"""Exact disclosure planning for a closed, deterministic, finite catalog.

All metadata, task requests and weights are fixed by a trusted host BEFORE
the actual world is read. Only the final local adapter may materialize a row.
One profile covers one persistent knowledge domain, across rooms/epochs.
"""
from __future__ import annotations

import json
import secrets
import sqlite3
from contextlib import closing
from dataclasses import asdict, dataclass
from itertools import combinations, product
from pathlib import Path

from .gate import Auth, Effect, Scope, enc, require, sha

Column = tuple[str, ...]


@dataclass(frozen=True)
class Rule:
    members: tuple[str, ...]
    side: Column
    num: int
    den: int


@dataclass(frozen=True)
class View:
    name: str
    values: Column


@dataclass(frozen=True)
class Task:
    name: str
    readers: tuple[str, ...]  # stable principals, including durable copies
    required: Column         # minimum answer the receiving party must recover
    utility: int
    options: tuple[View, ...]


def decodes(view: Column, required: Column) -> bool:
    """A deterministic decoder exists iff equal views imply equal answers."""
    mapping = {}
    return all(mapping.setdefault(v, t) == t for v, t in zip(view, required, strict=True))


def bounded(secret: Column, mass: tuple[int, ...], num: int, den: int,
            observations: tuple[Column, ...]) -> bool:
    """Check every nonempty cell using integers. Inputs validated by Profile."""
    bins = {}
    for i, s in enumerate(secret):
        key = tuple(col[i] for col in observations)
        counts = bins.setdefault(key, {})
        counts[s] = counts.get(s, 0) + mass[i]
    return all(den * max(group.values()) <= num * sum(group.values())
               for group in bins.values())


@dataclass(frozen=True)
class Profile:
    domain: str
    secret: Column
    mass: tuple[int, ...]
    rules: tuple[Rule, ...]
    tasks: tuple[Task, ...]

    def __post_init__(self):
        def strings(seq):
            return type(seq) is tuple and bool(seq) and all(type(x) is str and x for x in seq)
        def vector(seq):
            require(strings(seq) and len(seq) == len(self.secret))
        def ids(seq):
            require(strings(seq) and len(set(seq)) == len(seq))

        ids((self.domain,))
        vector(self.secret)
        require(type(self.mass) is tuple and len(self.mass) == len(self.secret)
                and all(type(x) is int and x > 0 for x in self.mass))
        require(type(self.rules) is tuple and self.rules and type(self.tasks) is tuple)
        covered = set()
        for r in self.rules:
            ids(r.members)
            vector(r.side)
            require(type(r.num) is type(r.den) is int and 0 < r.num <= r.den)
            covered.update(r.members)
        ids(tuple(t.name for t in self.tasks))
        ids(tuple(v.name for t in self.tasks for v in t.options))
        for t in self.tasks:
            ids(t.readers)
            require(set(t.readers) <= covered and type(t.utility) is int and t.utility > 0)
            require(type(t.options) is tuple and t.options)
            vector(t.required)
            for v in t.options:
                vector(v.values)
        require(self.safe(()))  # reject a policy already broken by side information

    @classmethod
    def load(cls, path):
        """Trusted local fixture. Structural checks also live in scripts/check.py."""
        doc = json.loads(Path(path).read_text())
        def rule(members, side, num, den):
            return Rule(tuple(members), tuple(side), num, den)
        def view(name, values):
            return View(name, tuple(values))
        def task(name, readers, required, utility, options):
            return Task(name, tuple(readers), tuple(required), utility, tuple(view(**v) for v in options))
        doc["mass"], doc["secret"] = tuple(doc["mass"]), tuple(doc["secret"])
        doc["rules"] = tuple(rule(**r) for r in doc["rules"])
        doc["tasks"] = tuple(task(**t) for t in doc["tasks"])
        return cls(**doc)

    @property
    def root(self):
        return sha(enc(asdict(self)))

    def catalog(self):
        return {v.name: (t, v) for t in self.tasks for v in t.options}

    def safe(self, names: tuple[str, ...]) -> bool:
        catalog = self.catalog()
        require(all(k in catalog for k in names))
        for rule in self.rules:
            cols = tuple(catalog[k][1].values for k in names
                         if set(rule.members).intersection(catalog[k][0].readers))
            if not bounded(self.secret, self.mass, rule.num, rule.den, (rule.side,) + cols):
                return False
        return True

    def conflicts(self, history: tuple[str, ...], jobs: tuple[str, ...]):
        """Minimal infeasible sets of exact answer obligations, internal only."""
        by_job = {t.name: t for t in self.tasks}
        require(self.safe(history) and len(set(jobs)) == len(jobs) and set(jobs) <= by_job.keys())
        edges = []
        catalog = self.catalog()
        for size in range(1, len(jobs)+1):
            for subset in combinations(sorted(jobs), size):
                if any(set(edge) <= set(subset) for edge in edges):
                    continue
                for rule in self.rules:
                    sees = lambda t: bool(set(rule.members).intersection(t.readers))
                    past = tuple(catalog[k][1].values for k in history if sees(catalog[k][0]))
                    need = tuple(by_job[j].required for j in subset if sees(by_job[j]))
                    if not bounded(self.secret, self.mass, rule.num, rule.den, (rule.side,) + past + need):
                        edges.append(subset)
                        break
        return tuple(edges)

    def best(self, history: tuple[str, ...], jobs: tuple[str, ...], *,
             available: frozenset[str] | None = None) -> tuple[str, ...]:
        """Maximize public utility, then choose the lexicographically first ID tuple."""
        catalog = self.catalog()
        by_job = {t.name: t for t in self.tasks}
        require(self.safe(history) and len(set(jobs)) == len(jobs) and set(jobs) <= by_job.keys())
        require(set(jobs).isdisjoint(catalog[k][0].name for k in history))
        if available is not None:
            require(available <= catalog.keys() and set(jobs) <= {catalog[k][0].name for k in available})
        choices = []
        for job in sorted(jobs):
            task = by_job[job]
            choices.append((None,) + tuple(v.name for v in task.options
                                             if (available is None or v.name in available)
                                             and decodes(v.values, task.required)))
        winner = (0, ())
        for candidate in product(*choices):
            names = tuple(v for v in candidate if v is not None)
            score = sum(catalog[k][0].utility for k in names)
            if (-score, names) < winner and self.safe(history + names):
                winner = (-score, names)
        return winner[1]


def initialize_ledger(path, profile: Profile, epoch: int):
    """Provision once at a trusted location. Reinitialization is an error."""
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        db.execute("CREATE TABLE domain (id INTEGER PRIMARY KEY CHECK(id=1), "
                   "root TEXT NOT NULL, rev INTEGER NOT NULL, epoch INTEGER NOT NULL)")
        db.execute("CREATE TABLE reservation (nonce TEXT PRIMARY KEY, job TEXT UNIQUE, "
                   "view TEXT, who BLOB, rev INTEGER, epoch INTEGER)")
        db.execute("INSERT INTO domain VALUES (1,?,0,?)", (profile.root, epoch))


def snapshot(db, profile):
    row = db.execute("SELECT root, rev, epoch FROM domain WHERE id=1").fetchone()
    require(row is not None and row[0] == profile.root)
    return row[1:]


def rotate(path, profile: Profile, new_epoch: int):
    """Invalidate outstanding tickets without deleting any historical observation."""
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        _, old = snapshot(db, profile)
        require(new_epoch > old)
        db.execute("UPDATE domain SET rev=rev+1, epoch=?", (new_epoch,))


def offline_scope(db, profile, epoch, who):
    """Read only host-provisioned limits. Absence is the original shared mode."""
    site = db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='site_scope'").fetchone()
    if site is None:
        return None
    row = db.execute("SELECT tenant, root, epoch, views FROM site_scope WHERE id=1").fetchone()
    require(row is not None and row[:3] == (who.tenant, profile.root, epoch))
    return frozenset(json.loads(row[3]))


def reserve(path, profile: Profile, who: Auth, revision: int, epoch: int, jobs: tuple[str, ...]):
    """Serialize the cross-room decision. Output is private to trusted services.

    Absence, timeout, denial after reservation and UNKNOWN never refund capacity.
    Admission of a subset may be observable. Its selection must be independent
    of the actual world, or modeled as part of the full observable columns.
    """
    with closing(sqlite3.connect(path, timeout=10)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        require(snapshot(db, profile) == (revision, epoch))
        history = tuple(r[0] for r in db.execute("SELECT view FROM reservation ORDER BY rev, job"))
        limits = offline_scope(db, profile, epoch, who)
        selected = profile.best(history, jobs, available=limits)
        catalog = profile.catalog()
        result = {}
        for name in selected:
            nonce = secrets.token_hex(16)
            db.execute("INSERT INTO reservation VALUES (?,?,?,?,?,?)",
                       (nonce, catalog[name][0].name, name, enc(asdict(who)), revision+1, epoch))
            result[name] = nonce
        if selected:
            db.execute("UPDATE domain SET rev=rev+1")
        return result


@dataclass(frozen=True)
class LocalBinding:
    """Single-recipient integration for the existing fixed local notify sink.

    Generated by the trusted adapter after reservation. world and lineage
    come from a pinned source snapshot, never from the request or the model.
    Only constant-envelope, single-slot releases fit this adapter.
    """
    profile: Profile
    world: int
    lineage: str

    def artifact(self, ticket):
        return sha(enc(["joint-local-v1", self.profile.root, self.lineage, ticket]))

    def check(self, db, a: Auth, e: Effect, scope: Scope):
        _, epoch = snapshot(db, self.profile)
        row = db.execute("SELECT view,who,epoch FROM reservation WHERE nonce=?", (scope.nonce,)).fetchone()
        require(row is not None and row[1:] == (enc(asdict(a)), epoch))
        limits = offline_scope(db, self.profile, epoch, a)
        require(limits is None or row[0] in limits)
        task, view = self.profile.catalog()[row[0]]
        require(task.readers == (e.destination,) and 0 <= self.world < len(view.values))
        require(e.artifact == self.artifact(scope.nonce) and e.body == view.values[self.world].encode())
