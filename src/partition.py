"""Offline placement of concrete disclosure functions.

Inputs are small, trusted profiles and fixed placements. This analysis issues
no capabilities. All functions are scoped to one immutable history prefix.
"""
from __future__ import annotations

from contextlib import closing
from dataclasses import dataclass
import sqlite3
from itertools import combinations
from typing import Iterable

from .gate import enc, require
from .joint import Profile, decodes, snapshot

Names = tuple[str, ...]


def subsets(items: Iterable[str]):
    ordered = tuple(sorted(items))
    for n in range(len(ordered)+1):
        yield from combinations(ordered, n)


def admissible(p: Profile, names: Names) -> bool:
    """Global invariant. Unary, single-task and pooled-observation checks."""
    catalog = p.catalog()
    require(all(n in catalog for n in names))
    jobs = [catalog[n][0].name for n in names]
    return (len(jobs) == len(set(jobs))
            and all(decodes(catalog[n][1].values, catalog[n][0].required) for n in names)
            and p.safe(names))


def minimal_edges(p: Profile, history: Names, candidates: Names) -> tuple[Names, ...]:
    """Minimal forbidden sets of actual views, including task/schema restrictions."""
    require(admissible(p, history) and len(set(candidates)) == len(candidates)
            and set(candidates) <= p.catalog().keys() and not set(history).intersection(candidates))
    edges = []
    for s in subsets(candidates):
        if any(set(edge).issubset(s) for edge in edges):
            continue
        if not admissible(p, history + s):
            edges.append(s)
    return tuple(edges)


def crossing(edges: tuple[Names, ...], placement: dict[str, str]) -> tuple[Names, ...]:
    """Assume disjoint ownership and independent choice of any legal local set."""
    require(all(type(s) is str and s for s in placement.values()))
    require(all(set(e) <= placement.keys() for e in edges))
    return tuple(e for e in edges if len({placement[n] for n in e}) > 1)


def explicit_bad_union(p: Profile, history: Names, placement: dict[str, str]):
    """Independent direct test, for small trusted examples with distinct view IDs."""
    require(admissible(p, history) and set(placement) <= p.catalog().keys()
            and not set(history).intersection(placement))
    sites = sorted(set(placement.values()))
    for proposal in subsets(placement):
        local_sets = [tuple(n for n in proposal if placement[n] == s) for s in sites]
        if all(admissible(p, history + local) for local in local_sets):
            if not admissible(p, history + proposal):
                return proposal
    return None


@dataclass(frozen=True)
class Allocation:
    kept: Names
    withheld: Names
    total_utility: int
    request_sets: int


def static_allocation(p: Profile, history: Names, placement: dict[str, str]) -> Allocation:
    """Maximize total utility over all nonempty demand subsets, equally weighted.

    Each task has one fixed, individually admissible view in this experiment.
    Copies of a task, alternative views, adaptive demand and rights transfers
    require a separate objective. Local conflicts may remain inside one site.
    """
    names = tuple(sorted(placement))
    require(names and all(admissible(p, history + (n,)) for n in names))
    jobs = {n: p.catalog()[n][0] for n in names}
    require(len({j.name for j in jobs.values()}) == len(names))
    cuts = crossing(minimal_edges(p, history, names), placement)
    demands = list(subsets(names))[1:]
    sites = sorted(set(placement.values()))
    # Site scores depend only on the available subset. Cache by that subset.
    scores = {}
    def utility(available):
        if available not in scores:
            scores[available] = max(sum(jobs[v].utility for v in choice)
                                    for choice in subsets(available)
                                    if admissible(p, history + choice))
        return scores[available]

    opt = None
    for kept in subsets(names):
        if any(set(edge).issubset(kept) for edge in cuts):
            continue
        total = sum(utility(tuple(n for n in kept if placement[n] == site and n in request))
                    for request in demands for site in sites)
        rank = (-total, kept)
        if opt is None or rank < opt:
            opt = rank
    neg, kept = opt
    return Allocation(kept, tuple(n for n in names if n not in kept), -neg, len(demands))


def provision_site(path, p: Profile, placement: dict[str, str], site: str, epoch: int):
    """Trusted, pre-service provisioning of one blank site. No live migration.

    All sites MUST use the same trusted placement and profile. The parent
    service must not expose any file before provisioning finishes. Refuse
    nonempty histories, repeat installation and replacement of the scope.
    """
    layout = dict(placement)
    require(site in layout.values())
    plan = static_allocation(p, (), layout)
    allowed = tuple(k for k in plan.kept if layout[k] == site)
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        require(snapshot(db, p) == (0, epoch))
        require(db.execute("SELECT count(*) FROM reservation").fetchone()[0] == 0)
        db.execute("CREATE TABLE site_scope (id INTEGER PRIMARY KEY CHECK(id=1), "
                   "tenant TEXT NOT NULL, root TEXT NOT NULL, epoch INTEGER NOT NULL, "
                   "views BLOB NOT NULL)")
        db.execute("INSERT INTO site_scope VALUES (1,?,?,?,?)", (site, p.root, epoch, enc(allowed)))
    return allowed
