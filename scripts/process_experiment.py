"""Local process boundaries, not a network or a distributed database.

All children use synthetic requests and temporary SQLite files. No remote
service receives a request. A child exits abruptly at the named checkpoint.
"""
from contextlib import closing
from dataclasses import replace
import json
import multiprocessing as mp
import os
from pathlib import Path
import secrets
import sqlite3
import sys
import tempfile

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.gate import Auth, Denied, Effect, Monitor, Scope, State, initialize, manifest, seal  # noqa: E402
from src.joint import LocalBinding, Profile, initialize_ledger, reserve, rotate  # noqa: E402

from src.partition import provision_site  # noqa: E402

AUTH = Auth("example", "dispatcher", "agent", "holder", "session")
STATE = State(4, 2, 7, frozenset({"Owner"}))
PROFILE = Profile.load(ROOT/"examples/joint-profile.json")
CTX = mp.get_context("spawn")
SINGLE = ("east",)
EXIT_REJECTED = 21
EXIT_BEFORE = 71
EXIT_AFTER = 72


def provision(path):
    initialize(path, AUTH, STATE)
    initialize_ledger(path, PROFILE, 7)


def before_commit():
    # Instrument only the disposable worker. The production code is unchanged.
    connect = sqlite3.connect

    def instrument(*args, **kwargs):
        db = connect(*args, **kwargs)
        def trace(sql):
            if sql.strip().upper() == "COMMIT":
                os._exit(EXIT_BEFORE)
        db.set_trace_callback(trace)
        return db
    sqlite3.connect = instrument


def reserve_child(path, checkpoint):
    if checkpoint == "before":
        before_commit()
    reserve(path, PROFILE, AUTH, 0, 7, SINGLE)
    os._exit(EXIT_AFTER)


def race_child(path, task, start, tenant):
    start.wait(timeout=20)
    try:
        who = replace(AUTH, actor=task, sid=task, tenant=tenant)
        if not reserve(path, PROFILE, who, 0, 7, (task,)):
            raise RuntimeError("unexpected empty plan at revision zero")
    except Denied:
        os._exit(EXIT_REJECTED)


def package(ticket):
    """Only the test issuer gets signing keys. Send public keys and seals."""
    binding = LocalBinding(PROFILE, 1, "derivation:1")
    e = Effect(b"AM", "mailbox:partner-17", "ops", "notify", "v1", "status", "slot-3",
               binding.artifact(ticket), frozenset({"Owner"}), True)
    scope = Scope(ticket, 100, 160)
    keys, approvals = {}, []
    doc = manifest(AUTH, e, STATE, scope)
    for role, user in [("INVOKE", "issuer"), ("DECLASSIFY", "alice")]:
        sk = Ed25519PrivateKey.generate()
        keys[(role, "test", user)] = sk.public_key().public_bytes_raw()
        approvals.append(seal(sk, role, "test", user, doc))
    return (keys, binding, secrets.token_bytes(32), secrets.token_bytes(32),
            (AUTH, e, scope, approvals[0], (approvals[1],)))


def consume(path, request):
    pub, binding, audit_key, vault_key, args = request
    keys = {k: Ed25519PublicKey.from_public_bytes(b) for k, b in pub.items()}
    monitor = Monitor(path, keys, {"alice": frozenset({"Owner"})},
                      audit_key, vault_key, lambda: 110, binding)
    try:
        monitor.redeem(*args)
        return "admitted"
    except Denied:
        return "denied"


def admission_child(path, request, checkpoint):
    if checkpoint == "before":
        before_commit()
    if consume(path, request) != "admitted":
        raise RuntimeError("initial admission failed")
    # The effect is the durable ADMITTED row. No reply reaches the parent.
    os._exit(EXIT_AFTER)


def run_children(calls):
    children = [CTX.Process(target=fn, args=args) for fn, args in calls]
    try:
        for child in children:
            child.start()
        for child in children:
            child.join(timeout=30)
            if child.is_alive():
                raise TimeoutError("worker deadline")
            if child.exitcode not in (0, EXIT_REJECTED, EXIT_BEFORE, EXIT_AFTER):
                raise RuntimeError(f"unexpected worker exit: {child.exitcode}")
        return sorted(child.exitcode for child in children)
    finally:
        for child in children:
            if child.is_alive():
                child.terminate()
                child.join()


def counts(path):
    tables = ("reservation", "spent", "audit", "evidence")
    with closing(sqlite3.connect(path)) as db:
        if db.execute("PRAGMA integrity_check").fetchone() != ("ok",):
            raise RuntimeError("integrity check failed")
        return {t: db.execute("SELECT count(*) FROM "+t).fetchone()[0] for t in tables}


def check(condition):
    if not condition:
        raise RuntimeError("checkpoint outcome differs from expected behavior")


def race(folder, shared, offline=False):
    a, b = folder/"a.db", folder/("a.db" if shared else "b.db")
    for path in {a,b}:
        provision(path)
    if offline:
        layout = {"east-slot":"site-A", "west-slot":"site-B", "copy-slot":"site-B"}
        check(provision_site(a, PROFILE, layout, "site-A", 7) == ())
        check(provision_site(b, PROFILE, layout, "site-B", 7) == ("copy-slot","west-slot"))
    barrier = CTX.Barrier(2)
    exits = run_children([(race_child, (a, "east", barrier, "site-A")),
                          (race_child, (b, "west", barrier, "site-B"))])
    protected = shared or offline
    check(exits == ([0, EXIT_REJECTED] if protected else [0,0]))
    names = []
    for path in {a,b}:
        with closing(sqlite3.connect(path)) as db:
            names.extend(v for v, in db.execute("SELECT view FROM reservation"))
    safe = PROFILE.safe(tuple(names))
    check(len(names) == (1 if protected else 2) and safe == protected)
    if offline:
        check(names == ["west-slot"])
    return {"workers": 2, "ledger_files": len({a,b}), "reservations": len(names),
            "jointly_safe_to_materialize": safe, "actual_messages_sent": 0}


def run():
    report = {"environment": "local Python spawn, SQLite files, synthetic approvals and fixed clock"}
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        for shared in (True, False):
            key = "shared" if shared else "independent"
            (base/key).mkdir()
            report[key] = race(base/key, shared)
        (base/"offline").mkdir()
        report["preallocated"] = race(base/"offline", False, offline=True)
        for checkpoint in ("before", "after"):
            pre = checkpoint == "before"
            expected = [EXIT_BEFORE if pre else EXIT_AFTER]
            path = base/("plan-"+checkpoint+".db")
            provision(path)
            check(run_children([(reserve_child, (path, checkpoint))]) == expected)
            saved = counts(path)["reservation"]
            west = reserve(path, PROFILE, AUTH, saved, 7, ("west",))
            check(saved == int(not pre) and bool(west) == pre)
            report["reservation_exit_"+checkpoint+"_commit"] = {
                "reservations_after_exit":saved, "west_can_reserve":bool(west)}

            path = base/("admit-"+checkpoint+".db")
            provision(path)
            ticket = reserve(path, PROFILE, AUTH, 0, 7, SINGLE)["east-slot"]
            request = package(ticket)
            check(run_children([(admission_child, (path, request, checkpoint))]) == expected)
            after_exit = counts(path)
            check(after_exit == dict(reservation=1, spent=int(not pre),
                                     audit=int(not pre), evidence=int(not pre)))
            retry = consume(path, request)
            final = counts(path)
            check(retry == ("admitted" if pre else "denied"))
            check(final == dict(reservation=1, spent=1, audit=1, evidence=1))
            report["admission_exit_"+checkpoint+"_commit"] = {
                "after_exit": after_exit, "same_request_retry":retry, "after_retry":final}

        path = base/"epoch.db"
        provision(path)
        request = package(reserve(path, PROFILE, AUTH, 0, 7, SINGLE)["east-slot"])
        rotate(path, PROFILE, 8)
        stale = consume(path, request)
        west = reserve(path, PROFILE, AUTH, 2, 8, ("west",))
        check(stale == "denied" and not west and counts(path)["reservation"] == 1)
        report["rotation"] = {"old_ticket": stale, "west_can_reserve":bool(west)}
    return report


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
