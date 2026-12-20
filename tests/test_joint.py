"""Synthetic cross-room decisions and optional integration with the signed sink."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from dataclasses import replace
from itertools import combinations, product
from pathlib import Path
import secrets
import sqlite3
import tempfile
from threading import Barrier
import unittest

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from src.gate import Auth, Denied, Effect, Monitor, Scope, State, initialize, manifest, seal
from src.joint import (Profile, Task, Rule, View, LocalBinding, bounded, decodes,
                       initialize_ledger, reserve, rotate)

ROOT = Path(__file__).resolve().parents[1]


class JointTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/"joint.db"
        self.profile = Profile.load(ROOT/"examples/joint-profile.json")
        self.a = Auth("tenant", "user", "agent", "holder", "session")
        self.state = State(4, 2, 7, frozenset({"Owner"}))
        initialize(self.path, self.a, self.state)
        initialize_ledger(self.path, self.profile, 7)

    def reserve(self, *jobs, rev=0, epoch=7):
        return reserve(self.path, self.profile, self.a, rev, epoch, jobs)

    def test_individual_vs_coalition(self):
        p = self.profile
        self.assertTrue(p.safe(("east-slot",)))
        self.assertTrue(p.safe(("west-slot",)))
        self.assertFalse(p.safe(("east-slot", "west-slot")))
        self.assertTrue(replace(p, rules=p.rules[:-1]).safe(("east-slot", "west-slot")))
        self.assertTrue(p.safe(("west-slot", "copy-slot")))

    def test_joint_tasks_and_information_loss(self):
        p = self.profile
        jobs = ("west-copy", "east", "west")
        self.assertEqual(p.conflicts((), jobs), (("east","west"), ("east","west-copy")))
        self.assertEqual(p.best((), jobs), ("west-slot", "copy-slot"))
        self.assertEqual(p.best((), ("east",)), ("east-slot",))
        t = p.tasks[0]
        self.assertFalse(decodes(t.options[0].values, t.required))
        self.assertTrue(p.safe(("east-erased",)))
        self.assertTrue(decodes(t.options[2].values, t.required))
        self.assertFalse(p.safe(("east-extra",)))
        self.assertEqual(p.conflicts(("east-slot",), ("west",)), (("west",),))

    def test_side_information_and_unequal_prior(self):
        p = self.profile
        joint = replace(p.rules[-1], side=p.tasks[1].required)
        self.assertEqual(replace(p, rules=(joint,)).best((), ("east",)), ())
        # A balanced prior can conceal a conditional 9/10 risk.
        q = replace(p, mass=(9,1,9,1))
        self.assertFalse(q.safe(("east-slot",)))
        self.assertTrue(replace(q, rules=(replace(p.rules[-1], num=9, den=10),)).safe(("east-slot",)))
        with self.assertRaises(Denied):
            replace(p, mass=(9,1,1,1))

    def test_unknown_invalid_and_repeated(self):
        for changes in [dict(rules=()), dict(secret=("odd",)), dict(mass=(0,1,1,1)),
                        dict(tasks=self.profile.tasks*2), dict(rules=self.profile.rules[:1])]:
            with self.assertRaises(Denied):
                replace(self.profile, **changes)
        for names in [("new",), ("east", "east")]:
            with self.assertRaises(Denied):
                self.reserve(*names)
        with self.assertRaises(Denied):
            self.profile.safe(("unstamped",))
        self.reserve("east")
        with self.assertRaises(Denied):
            self.reserve("east", rev=1)

    def test_three_party_conflict(self):
        worlds = tuple(product("01", repeat=3))
        s = tuple(str(w.count("1") % 2) for w in worlds)
        def task(i):
            col = tuple(w[int(i)] for w in worlds)
            return Task(i, (i,), col, 1, (View(i, col),))
        names = ("0","1","2")
        rule = Rule(names, ("fixed",)*8, 1, 2)
        p = Profile("test", s, (1,)*8, (rule,), tuple(map(task, names)))
        self.assertTrue(all(p.safe(pair) for pair in combinations(names, 2)))
        self.assertFalse(p.safe(names))
        self.assertEqual(p.conflicts((), names), (names,))
        self.assertEqual(p.best((), names), names[:2])

    def test_four_world_matching(self):
        secret = self.profile.secret
        count = 0
        for left, right in product(product("01", repeat=4), repeat=2):
            a, b, c, d = zip(left, right)
            matching = (a == b and d == c) or (a == c and d == b)
            self.assertEqual(matching, bounded(secret, (1,)*4, 1, 2, (left, right)))
            count += 1
        self.assertEqual(count, 256)

    def test_receipt_and_selection_channel(self):
        s = self.profile.secret
        plain = ("REVIEW",)*4
        self.assertTrue(bounded(s,(1,)*4,1,2,(plain,)))
        timing = tuple("late" if item == "same" else "early" for item in s)
        self.assertFalse(bounded(s,(1,)*4,1,2,(plain, timing)))
        # Seeing approval vs refusal is itself a binary release.
        refusal = tuple("sent" if item == "same" else "denied" for item in s)
        self.assertFalse(bounded(s,(1,)*4,1,2,(refusal,)))

    def test_atomic_cross_room_race(self):
        barrier = Barrier(2)
        def run(job):
            barrier.wait()
            who = replace(self.a, sid=job, actor=job)
            try:
                return job, reserve(self.path, self.profile, who, 0, 7, (job,))
            except Denied:
                return job, None
        with ThreadPoolExecutor(max_workers=2) as pool:
            results = list(pool.map(run, ["east", "west"]))
        self.assertEqual(sum(bool(views) for _, views in results), 1)
        other, = [job for job, views in results if views is None]
        self.assertEqual(self.reserve(other, rev=1), {})

    def test_unknown_no_refund_and_epoch(self):
        self.reserve("east")
        # No admission or delivery evidence is recorded. The reservation stays.
        rotate(self.path, self.profile, 8)
        with self.assertRaises(Denied):
            self.reserve("west", rev=2)
        self.assertEqual(self.reserve("west", rev=2, epoch=8), {})
        with self.assertRaises(Denied):
            reserve(self.path, replace(self.profile, domain="reset"), self.a, 2, 8, ("west",))
        with self.assertRaises(sqlite3.OperationalError):
            initialize_ledger(self.path, self.profile, 9)

    def signed_case(self, token, value=b"AM", world=1, artifact=None):
        binding = LocalBinding(self.profile, world, "derivation:1")
        e = Effect(value, "mailbox:partner-17", "ops", "notify", "v1", "status", "slot-3",
                   artifact or binding.artifact(token), frozenset({"Owner"}), True)
        scope = Scope(token, 100, 160)
        keys, seals = {}, []
        doc = manifest(self.a, e, self.state, scope)
        for kind, principal in [("INVOKE", "issuer"), ("DECLASSIFY", "alice")]:
            sk = Ed25519PrivateKey.generate()
            keys[(kind, "key", principal)] = sk.public_key()
            seals.append(seal(sk, kind, "key", principal, doc))
        monitor = Monitor(self.path, keys, {"alice": frozenset({"Owner"})},
                          secrets.token_bytes(32), secrets.token_bytes(32), lambda: 110, binding)
        return monitor, (self.a, e, scope, seals[0], (seals[1],))

    def test_signed_effect_must_match_reservation(self):
        ticket = self.reserve("east")["east-slot"]
        for request in [self.signed_case("0"*32), self.signed_case(ticket, b"PM"),
                        self.signed_case(ticket, artifact="unbound")]:
            # Both signatures are valid for these requests.
            with self.assertRaises(Denied):
                request[0].redeem(*request[1])
        monitor, args = self.signed_case(ticket)
        with self.assertRaises(Denied):
            replace(monitor, binding=None).redeem(*args)
        self.assertEqual(monitor.redeem(*args)[0], 1)
        with self.assertRaises(Denied):
            monitor.redeem(*args)
        with closing(sqlite3.connect(self.path)) as db:
            self.assertEqual(db.execute("SELECT count(*) FROM audit").fetchone()[0], 1)

    def test_wrong_reader_and_old_roster(self):
        other = self.reserve("west")["west-slot"]
        monitor, args = self.signed_case(other, b"PM")
        with self.assertRaises(Denied):
            monitor.redeem(*args)
        copy = self.reserve("west-copy",rev=1)["copy-slot"]
        monitor, args = self.signed_case(copy, b"PM")
        rotate(self.path, self.profile, 8)
        with self.assertRaises(Denied):
            monitor.redeem(*args)

    def test_roster_invalidation_alone(self):
        ticket = self.reserve("east")["east-slot"]
        monitor, args = self.signed_case(ticket)
        rotate(self.path, self.profile, 8)
        with self.assertRaises(Denied):
            monitor.redeem(*args)

    def test_auth_bound_to_ticket(self):
        other = replace(self.a, sid="other-session")
        ticket = reserve(self.path, self.profile, other, 0, 7, ("east",))["east-slot"]
        monitor, args = self.signed_case(ticket)
        with self.assertRaises(Denied):
            monitor.redeem(*args)
