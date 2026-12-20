"""Synthetic fixtures only. These tests exercise Python, not Rattle or an MCP service."""
import base64
import hmac
import itertools
import json
import secrets
import sqlite3
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from dataclasses import replace
from pathlib import Path
from threading import Barrier

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

from src.gate import (Auth, Denied, Effect, Monitor, Scope, State, advance,
                      check_chain, eligible, initialize, manifest, model_gen, seal, sha)


class GateTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "fixture.db"
        self.a = Auth("t1", "requester", "agent-7", "attested-key", "session-4")
        self.s = State(2, 7, 12, frozenset({"Legal"}))
        self.e = Effect(b"REVIEW", "mailbox:partner-17", "ops", "notify", "v1",
                        "status", "slot-3", "artifact:9", frozenset({"Finance"}), True)
        self.scope = Scope(secrets.token_hex(16), 100, 160)
        self.now = 120
        self.sk = {p: Ed25519PrivateKey.generate() for p in ["issuer", "sam", "lee"]}
        keys = {("INVOKE" if p == "issuer" else "DECLASSIFY", "k-" + p, p): k.public_key()
                for p, k in self.sk.items()}
        self.m = Monitor(self.path, keys, {"sam": frozenset({"Finance"}), "lee": frozenset({"Legal"})},
                         secrets.token_bytes(32), secrets.token_bytes(32), lambda: self.now)
        initialize(self.path, self.a, self.s)
        self.request = self.signed()

    def signed(self, **changes):
        r = dict(a=self.a, e=self.e, scope=self.scope, state=self.s)
        r.update(changes)
        doc = manifest(**dict(a=r["a"], e=r["e"], scope=r["scope"], s=r.pop("state")))
        r["cap"] = seal(self.sk["issuer"], "INVOKE", "k-issuer", "issuer", doc)
        r["approvals"] = tuple(seal(self.sk[p], "DECLASSIFY", "k-"+p, p, doc) for p in ("sam", "lee"))
        return r

    def call(self, **changes):
        return self.m.redeem(**{**self.request, **changes})

    def rows(self, sql="SELECT * FROM audit ORDER BY seq"):
        with closing(sqlite3.connect(self.path)) as db:
            return list(db.execute(sql))

    def test_01_owner_and_integrity(self):
        first, second = self.request["approvals"]
        for items in [(), (first,), (second,), (first, first), (first, replace(second, principal="sam"))]:
            with self.subTest(items=len(items)), self.assertRaises(Denied):
                self.call(approvals=items)
        with self.assertRaises(Denied):
            self.call(e=replace(self.e, control_ok=False))
        self.assertFalse(self.rows())
        self.assertEqual(self.call()[0], 1)

    def test_02_clean_flow_still_requires_capability(self):
        a = replace(self.a, sid="clean")
        s = State(1, 1, 1, frozenset())
        e = replace(self.e, label=frozenset())
        with closing(sqlite3.connect(self.path)) as db, db:
            db.executescript("DROP TABLE live; DROP TABLE spent; DROP TABLE audit; DROP TABLE evidence;")
        initialize(self.path, a, s)
        fresh = self.signed(a=a, e=e, state=s)
        fresh["approvals"] = ()
        with self.assertRaises(Denied):
            self.m.redeem(**{**fresh, "cap": self.request["cap"]})
        self.m.redeem(**fresh)
        self.assertEqual(json.loads(self.rows()[0][1])["kind"], "FLOW")

    def test_03_effect_substitution(self):
        for field, other in dict(body=b"REVlEW", destination="mailbox:partner-18", account="legal",
                                 tool="broadcast", tool_version="v2", purpose="training",
                                 occurrence="slot-4", artifact="artifact:10", label=frozenset()).items():
            with self.subTest(field=field), self.assertRaises(Denied):
                self.call(e=replace(self.e, **{field: other}))
        changed = self.signed(e=replace(self.e, body=b"REVIEW "))
        with self.assertRaises(Denied):
            self.m.redeem(**{**changed, "approvals": self.request["approvals"]})
        self.assertFalse(self.rows())

    def test_04_caller_or_sender_substitution(self):
        for field in ("tenant", "sub", "actor", "holder", "sid"):
            with self.subTest(field=field), self.assertRaises(Denied):
                self.call(a=replace(self.a, **{field: "other"}))

    def test_05_stale_context(self):
        new = replace(self.s, epoch=3, taint=self.s.taint | {"HR"})
        advance(self.path, self.a, new)
        with self.assertRaises(Denied):
            self.call()
        with self.assertRaises(Denied):
            self.m.redeem(**self.signed(state=new))
        with self.assertRaises(Denied):
            advance(self.path, self.a, self.s)

    def test_06_acl_and_policy(self):
        for field in ("acl", "policy", "epoch"):
            with self.subTest(field=field), self.assertRaises(Denied):
                self.m.redeem(**self.signed(state=replace(self.s, **{field: 99})))
        new = replace(self.s, epoch=3, active=False)
        advance(self.path, self.a, new)
        with self.assertRaises(Denied):
            self.m.redeem(**self.signed(state=new))

    def test_07_time_and_rollback(self):
        for self.now in (99, 160, 170):
            with self.assertRaises(Denied):
                self.call()
        self.now = 120
        with self.assertRaises(Denied):
            self.m.redeem(**self.signed(scope=replace(self.scope, expiry=221)))
        clock = iter([159, 160])
        with self.assertRaises(Denied):
            replace(self.m, clock=lambda: next(clock)).redeem(**self.request)
        for name in ("spent", "audit", "evidence"):
            self.assertFalse(self.rows("SELECT * FROM " + name))
        self.now = 100
        self.call()

    def test_08_signature_domains(self):
        bad = replace(self.request["cap"], signature=bytes(64))
        for token in (bad, self.request["approvals"][0]):
            with self.assertRaises(Denied):
                self.call(cap=token)
        with self.assertRaises(Denied):
            self.call(scope=replace(self.scope, nonce=secrets.token_hex(16)))

    def test_09_parallel_replay(self):
        ready = Barrier(16)
        def contender(_):
            ready.wait(timeout=10)
            try:
                self.call()
                return 1
            except Denied:
                return 0
        with ThreadPoolExecutor(max_workers=16) as pool:
            self.assertEqual(sum(pool.map(contender, range(16))), 1)
        self.assertEqual(len(self.rows()), 1)

    def test_10_confidential_evidence(self):
        self.call()
        _, event, _ = self.rows()[0]
        ref, iv, ct = self.rows("SELECT * FROM evidence")[0]
        self.assertNotIn(self.e.body, event)
        self.assertNotIn(sha(self.e.body).encode(), event)
        self.assertNotIn(self.e.destination.encode(), event)
        vault = AESGCM(self.m.vault_key)
        data = vault.decrypt(iv, ct, event)
        tag = hmac.digest(self.m.audit_key, b"ifc-audit-v1/" + ref.encode() + data, "sha256").hex()
        self.assertTrue(hmac.compare_digest(tag, json.loads(event)["tag"]))
        self.assertEqual(base64.b64decode(json.loads(data)["body"]), self.e.body)
        with self.assertRaises(InvalidTag):
            vault.decrypt(iv, ct, event + b" ")

    def test_11_checkpoint_required(self):
        old = self.call()
        new = self.m.redeem(**self.signed(scope=replace(self.scope, nonce=secrets.token_hex(16))))
        rows = self.rows()
        check_chain(rows, new)
        check_chain(rows[:1], old)  # old head alone cannot reveal a missing suffix
        with self.assertRaises(Denied):
            check_chain(rows[:1], new)
        i, event, head = rows[0]
        with self.assertRaises(Denied):
            check_chain([(i, event + b" ", head), rows[1]], new)

    def test_12_control_channel(self):
        # Same public text, secret-dependent decision to send or stay silent.
        public = frozenset()
        self.assertFalse(model_gen(public, public))
        self.assertTrue(model_gen(frozenset({"Legal"}), public))
        self.assertFalse(eligible(True, False, True, True, True))
        with self.assertRaises(Denied):
            model_gen(public, None)

    def test_13_boolean_projection(self):
        bits = [False, True]
        for pc, data in itertools.product(bits, repeat=2):
            labels = [frozenset(), frozenset({"owner"})]
            self.assertEqual(bool(model_gen(labels[pc], labels[data])), pc or data)
        for h, a, i, c, f in itertools.product(bits, repeat=5):
            blockers = [h and not a, not i, not c, not f]
            self.assertEqual(eligible(h, a, i, c, f), not any(blockers))


if __name__ == "__main__":
    unittest.main()
