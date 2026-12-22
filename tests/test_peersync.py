"""PeerSync bot.v1 profile: schema, fixture and nine adversarial conformance vectors.

The vectors describe guarantees of qybaihe/botark PR #256 (merged 88b0db2).
Each is replayed through src/peersync.py twice: the merged rules ("final")
must match `expected`; the first PR 3b commit ("initial") must match
`regression.outcome`. No network, keys or wall clock are used.
"""
import base64
import hashlib
import json
import unittest
from pathlib import Path

from jsonschema import Draft202012Validator

from src import peersync
from src.peersync import (
    BotCert, BotRow, Member, PeerSyncError, Roster, World, ZERO_PREV_HASH,
    assert_roster_shape, assert_roster_succession, cert_arrival, cert_usable,
    peer_id, replay, revoked_list, sign_pub, union_revoked,
)

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = json.loads((ROOT / "schemas/peersync-profile.schema.json").read_text(encoding="utf8"))
PROFILE = json.loads((ROOT / "examples/peersync-profile.json").read_text(encoding="utf8"))
VECTORS = json.loads((ROOT / "conformance/vectors/peersync-3b-vectors.json").read_text(encoding="utf8"))

KNOWN_COMMITS = {
    "88b0db2871d41932d9794a06a3ea324de1d3265f",
    "b1aeefff82416c28b69a0c2c086e2b6c07556d11",
    "c4904ac16f967f0a147a3a564f51e8d37b4df377",
    "5dcc4a8417fc1e2b756be1dfeec3a3f5939f6590",
    "a7936acfe6dc311d99e92ac587ee28374465618f",
}
VECTOR_KEYS = ("id", "suite", "title", "threat", "invariant", "precondition", "clock",
               "sequence", "expected_verdict", "expected", "rationale", "source_ref", "regression")


def subset(actual, expected):
    """True when every key/value named in expected is present and equal in actual."""
    if isinstance(expected, dict):
        return isinstance(actual, dict) and all(
            key in actual and subset(actual[key], expected[key]) for key in expected)
    if isinstance(expected, list):
        return (isinstance(actual, list) and len(actual) == len(expected)
                and all(subset(a, e) for a, e in zip(actual, expected)))
    return actual == expected


def validator_for(def_name):
    root = {"$schema": SCHEMA["$schema"], "$defs": SCHEMA["$defs"],
            "$ref": f"#/$defs/{def_name}"}
    Draft202012Validator.check_schema(root)
    return Draft202012Validator(root)


class PeerSyncProfileSchemaTest(unittest.TestCase):
    def test_schema_and_profile_fixture(self):
        Draft202012Validator.check_schema(SCHEMA)
        validator = Draft202012Validator(SCHEMA)
        validator.validate(PROFILE)
        for field in PROFILE:
            mutant = {k: v for k, v in PROFILE.items() if k != field}
            self.assertFalse(validator.is_valid(mutant), f"missing profile property accepted: {field}")
        self.assertFalse(validator.is_valid({**PROFILE, "extra": 1}))
        self.assertFalse(validator.is_valid({**PROFILE, "profile": "peersync-bot-v2"}))

    def test_constants_are_pinned_to_the_implementation(self):
        self.assertEqual(PROFILE["constants"], peersync.CONSTANTS)
        schema_consts = {k: v["const"] for k, v in SCHEMA["properties"]["constants"]["properties"].items()}
        self.assertEqual(schema_consts, peersync.CONSTANTS)
        required = SCHEMA["properties"]["constants"]["required"]
        self.assertEqual(set(required), set(peersync.CONSTANTS))

    def test_source_pins_merge_and_review_commits(self):
        for value in (PROFILE["source"]["mergeCommit"], PROFILE["source"]["initialCommit"],
                      PROFILE["source"]["reviewFixCommit"], PROFILE["source"]["hardeningCommit"],
                      PROFILE["source"]["maintainerCommit"]):
            self.assertIn(value, KNOWN_COMMITS)
        for field in ("mergeCommit", "initialCommit", "reviewFixCommit", "hardeningCommit",
                      "maintainerCommit"):
            bad = {**PROFILE, "source": {**PROFILE["source"], field: "0" * 40}}
            self.assertFalse(Draft202012Validator(SCHEMA).is_valid(bad))

    def test_bot_cert_def_bounds_and_forbidden_fields(self):
        cert = PROFILE["fixtures"]["botCert"]
        validator = validator_for("botCert")
        validator.validate(cert)
        self.assertFalse(validator.is_valid({**cert, "accountId": "gemini-a"}))
        self.assertFalse(validator.is_valid({**cert, "sessionId": "s"}))
        self.assertFalse(validator.is_valid({**cert, "botId": "b"}))
        self.assertFalse(validator.is_valid({**cert, "certId": "short"}))
        self.assertFalse(validator.is_valid({**cert, "ownerPeerId": "not43"}))
        self.assertTrue(cert["exp"] > cert["iat"])
        self.assertLessEqual(cert["exp"] - cert["iat"], peersync.CONSTANTS["certMaxTtlMs"])

    def test_room_roster_def_bounds(self):
        roster = PROFILE["fixtures"]["roomRoster"]
        validator = validator_for("roomRoster")
        validator.validate(roster)
        # revokedCertIds must be sorted, unique, bounded by MAX_REVOKED_CERT_IDS.
        self.assertEqual(roster["revokedCertIds"], sorted(set(roster["revokedCertIds"])))
        ids = [f"cert{i:04d}" for i in range(1024)]
        validator.validate({**roster, "revokedCertIds": ids})
        with self.assertRaises(Exception):
            validator.validate({**roster, "revokedCertIds": ids + ["cert1024"]})
        with self.assertRaises(Exception):
            validator.validate({**roster, "revokedCertIds": ["cert0000", "cert0000"]})
        with self.assertRaises(Exception):
            validator.validate({**roster, "members": roster["members"] * 9})
        with self.assertRaises(Exception):
            validator.validate({**roster, "members": []})
        self.assertLessEqual(len(roster["members"]) + len(roster["bots"]),
                             peersync.CONSTANTS["roomParticipantCap"])
        member_ids = {m["peerId"] for m in roster["members"]}
        for bot in roster["bots"]:
            self.assertIn(bot["ownerPeerId"], member_ids)
            self.assertNotIn(bot["certId"], roster["revokedCertIds"])

    def test_approval_binding_def(self):
        binding = PROFILE["fixtures"]["approvalBinding"]
        record = PROFILE["fixtures"]["approvalRecord"]
        validator_for("approvalBinding").validate(binding)
        validator_for("approvalRecord").validate(record)
        self.assertEqual(len(binding), 7)
        self.assertRegex(binding["outboundSha256"], r"^[A-Za-z0-9_-]{43}$")
        self.assertEqual(binding["outboundSha256"], base64.urlsafe_b64encode(
            hashlib.sha256(record["body"].encode("utf8")).digest()).rstrip(b"=").decode())
        with self.assertRaises(Exception):
            validator_for("approvalBinding").validate({**binding, "outboundSha256": "x" * 64})
        with self.assertRaises(Exception):
            validator_for("approvalRecord").validate({**record, "hop": 4})
        self.assertTrue(1 <= record["hop"] <= peersync.CONSTANTS["botHopLimit"])
        # The binding is the 7-tuple (approvalId, nonce, roomId, rosterEpoch, certId, sha256, expiresAt).
        self.assertEqual(set(binding), {"approvalId", "nonce", "roomId", "rosterEpoch", "certId",
                                        "outboundSha256", "expiresAt"})


class PeerSyncVectorTest(unittest.TestCase):
    def test_suite_metadata(self):
        self.assertEqual(VECTORS["schema"], "ac-conformance-vectors/1")
        self.assertEqual(VECTORS["suite"], "PEERSYNC-3B")
        self.assertEqual(VECTORS["profile"], "peersync-bot-v1")
        self.assertEqual(VECTORS["count"], 9)
        self.assertEqual(len(VECTORS["vectors"]), 9)
        source = VECTORS["source"]
        self.assertEqual(source["pullRequest"], "https://github.com/qybaihe/botark/pull/256")
        self.assertEqual(source["repository"], "qybaihe/botark")
        for key in ("mergeCommit", "initialCommit", "reviewFixCommit", "hardeningCommit", "maintainerCommit"):
            self.assertIn(source[key], KNOWN_COMMITS)
        self.assertEqual(source["mergeCommit"], PROFILE["source"]["mergeCommit"])

    def test_vector_structure_and_unique_ids(self):
        ids = [v["id"] for v in VECTORS["vectors"]]
        self.assertEqual(ids, [f"PEERSYNC-3B-{i:02d}" for i in range(1, 10)])
        self.assertEqual(len(set(ids)), 9)
        verdicts = []
        for vector in VECTORS["vectors"]:
            for key in VECTOR_KEYS:
                self.assertIn(key, vector, f"{vector.get('id')} missing {key}")
            self.assertEqual(vector["suite"], "PEERSYNC-3B")
            self.assertRegex(vector["expected_verdict"], r"^[A-Z0-9_]{3,40}$")
            self.assertIsInstance(vector["threat"], str)
            self.assertTrue(vector["threat"])
            self.assertIsInstance(vector["precondition"], str)
            self.assertTrue(vector["precondition"])
            self.assertIsInstance(vector["rationale"], str)
            self.assertTrue(vector["rationale"])
            self.assertGreater(len(vector["sequence"]), 3)
            self.assertTrue(all("op" in step for step in vector["sequence"]))
            self.assertIn("steps", vector["expected"])
            self.assertTrue(vector["expected"]["steps"], f"{vector['id']} has no expected steps")
            labels = {step.get("label") for step in vector["sequence"] if step.get("label")}
            self.assertLessEqual(set(vector["expected"]["steps"]), labels,
                                 f"{vector['id']} expects steps that carry no label")
            self.assertLessEqual(set(vector["regression"]["outcome"]["steps"]), labels,
                                 f"{vector['id']} regression expects unlabelled steps")
            self.assertEqual(vector["regression"]["variant"], "initial")
            self.assertTrue(vector["regression"]["outcome"]["steps"])
            verdicts.append(vector["expected_verdict"])
        self.assertEqual(len(set(verdicts)), 9)
        self.assertEqual(len({v["invariant"] for v in VECTORS["vectors"]}), 9)

    def test_source_refs_present_and_well_formed(self):
        for vector in VECTORS["vectors"]:
            ref = vector["source_ref"]
            self.assertEqual(ref["pull_request"], "https://github.com/qybaihe/botark/pull/256")
            self.assertIn("review_item", ref)
            self.assertIn("review_comment", ref)
            self.assertIn("review_comment", ref)
            self.assertTrue(ref["commits"])
            for commit in ref["commits"]:
                self.assertIn(commit, KNOWN_COMMITS)
            self.assertTrue(ref["files"])
            for entry in ref["files"]:
                self.assertTrue(entry.startswith("https://github.com/qybaihe/botark/"), entry)
                self.assertIn("src/", entry)
            self.assertTrue(ref["regression_test"])
            self.assertTrue(ref["regression_test"].startswith(("src/", "src/")))

    def test_profile_invariants_match_vectors(self):
        invariants = PROFILE["invariants"]
        self.assertEqual(len(invariants), 9)
        by_vector = {inv["vector"]: inv for inv in invariants}
        self.assertEqual(set(by_vector), {v["id"] for v in VECTORS["vectors"]})
        for vector in VECTORS["vectors"]:
            inv = by_vector[vector["id"]]
            self.assertEqual(inv["id"], vector["invariant"])
            self.assertEqual(inv["verdict"], vector["expected_verdict"])
            self.assertTrue(inv["rule"])
            self.assertTrue(inv["transition"])
        self.assertEqual(len({inv["id"] for inv in invariants}), 9)

    def test_vectors_replay_against_the_reference_model(self):
        for vector in VECTORS["vectors"]:
            with self.subTest(vector=vector["id"], variant="final"):
                result = replay(vector, "final")
                self.assertTrue(subset(result["steps"], vector["expected"]["steps"]),
                                f"{vector['id']} final steps differ")
                if "final" in vector["expected"]:
                    self.assertTrue(subset(result["final"], vector["expected"]["final"]),
                                    f"{vector['id']} final snapshot differs")
            with self.subTest(vector=vector["id"], variant="initial"):
                result = replay(vector, "initial")
                outcome = vector["regression"]["outcome"]
                self.assertTrue(subset(result["steps"], outcome["steps"]),
                                f"{vector['id']} initial steps differ")
                if "final" in outcome:
                    self.assertTrue(subset(result["final"], outcome["final"]),
                                    f"{vector['id']} initial snapshot differs")

    def test_vectors_distinguish_initial_from_final(self):
        """Every vector except 08 detects the pre-review behaviour it targets."""
        for vector in VECTORS["vectors"]:
            initial = replay(vector, "initial")
            matches_expected = subset(initial["steps"], vector["expected"]["steps"])
            if vector["id"] == "PEERSYNC-3B-08":
                self.assertTrue(matches_expected,
                                "vector 08 is documented as already holding in the initial PR 3b commit")
            else:
                self.assertFalse(matches_expected,
                                 f"{vector['id']} does not separate initial from final")
                self.assertNotEqual(vector["regression"]["outcome"]["steps"],
                                    vector["expected"]["steps"])


class PeerSyncModelTest(unittest.TestCase):
    def test_revoked_list_is_sorted_unique_union(self):
        self.assertEqual(revoked_list(["b", "a", "b"]), ("a", "b"))
        self.assertEqual(revoked_list(None), ())
        self.assertEqual(union_revoked(["b"], ["a"]), ("a", "b"))
        self.assertEqual(union_revoked(("x",), ()), ("x",))

    def test_roster_shape_cap_and_bot_owner(self):
        admin = Member(peer_id("alice"), "admin", 1, sign_pub("alice"))
        base = Roster("room-0001", "Room", 1, ZERO_PREV_HASH, (admin,), ())
        assert_roster_shape(base, "final")
        ids = tuple(f"cert{i:04d}" for i in range(1024))
        assert_roster_shape(Roster("room-0001", "Room", 1, ZERO_PREV_HASH, (admin,), (), ids), "final")
        with self.assertRaises(PeerSyncError) as ctx:
            assert_roster_shape(Roster("room-0001", "Room", 1, ZERO_PREV_HASH, (admin,), (),
                                       ids + ("cert1024",)), "final")
        self.assertIn("limit", ctx.exception.message)
        orphan = BotRow("ref-cert0001", "cert0001", "Helper", peer_id("bob"))
        with self.assertRaises(PeerSyncError) as ctx:
            assert_roster_shape(Roster("room-0001", "Room", 1, ZERO_PREV_HASH, (admin,), (orphan,)), "final")
        self.assertEqual(ctx.exception.message, "Room bot owner is not a member")
        revoked_bot = BotRow("ref-cert0001", "cert0001", "Helper", peer_id("alice"))
        with self.assertRaises(PeerSyncError) as ctx:
            assert_roster_shape(Roster("room-0001", "Room", 1, ZERO_PREV_HASH, (admin,),
                                       (revoked_bot,), ("cert0001",)), "final")
        self.assertIn("revoked", ctx.exception.message)

    def test_roster_succession_rejects_revoked_shrink_and_history_rewrite(self):
        admin = Member(peer_id("alice"), "admin", 1, sign_pub("alice"))
        parent = Roster("room-0001", "Room", 1, ZERO_PREV_HASH, (admin,), (), ("cert0001",))
        shrunk = Roster("room-0001", "Room", 2, parent.digest(), (admin,), ())
        with self.assertRaises(PeerSyncError) as ctx:
            assert_roster_succession(parent, shrunk, "final")
        self.assertEqual(ctx.exception.message, "Room revoked certs shrank")
        grown = Roster("room-0001", "Room", 2, parent.digest(), (admin,), (), ("cert0001", "cert0002"))
        assert_roster_succession(parent, grown, "final")
        bob = Member(peer_id("bob"), "member", 3, sign_pub("bob"))
        late_bob = Member(peer_id("bob"), "member", 2, sign_pub("bob"))
        base2 = Roster("room-0001", "Room", 2, parent.digest(), (admin,), (), ("cert0001",))
        assert_roster_succession(base2, Roster("room-0001", "Room", 3, base2.digest(), (admin, bob), (),
                                               ("cert0001",)), "final")
        with self.assertRaises(PeerSyncError) as ctx:
            assert_roster_succession(base2, Roster("room-0001", "Room", 3, base2.digest(), (admin, late_bob),
                                                   (), ("cert0001",)), "final")
        self.assertIn("join at this epoch", ctx.exception.message)

    def test_cert_arrival_and_expiry_boundaries(self):
        now = 1_700_000_000_000
        cert = BotCert("cert-helper-1", "ops-room-1", peer_id("alice"), sign_pub("alice"),
                       "Helper", "Helper", now, now + 1000)
        self.assertEqual(cert_arrival(cert, now, "final"), "ok")
        self.assertTrue(cert_usable(cert, now))
        self.assertEqual(cert_arrival(cert, now + 1000, "final"), "reject")  # exp itself is closed
        self.assertFalse(cert_usable(cert, now + 1000))
        ahead_ok = BotCert("cert-helper-1", "ops-room-1", peer_id("alice"), sign_pub("alice"),
                           "Helper", "Helper", now + 300_000, now + 400_000)
        self.assertEqual(cert_arrival(ahead_ok, now, "final"), "retry")
        self.assertEqual(cert_arrival(ahead_ok, now, "initial"), "reject")
        ahead_bad = BotCert("cert-helper-1", "ops-room-1", peer_id("alice"), sign_pub("alice"),
                            "Helper", "Helper", now + 300_001, now + 400_000)
        self.assertEqual(cert_arrival(ahead_bad, now, "final"), "reject")
        too_long = BotCert("cert-helper-1", "ops-room-1", peer_id("alice"), sign_pub("alice"),
                           "Helper", "Helper", now, now + peersync.CONSTANTS["certMaxTtlMs"] + 1)
        self.assertEqual(cert_arrival(too_long, now, "final"), "reject")

    def test_guardrail_byte_and_hop_caps(self):
        world = World("final", now=1_700_000_000_000)
        guard = world.guard
        guard.assert_("room-a", "cert-a", 1, 4096)
        with self.assertRaises(PeerSyncError) as ctx:
            guard.assert_("room-a", "cert-a", 1, 4097)
        self.assertEqual(ctx.exception.message, "Bot reply is over the byte budget")
        with self.assertRaises(PeerSyncError) as ctx:
            guard.assert_("room-a", "cert-a", 4, 1)
        self.assertEqual(ctx.exception.message, "Bot hop is over the limit")
        for _ in range(8):
            guard.commit("room-a", "cert-a", 4096)
        with self.assertRaises(PeerSyncError) as ctx:
            guard.assert_("room-a", "cert-a", 1, 1)
        self.assertEqual(ctx.exception.message, "Bot hourly byte budget is spent")
        for _ in range(2):
            guard.commit("room-a", "cert-a", 0)
        with self.assertRaises(PeerSyncError) as ctx:
            guard.assert_("room-a", "cert-a", 1, 0)
        self.assertEqual(ctx.exception.message, "Bot reply rate is over the limit")


if __name__ == "__main__":
    unittest.main()
