"""Tests for H-06 handoff topology and silence-as-signal side-channel."""
import json
from pathlib import Path
import unittest

from src.handoff import (
    HANDOFF_MODES,
    enforce_oblivious_schedule,
    explore_handoff_protocol,
    four_world_handoff_census,
    handoff_balanced4,
    handoff_safe,
    is_oblivious_turn_schedule,
    minimal_handoff_counterexample,
    run_handoff_experiment,
)
from src.joint import Profile, Rule, Task, View, bounded
from src.timing import timed_balanced4

ROOT = Path(__file__).resolve().parents[1]


class HandoffSideChannelTest(unittest.TestCase):
    def test_minimal_counterexamples_break_content_and_fixed_cadence(self):
        res = minimal_handoff_counterexample()
        ca = res["counterexample_a_content_x_speaker"]
        self.assertEqual(ca["content_only_posterior"], "1/2")
        self.assertEqual(ca["timing_only_posterior"], "1/2")
        self.assertEqual(ca["speaker_only_posterior"], "1/2")
        self.assertEqual(ca["termination_only_posterior"], "1/2")
        self.assertEqual(ca["content_plus_timing_posterior"], "1/2")
        self.assertEqual(ca["joint_content_speaker_posterior"], "1/1")
        self.assertEqual(ca["oblivious_schedule_posterior"], "1/2")

        cb = res["counterexample_b_pure_metadata_zero_content_entropy"]
        self.assertEqual(cb["content_only_posterior"], "1/2")
        self.assertEqual(cb["timing_only_posterior"], "1/2")
        self.assertEqual(cb["speaker_only_posterior"], "1/2")
        self.assertEqual(cb["termination_only_posterior"], "1/2")
        self.assertEqual(cb["content_plus_timing_posterior"], "1/2")
        self.assertEqual(cb["joint_speaker_termination_posterior"], "1/1")
        self.assertFalse(cb["adaptive_handoff_safe"])
        self.assertEqual(cb["oblivious_schedule_posterior"], "1/2")
        self.assertTrue(cb["oblivious_schedule_safe"])

    def test_oblivious_schedule_restores_exact_equivalence(self):
        worlds = ("00", "01", "10", "11")
        secret = ("0", "1", "1", "0")
        mass = (1, 1, 1, 1)
        side = ("-", "-", "-", "-")
        content = ("0", "0", "1", "1")
        speaker = ("east", "west", "east", "west")
        term = ("CONTINUE", "FINAL", "CONTINUE", "FINAL")
        self.assertFalse(is_oblivious_turn_schedule(speaker, term))
        os, oe = enforce_oblivious_schedule(speaker, term)
        self.assertTrue(is_oblivious_turn_schedule(os, oe))
        profile = Profile(
            domain="handoff_test",
            secret=secret,
            mass=mass,
            tasks=(Task("t", ("obs",), content, 1, (View("v", content),)),),
            rules=(Rule(("obs",), side, 1, 2),),
        )
        self.assertFalse(handoff_safe(profile, ("v",), {"v": speaker}, {"v": term}))
        self.assertTrue(handoff_safe(profile, ("v",), {"v": os}, {"v": oe}))

    def test_rattle_handoff_balanced4_specialization(self):
        secret = ("0", "1", "1", "0")
        mass = (1, 1, 1, 1)
        # Constant speaker & termination collapses handoff_balanced4 to balanced4
        for ec1 in (False, True):
            for ec2 in (False, True):
                for ec3 in (False, True):
                    for ec4 in (False, True):
                        self.assertEqual(
                            handoff_balanced4(
                                ec1, ec2, ec3, ec4,
                                True, True, True, True,
                                True, True, True, True,
                            ),
                            timed_balanced4(
                                ec1, ec2, ec3, ec4,
                                True, True, True, True,
                            ),
                        )
        # Counterexample B check against truth table
        c = ("ok", "ok", "ok", "ok")
        s = ("east", "east", "west", "west")
        e = ("CONTINUE", "FINAL", "CONTINUE", "FINAL")
        got = handoff_balanced4(
            c[0] == c[1], c[3] == c[2], c[0] == c[2], c[3] == c[1],
            s[0] == s[1], s[3] == s[2], s[0] == s[2], s[3] == s[1],
            e[0] == e[1], e[3] == e[2], e[0] == e[2], e[3] == e[1],
        )
        self.assertFalse(got)
        self.assertFalse(bounded(secret, mass, 1, 2, (c, s, e)))

    def test_censuses_match_artifact_and_combinatorial_counts(self):
        c4 = four_world_handoff_census()
        self.assertEqual(c4["total_binary_schedules"], 16)
        self.assertEqual(c4["individually_safe_schedules"], 6)
        self.assertEqual(c4["constant_schedules"], 2)
        self.assertEqual(c4["pure_metadata_safe_pairs"], 36)
        self.assertEqual(c4["pure_metadata_joint_leaks"], 8)
        self.assertEqual(c4["silence_suppressed_triples"], 72)
        self.assertEqual(c4["silence_suppressed_leaks"], 16)
        self.assertEqual(c4["speaker_masked_triples"], 72)
        self.assertEqual(c4["speaker_masked_leaks"], 16)
        self.assertEqual(c4["oblivious_triples"], 24)
        self.assertEqual(c4["oblivious_leaks"], 0)

        artifact = json.loads((ROOT / "examples" / "handoff-results.json").read_text(encoding="utf8"))
        self.assertEqual(run_handoff_experiment(), artifact)

    def test_handoff_protocol_automata_safety_and_liveness(self):
        res = {m: explore_handoff_protocol(m) for m in HANDOFF_MODES}
        for unsafe_mode in ("adaptive_handoff", "silence_suppressed", "speaker_masked_only"):
            self.assertGreater(res[unsafe_mode]["violations"], 0, unsafe_mode)
            self.assertEqual(res[unsafe_mode]["shortest_witness_len"], 2, unsafe_mode)
        self.assertEqual(res["strict_halt_gate"]["violations"], 0)
        self.assertFalse(res["strict_halt_gate"]["all_worlds_completed"])
        self.assertEqual(res["oblivious_turn_schedule"]["violations"], 0)
        self.assertTrue(res["oblivious_turn_schedule"]["all_worlds_completed"])
        self.assertEqual(res["oblivious_turn_schedule"]["mean_rounds"], 2.0)


if __name__ == "__main__":
    unittest.main()
