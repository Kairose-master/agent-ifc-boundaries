import json
from itertools import product
from pathlib import Path
import unittest

from src.joint import bounded
from src.timing import (
    TIMED_MODES,
    census_4world,
    census_8world,
    explore_timed_protocol,
    four_world_profile,
    is_fixed_cadence,
    minimal_counterexample,
    quantize_fixed_cadence,
    replay_timed_protocol,
    timed_balanced4,
    timed_safe,
    timed_violations,
)

ROOT = Path(__file__).resolve().parents[1]


class TimingSideChannelTest(unittest.TestCase):
    def test_minimal_counterexample_breaks_content_only_ifc(self):
        ce = minimal_counterexample()
        self.assertTrue(ce["content_only_safe"])
        self.assertEqual(ce["content_only_posterior"], [1, 2])
        self.assertTrue(ce["timing_only_safe"])
        self.assertEqual(ce["timing_only_posterior"], [1, 2])
        self.assertTrue(ce["per_peer_east_safe"])
        self.assertTrue(ce["per_peer_west_safe"])
        self.assertFalse(ce["adaptive_timed_safe"])
        self.assertEqual(ce["adaptive_joint_posterior"], [1, 1])
        self.assertTrue(ce["fixed_cadence_timed_safe"])
        self.assertEqual(ce["fixed_cadence_joint_posterior"], [1, 2])

    def test_constant_slot_invariant_is_necessary_and_sufficient(self):
        secret = ("1", "0", "0", "1")
        mass = (1, 1, 1, 1)
        all_bin = [tuple(str((m >> i) & 1) for i in range(4)) for m in range(16)]
        safe_funcs = [f for f in all_bin if bounded(secret, mass, 1, 2, (f,))]

        # Sufficiency: every constant timing column preserves safety for all content views
        for t in safe_funcs:
            if is_fixed_cadence(t):
                for c in all_bin:
                    self.assertEqual(
                        bounded(secret, mass, 1, 2, (c,)),
                        bounded(secret, mass, 1, 2, (c, t)),
                    )
            else:
                # Minimality / Necessity: every non-constant balanced timing column has
                # an individually safe content view that jointly leaks 100%
                has_adversarial_content = any(
                    not bounded(secret, mass, 1, 2, (c, t)) for c in safe_funcs
                )
                self.assertTrue(has_adversarial_content, f"expected leak for non-constant {t}")

    def test_quantize_fixed_cadence_restores_equivalence(self):
        prof = four_world_profile()
        t_east = ("slot_0", "slot_0", "slot_0", "slot_0")
        t_west = ("fast", "retry_slot", "fast", "retry_slot")
        self.assertFalse(timed_safe(prof, ("v_east", "v_west_ok"), {"v_east": t_east, "v_west_ok": t_west}))
        t_west_q = quantize_fixed_cadence(t_west, "slot_fixed")
        self.assertTrue(is_fixed_cadence(t_west_q))
        self.assertTrue(timed_safe(prof, ("v_east", "v_west_ok"), {"v_east": t_east, "v_west_ok": t_west_q}))

    def test_censuses_match_artifact_and_combinatorial_counts(self):
        saved = json.loads((ROOT / "examples" / "timing-results.json").read_text(encoding="utf-8"))
        c4 = census_4world()
        c8 = census_8world()
        self.assertEqual(c4, saved["census_4world"])
        self.assertEqual(c8, saved["census_8world"])
        self.assertEqual(c4["total_timing_functions"], 16)
        self.assertEqual(c4["cross_channel_leaks"], 2)
        self.assertEqual(c4["all_safe_pairs"], 36)
        self.assertEqual(c4["pair_cross_leaks"], 8)
        self.assertEqual(c4["fixed_cadence_pairs"], 12)
        self.assertEqual(c4["fixed_cadence_leaks"], 0)
        self.assertEqual(c8["balanced_functions"], 70)
        self.assertEqual(c8["three_way_timing_leaks"], 576)
        self.assertEqual(c8["fixed_cadence_leaks"], 0)

    def test_timed_protocol_automata_safety_and_liveness(self):
        graphs = {m: explore_timed_protocol(m) for m in TIMED_MODES}
        # adaptive_timeout has a reachable cross-channel timing leak witness
        self.assertEqual(graphs["adaptive_timeout"]["violating_states"]["cross_channel_timing_leak"], 1)
        witness = graphs["adaptive_timeout"]["shortest_witness"]["cross_channel_timing_leak"]
        self.assertEqual(len(witness), 4)
        final_state = replay_timed_protocol("adaptive_timeout", witness)
        self.assertTrue(timed_violations(final_state)["cross_channel_timing_leak"])

        # timed_gate is safe (0 leaks) but sacrifices liveness (both sites cannot deliver)
        self.assertEqual(graphs["timed_gate"]["violating_states"]["cross_channel_timing_leak"], 0)
        self.assertFalse(graphs["timed_gate"]["both_sites_delivered"])

        # fixed_cadence achieves both safety (0 leaks) and liveness (both sites deliver)
        self.assertEqual(graphs["fixed_cadence"]["violating_states"]["cross_channel_timing_leak"], 0)
        self.assertTrue(graphs["fixed_cadence"]["both_sites_delivered"])

    def test_rattle_timed_balanced4_specialization(self):
        # Counterexample: content balanced on {00,01}/{11,10}, timing balanced on {00,10}/{11,01}
        self.assertFalse(timed_balanced4(True, True, False, False, False, False, True, True))
        # Constant-slot collapse: eq_t* all True => identical to balanced4 on all 16 truth assignments
        for c00_01, c11_10, c00_10, c11_01 in product((False, True), repeat=4):
            balanced4 = (c00_01 and c11_10) or (c00_10 and c11_01)
            self.assertEqual(
                timed_balanced4(c00_01, c11_10, c00_10, c11_01, True, True, True, True),
                balanced4,
            )


if __name__ == "__main__":
    unittest.main()
