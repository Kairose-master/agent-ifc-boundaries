"""Exhaust a small fixed-owner DLM. Counts are states, not empirical rates."""
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.gate import eligible, model_gen  # noqa: E402


def enumerate_policy():
    # Two owners, three possible readers. Each integer is a 3-bit reader set.
    labels = list(product(range(8), repeat=2))
    approvals = [frozenset(i for i in range(2) if mask & (1 << i)) for mask in range(4)]
    def blockers(label, d):
        return frozenset(o for o in range(2) if d & ~label[o])
    tally = {k: {"false_accept": 0, "false_reject": 0} for k in
             ("complete", "ignore_pc", "any_one_owner", "public_writer", "deny_all_high")}
    cases = allowed = projections = 0
    for data, pc, d in product(labels, labels, range(1, 8)):
        out = tuple(x & y for x, y in zip(data, pc))
        direct = blockers(data, d)
        joined = model_gen(blockers(pc, d), direct)
        if joined != blockers(out, d):
            raise AssertionError("join projection failed")
        projections += 1
        for signed in approvals:
            # Independent pointwise oracle over the actual reader masks.
            oracle = all(i in signed or (out[i] & d) == d for i in range(2))
            checks = dict(complete=eligible(bool(joined), joined <= signed, True, True, True),
                          ignore_pc=direct <= signed,
                          any_one_owner=not joined or bool(joined & signed),
                          public_writer=True, deny_all_high=not joined)
            cases += 1
            allowed += int(oracle)
            for key, verdict in checks.items():
                if verdict != oracle:
                    tally[key]["false_accept" if verdict else "false_reject"] += 1
    return dict(owners=2, readers=3, labels=len(labels), observer_sets=7, signer_sets=4,
                projections=projections, cases=cases, oracle_allow=allowed, oracle_deny=cases-allowed,
                fixed_true=["control_ok", "cap_ok", "current"], variants=tally)


if __name__ == "__main__":
    print(json.dumps(enumerate_policy(), indent=2))
