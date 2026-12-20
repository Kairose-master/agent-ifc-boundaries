"""Exact census, with a second counting procedure independent of bounded()."""
from itertools import combinations, product
import json
from math import factorial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.joint import Profile, bounded  # noqa: E402


def run():
    worlds = tuple(product("01", repeat=3))
    secret = tuple("odd" if row.count("1") % 2 else "even" for row in worlds)
    tables = list(product("01", repeat=len(worlds)))

    def test(cols):
        ok = bounded(secret, (1,) * len(worlds), 1, 2, cols)
        # A cell is acceptable at 1/2 iff the sorted lists of observations
        # for odd and even worlds (with multiplicities) are identical.
        def projection(label):
            return sorted(tuple(c[i] for c in cols) for i, s in enumerate(secret) if s == label)
        if ok != (projection("even") == projection("odd")):
            raise AssertionError("inconsistent decision")
        return ok

    singles = [t for t in tables if test((t,))]
    pairs = {p for p in combinations(singles, 2) if test(p)}
    triples = pair_pass = triple_pass = 0
    for cols in combinations(singles, 3):
        triples += 1
        pair_ok = all(pair in pairs for pair in combinations(cols, 2))
        ok = test(cols)
        if ok and not pair_ok:
            raise AssertionError("refinement violated")
        pair_pass += pair_ok
        triple_pass += ok

    # Section 12.2. Zero pairwise margins force a checkerboard difference.
    # At four rows per secret, each of the two parity supports is a bijection.
    closed_form = 2 * factorial(4)**2 // factorial(3)
    if pair_pass - triple_pass != closed_form:
        raise AssertionError("combinatorial count differs from census")

    profile = Profile.load(ROOT/"examples/joint-profile.json")
    jobs = tuple(t.name for t in profile.tasks)
    greedy = ()
    for task in sorted(profile.tasks, key=lambda t: -t.utility):
        greedy += profile.best(greedy, (task.name,))
    plan = profile.best((), jobs)

    def report(names):
        return {"views": list(names), "utility": sum(profile.catalog()[x][0].utility for x in names)}

    return {
        "census": {
            "worlds": len(worlds), "secret": "parity of three slots", "prior": "uniform",
            "threshold": "1/2", "observers": "all selected columns together",
            "tables": len(tables), "safe_singles": len(singles),
            "pairs_of_safe_singles": len(list(combinations(singles, 2))), "safe_pairs": len(pairs),
            "distinct_triples_of_safe_singles": triples, "pass_all_pairs": pair_pass,
            "pass_joint": triple_pass, "false_accept_single_only": triples - triple_pass,
            "false_accept_pair_only": pair_pass - triple_pass,
            "closed_form_pair_only_misses": closed_form, "disagreements_vs_sorted_multisets": 0,
        },
        "schedule": {"greedy": report(greedy), "batch": report(plan),
                     "minimal_conflicts": [list(x) for x in profile.conflicts((), jobs)]},
    }


if __name__ == "__main__":
    print(json.dumps(run(), ensure_ascii=False, indent=2))
