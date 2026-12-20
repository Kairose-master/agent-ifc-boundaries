"""Reproducible, deterministic enumeration. No network or application data."""
from dataclasses import asdict
from itertools import combinations, product
import json
from math import comb, factorial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.joint import Profile, bounded  # noqa: E402
from src.partition import crossing, explicit_bad_union, minimal_edges, static_allocation  # noqa: E402
from src.protocol_model import MODES, explore, replay, violations  # noqa: E402


def census():
    rows = tuple(product("01", repeat=3))
    secret = tuple(str(w.count("1") % 2) for w in rows)
    def safe(*cols):
        return bounded(secret, (1,)*8, 1, 2, cols)

    singles = [col for col in product("01", repeat=8) if safe(col)]
    pairs = {pair: safe(*pair) for pair in combinations(singles, 2)}
    # 3 choices of the isolated site, modulo exchanging site names.
    partitions = ((1, 6), (2, 5), (4, 3))
    layouts = merged_bad = pair_misses = disagreements = 0
    for a, b, c in combinations(singles, 3):
        # bit i selects view i. Index 0 = empty, 7 = all.
        valid = (True, True, True, pairs[a,b], True, pairs[a,c], pairs[b,c], safe(a,b,c))
        # Enumerate minimal forbidden masks from one-step predecessors.
        cuts = [x for x in range(1,8) if not valid[x] and
                all(valid[x ^ bit] for bit in (1,2,4) if x & bit)]
        for left, right in partitions:
            layouts += 1
            # Independent decision procedure over the Cartesian product of
            # the two sets of locally valid subsets, using the truth table.
            unsafe = any(valid[x & left] and valid[x & right] and not valid[x]
                         for x in range(8))
            crosses = any((x & left) and (x & right) for x in cuts)
            pair_flag = any((x & left) and (x & right) and x.bit_count() == 2 for x in cuts)
            merged_bad += unsafe
            pair_misses += unsafe and not pair_flag
            disagreements += unsafe != crosses
    if disagreements:
        raise AssertionError("cut and direct union criteria disagree")
    # Count by the number of ones k on each secret class for the isolated
    # site's column. This does not enumerate views or compare prior decisions.
    degrees = [comb(2*k, k)*comb(8-2*k, 4-k)-1 for k in range(5)]
    only_pairs = sum(comb(4,k)**2 * comb(degrees[k],2) for k in range(5))
    pure_triple = 3 * (2 * factorial(4)**2 // factorial(3))
    closed_safe = only_pairs - pure_triple
    closed_total = 3 * comb(sum(comb(4,k)**2 for k in range(5)), 3)
    if (closed_total, closed_safe, pure_triple) != (layouts, layouts-merged_bad, pair_misses):
        raise AssertionError("independent layout count differs")
    return dict(layouts=layouts, unsafe_layouts=merged_bad, safe_layouts=layouts-merged_bad,
                closed_form_safe=closed_safe, pair_only_predicted_safe=only_pairs,
                degrees_by_k=degrees,
                pair_only_false_negatives=pair_misses, criterion_disagreements=disagreements)


def run():
    p = Profile.load(ROOT/"examples/joint-profile.json")
    placement = {"east-slot":"site-A","west-slot":"site-B","copy-slot":"site-B"}
    edges = minimal_edges(p, (), tuple(placement))
    central = dict.fromkeys(placement, "single-site")
    schedule = {"placement": placement, "crossing": crossing(edges, placement),
                "first_bad_union": explicit_bad_union(p, (), placement),
                "offline": asdict(static_allocation(p, (), placement)),
                "central": asdict(static_allocation(p, (), central))}
    graphs = {mode: explore(mode) for mode in MODES}
    for mode, g in graphs.items():
        for violation, trace in g["shortest_witness"].items():
            if trace is not None and not violations(replay(mode, trace))[violation]:
                raise AssertionError("bad witness")
    return {"schedule":schedule, "placement_census":census(), "graphs":graphs}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
