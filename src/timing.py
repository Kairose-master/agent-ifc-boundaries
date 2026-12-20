"""Timing and delivery-delay side-channel analysis under joint observation.

Extends the finite disclosure model in src/joint.py with observable delivery/ACK
timing slots L_v^G(w). Shows that content-only, timing-only, and per-peer checks
are each insufficient against cross-channel joint observation, and proves that
world-independent constant-slot (fixed-cadence) scheduling restores exact
equivalence with content-only safety.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass, replace
from itertools import product

from .gate import require
from .joint import Column, Profile, Rule, Task, View, bounded


@dataclass(frozen=True)
class TimedView:
    name: str
    values: Column
    timing: Column


def is_fixed_cadence(timing: Column) -> bool:
    """True iff the timing column is constant across all modeled worlds."""
    return len(set(timing)) <= 1


def quantize_fixed_cadence(timing: Column, slot: str = "slot_fixed") -> Column:
    """Enforce the minimal constant-slot scheduling invariant."""
    require(isinstance(slot, str) and bool(slot))
    return tuple(slot for _ in timing)


def timed_safe(profile: Profile, names: tuple[str, ...],
               timing_by_view: dict[str, Column]) -> bool:
    """Joint safety over both content columns V_v^G(w) and timing slots L_v^G(w)."""
    catalog = profile.catalog()
    require(all(k in catalog for k in names))
    for k in names:
        require(k in timing_by_view and len(timing_by_view[k]) == len(profile.secret))
    for rule in profile.rules:
        cols = []
        for k in names:
            task, view = catalog[k]
            if set(rule.members).intersection(task.readers):
                cols.append(view.values)
                cols.append(timing_by_view[k])
        if not bounded(profile.secret, profile.mass, rule.num, rule.den, (rule.side,) + tuple(cols)):
            return False
    return True


def timed_balanced4(eq_c00_01: bool, eq_c11_10: bool,
                    eq_c00_10: bool, eq_c11_01: bool,
                    eq_t00_01: bool, eq_t11_10: bool,
                    eq_t00_10: bool, eq_t11_01: bool) -> bool:
    """Exact mirror of rattle/src/lib.rt::timed_balanced4."""
    return (
        ((eq_c00_01 and eq_t00_01) and (eq_c11_10 and eq_t11_10))
        or ((eq_c00_10 and eq_t00_10) and (eq_c11_01 and eq_t11_01))
    )


def max_posterior_fraction(secret: Column, mass: tuple[int, ...],
                           observations: tuple[Column, ...]) -> tuple[int, int]:
    """Return exact worst-case posterior as (numerator, denominator) reduced."""
    from math import gcd
    bins: dict[tuple[str, ...], dict[str, int]] = {}
    for i, s in enumerate(secret):
        key = tuple(col[i] for col in observations)
        counts = bins.setdefault(key, {})
        counts[s] = counts.get(s, 0) + mass[i]
    best_num, best_den = 0, 1
    for group in bins.values():
        num, den = max(group.values()), sum(group.values())
        if num * best_den > best_num * den:
            best_num, best_den = num, den
    g = gcd(best_num, best_den)
    return best_num // g, best_den // g


def four_world_profile() -> Profile:
    """4-world uniform shipment profile: worlds 00, 01, 10, 11; S = (b0 == b1)."""
    secret = ("joint", "split", "split", "joint")
    mass = (1, 1, 1, 1)
    side = ("0", "0", "0", "0")
    rules = (Rule(members=("atlas",), side=side, num=1, den=2),)
    tasks = (
        Task(
            name="east_shift",
            readers=("atlas",),
            required=("am", "am", "pm", "pm"),
            utility=10,
            options=(View(name="v_east", values=("am", "am", "pm", "pm")),),
        ),
        Task(
            name="west_heartbeat",
            readers=("atlas",),
            required=("ok", "ok", "ok", "ok"),
            utility=5,
            options=(View(name="v_west_ok", values=("ok", "ok", "ok", "ok")),),
        ),
    )
    return Profile(domain="timing_counterexample_4w", secret=secret, mass=mass, rules=rules, tasks=tasks)


def minimal_counterexample() -> dict:
    """Construct and verify the 4-world cross-channel timing counterexample."""
    prof = four_world_profile()
    v_east = ("am", "am", "pm", "pm")
    v_west = ("ok", "ok", "ok", "ok")
    t_east = ("slot_0", "slot_0", "slot_0", "slot_0")
    t_west_adaptive = ("fast", "retry_slot", "fast", "retry_slot")
    t_west_fixed = quantize_fixed_cadence(t_west_adaptive, "slot_fixed")

    names = ("v_east", "v_west_ok")
    adaptive_map = {"v_east": t_east, "v_west_ok": t_west_adaptive}
    fixed_map = {"v_east": t_east, "v_west_ok": t_west_fixed}

    return {
        "worlds": 4,
        "bound": [1, 2],
        "content_only_safe": prof.safe(names),
        "content_only_posterior": list(max_posterior_fraction(prof.secret, prof.mass, (v_east, v_west))),
        "timing_only_safe": bounded(prof.secret, prof.mass, 1, 2, (t_east, t_west_adaptive)),
        "timing_only_posterior": list(max_posterior_fraction(prof.secret, prof.mass, (t_east, t_west_adaptive))),
        "per_peer_east_safe": bounded(prof.secret, prof.mass, 1, 2, (v_east, t_east)),
        "per_peer_west_safe": bounded(prof.secret, prof.mass, 1, 2, (v_west, t_west_adaptive)),
        "adaptive_timed_safe": timed_safe(prof, names, adaptive_map),
        "adaptive_joint_posterior": list(max_posterior_fraction(
            prof.secret, prof.mass, (v_east, v_west, t_east, t_west_adaptive)
        )),
        "fixed_cadence_timed_safe": timed_safe(prof, names, fixed_map),
        "fixed_cadence_joint_posterior": list(max_posterior_fraction(
            prof.secret, prof.mass, (v_east, v_west, t_east, t_west_fixed)
        )),
    }


def census_4world() -> dict:
    """Exhaustive census over all 16 binary timing columns on 4 worlds."""
    secret = ("1", "0", "0", "1")
    mass = (1, 1, 1, 1)
    v_east = ("0", "0", "1", "1")
    v_west = ("ok", "ok", "ok", "ok")
    t_east = ("0", "0", "0", "0")

    all_bin = [tuple(str((m >> i) & 1) for i in range(4)) for m in range(16)]
    constant = sum(1 for t in all_bin if is_fixed_cadence(t))
    timing_safe = sum(1 for t in all_bin if bounded(secret, mass, 1, 2, (t,)))
    per_peer_safe = sum(
        1 for t in all_bin
        if bounded(secret, mass, 1, 2, (v_east, t_east))
        and bounded(secret, mass, 1, 2, (v_west, t))
    )
    joint_safe = sum(1 for t in all_bin if bounded(secret, mass, 1, 2, (v_east, v_west, t_east, t)))
    cross_channel_leaks = sum(
        1 for t in all_bin
        if bounded(secret, mass, 1, 2, (t,))
        and bounded(secret, mass, 1, 2, (v_west, t))
        and not bounded(secret, mass, 1, 2, (v_east, v_west, t_east, t))
    )

    safe_funcs = [f for f in all_bin if bounded(secret, mass, 1, 2, (f,))]
    pair_cross_leaks = 0
    fixed_pairs = 0
    fixed_leaks = 0
    for v, l in product(safe_funcs, safe_funcs):
        ok = bounded(secret, mass, 1, 2, (v, l))
        if not ok:
            pair_cross_leaks += 1
        if is_fixed_cadence(l):
            fixed_pairs += 1
            if not ok:
                fixed_leaks += 1

    return {
        "total_timing_functions": len(all_bin),
        "constant_timing_functions": constant,
        "timing_only_safe": timing_safe,
        "per_peer_safe": per_peer_safe,
        "joint_safe": joint_safe,
        "cross_channel_leaks": cross_channel_leaks,
        "all_safe_pairs": len(safe_funcs) * len(safe_funcs),
        "pair_cross_leaks": pair_cross_leaks,
        "fixed_cadence_pairs": fixed_pairs,
        "fixed_cadence_leaks": fixed_leaks,
    }


def census_8world() -> dict:
    """Exhaustive census on 8-world parity matching the 70 balanced binary functions."""
    secret = tuple(str(((i >> 2) ^ ((i >> 1) & 1) ^ (i & 1))) for i in range(8))
    mass = (1,) * 8
    safe_funcs = [
        tuple(str((m >> i) & 1) for i in range(8))
        for m in range(256)
        if bounded(secret, mass, 1, 2, (tuple(str((m >> i) & 1) for i in range(8)),))
    ]
    const_funcs = [f for f in safe_funcs if is_fixed_cadence(f)]
    pair_and_timing_pass = 0
    three_way_timing_leaks = 0
    fixed_checked = 0
    fixed_leaks = 0
    for i in range(len(safe_funcs)):
        for j in range(i + 1, len(safe_funcs)):
            if not bounded(secret, mass, 1, 2, (safe_funcs[i], safe_funcs[j])):
                continue
            for k in range(len(safe_funcs)):
                if k == i or k == j:
                    continue
                if not bounded(secret, mass, 1, 2, (safe_funcs[i], safe_funcs[k])):
                    continue
                if not bounded(secret, mass, 1, 2, (safe_funcs[j], safe_funcs[k])):
                    continue
                pair_and_timing_pass += 1
                if not bounded(secret, mass, 1, 2, (safe_funcs[i], safe_funcs[j], safe_funcs[k])):
                    three_way_timing_leaks += 1
            for c in const_funcs:
                fixed_checked += 1
                if not bounded(secret, mass, 1, 2, (safe_funcs[i], safe_funcs[j], c)):
                    fixed_leaks += 1
    return {
        "balanced_functions": len(safe_funcs),
        "non_constant_functions": len(safe_funcs) - len(const_funcs),
        "constant_functions": len(const_funcs),
        "pairwise_safe_content_timing_triples": pair_and_timing_pass,
        "three_way_timing_leaks": three_way_timing_leaks,
        "fixed_cadence_checked": fixed_checked,
        "fixed_cadence_leaks": fixed_leaks,
    }


TIMED_MODES = ("adaptive_timeout", "timed_gate", "fixed_cadence")


@dataclass(frozen=True)
class TimedState:
    east_phase: str = "IDLE"      # IDLE -> RESERVED -> SENT
    west_phase: str = "IDLE"      # IDLE -> RESERVED -> SENT | BLOCKED
    east_content_sent: bool = False
    west_content_sent: bool = False
    west_timing_adaptive: bool = False


def timed_successors(s: TimedState, mode: str):
    if mode not in TIMED_MODES:
        raise ValueError(mode)
    if s.east_phase == "IDLE":
        if mode == "timed_gate" and s.west_phase in ("RESERVED", "SENT"):
            yield "east.block_after_adaptive_timing", replace(s, east_phase="BLOCKED")
        else:
            yield "east.reserve_content", replace(s, east_phase="RESERVED")
    elif s.east_phase == "RESERVED":
        if mode == "timed_gate" and s.west_phase in ("RESERVED", "SENT"):
            yield "east.block_after_adaptive_timing", replace(s, east_phase="BLOCKED")
        else:
            yield "east.send_slot0", replace(s, east_phase="SENT", east_content_sent=True)

    if s.west_phase == "IDLE":
        if mode == "timed_gate" and s.east_phase in ("RESERVED", "SENT"):
            yield "west.block_adaptive_timing", replace(s, west_phase="BLOCKED")
        else:
            yield "west.reserve_heartbeat", replace(s, west_phase="RESERVED")
    elif s.west_phase == "RESERVED":
        if mode == "fixed_cadence":
            yield "west.send_fixed_cadence", replace(
                s, west_phase="SENT", west_content_sent=True, west_timing_adaptive=False
            )
        elif mode == "timed_gate":
            if s.east_phase in ("RESERVED", "SENT"):
                yield "west.block_adaptive_timing", replace(s, west_phase="BLOCKED")
            else:
                yield "west.send_adaptive_retry", replace(
                    s, west_phase="SENT", west_content_sent=True, west_timing_adaptive=True
                )
        else:
            yield "west.send_adaptive_retry", replace(
                s, west_phase="SENT", west_content_sent=True, west_timing_adaptive=True
            )


def timed_violations(s: TimedState) -> dict[str, bool]:
    return {
        "cross_channel_timing_leak": s.east_content_sent and s.west_timing_adaptive,
    }


def explore_timed_protocol(mode: str) -> dict:
    start = TimedState()
    queue = deque([start])
    paths = {start: ()}
    witnesses = {k: None for k in timed_violations(start)}
    counts = {k: 0 for k in witnesses}
    edges = 0
    both_delivered = False
    while queue:
        state = queue.popleft()
        if state.east_content_sent and state.west_content_sent:
            both_delivered = True
        for name, bad in timed_violations(state).items():
            if bad:
                counts[name] += 1
                if witnesses[name] is None:
                    witnesses[name] = list(paths[state])
        for action, nxt in timed_successors(state, mode):
            edges += 1
            if nxt not in paths:
                paths[nxt] = paths[state] + (action,)
                queue.append(nxt)
    return {
        "reachable_states": len(paths),
        "transitions": edges,
        "both_sites_delivered": both_delivered,
        "violating_states": counts,
        "shortest_witness": witnesses,
    }


def replay_timed_protocol(mode: str, trace: list[str]) -> TimedState:
    s = TimedState()
    for event in trace:
        options = dict(timed_successors(s, mode))
        if event not in options:
            raise ValueError(f"disabled event {event}")
        s = options[event]
    return s
