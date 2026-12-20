"""Handoff topology and silence-as-signal side-channel analysis (H-06).

Extends the finite disclosure model in src/joint.py and src/timing.py with
observable multi-agent room routing metadata:
  - S_v(w): next-speaker activation / [HANDOFF] target
  - E_v(w): early termination / [FINAL] / silence-as-signal flag

Proves that even when message bodies are constant (zero content entropy) and
deliveries obey H-01 fixed-cadence timing, adaptive speaker selection and
silence/termination jointly leak secrets to a passive room observer. Shows
that partial mitigations (silence_suppressed or speaker_masked_only) remain
vulnerable, and proves that the oblivious turn-scheduling invariant
(world-independent speaker order + constant padded round horizon) restores
exact equivalence with content+timing safety at a quantifiable round overhead.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass, replace
from itertools import product

from .gate import require
from .joint import Column, Profile, Rule, Task, View, bounded
from .timing import max_posterior_fraction


@dataclass(frozen=True)
class HandoffView:
    name: str
    content: Column
    speaker: Column
    termination: Column


def is_oblivious_speaker(speaker: Column) -> bool:
    """True iff the speaker-selection schedule is world-independent."""
    return len(set(speaker)) <= 1


def is_oblivious_termination(termination: Column) -> bool:
    """True iff the termination/silence schedule is world-independent."""
    return len(set(termination)) <= 1


def is_oblivious_turn_schedule(speaker: Column, termination: Column) -> bool:
    """Minimal H-06 invariant: both speaker order and turn horizon are public."""
    return is_oblivious_speaker(speaker) and is_oblivious_termination(termination)


def enforce_oblivious_schedule(
    speaker: Column,
    termination: Column,
    pub_speaker: str = "east",
    pub_termination: str = "CONTINUE",
) -> tuple[Column, Column]:
    """Project any routing schedule onto a constant public turn schedule."""
    require(isinstance(pub_speaker, str) and bool(pub_speaker))
    require(isinstance(pub_termination, str) and bool(pub_termination))
    require(len(speaker) == len(termination))
    n = len(speaker)
    return (
        tuple(pub_speaker for _ in range(n)),
        tuple(pub_termination for _ in range(n)),
    )


def handoff_safe(
    profile: Profile,
    names: tuple[str, ...],
    speaker_by_view: dict[str, Column],
    termination_by_view: dict[str, Column],
) -> bool:
    """Joint safety over (content, speaker, termination) across all rules."""
    catalog = profile.catalog()
    require(all(k in catalog for k in names))
    n = len(profile.secret)
    for k in names:
        require(k in speaker_by_view and len(speaker_by_view[k]) == n)
        require(k in termination_by_view and len(termination_by_view[k]) == n)
    for rule in profile.rules:
        cols: list[Column] = []
        for k in names:
            task, view = catalog[k]
            if set(rule.members).intersection(task.readers):
                cols.append(view.values)
                cols.append(speaker_by_view[k])
                cols.append(termination_by_view[k])
        if not bounded(
            profile.secret, profile.mass, rule.num, rule.den, (rule.side,) + tuple(cols)
        ):
            return False
    return True


def handoff_balanced4(
    eq_c00_01: bool,
    eq_c11_10: bool,
    eq_c00_10: bool,
    eq_c11_01: bool,
    eq_s00_01: bool,
    eq_s11_10: bool,
    eq_s00_10: bool,
    eq_s11_01: bool,
    eq_e00_01: bool,
    eq_e11_10: bool,
    eq_e00_10: bool,
    eq_e11_01: bool,
) -> bool:
    """Exact mirror of rattle/src/lib.rt::handoff_balanced4."""
    return (
        (
            (eq_c00_01 and eq_s00_01 and eq_e00_01)
            and (eq_c11_10 and eq_s11_10 and eq_e11_10)
        )
        or (
            (eq_c00_10 and eq_s00_10 and eq_e00_10)
            and (eq_c11_01 and eq_s11_01 and eq_e11_01)
        )
    )


def minimal_handoff_counterexample() -> dict[str, object]:
    """Construct the two minimal 4-world H-06 counterexamples (fixed cadence)."""
    worlds = ("00", "01", "10", "11")
    secret = ("0", "1", "1", "0")
    mass = (1, 1, 1, 1)
    side = ("-", "-", "-", "-")
    fixed_timing = ("slot_fixed", "slot_fixed", "slot_fixed", "slot_fixed")

    # Counterexample A: safe content x safe speaker-selection (silence suppressed)
    content_a = ("0", "0", "1", "1")
    speaker_a = ("east", "west", "east", "west")
    term_a = ("CONTINUE", "CONTINUE", "CONTINUE", "CONTINUE")

    # Counterexample B: ZERO content entropy (constant body + fixed cadence),
    # pure routing metadata (speaker-selection x silence-as-signal) leaks 1/1!
    content_b = ("ok", "ok", "ok", "ok")
    speaker_b = ("east", "east", "west", "west")
    term_b = ("CONTINUE", "FINAL", "CONTINUE", "FINAL")
    obliv_speaker_b, obliv_term_b = enforce_oblivious_schedule(speaker_b, term_b)

    profile_b = Profile(
        domain="handoff_room",
        secret=secret,
        mass=mass,
        tasks=(
            Task("room_turn", ("observer",), content_b, 1, (View("turn_b", content_b),)),
        ),
        rules=(Rule(("observer",), side, 1, 2),),
    )

    def frac(cols: tuple[Column, ...]) -> str:
        n, d = max_posterior_fraction(secret, mass, cols)
        return f"{n}/{d}"

    return {
        "worlds": list(worlds),
        "secret": list(secret),
        "bound": "1/2",
        "counterexample_a_content_x_speaker": {
            "content_only_posterior": frac((content_a,)),
            "timing_only_posterior": frac((fixed_timing,)),
            "speaker_only_posterior": frac((speaker_a,)),
            "termination_only_posterior": frac((term_a,)),
            "content_plus_timing_posterior": frac((content_a, fixed_timing)),
            "joint_content_speaker_posterior": frac((content_a, speaker_a, term_a)),
            "oblivious_schedule_posterior": frac((content_a, ("east",) * 4, term_a)),
        },
        "counterexample_b_pure_metadata_zero_content_entropy": {
            "content_only_posterior": frac((content_b,)),
            "timing_only_posterior": frac((fixed_timing,)),
            "speaker_only_posterior": frac((speaker_b,)),
            "termination_only_posterior": frac((term_b,)),
            "content_plus_timing_posterior": frac((content_b, fixed_timing)),
            "joint_speaker_termination_posterior": frac((content_b, fixed_timing, speaker_b, term_b)),
            "adaptive_handoff_safe": handoff_safe(
                profile_b, ("turn_b",), {"turn_b": speaker_b}, {"turn_b": term_b}
            ),
            "oblivious_schedule_posterior": frac((content_b, fixed_timing, obliv_speaker_b, obliv_term_b)),
            "oblivious_schedule_safe": handoff_safe(
                profile_b, ("turn_b",), {"turn_b": obliv_speaker_b}, {"turn_b": obliv_term_b}
            ),
        },
    }


def four_world_handoff_census() -> dict[str, int]:
    """Exhaustive 4-world census over speaker, silence/termination, and content."""
    secret = ("0", "1", "1", "0")
    mass = (1, 1, 1, 1)
    all_binary = [tuple(bits) for bits in product(("0", "1"), repeat=4)]
    safe_cols = [c for c in all_binary if bounded(secret, mass, 1, 2, (c,))]
    const_cols = [c for c in safe_cols if len(set(c)) == 1]

    # Pure metadata pairs (S, E) with constant content
    pure_safe_pairs = len(safe_cols) * len(safe_cols)
    pure_metadata_leaks = sum(
        1 for s in safe_cols for e in safe_cols
        if not bounded(secret, mass, 1, 2, (s, e))
    )

    # Partial mitigation 1: silence_suppressed (E constant, C & S individually safe)
    silence_suppressed_triples = len(safe_cols) * len(safe_cols) * len(const_cols)
    silence_suppressed_leaks = sum(
        1 for c in safe_cols for s in safe_cols for e in const_cols
        if not bounded(secret, mass, 1, 2, (c, s, e))
    )

    # Partial mitigation 2: speaker_masked_only (S constant, C & E individually safe)
    speaker_masked_triples = len(safe_cols) * len(const_cols) * len(safe_cols)
    speaker_masked_leaks = sum(
        1 for c in safe_cols for s in const_cols for e in safe_cols
        if not bounded(secret, mass, 1, 2, (c, s, e))
    )

    # Full H-06 invariant: oblivious_turn_schedule (both S and E constant)
    oblivious_triples = len(safe_cols) * len(const_cols) * len(const_cols)
    oblivious_leaks = sum(
        1 for c in safe_cols for s in const_cols for e in const_cols
        if not bounded(secret, mass, 1, 2, (c, s, e))
    )

    return {
        "total_binary_schedules": len(all_binary),
        "individually_safe_schedules": len(safe_cols),
        "constant_schedules": len(const_cols),
        "pure_metadata_safe_pairs": pure_safe_pairs,
        "pure_metadata_joint_leaks": pure_metadata_leaks,
        "silence_suppressed_triples": silence_suppressed_triples,
        "silence_suppressed_leaks": silence_suppressed_leaks,
        "speaker_masked_triples": speaker_masked_triples,
        "speaker_masked_leaks": speaker_masked_leaks,
        "oblivious_triples": oblivious_triples,
        "oblivious_leaks": oblivious_leaks,
    }


def eight_world_handoff_census() -> dict[str, int]:
    """8-world parity census: pairwise-safe (C, S, E) triples that leak 3-way."""
    secret = tuple(
        str(((w >> 2) & 1) ^ ((w >> 1) & 1) ^ (w & 1))
        for w in range(8)
    )
    mass = (1,) * 8
    balanced: list[int] = []
    for mask in range(256):
        c0 = [0, 0]
        c1 = [0, 0]
        for w in range(8):
            s = int(secret[w])
            if (mask >> w) & 1:
                c1[s] += 1
            else:
                c0[s] += 1
        if c0[0] == c0[1] and c1[0] == c1[1]:
            balanced.append(mask)

    # Precompute pairwise safety on balanced functions
    pair_safe = [[False] * len(balanced) for _ in range(len(balanced))]
    for i, a in enumerate(balanced):
        for j, b in enumerate(balanced):
            bins: dict[tuple[int, int], list[int]] = {}
            ok = True
            for w in range(8):
                k = ((a >> w) & 1, (b >> w) & 1)
                cnt = bins.setdefault(k, [0, 0])
                cnt[int(secret[w])] += 1
            for cnt in bins.values():
                if 2 * max(cnt) > sum(cnt):
                    ok = False
                    break
            pair_safe[i][j] = ok

    pairwise_safe_triples = 0
    three_way_leaks = 0
    n = len(balanced)
    for i in range(n):
        a = balanced[i]
        for j in range(n):
            if not pair_safe[i][j]:
                continue
            b = balanced[j]
            for k in range(n):
                if not (pair_safe[i][k] and pair_safe[j][k]):
                    continue
                pairwise_safe_triples += 1
                c = balanced[k]
                bins3: dict[tuple[int, int, int], list[int]] = {}
                for w in range(8):
                    key = ((a >> w) & 1, (b >> w) & 1, (c >> w) & 1)
                    cnt = bins3.setdefault(key, [0, 0])
                    cnt[int(secret[w])] += 1
                if any(2 * max(cnt) > sum(cnt) for cnt in bins3.values()):
                    three_way_leaks += 1

    # Oblivious turn schedule: constant S (2) and constant E (2) with any balanced C (70)
    const_masks = (0, 255)
    oblivious_checked = len(balanced) * len(const_masks) * len(const_masks)
    oblivious_leaks = 0
    for a in balanced:
        for s_mask in const_masks:
            for e_mask in const_masks:
                col_a = tuple(str((a >> w) & 1) for w in range(8))
                col_s = tuple(str((s_mask >> w) & 1) for w in range(8))
                col_e = tuple(str((e_mask >> w) & 1) for w in range(8))
                if not bounded(secret, mass, 1, 2, (col_a, col_s, col_e)):
                    oblivious_leaks += 1

    return {
        "balanced_functions": len(balanced),
        "pairwise_safe_triples": pairwise_safe_triples,
        "three_way_handoff_leaks": three_way_leaks,
        "oblivious_checked": oblivious_checked,
        "oblivious_leaks": oblivious_leaks,
    }


@dataclass(frozen=True)
class HandoffRoomState:
    round_idx: int
    r1_done: bool
    r2_done: bool
    halted_early: bool
    obs_cols: tuple[Column, ...]


HANDOFF_MODES = (
    "adaptive_handoff",
    "silence_suppressed",
    "speaker_masked_only",
    "strict_halt_gate",
    "oblivious_turn_schedule",
)


def explore_handoff_protocol(mode: str) -> dict[str, object]:
    """Order-independent BFS exploration of a 2-round multi-agent room protocol.

    Room setup (4 uniform worlds 00, 01, 10, 11; secret a ^ b; bound 1/2):
      - Round 1: Safe public content is fixed ("ok"), speaker S1 depends on bit a
        in adaptive/silence_suppressed modes, or is fixed ("east") in
        speaker_masked_only / oblivious_turn_schedule modes.
      - Round 2: Continuation/silence E2 depends on bit b in adaptive /
        speaker_masked_only modes (world b=1 halts with [FINAL] after 1 round,
        world b=0 runs round 2), or is padded to 2 rounds in silence_suppressed /
        oblivious_turn_schedule modes.
      - In strict_halt_gate: before emitting any routing event whose joint
        observation with history exceeds bound 1/2, the gate halts the room.
      - Order-independence: either round's metadata event can be observed in
        interleaved order (r1 then r2, or r2 pre-announcement then r1).
    """
    require(mode in HANDOFF_MODES)
    secret = ("0", "1", "1", "0")
    mass = (1, 1, 1, 1)

    # Columns representing observable room metadata per mode
    if mode == "adaptive_handoff":
        col_r1 = ("handoff:east", "handoff:east", "handoff:west", "handoff:west")
        col_r2 = ("CONTINUE", "FINAL", "CONTINUE", "FINAL")
        rounds_per_world = (2, 1, 2, 1)
    elif mode == "silence_suppressed":
        # Suppresses early [FINAL] (always 2 rounds), but [HANDOFF] speaker
        # in round 1 depends on a and round 2 speaker depends on b.
        col_r1 = ("handoff:east", "handoff:east", "handoff:west", "handoff:west")
        col_r2 = ("handoff:east", "handoff:west", "handoff:east", "handoff:west")
        rounds_per_world = (2, 2, 2, 2)
    elif mode == "speaker_masked_only":
        # Fixed speaker order ("east" -> "west"), but content in r1 reveals a
        # (individually safe) and early [FINAL] silence in r2 reveals b.
        col_r1 = ("body:0", "body:0", "body:1", "body:1")
        col_r2 = ("CONTINUE", "FINAL", "CONTINUE", "FINAL")
        rounds_per_world = (2, 1, 2, 1)
    elif mode == "strict_halt_gate":
        # Same adaptive room, but gate blocks the second event if unsafe.
        col_r1 = ("handoff:east", "handoff:east", "handoff:west", "handoff:west")
        col_r2 = ("CONTINUE", "FINAL", "CONTINUE", "FINAL")
        rounds_per_world = (1, 1, 1, 1)
    else:  # oblivious_turn_schedule
        # Fixed public speaker order + constant 2-round padded horizon.
        # Safe public content (bit a) can still be exchanged without leaking!
        col_r1 = ("east:body:0", "east:body:0", "east:body:1", "east:body:1")
        col_r2 = ("west:pad", "west:pad", "west:pad", "west:pad")
        rounds_per_world = (2, 2, 2, 2)

    init = HandoffRoomState(0, False, False, False, ())
    seen: dict[HandoffRoomState, tuple[str, ...]] = {init: ()}
    q = deque([init])
    transitions = 0
    violations = 0
    shortest_witness: tuple[str, ...] | None = None
    all_worlds_completed = False

    def is_safe(cols: tuple[Column, ...]) -> bool:
        if not cols:
            return True
        return bounded(secret, mass, 1, 2, cols)

    while q:
        st = q.popleft()
        path = seen[st]
        if not is_safe(st.obs_cols):
            violations += 1
            if shortest_witness is None or len(path) < len(shortest_witness):
                shortest_witness = path
        if st.r1_done and st.r2_done and not st.halted_early:
            all_worlds_completed = True

        nxt_steps: list[tuple[str, HandoffRoomState]] = []
        if not st.halted_early:
            if not st.r1_done:
                cand_cols = st.obs_cols + (col_r1,)
                if mode == "strict_halt_gate" and not is_safe(cand_cols):
                    nxt_steps.append((
                        "halt_gate_block_r1",
                        replace(st, halted_early=True),
                    ))
                else:
                    nxt_steps.append((
                        "emit_r1",
                        replace(st, round_idx=st.round_idx + 1, r1_done=True, obs_cols=cand_cols),
                    ))
            if not st.r2_done:
                cand_cols = st.obs_cols + (col_r2,)
                if mode == "strict_halt_gate" and not is_safe(cand_cols):
                    nxt_steps.append((
                        "halt_gate_block_r2",
                        replace(st, halted_early=True),
                    ))
                else:
                    nxt_steps.append((
                        "emit_r2",
                        replace(st, round_idx=st.round_idx + 1, r2_done=True, obs_cols=cand_cols),
                    ))

        for label, nxt in nxt_steps:
            transitions += 1
            if nxt not in seen:
                seen[nxt] = path + (label,)
                q.append(nxt)

    mean_rounds = sum(rounds_per_world) / len(rounds_per_world)
    baseline_adaptive_mean = 1.5
    return {
        "mode": mode,
        "states": len(seen),
        "transitions": transitions,
        "violations": violations,
        "shortest_witness_len": None if shortest_witness is None else len(shortest_witness),
        "shortest_witness": None if shortest_witness is None else list(shortest_witness),
        "all_worlds_completed": all_worlds_completed,
        "mean_rounds": mean_rounds,
        "max_rounds": max(rounds_per_world),
        "round_overhead_vs_adaptive": round((mean_rounds - baseline_adaptive_mean) / baseline_adaptive_mean, 4),
    }


def run_handoff_experiment() -> dict[str, object]:
    """Produce the full verified H-06 experimental artifact."""
    return {
        "hypothesis": "H-06",
        "title": "Handoff Topology and Silence-as-Signal Leakage in Multi-Agent Rooms",
        "minimal_counterexample": minimal_handoff_counterexample(),
        "four_world_census": four_world_handoff_census(),
        "eight_world_census": eight_world_handoff_census(),
        "protocol_automata": {
            m: explore_handoff_protocol(m) for m in HANDOFF_MODES
        },
    }
