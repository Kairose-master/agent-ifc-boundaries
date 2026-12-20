"""Finite transition relation for two site-local workers and conflicting releases.

One fixed request per worker. An epoch can advance once. The sink and ledger
are durable. Volatile workers may crash, recover and retry. Each graph uses
a different protocol. No probability, message data or clocks in this model.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass, replace

MODES = ("shared", "preallocated", "independent", "refund_unknown",
         "skip_epoch", "no_dedup")
SITE = ("east", "west")


@dataclass(frozen=True)
class Worker:
    phase: str = "IDLE"
    issued: int = -1
    effects: int = 0   # 2 means two or more


@dataclass(frozen=True)
class State:
    epoch: int = 0
    charged: int = 0   # bit i records a durable reservation, even if undelivered
    workers: tuple[Worker, Worker] = (Worker(), Worker())
    stale_effect: bool = False


def successors(s: State, mode: str):
    if mode not in MODES:
        raise ValueError(mode)
    if s.epoch == 0:
        yield "roster.rotate", replace(s, epoch=1)
    for i, w in enumerate(s.workers):
        site, bit = SITE[i], 1 << i

        def step(label, phase, *, issued=w.issued, effects=w.effects,
                 charged=s.charged, stale=s.stale_effect):
            workers = list(s.workers)
            workers[i] = Worker(phase, issued, effects)
            return site+"."+label, State(s.epoch, charged, tuple(workers), stale)

        if w.phase == "IDLE":
            # Preallocation withholds east. Independent means one ledger per
            # site, with no common reservation check. Each view alone is safe.
            if mode == "preallocated" and i == 0:
                continue
            if mode == "independent" or not s.charged:
                yield step("reserve", "READY", issued=s.epoch, charged=s.charged | bit)
        elif w.phase in ("READY", "UNKNOWN"):
            yield step("crash", "DOWN_" + w.phase)
            if w.phase == "UNKNOWN":
                # The sink may have committed. Only the deliberately faulty
                # protocol removes the charge when abandoning this retry.
                keep = s.charged & ~bit if mode == "refund_unknown" else s.charged
                yield step("abandon", "CLOSED", charged=keep)
            if w.issued != s.epoch and mode != "skip_epoch":
                yield step("reject_stale", "CLOSED")
            elif w.effects and mode != "no_dedup":
                yield step("read_receipt", "ACK")
            else:
                total = min(2, w.effects + 1)
                stale = s.stale_effect or w.issued != s.epoch
                yield step("apply_and_ack", "ACK", effects=total, stale=stale)
                yield step("apply_lose_ack", "UNKNOWN", effects=total, stale=stale)
        elif w.phase in ("DOWN_READY", "DOWN_UNKNOWN"):
            yield step("recover", w.phase.removeprefix("DOWN_"))


def violations(s: State):
    visible = sum(1 << i for i, w in enumerate(s.workers) if w.effects)
    return {
        "unsafe_reservation_union": s.charged == 3,
        "unaccounted_effect": bool(visible & ~s.charged),
        "joint_disclosure": visible == 3,
        "stale_effect": s.stale_effect,
        "duplicate_effect": any(w.effects >= 2 for w in s.workers),
    }


def explore(mode: str):
    """Exhaust the finite graph. Stuttering denials are omitted."""
    start = State()
    queue = deque([start])
    paths = {start: ()}
    witnesses = {key: None for key in violations(start)}
    counts = {key: 0 for key in witnesses}
    edges = 0
    ever_applied = set()
    while queue:
        state = queue.popleft()
        ever_applied.update(SITE[i] for i, w in enumerate(state.workers) if w.effects)
        for name, bad in violations(state).items():
            if bad:
                counts[name] += 1
                if witnesses[name] is None:
                    witnesses[name] = list(paths[state])
        for action, new in successors(state, mode):
            edges += 1
            if new not in paths:
                paths[new] = paths[state] + (action,)
                queue.append(new)
    return {"reachable_states": len(paths), "transitions": edges,
            "sites_with_some_effect": sorted(ever_applied),
            "violating_states": counts, "shortest_witness": witnesses}


def replay(mode: str, trace: list[str]):
    s = State()
    for event in trace:
        options = dict(successors(s, mode))
        if event not in options:
            raise ValueError(f"disabled event {event}")
        s = options[event]
    return s
