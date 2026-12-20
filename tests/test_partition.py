"""Exact cut criterion and finite histories. All inputs are synthetic."""
from dataclasses import replace
from itertools import product
from pathlib import Path
import sqlite3
import tempfile
import unittest

from scripts.process_experiment import AUTH, PROFILE, consume, package, provision
from src.joint import reserve, rotate
from src.partition import provision_site

from src.gate import Denied
from src.joint import Profile, Rule, Task, View
from src.partition import admissible, crossing, explicit_bad_union, minimal_edges, static_allocation
from src.protocol_model import MODES, explore, replay, successors, violations, State

ROOT = Path(__file__).resolve().parents[1]


def three_bits():
    worlds = tuple(product("01", repeat=3))
    secret = tuple(str(w.count("1") % 2) for w in worlds)
    ids = ("a", "b", "c")
    tasks = []
    for k, name in enumerate(ids):
        col = tuple(w[k] for w in worlds)
        tasks.append(Task(name, (name,), col, 1, (View(name, col),)))
    return Profile("parity", secret, (1,)*8, (Rule(ids, ("fixed",)*8, 1, 2),), tuple(tasks))


class PlacementTest(unittest.TestCase):
    def setUp(self):
        self.p = Profile.load(ROOT/"examples/joint-profile.json")
        self.m = {"east-slot":"A", "west-slot":"B", "copy-slot":"B"}

    def test_schedule_and_utility(self):
        edges = minimal_edges(self.p, (), tuple(self.m))
        self.assertEqual(crossing(edges, self.m),
                         (("copy-slot","east-slot"), ("east-slot","west-slot")))
        self.assertIn(explicit_bad_union(self.p, (), self.m), edges)
        offline = static_allocation(self.p, (), self.m)
        central = static_allocation(self.p, (), dict.fromkeys(self.m,"A"))
        self.assertEqual((offline.total_utility,central.total_utility,central.request_sets), (24,33,7))
        self.assertEqual(offline.withheld, ("east-slot",))
        self.assertIsNone(explicit_bad_union(self.p, (), {n:self.m[n] for n in offline.kept}))

    def test_local_conflict_can_remain(self):
        m = dict.fromkeys(self.m, "same")
        self.assertEqual(crossing(minimal_edges(self.p, (), tuple(m)), m), ())
        self.assertIsNone(explicit_bad_union(self.p, (), m))
        self.assertFalse(admissible(self.p, tuple(m)))
        self.assertEqual(len(static_allocation(self.p, (), m).kept), 3)

    def test_three_sites_need_three_way_check(self):
        p = three_bits()
        edges = minimal_edges(p, (), ("b","c","a"))
        self.assertEqual(edges, (("a","b","c"),))
        for sites in product("ABC", repeat=3):
            m = dict(zip(("a","b","c"),sites))
            with self.subTest(sites=sites):
                self.assertEqual(bool(crossing(edges,m)), len(set(sites)) > 1)
                self.assertEqual(bool(crossing(edges,m)), bool(explicit_bad_union(p, (), m)))

    def test_history_changes_edges(self):
        p = three_bits()
        self.assertEqual(minimal_edges(p, ("a",), ("b","c")), (("b","c"),))
        self.assertEqual(minimal_edges(p, ("a","b"), ("c",)), (("c",),))
        self.assertIsNone(explicit_bad_union(p, ("a","b"), {"c":"C"}))
        with self.assertRaises(Denied):
            minimal_edges(p, ("a","b","c"), ())

    def test_required_answers_underestimate_actual_views(self):
        changed = tuple(replace(t, required=("constant",)*4) for t in self.p.tasks)
        p = replace(self.p, tasks=changed)
        self.assertEqual(p.conflicts((), ("east","west")), ())
        self.assertEqual(minimal_edges(p, (), ("east-slot","west-slot")),
                         (("east-slot","west-slot"),))

    def test_alternatives_singletons_and_bad_inputs(self):
        t = self.p.tasks[0]
        alt = View("alias", t.required)
        p = replace(self.p, tasks=(replace(t, options=t.options+(alt,)),)+self.p.tasks[1:])
        names = ("alias","east-slot","east-extra","east-erased")
        self.assertEqual(minimal_edges(p, (), names),
                         (("east-erased",), ("east-extra",), ("alias","east-slot")))
        with self.assertRaises(Denied):
            static_allocation(p, (), {"east-slot":"A","alias":"B"})
        with self.assertRaises(Denied):
            minimal_edges(p, (), ("new",))
        with self.assertRaises(Denied):
            crossing((("east-slot","alias"),), {"east-slot":"A"})


class ProtocolTest(unittest.TestCase):
    def test_safe_graphs_have_reachable_effects(self):
        for name, sites in (("shared",["east","west"]), ("preallocated",["west"])):
            graph = explore(name)
            self.assertFalse(any(graph["violating_states"].values()))
            self.assertEqual(graph["sites_with_some_effect"], sites)

    def test_counterexample_lengths_and_replay(self):
        cases = [("independent","joint_disclosure",4), ("refund_unknown","joint_disclosure",5),
                 ("skip_epoch","stale_effect",3), ("no_dedup","duplicate_effect",3)]
        for mode, failure, length in cases:
            trace = explore(mode)["shortest_witness"][failure]
            self.assertEqual(len(trace), length)
            self.assertTrue(violations(replay(mode,trace))[failure])
            self.assertFalse(violations(replay(mode,trace[:-1]))[failure])

    def test_retry_receipt_and_crash(self):
        trace = ["east.reserve","east.crash","east.recover","east.apply_lose_ack",
                 "east.crash","east.recover","east.read_receipt"]
        s = replay("shared", trace)
        self.assertEqual(s.workers[0].effects,1)
        self.assertFalse(any(violations(s).values()))
        with self.assertRaises(ValueError):
            replay("shared",trace+["west.reserve"])

    def test_stale_rejection_and_crash(self):
        s = replay("shared", ["east.reserve","east.crash","roster.rotate","east.recover",
                              "east.reject_stale"])
        self.assertEqual(s.charged, 1)
        self.assertFalse(s.workers[0].effects)
        self.assertFalse(any(violations(s).values()))

    def test_no_ambiguous_action_labels(self):
        for mode in MODES:
            todo, seen = [State()], set()
            while todo:
                state = todo.pop()
                if state in seen:
                    continue
                seen.add(state)
                moves = list(successors(state,mode))
                self.assertEqual(len(moves),len(dict(moves)))
                todo.extend(t for _, t in moves)
            self.assertEqual(len(seen),explore(mode)["reachable_states"])


class ProvisionTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/"site.db"
        provision(self.path)
        self.layout = {"east-slot":"example"}

    def test_fixed_site_and_restricted_catalog(self):
        views = provision_site(self.path, PROFILE, self.layout, "example", 7)
        self.assertEqual(views, ("east-slot",))
        with self.assertRaises(Denied):
            reserve(self.path, PROFILE, replace(AUTH,tenant="unrelated"), 0, 7, ("east",))
        with self.assertRaises(Denied):
            reserve(self.path, PROFILE, AUTH, 0, 7, ("west",))
        token = reserve(self.path, PROFILE, AUTH, 0, 7, ("east",))["east-slot"]
        request = package(token)
        self.assertEqual(consume(self.path, request), "admitted")
        self.assertEqual(consume(self.path, request), "denied")

    def test_no_replacement_or_implicit_reactivation(self):
        provision_site(self.path, PROFILE, self.layout, "example", 7)
        with self.assertRaises(sqlite3.OperationalError):
            provision_site(self.path, PROFILE, self.layout, "example", 7)
        rotate(self.path, PROFILE, 8)
        with self.assertRaises(Denied):
            reserve(self.path, PROFILE, AUTH, 1, 8, ("east",))

    def test_cannot_forget_history_at_partition(self):
        reserve(self.path, PROFILE, AUTH, 0, 7, ("west",))
        with self.assertRaises(Denied):
            provision_site(self.path, PROFILE, self.layout, "example", 7)
