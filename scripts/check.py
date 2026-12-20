"""Offline consistency checks for the research artifact, not a production gate."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from jsonschema import Draft202012Validator

ROOT = Path(__file__).resolve().parents[1]
def read(path):
    return (ROOT / path).read_text(encoding="utf8")
def rows(path):
    return [json.loads(line) for line in read(path).splitlines()]
def verify(ok, message):
    if not ok:
        raise ValueError(message)
def digest(x):
    raw = json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",",":")).encode()
    return hashlib.sha256(raw).hexdigest()

sources = rows("agents/sources.jsonl")
index = {s["id"]: s for s in sources}
quotes = rows("agents/excerpts.jsonl")
claims = rows("agents/claims.jsonl")
body, refs = read("paper/manuscript.ko.md").split("<!-- bibliography -->")
verify(len(sources) == len(index) == 71, "sources")
verify(set(index) == set(re.findall(r"\[(S\d+)\]",body)), "paper source coverage")
verify({x["source_id"] for x in quotes} == set(index) and len(quotes)==len(index), "excerpts")
verify(len({c["id"] for c in claims}) == len(claims), "claim IDs")
verify(set(index) == set().union(*(set(c["source_ids"]) for c in claims)), "claim coverage")
for c in claims:
    verify((ROOT/c["artifact"]).exists(), "missing evidence file")
    verify(c["kind"] == "experiment" or c["source_ids"], "unattributed claim")
for q in quotes:
    s = index[q["source_id"]]
    verify(q["url"] == s["url"] and len(q["excerpt"].split()) <= 20, "quote")
    verify(f'[{s["id"]}]: {s["url"]}' in refs, "URL mismatch")
    verify("@misc{"+s["id"]+"," in read("paper/references.bib"), "bib")
print(f"Sources {len(index)}, excerpts {len(quotes)}, claims {len(claims)}, all cross-linked.")

example = json.loads(read("examples/unsigned.json"))
for name in ("effect", "approval", "artifact", "capability", "event"):
    schema = json.loads(read(f"schemas/{name}.schema.json"))
    Draft202012Validator.check_schema(schema)
    validator = Draft202012Validator(schema)
    for x in example["approvals"] if name=="approval" else [example[name]]:
        validator.validate(x)
        for key in x:
            wrong = dict(x)
            del wrong[key]
            verify(not validator.is_valid(wrong), "missing key allowed: "+key)
        verify(not validator.is_valid({**x, "extra":"x"}), "unknown field allowed")
e, k, a = example["effect"], example["capability"], example["approvals"]
verify(digest(e) == k["effect_hash"] and all(x["effect_hash"] == digest(e) for x in a), "effect hash")
verify(digest(example["artifact"]) == e["artifact_root"], "wrong input root")
verify(k["approvals"] == list(map(digest, a)), "approval binding")
verify(k["ctx"] == e["ctx"] and k["auth"]==e["auth"] and k["aud"]==e["executor"],"session")
verify(e["iat"] <= e["nbf"] < k["exp"] <= e["exp"],"expiry")
verify(set().union(*(set(x["represented"]) for x in a)) == set(e["release"]["weakened"]), "owners")
verify(digest(example["arguments"]) == e["args_sha256"], "args")
data = example["arguments"]["text"].encode()
verify(len(data) == e["payload"]["length"] and hashlib.sha256(data).hexdigest()==e["payload"]["sha256"],"body")
print("Five schemas, unsigned fixture, negative structure checks and cross-document bindings passed.")
rt = "\n".join(line for line in read("rattle/src/lib.rt").splitlines()
               if not line.startswith(("//","#!"))).strip()
rt_quoted = "\n\n".join(part.split("```")[0].strip() for part in body.split("```rust\n")[1:])
verify(re.sub(r"\n{2,}", "\n\n", rt_quoted) == re.sub(r"\n{2,}", "\n\n", rt), "Rattle listing mismatch")
print("Rattle listing matches the source fragment. No Rattle proof or compilation performed.")
result = json.loads(subprocess.check_output([sys.executable,"scripts/enumerate_policy.py"],cwd=ROOT))
verify(result==json.loads(read("examples/enumeration.json")), "stale enumeration")
for number in [result["cases"], result["oracle_allow"], result["oracle_deny"], result["projections"],
               *[a for v in result["variants"].values() for a in v.values() if a]]:
    verify(format(number,",") in body,"paper totals")
print("Policy enumeration reproducible and consistent with manuscript.")
wiki = json.loads(read("agents/wiki-map.json"))
verify([x["chapter"] for x in wiki["chapters"]] == list(range(1,10)), "chapter coverage")
verify(all(wiki["snapshot"] in row["pinned"] for row in wiki["chapters"]), "unpinned chapter")
pointers = wiki["external_index"]
verify(len(pointers)==len({row["key"] for row in pointers})==56, "wiki index")
for classification, expected in (("index_only",39),("related",3),("same_work",14)):
    verify(sum(row["status"] == classification for row in pointers) == expected, "wiki classification")
for row in pointers:
    verify(set(row["source_ids"]) <= index.keys() and
           bool(row["source_ids"]) == (row["status"] != "index_only"), "crosswalk")
print("Wiki map checks passed for 9 chapters and 56 discovery pointers.")
schema = json.loads(read("schemas/joint-profile.schema.json"))
profile = json.loads(read("examples/joint-profile.json"))
Draft202012Validator.check_schema(schema)
validator = Draft202012Validator(schema)
validator.validate(profile)
for field in profile:
    mutant = {k:v for k,v in profile.items() if k != field}
    verify(not validator.is_valid(mutant), "missing profile property accepted")
verify(not validator.is_valid(dict(profile, world=1)), "realized state must not be a planner input")
joint = json.loads(subprocess.check_output([sys.executable,"scripts/joint_experiment.py"],cwd=ROOT))
verify(joint == json.loads(read("examples/joint-results.json")), "stale joint census")
for key, val in joint["census"].items():
    if isinstance(val,int) and val >= 10:
        verify(format(val,",") in body, "missing paper count "+key)
verify(joint["census"]["false_accept_pair_only"] == joint["census"]["closed_form_pair_only_misses"],
       "independent combinatorial check failed")
preview = json.loads(subprocess.check_output([sys.executable,"scripts/plan.py"],cwd=ROOT))
verify(preview == json.loads(read("examples/joint-plan.json")), "stale batch preview")
verify(preview["selected"] == joint["schedule"]["batch"]["views"], "batch mismatch")
verify(preview["minimal_required_answer_conflicts"] == joint["schedule"]["minimal_conflicts"], "conflicts")
print("Finite profile, batch preview, complete triple census and combinatorial count match.")
partition = json.loads(subprocess.check_output([sys.executable,"scripts/partition_experiment.py"],cwd=ROOT))
verify(partition == json.loads(read("examples/partition-results.json")), "stale placement or protocol results")
counts = partition["placement_census"]
for key in ("layouts", "unsafe_layouts", "safe_layouts", "pair_only_predicted_safe", "pair_only_false_negatives"):
    verify(format(counts[key], ",") in body, "missing placement result "+key)
verify(counts["layouts"] == counts["unsafe_layouts"] + counts["safe_layouts"], "layout count")
verify(counts["pair_only_false_negatives"] == 3*joint["census"]["false_accept_pair_only"], "layout misses")
verify(counts["criterion_disagreements"] == 0 and counts["safe_layouts"] == counts["closed_form_safe"],
       "independent placement counts")
for mode, graph in partition["graphs"].items():
    verify(f'{graph["reachable_states"]} · {graph["transitions"]}' in body, "graph count "+mode)
    verify(any(graph["violating_states"].values()) == (mode not in {"shared","preallocated"}), "protocol "+mode)
    for key, path in graph["shortest_witness"].items():
        verify(bool(path) == bool(graph["violating_states"][key]), "missing witness")
processes = json.loads(subprocess.check_output([sys.executable,"scripts/process_experiment.py"],cwd=ROOT))
verify(processes == json.loads(read("examples/process-results.json")), "worker replay differs")
print("Site layouts, six reachable-state graphs, witnesses and fresh subprocess runs reproduced.")
timing = json.loads(subprocess.check_output([sys.executable,"scripts/timing_experiment.py"],cwd=ROOT))
verify(timing == json.loads(read("examples/timing-results.json")), "stale timing results")
verify(timing["census_4world"]["pair_cross_leaks"] == 8 and timing["census_4world"]["fixed_cadence_leaks"] == 0, "timing 4w")
verify(timing["census_8world"]["three_way_timing_leaks"] == 576 and timing["census_8world"]["fixed_cadence_leaks"] == 0, "timing 8w")
verify(timing["protocol_graphs"]["adaptive_timeout"]["violating_states"]["cross_channel_timing_leak"] == 1, "timing witness")
verify(timing["protocol_graphs"]["fixed_cadence"]["violating_states"]["cross_channel_timing_leak"] == 0, "timing fixed")
print("Timing side-channel counterexample, censuses and protocol automata reproduced.")
subprocess.run([sys.executable,"-m","unittest","discover","-s","tests","-v"],cwd=ROOT,check=True)

handoff = json.loads(subprocess.check_output([sys.executable,"scripts/handoff_experiment.py"],cwd=ROOT))
verify(handoff == json.loads(read("examples/handoff-results.json")), "stale handoff results")
verify(handoff["four_world_census"]["pure_metadata_joint_leaks"] == 8, "handoff 4-world leaks")
verify(handoff["four_world_census"]["oblivious_leaks"] == 0, "handoff 4-world oblivious leaks")
verify(handoff["eight_world_census"]["three_way_handoff_leaks"] == 1152, "handoff 8-world leaks")
verify(handoff["eight_world_census"]["oblivious_leaks"] == 0, "handoff 8-world oblivious leaks")
print("Handoff topology & silence-as-signal (H-06) checks passed.")
