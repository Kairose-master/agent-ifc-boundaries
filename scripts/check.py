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
verify(len(sources) == len(index) == 52, "sources")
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
rt_quoted = body.split("```rust\n")[1].split("```")[0].strip()
verify(rt_quoted == rt, "Rattle listing mismatch")
print("Rattle listing matches the source fragment. No Rattle proof or compilation performed.")
result = json.loads(subprocess.check_output([sys.executable,"scripts/enumerate_policy.py"],cwd=ROOT))
verify(result==json.loads(read("examples/enumeration.json")), "stale enumeration")
for number in [result["cases"], result["oracle_allow"], result["oracle_deny"], result["projections"],
               *[a for v in result["variants"].values() for a in v.values() if a]]:
    verify(format(number,",") in body,"paper totals")
print("Policy enumeration reproducible and consistent with manuscript.")
subprocess.run([sys.executable,"-m","unittest","discover","-s","tests","-v"],cwd=ROOT,check=True)
