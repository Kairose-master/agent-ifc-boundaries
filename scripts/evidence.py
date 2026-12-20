"""Print source-linked records without networking. Run with a claim or a source ID."""
from pathlib import Path
import json
import argparse

ROOT = Path(__file__).resolve().parents[1] / "agents"

def load(name):
    return [json.loads(l) for l in (ROOT / (name+".jsonl")).read_text(encoding="utf8").splitlines()]

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("identifier", help="S20, B03, X02, ...")
k = p.parse_args().identifier.upper()
sources = {r["id"]:r for r in load("sources")}
excerpts = {r["source_id"]:r["excerpt"] for r in load("excerpts")}
claims = [c for c in load("claims") if c["id"]==k or k in c["source_ids"]]
if not claims and k not in sources:
    p.error("Unknown source or claim ID")
ids = [k] if k in sources else sorted({s for c in claims for s in c["source_ids"]})
print(json.dumps({"claims":claims,"sources":[{**sources[i],"excerpt":excerpts[i]} for i in ids]},
                 ensure_ascii=False, indent=2))
