#!/usr/bin/env python3
"""Verification gates G0-G6 for agent-ifc-boundaries.

Usage: python3 scripts/gates.py [--only G0,G3] [--json]

Exit code 0 iff every selected gate passes. Uses only the Python stdlib plus
the local toolchains (cargo, lean/lake via ~/.elan/bin, node).
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LAB = ROOT.parent / "agent-message-lab"
ENV = dict(os.environ)
ENV["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + ENV.get("PATH", "")

REQUIRED_META = ["LICENSE", "CITATION.cff", ".zenodo.json", "traceability.toml", "claims.jsonl"]
GRADES = {"L", "R", "E", "C"}


def run(cmd, cwd=ROOT, timeout=1800):
    p = subprocess.run(cmd, cwd=str(cwd), env=ENV, shell=isinstance(cmd, str),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=timeout)
    return p.returncode, p.stdout


def tail(s, n=12):
    return "\n".join(s.strip().splitlines()[-n:])


def g0():
    msgs = []
    missing = [f for f in REQUIRED_META if not (ROOT / f).is_file()]
    if missing:
        return False, "missing metadata: " + ", ".join(missing)
    if "MIT" not in (ROOT / "LICENSE").read_text():
        return False, "LICENSE is not MIT"
    try:
        z = json.loads((ROOT / ".zenodo.json").read_text())
        assert z.get("license") == "mit" and z.get("creators"), "zenodo license/creators"
    except Exception as e:  # noqa
        return False, f".zenodo.json invalid: {e}"
    cff = (ROOT / "CITATION.cff").read_text()
    for key in ["cff-version: 1.2.0", "family-names:", "title:", "license: MIT"]:
        if key not in cff:
            return False, f"CITATION.cff missing {key!r}"
    code, out = run(["git", "diff", "--check"])
    if code != 0:
        return False, "whitespace/conflict markers:\n" + tail(out)
    code, out = run(["git", "status", "--porcelain"])
    msgs.append("metadata present: " + ", ".join(REQUIRED_META))
    dirty = [l for l in out.splitlines() if l.strip()]
    msgs.append(f"working tree entries: {len(dirty)} (informational)")
    return True, "; ".join(msgs)


def g1():
    code, out = run([sys.executable, "-m", "unittest", "discover", "-s", "tests"])
    m = re.search(r"Ran (\d+) tests?", out)
    return code == 0, (f"Ran {m.group(1)} tests; " if m else "") + tail(out, 3)


def g2():
    kdir = ROOT / "kernel" / "ac-kernel"
    lib = (kdir / "src" / "lib.rs").read_text()
    if "#![forbid(unsafe_code)]" not in lib:
        return False, "#![forbid(unsafe_code)] missing in src/lib.rs"
    cargo = tomllib.loads((kdir / "Cargo.toml").read_text())
    if cargo.get("dependencies"):
        return False, "ac-kernel declares external dependencies"
    unsafe = []
    for p in kdir.rglob("*.rs"):
        if "target" in p.parts:
            continue
        if re.search(r"\bunsafe\b", p.read_text()):
            unsafe.append(str(p.relative_to(ROOT)))
    if unsafe:
        return False, "unsafe keyword found in " + ", ".join(unsafe)
    code, out = run(["cargo", "test", "--offline", "--", "--nocapture"], cwd=kdir)
    if code != 0:
        return False, "cargo test failed:\n" + tail(out, 25)
    if "AML-001 B3 differential parity: 40/40" not in out:
        return False, "AML-001 40/40 parity line not reported:\n" + tail(out, 25)
    if "AML-002 B3 differential parity: 30/30" not in out:
        return False, "AML-002 30/30 parity line not reported:\n" + tail(out, 25)
    if "AML-006 B3 differential parity: 30/30" not in out:
        return False, "AML-006 30/30 parity line not reported:\n" + tail(out, 25)
    if "AML-007 canonical B3 parity: 30/30" not in out:
        return False, "AML-007 30/30 parity line not reported:\n" + tail(out, 25)
    if "AML-008 canonical B3 parity: 30/30" not in out:
        return False, "AML-008 30/30 parity line not reported:\n" + tail(out, 25)
    if "AML-009 canonical B3 parity: 30/30" not in out:
        return False, "AML-009 30/30 parity line not reported:\n" + tail(out, 25)
    if "AML-010 canonical B3 parity: 30/30" not in out:
        return False, "AML-010 30/30 parity line not reported:\n" + tail(out, 25)
    if "AML-011 canonical B3 parity: 30/30" not in out:
        return False, "AML-011 30/30 parity line not reported:\n" + tail(out, 25)
    if "AML-012 canonical B3 parity: 30/30" not in out:
        return False, "AML-012 30/30 parity line not reported:\n" + tail(out, 25)
    if "AML-013 canonical B3 parity: 30/30" not in out:
        return False, "AML-013 30/30 parity line not reported:\n" + tail(out, 25)
    if "AML-014 canonical B3 parity: 30/30" not in out:
        return False, "AML-014 30/30 parity line not reported:\n" + tail(out, 25)
    for t in [
        "lattice_partial_order_laws_100k",
        "join_meet_absorption_and_bounds_100k",
        "allow_monotonicity_100k",
        "multihop_provenance_monotonicity_and_idempotence_100k",
        "prop_ac6_stochastic_dpi_invariants_100k",
        "prop_ac7_cross_hop_revocation_invariants_100k",
        "prop_ac8_federated_epoch_invariants_100k",
        "prop_ac9_gossip_eclipse_invariants_100k",
        "prop_ac10_clock_skew_lease_invariants_100k",
        "prop_ac11_byzantine_quorum_clock_invariants_100k",
        "prop_ac12_equivocation_quorum_clock_invariants_100k",
        "prop_ac13_reconfigurable_quorum_clock_invariants_100k",
        "prop_ac14_chained_handoff_light_client_invariants_100k",
    ]:
        if not re.search(rf"test {t} \.\.\. ok", out):
            return False, f"property test {t} did not pass"
    tmp_bench = Path("/tmp/ac-kernel-bench-results.json")
    prev_env_out = ENV.get("AC_BENCH_OUT")
    ENV["AC_BENCH_OUT"] = str(tmp_bench)
    try:
        code2, out2 = run(["cargo", "test", "--release", "--offline", "--test", "bench", "--", "--nocapture"], cwd=kdir)
    finally:
        if prev_env_out is None:
            ENV.pop("AC_BENCH_OUT", None)
        else:
            ENV["AC_BENCH_OUT"] = prev_env_out
    if code2 != 0:
        return False, "release bench failed:\n" + tail(out2, 20)
    if not (kdir / "bench-results.json").is_file():
        return False, "committed kernel/ac-kernel/bench-results.json missing"
    bench = json.loads(tmp_bench.read_text())
    lat = bench["latencyNs"]
    lines = [l for l in out.splitlines() if "parity" in l or "100000 cases" in l]
    return True, ("forbid(unsafe_code), 0 deps; " + " | ".join(s.strip() for s in lines) +
                  f" | release bench p50={lat['p50']}ns p95={lat['p95']}ns p99={lat['p99']}ns")


def g3():
    ldir = ROOT / "lean"
    if not (ldir / "lean-toolchain").is_file():
        return False, "lean/lean-toolchain missing"
    code, out = run(["lake", "build"], cwd=ldir)
    if code != 0:
        return False, "lake build failed:\n" + tail(out, 25)
    bad = []
    for p in sorted((ldir / "AC").glob("*.lean")):
        for i, line in enumerate(p.read_text().splitlines(), 1):
            if re.search(r"\bsorry\b", line) or re.search(r"^\s*(private\s+)?axiom\b", line) or re.search(r"\bsorryAx\b", line):
                bad.append(f"{p.name}:{i}")
    if bad:
        return False, "sorry/axiom found: " + ", ".join(bad)
    if re.search(r"declaration uses .sorry.|sorry", out):
        return False, "build output mentions sorry:\n" + tail(out)
    thms = sum(len(re.findall(r"^\s*theorem\s", p.read_text(), re.M)) for p in (ldir / "AC").glob("*.lean"))
    code, ver = run("cd lean && lean --version")
    if code != 0:
        ver = (ldir / "lean-toolchain").read_text().strip()
    return True, f"{ver.strip()}; lake build ok; {thms} theorems; 0 sorry, 0 axiom declarations in lean/AC/"


def load_claims():
    claims = []
    for i, line in enumerate((ROOT / "claims.jsonl").read_text().splitlines(), 1):
        if line.strip():
            try:
                claims.append(json.loads(line))
            except json.JSONDecodeError as e:
                raise ValueError(f"claims.jsonl line {i}: {e}")
    return claims


def g4():
    try:
        t = tomllib.loads((ROOT / "traceability.toml").read_text())
        claims = load_claims()
    except Exception as e:  # noqa
        return False, f"parse error: {e}"
    errs = []
    ids = set()
    for c in t.get("claim", []):
        for k in ["id", "statement", "grade", "artifacts"]:
            if k not in c:
                errs.append(f"traceability claim missing {k}: {c.get('id')}")
        if c.get("grade") not in GRADES:
            errs.append(f"{c.get('id')}: bad grade {c.get('grade')}")
        if c.get("id") in ids:
            errs.append(f"duplicate id {c.get('id')}")
        ids.add(c.get("id"))
        for a in c.get("artifacts", []):
            if not (ROOT / a).exists():
                errs.append(f"{c.get('id')}: missing artifact {a}")
    cids = set()
    for c in claims:
        for k in ["id", "grade", "statement", "artifact", "verification_cmd"]:
            if k not in c:
                errs.append(f"claims.jsonl {c.get('id')}: missing {k}")
        if c.get("grade") not in GRADES:
            errs.append(f"claims.jsonl {c.get('id')}: bad grade")
        cids.add(c.get("id"))
        for a in c.get("artifacts", []) + ([c["artifact"]] if c.get("artifact") else []):
            if not (ROOT / a).exists():
                errs.append(f"claims.jsonl {c.get('id')}: missing artifact {a}")
    if ids != cids:
        errs.append(f"id mismatch traceability vs claims: {sorted(ids ^ cids)}")
    tgrade = {c["id"]: c["grade"] for c in t.get("claim", [])}
    for c in claims:
        if tgrade.get(c["id"]) not in (None, c["grade"]):
            errs.append(f"{c['id']}: grade differs between traceability and claims")
    if errs:
        return False, "; ".join(errs)
    return True, f"{len(ids)} traceability claims, {len(claims)} claims.jsonl entries, all referenced files exist"


def lean_theorem_present(target):
    name = target.split(".")[-1]
    for p in (ROOT / "lean" / "AC").glob("*.lean"):
        txt = p.read_text()
        if re.search(rf"^\s*theorem\s+{re.escape(name)}\b", txt, re.M):
            if re.search(r"\bsorry\b", txt):
                return False
            return True
    return False


def g5():
    claims = load_claims()
    errs = []
    counts = {g: 0 for g in GRADES}
    code, tracked = run(["git", "ls-files"])
    tracked = set(tracked.splitlines())
    for c in claims:
        counts[c["grade"]] = counts.get(c["grade"], 0) + 1
        if c["grade"] == "L":
            targets = c.get("proof_targets") or []
            if not targets:
                errs.append(f"{c['id']}: L-grade without proof targets")
            for t in targets:
                if not lean_theorem_present(t):
                    errs.append(f"{c['id']}: L target {t} not found as sorry-free Lean theorem")
            if not str(c.get("artifact", "")).endswith(".lean"):
                errs.append(f"{c['id']}: L artifact is not a .lean file")
        elif c["grade"] == "E":
            a = c.get("artifact") or ""
            if not a.endswith(".json") or not (ROOT / a).is_file():
                errs.append(f"{c['id']}: E artifact {a!r} is not an existing JSON metrics file")
            elif a not in tracked:
                errs.append(f"{c['id']}: E metrics {a} is not committed (git ls-files)")
            else:
                try:
                    json.loads((ROOT / a).read_text())
                except Exception:  # noqa
                    errs.append(f"{c['id']}: E metrics {a} is not valid JSON")
    if errs:
        return False, "; ".join(errs)
    return True, "grade counts " + ", ".join(f"{k}={v}" for k, v in sorted(counts.items())) + "; L targets verified, E metrics committed"


def g6():
    if not LAB.is_dir():
        return True, "agent-message-lab not present; skipped"
    if not shutil.which("node", path=ENV["PATH"]):
        return False, "node not found"
    code1, out1 = run(["node", "conformance/export-aml-001-vectors.mjs", "--check", "--lab", str(LAB)])
    if code1 != 0:
        return False, "AML-001: " + tail(out1)
    vec1 = json.loads((ROOT / "conformance" / "vectors" / "aml-001-vectors.json").read_text())
    if vec1.get("count") != 40 or len(vec1.get("vectors", [])) != 40:
        return False, "expected 40 AML-001 vectors"
    code2, out2 = run(["node", "conformance/export-aml-002-vectors.mjs", "--check", "--lab", str(LAB)])
    if code2 != 0:
        return False, "AML-002: " + tail(out2)
    vec2 = json.loads((ROOT / "conformance" / "vectors" / "aml-002-vectors.json").read_text())
    if vec2.get("count") != 30 or len(vec2.get("vectors", [])) != 30:
        return False, "expected 30 AML-002 vectors"
    code3, out3 = run(["node", "conformance/export-aml-003-vectors.mjs", "--check", "--lab", str(LAB)])
    if code3 != 0:
        return False, "AML-003: " + tail(out3)
    vec3 = json.loads((ROOT / "conformance" / "vectors" / "aml-003-vectors.json").read_text())
    if vec3.get("count") != 30 or len(vec3.get("vectors", [])) != 30:
        return False, "expected 30 AML-003 vectors"
    code4, out4 = run(["node", "conformance/export-aml-004-vectors.mjs", "--check", "--lab", str(LAB)])
    if code4 != 0:
        return False, "AML-004: " + tail(out4)
    vec4 = json.loads((ROOT / "conformance" / "vectors" / "aml-004-vectors.json").read_text())
    if vec4.get("count") != 30 or len(vec4.get("vectors", [])) != 30:
        return False, "expected 30 AML-004 vectors"
    code5, out5 = run(["node", "conformance/export-aml-005-vectors.mjs", "--check", "--lab", str(LAB)])
    if code5 != 0:
        return False, "AML-005: " + tail(out5)
    vec5 = json.loads((ROOT / "conformance" / "vectors" / "aml-005-vectors.json").read_text())
    if vec5.get("count") != 30 or len(vec5.get("vectors", [])) != 30:
        return False, "expected 30 AML-005 vectors"
    code6, out6 = run(["node", "conformance/export-aml-006-vectors.mjs", "--check", "--lab", str(LAB)])
    if code6 != 0:
        return False, "AML-006: " + tail(out6)
    vec6 = json.loads((ROOT / "conformance" / "vectors" / "aml-006-vectors.json").read_text())
    if vec6.get("count") != 30 or len(vec6.get("vectors", [])) != 30:
        return False, "expected 30 AML-006 vectors"
    code7, out7 = run(["node", "conformance/export-aml-007-vectors.mjs", "--check", "--lab", str(LAB)])
    if code7 != 0:
        return False, "AML-007: " + tail(out7)
    vec7 = json.loads((ROOT / "conformance" / "vectors" / "aml-007-vectors.json").read_text())
    if vec7.get("count") != 30 or len(vec7.get("vectors", [])) != 30:
        return False, "expected 30 AML-007 vectors"
    code8, out8 = run(["node", "conformance/export-aml-008-vectors.mjs", "--check", "--lab", str(LAB)])
    if code8 != 0:
        return False, "AML-008: " + tail(out8)
    vec8 = json.loads((ROOT / "conformance" / "vectors" / "aml-008-vectors.json").read_text())
    if vec8.get("count") != 30 or len(vec8.get("vectors", [])) != 30:
        return False, "expected 30 AML-008 vectors"
    code9, out9 = run(["node", "conformance/export-aml-009-vectors.mjs", "--check", "--lab", str(LAB)])
    if code9 != 0:
        return False, "AML-009: " + tail(out9)
    vec9 = json.loads((ROOT / "conformance" / "vectors" / "aml-009-vectors.json").read_text())
    if vec9.get("count") != 30 or len(vec9.get("vectors", [])) != 30:
        return False, "expected 30 AML-009 vectors"
    code10, out10 = run(["node", "conformance/export-aml-010-vectors.mjs", "--check", "--lab", str(LAB)])
    if code10 != 0:
        return False, "AML-010: " + tail(out10)
    vec10 = json.loads((ROOT / "conformance" / "vectors" / "aml-010-vectors.json").read_text())
    if vec10.get("count") != 30 or len(vec10.get("vectors", [])) != 30:
        return False, "expected 30 AML-010 vectors"
    code11, out11 = run(["node", "conformance/export-aml-011-vectors.mjs", "--check", "--lab", str(LAB)])
    if code11 != 0:
        return False, "AML-011: " + tail(out11)
    vec11 = json.loads((ROOT / "conformance" / "vectors" / "aml-011-vectors.json").read_text())
    if vec11.get("count") != 30 or len(vec11.get("vectors", [])) != 30:
        return False, "expected 30 AML-011 vectors"
    code12, out12 = run(["node", "conformance/export-aml-012-vectors.mjs", "--check", "--lab", str(LAB)])
    if code12 != 0:
        return False, "AML-012: " + tail(out12)
    vec12 = json.loads((ROOT / "conformance" / "vectors" / "aml-012-vectors.json").read_text())
    if vec12.get("count") != 30 or len(vec12.get("vectors", [])) != 30:
        return False, "expected 30 AML-012 vectors"
    code13, out13 = run(["node", "conformance/export-aml-013-vectors.mjs", "--check", "--lab", str(LAB)])
    if code13 != 0:
        return False, "AML-013: " + tail(out13)
    vec13 = json.loads((ROOT / "conformance" / "vectors" / "aml-013-vectors.json").read_text())
    if vec13.get("count") != 30 or len(vec13.get("vectors", [])) != 30:
        return False, "expected 30 AML-013 vectors"
    code14, out14 = run(["node", "conformance/export-aml-014-vectors.mjs", "--check", "--lab", str(LAB)])
    if code14 != 0:
        return False, "AML-014: " + tail(out14)
    vec14 = json.loads((ROOT / "conformance" / "vectors" / "aml-014-vectors.json").read_text())
    if vec14.get("count") != 30 or len(vec14.get("vectors", [])) != 30:
        return False, "expected 30 AML-014 vectors"
    code15, out15 = run(["node", "conformance/export-aml-015-vectors.mjs", "--check", "--lab", str(LAB)])
    if code15 != 0:
        return False, "AML-015: " + tail(out15)
    vec15 = json.loads((ROOT / "conformance" / "vectors" / "aml-015-vectors.json").read_text())
    if vec15.get("count") != 30 or len(vec15.get("vectors", [])) != 30:
        return False, "expected 30 AML-015 vectors"
    code16, out16 = run(["node", "conformance/export-aml-016-vectors.mjs", "--check", "--lab", str(LAB)])
    if code16 != 0:
        return False, "AML-016: " + tail(out16)
    vec16 = json.loads((ROOT / "conformance" / "vectors" / "aml-016-vectors.json").read_text())
    if vec16.get("count") != 30 or len(vec16.get("vectors", [])) != 30:
        return False, "expected 30 AML-016 vectors"
    code17, out17 = run(["node", "conformance/export-aml-017-vectors.mjs", "--check", "--lab", str(LAB)])
    if code17 != 0:
        return False, "AML-017: " + tail(out17)
    vec17 = json.loads((ROOT / "conformance" / "vectors" / "aml-017-vectors.json").read_text())
    if vec17.get("count") != 30 or len(vec17.get("vectors", [])) != 30:
        return False, "expected 30 AML-017 vectors"
    total_vecs = vec1["count"] + vec2["count"] + vec3["count"] + vec4["count"] + vec5["count"] + vec6["count"] + vec7["count"] + vec8["count"] + vec9["count"] + vec10["count"] + vec11["count"] + vec12["count"] + vec13["count"] + vec14["count"] + vec15["count"] + vec16["count"] + vec17["count"]
    code18, out18 = run(["node", "conformance/export-aml-018-vectors.mjs", "--check", "--lab", str(LAB)])
    if code18 != 0:
        return False, "AML-018: " + tail(out18)
    vec18 = json.loads((ROOT / "conformance" / "vectors" / "aml-018-vectors.json").read_text())
    if vec18.get("count") != 30 or len(vec18.get("vectors", [])) != 30:
        return False, "expected 30 AML-018 vectors"
    total_vecs = vec1["count"] + vec2["count"] + vec3["count"] + vec4["count"] + vec5["count"] + vec6["count"] + vec7["count"] + vec8["count"] + vec9["count"] + vec10["count"] + vec11["count"] + vec12["count"] + vec13["count"] + vec14["count"] + vec15["count"] + vec16["count"] + vec17["count"] + vec18["count"]
    code19, out19 = run(["node", "conformance/export-aml-019-vectors.mjs", "--check", "--lab", str(LAB)])
    if code19 != 0:
        return False, "AML-019: " + tail(out19)
    vec19 = json.loads((ROOT / "conformance" / "vectors" / "aml-019-vectors.json").read_text())
    if vec19.get("count") != 30 or len(vec19.get("vectors", [])) != 30:
        return False, "expected 30 AML-019 vectors"
    total_vecs = vec1["count"] + vec2["count"] + vec3["count"] + vec4["count"] + vec5["count"] + vec6["count"] + vec7["count"] + vec8["count"] + vec9["count"] + vec10["count"] + vec11["count"] + vec12["count"] + vec13["count"] + vec14["count"] + vec15["count"] + vec16["count"] + vec17["count"] + vec18["count"] + vec19["count"]
    return True, f"580/580 ({total_vecs} vectors) | {out1.strip()} | {out2.strip()} | {out3.strip()} | {out4.strip()} | {out5.strip()} | {out6.strip()} | {out7.strip()} | {out8.strip()} | {out9.strip()} | {out10.strip()} | {out11.strip()} | {out12.strip()} | {out13.strip()} | {out14.strip()} | {out15.strip()} | {out16.strip()} | {out17.strip()} | {out18.strip()} | {out19.strip()}"


GATES = [("G0", "metadata & repo hygiene", g0), ("G1", "Python unit tests", g1),
         ("G2", "Rust ac-kernel build/conformance/properties", g2), ("G3", "Lean 4 lake build, 0 sorry/axiom", g3),
         ("G4", "traceability & claims schema", g4), ("G5", "evidence-grade hygiene", g5),
         ("G6", "cross-repo Node parity", g6)]


def main():
    only = None
    if "--only" in sys.argv:
        only = set(sys.argv[sys.argv.index("--only") + 1].split(","))
    results = []
    for gid, desc, fn in GATES:
        if only and gid not in only:
            continue
        try:
            ok, msg = fn()
        except Exception as e:  # noqa
            ok, msg = False, f"exception: {e}"
        results.append({"gate": gid, "description": desc, "pass": ok, "detail": msg})
        print(f"[{'PASS' if ok else 'FAIL'}] {gid} {desc}: {msg}")
    allok = all(r["pass"] for r in results)
    if "--json" in sys.argv:
        print(json.dumps(results, indent=2, ensure_ascii=False))
    print(f"SUMMARY: {sum(r['pass'] for r in results)}/{len(results)} gates passed")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
