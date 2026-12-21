#!/usr/bin/env python3
"""C-ABI smoke test for libac_kernel_ffi.so across all 14 suites (AML-001..AML-014)."""
import ctypes
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
LIB_PATH = ROOT / "kernel" / "ac-kernel-ffi" / "target" / "release" / "libac_kernel_ffi.so"
VEC_DIR = ROOT / "conformance" / "vectors"

if not LIB_PATH.exists():
    sys.exit(f"Missing compiled shared library: {LIB_PATH}")

lib = ctypes.CDLL(str(LIB_PATH))
lib.ac_kernel_version.argtypes = []
lib.ac_kernel_version.restype = ctypes.c_char_p
lib.ac_kernel_eval_json.argtypes = [ctypes.c_char_p]
lib.ac_kernel_eval_json.restype = ctypes.c_void_p
lib.ac_kernel_free_string.argtypes = [ctypes.c_void_p]
lib.ac_kernel_free_string.restype = None

def eval_json(payload_obj) -> dict:
    raw = json.dumps(payload_obj).encode("utf-8")
    ptr = lib.ac_kernel_eval_json(raw)
    assert ptr, "null pointer returned"
    try:
        text = ctypes.cast(ptr, ctypes.c_char_p).value.decode("utf-8")
    finally:
        lib.ac_kernel_free_string(ptr)
    return json.loads(text)

ver = lib.ac_kernel_version().decode("utf-8")
assert ver == "0.1.0", f"unexpected version: {ver}"

# Check NULL safety
null_ptr = lib.ac_kernel_eval_json(None)
try:
    null_resp = json.loads(ctypes.cast(null_ptr, ctypes.c_char_p).value.decode("utf-8"))
finally:
    lib.ac_kernel_free_string(null_ptr)
assert null_resp["ok"] is False

# Verify 100% parity across all 460 canonical B3 vectors via C-ABI cdylib
suites = [
    ("AML-001", "aml-001-vectors.json"),
    ("AML-002", "aml-002-vectors.json"),
    ("AML-003", "aml-003-vectors.json"),
    ("AML-004", "aml-004-vectors.json"),
    ("AML-005", "aml-005-vectors.json"),
    ("AML-006", "aml-006-vectors.json"),
    ("AML-007", "aml-007-vectors.json"),
    ("AML-008", "aml-008-vectors.json"),
    ("AML-009", "aml-009-vectors.json"),
    ("AML-010", "aml-010-vectors.json"),
    ("AML-011", "aml-011-vectors.json"),
    ("AML-012", "aml-012-vectors.json"),
    ("AML-013", "aml-013-vectors.json"),
    ("AML-014", "aml-014-vectors.json"),
    ("AML-015", "aml-015-vectors.json"),
    ("AML-016", "aml-016-vectors.json"),
    ("AML-017", "aml-017-vectors.json"),
    ("AML-018", "aml-018-vectors.json"),
    ("AML-019", "aml-019-vectors.json"),
]

total = 0
matched = 0
for suite, fname in suites:
    doc = json.loads((VEC_DIR / fname).read_text(encoding="utf-8"))
    now_ms = doc.get("nowMs", 0)
    for v in doc["vectors"]:
        req = {
            "id": v["id"],
            "suite": suite,
            "preset": "B3",
            "nowMs": now_ms,
            "input": v["input"],
        }
        res = eval_json(req)
        exp = v["expected"]["B3"]
        total += 1
        assert res["ok"] is True, f"{suite}/{v['id']} error: {res}"
        assert res["allow"] == exp["allow"] and res["reason"] == exp["code"], (
            f"{suite}/{v['id']} mismatch: ffi=({res['allow']}, {res['reason']}) "
            f"expected=({exp['allow']}, {exp['code']})"
        )
        matched += 1

print(f"libac_kernel_ffi.so v{ver} ctypes smoke test PASS: {matched}/{total} B3 vectors matched (100.0%)")
