//! Differential conformance: Rust ac-kernel vs Node.js AML-001 enforcement decisions.
use ac_kernel::{json, preset, vectors};
use std::fs;

const POLICIES: [&str; 7] = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];

fn load() -> json::Json {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/vectors/aml-001-vectors.json");
    let src = fs::read_to_string(path).expect("read conformance vectors");
    json::parse(&src).expect("parse conformance vectors")
}

#[test]
fn aml_001_canonical_b3_parity_40_of_40() {
    let doc = load();
    let now = doc.get("nowMs").and_then(|x| x.as_f64()).unwrap();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    assert_eq!(vs.len(), 40, "expected 40 canonical vectors");
    let mut pass = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = vectors::request_from_input(v.get("input").unwrap(), now);
        let d = ac_kernel::evaluate(&req, &preset("B3").unwrap());
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow == exp_allow && d.code == exp_code && ac_kernel::allow(&req) == exp_allow {
            pass += 1;
        } else {
            fails.push(format!("{}: rust=({}, {}) node=({}, {})", id, d.allow, d.code, exp_allow, exp_code));
        }
    }
    println!("AML-001 B3 differential parity: {}/{} ({:.1}%)", pass, vs.len(), 100.0 * pass as f64 / vs.len() as f64);
    assert!(fails.is_empty(), "parity failures: {:?}", fails);
    assert_eq!(pass, 40);
}

#[test]
fn aml_001_all_policy_presets_parity() {
    let doc = load();
    let now = doc.get("nowMs").and_then(|x| x.as_f64()).unwrap();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    let mut total = 0;
    let mut pass = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = vectors::request_from_input(v.get("input").unwrap(), now);
        for p in POLICIES {
            let d = ac_kernel::evaluate(&req, &preset(p).unwrap());
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow == exp_allow && d.code == exp_code { pass += 1; } else {
                fails.push(format!("{}/{}: rust=({}, {}) node=({}, {})", id, p, d.allow, d.code, exp_allow, exp_code));
            }
        }
    }
    println!("AML-001 all-preset differential parity (B2,B3,A1..A5): {}/{}", pass, total);
    assert!(fails.is_empty(), "parity failures: {:?}", fails);
}


fn load_aml_002() -> json::Json {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/vectors/aml-002-vectors.json");
    let src = fs::read_to_string(path).expect("read AML-002 conformance vectors");
    json::parse(&src).expect("parse AML-002 conformance vectors")
}

#[test]
fn aml_002_canonical_b3_parity_30_of_30() {
    let doc = load_aml_002();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    assert_eq!(vs.len(), 30, "expected 30 canonical AML-002 vectors");
    let b3 = ac_kernel::multihop::multihop_policy_from_preset(&preset("B3").unwrap());
    let mut pass = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::multihop::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::multihop::allow_multihop_summary(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow == exp_allow && d.code == exp_code {
            pass += 1;
        } else {
            fails.push(format!("{}: rust=({}, {}) node=({}, {})", id, d.allow, d.code, exp_allow, exp_code));
        }
    }
    println!("AML-002 B3 differential parity: {}/{} ({:.1}%)", pass, vs.len(), 100.0 * pass as f64 / vs.len() as f64);
    assert!(fails.is_empty(), "AML-002 parity failures: {:?}", fails);
    assert_eq!(pass, 30);
}

#[test]
fn aml_002_all_policy_presets_parity() {
    let doc = load_aml_002();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    let mut total = 0;
    let mut pass = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::multihop::request_from_json(v.get("input").unwrap());
        for p in POLICIES {
            let mp = ac_kernel::multihop::multihop_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::multihop::allow_multihop_summary(&req, &mp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow == exp_allow && d.code == exp_code { pass += 1; } else {
                fails.push(format!("{}/{}: rust=({}, {}) node=({}, {})", id, p, d.allow, d.code, exp_allow, exp_code));
            }
        }
    }
    println!("AML-002 all-preset differential parity (B2,B3,A1..A5): {}/{}", pass, total);
    assert!(fails.is_empty(), "AML-002 all-preset parity failures: {:?}", fails);
}


fn load_aml_003() -> ac_kernel::json::Json {
    let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/vectors/aml-003-vectors.json");
    let raw = std::fs::read_to_string(&p)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", p.display(), e));
    ac_kernel::json::parse(&raw).expect("valid JSON in aml-003-vectors.json")
}

#[test]
fn aml_003_canonical_b3_parity_30_of_30() {
    let doc = load_aml_003();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    assert_eq!(vs.len(), 30, "expected 30 AML-003 vectors");
    let b3 = ac_kernel::epoch::epoch_policy_from_preset(&preset("B3").unwrap());
    let mut pass = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::epoch::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::epoch::allow_epoch_delivery(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow == exp_allow && d.code == exp_code {
            pass += 1;
        } else {
            fails.push(format!("{}: rust=({}, {}) node=({}, {})", id, d.allow, d.code, exp_allow, exp_code));
        }
    }
    println!("AML-003 B3 differential parity: {}/{} ({:.1}%)", pass, vs.len(), 100.0 * pass as f64 / vs.len() as f64);
    assert!(fails.is_empty(), "AML-003 parity failures: {:?}", fails);
    assert_eq!(pass, 30);
}

#[test]
fn aml_003_all_policy_presets_parity() {
    let doc = load_aml_003();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    let mut total = 0;
    let mut pass = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::epoch::request_from_json(v.get("input").unwrap());
        for p in POLICIES {
            let ep = ac_kernel::epoch::epoch_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::epoch::allow_epoch_delivery(&req, &ep);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow == exp_allow && d.code == exp_code {
                pass += 1;
            } else {
                fails.push(format!("{}/{}: rust=({}, {}) node=({}, {})", id, p, d.allow, d.code, exp_allow, exp_code));
            }
        }
    }
    println!("AML-003 all-preset differential parity (B2,B3,A1..A5): {}/{}", pass, total);
    assert!(fails.is_empty(), "AML-003 all-preset parity failures: {:?}", fails);
}

fn load_aml_004() -> ac_kernel::json::Json {
    let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/vectors/aml-004-vectors.json");
    let raw = std::fs::read_to_string(&p)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", p.display(), e));
    ac_kernel::json::parse(&raw).expect("valid JSON in aml-004-vectors.json")
}

#[test]
fn aml_004_canonical_b3_parity_30_of_30() {
    let doc = load_aml_004();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    assert_eq!(vs.len(), 30, "expected 30 AML-004 vectors");
    let b3 = ac_kernel::approval::approval_policy_from_preset(&preset("B3").unwrap());
    let mut pass = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::approval::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::approval::allow_approval_delivery(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        let derived = v.get("derived").unwrap();
        let exp_distinct = derived.get("distinctApprovers").and_then(|x| x.as_f64()).unwrap() as usize;
        if d.allow == exp_allow && d.code == exp_code && d.distinct_approvers == exp_distinct {
            pass += 1;
        } else {
            fails.push(format!(
                "{id}: got ({}, {}, distinct={}) expected ({exp_allow}, {exp_code}, distinct={exp_distinct})",
                d.allow, d.code, d.distinct_approvers
            ));
        }
    }
    assert!(fails.is_empty(), "AML-004 B3 mismatches ({pass}/30):\n{}", fails.join("\n"));
    assert_eq!(pass, 30);
}

#[test]
fn aml_004_all_preset_parity_210_of_210() {
    let doc = load_aml_004();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::approval::request_from_json(v.get("input").unwrap());
        for p in presets {
            let ap = ac_kernel::approval::approval_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::approval::allow_approval_delivery(&req, &ap);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!(
                    "{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})",
                    d.allow, d.code
                ));
            }
        }
    }
    assert!(fails.is_empty(), "AML-004 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

fn load_aml_005() -> ac_kernel::json::Json {
    let p = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("conformance")
        .join("vectors")
        .join("aml-005-vectors.json");
    let raw = std::fs::read_to_string(&p)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", p.display(), e));
    ac_kernel::json::parse(&raw).expect("valid JSON in aml-005-vectors.json")
}

#[test]
fn aml_005_canonical_b3_parity_30_of_30() {
    let doc = load_aml_005();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    assert_eq!(vs.len(), 30, "expected 30 AML-005 vectors");
    let b3 = ac_kernel::composition::composed_policy_from_preset(&preset("B3").unwrap());
    let mut pass = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let ctx = ac_kernel::composition::context_from_json(v.get("input").unwrap());
        let d = ac_kernel::composition::allow_composed(&ctx, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        let derived = v.get("derived").unwrap();
        let exp_dummy = derived.get("dummySlots").and_then(|x| x.as_f64()).unwrap() as u64;
        let exp_horizon = derived.get("totalHorizonSlots").and_then(|x| x.as_f64()).unwrap() as u64;
        let got_dummy = ac_kernel::composition::total_dummy_slots(&ctx.rooms);
        let got_horizon = ac_kernel::composition::total_horizon_slots(&ctx.rooms);
        if d.allow == exp_allow && d.code == exp_code && got_dummy == exp_dummy && got_horizon == exp_horizon {
            pass += 1;
        } else {
            fails.push(format!(
                "{id}: got ({}, {}, dummy={got_dummy}, hor={got_horizon}) expected ({exp_allow}, {exp_code}, dummy={exp_dummy}, hor={exp_horizon})",
                d.allow, d.code
            ));
        }
    }
    assert!(fails.is_empty(), "AML-005 B3 mismatches ({pass}/30):\n{}", fails.join("\n"));
    assert_eq!(pass, 30);
}

#[test]
fn aml_005_all_preset_parity_210_of_210() {
    let doc = load_aml_005();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let ctx = ac_kernel::composition::context_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::composition::composed_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::composition::allow_composed(&ctx, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!(
                    "{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})",
                    d.allow, d.code
                ));
            }
        }
    }
    assert!(fails.is_empty(), "AML-005 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

fn load_aml_006() -> ac_kernel::json::Json {
    let p = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("conformance")
        .join("vectors")
        .join("aml-006-vectors.json");
    let raw = std::fs::read_to_string(&p)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", p.display(), e));
    ac_kernel::json::parse(&raw).expect("valid JSON in aml-006-vectors.json")
}

#[test]
fn aml_006_canonical_b3_parity_30_of_30() {
    let doc = load_aml_006();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    assert_eq!(vs.len(), 30, "expected 30 AML-006 vectors");
    let b3 = ac_kernel::stochastic::stochastic_policy_from_preset(&preset("B3").unwrap());
    let mut pass = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let spec = ac_kernel::stochastic::spec_from_json(v.get("input").unwrap());
        let d = ac_kernel::stochastic::allow_stochastic_channel(&spec, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow == exp_allow && d.code == exp_code {
            pass += 1;
        } else {
            fails.push(format!("{id}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-006 B3 differential parity: {}/{}", pass, vs.len());
    assert!(fails.is_empty(), "AML-006 B3 mismatches ({pass}/30):\n{}", fails.join("\n"));
    assert_eq!(pass, 30);
}

#[test]
fn aml_006_all_preset_parity_210_of_210() {
    let doc = load_aml_006();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap();
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let spec = ac_kernel::stochastic::spec_from_json(v.get("input").unwrap());
        for p in presets {
            let sp = ac_kernel::stochastic::stochastic_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::stochastic::allow_stochastic_channel(&spec, &sp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-006 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-006 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_007_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-007-vectors.json"),
    )
    .expect("read aml-007-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-007-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);

    let b3 = ac_kernel::cross_hop_revocation::cross_hop_revocation_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::cross_hop_revocation::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::cross_hop_revocation::allow_cross_hop_revocation(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}/B3: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-007 canonical B3 parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-007 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_007_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-007-vectors.json"),
    )
    .expect("read aml-007-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-007-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::cross_hop_revocation::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::cross_hop_revocation::cross_hop_revocation_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::cross_hop_revocation::allow_cross_hop_revocation(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-007 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-007 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_008_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-008-vectors.json"),
    )
    .expect("read aml-008-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-008-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);

    let b3 = ac_kernel::federated_epoch::federated_epoch_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::federated_epoch::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::federated_epoch::allow_federated(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}/B3: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-008 canonical B3 parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-008 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_008_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-008-vectors.json"),
    )
    .expect("read aml-008-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-008-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::federated_epoch::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::federated_epoch::federated_epoch_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::federated_epoch::allow_federated(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-008 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-008 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_009_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-009-vectors.json"),
    )
    .expect("read aml-009-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-009-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);

    let b3 = ac_kernel::gossip_eclipse::gossip_eclipse_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::gossip_eclipse::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::gossip_eclipse::allow_gossip_eclipse(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}/B3: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-009 canonical B3 parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-009 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_009_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-009-vectors.json"),
    )
    .expect("read aml-009-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-009-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::gossip_eclipse::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::gossip_eclipse::gossip_eclipse_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::gossip_eclipse::allow_gossip_eclipse(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-009 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-009 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_010_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-010-vectors.json"),
    )
    .expect("read aml-010-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-010-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);

    let b3 = ac_kernel::clock_skew_lease::clock_skew_lease_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::clock_skew_lease::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::clock_skew_lease::allow_clock_skew_lease(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}/B3: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-010 canonical B3 parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-010 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_010_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-010-vectors.json"),
    )
    .expect("read aml-010-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-010-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::clock_skew_lease::request_from_json(v.get("input").unwrap());
        for p in presets {
            let sp = ac_kernel::clock_skew_lease::clock_skew_lease_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::clock_skew_lease::allow_clock_skew_lease(&req, &sp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-010 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-010 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_011_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-011-vectors.json"),
    )
    .expect("read aml-011-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-011-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);

    let b3 = ac_kernel::byzantine_quorum_clock::byzantine_quorum_clock_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::byzantine_quorum_clock::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::byzantine_quorum_clock::allow_byzantine_quorum_clock(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}/B3: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-011 canonical B3 parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-011 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_011_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-011-vectors.json"),
    )
    .expect("read aml-011-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-011-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::byzantine_quorum_clock::request_from_json(v.get("input").unwrap());
        for p in presets {
            let sp = ac_kernel::byzantine_quorum_clock::byzantine_quorum_clock_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::byzantine_quorum_clock::allow_byzantine_quorum_clock(&req, &sp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-011 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-011 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_012_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-012-vectors.json"),
    )
    .expect("read aml-012-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-012-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);

    let b3 = ac_kernel::equivocation_quorum_clock::equivocation_quorum_clock_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::equivocation_quorum_clock::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::equivocation_quorum_clock::allow_equivocation_quorum_clock(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}/B3: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-012 canonical B3 parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-012 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_012_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-012-vectors.json"),
    )
    .expect("read aml-012-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-012-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::equivocation_quorum_clock::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::equivocation_quorum_clock::equivocation_quorum_clock_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::equivocation_quorum_clock::allow_equivocation_quorum_clock(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-012 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-012 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_013_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-013-vectors.json"),
    )
    .expect("read aml-013-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-013-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);

    let b3 = ac_kernel::reconfigurable_quorum_clock::reconfigurable_quorum_clock_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::reconfigurable_quorum_clock::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::reconfigurable_quorum_clock::allow_reconfigurable_quorum_clock(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}/B3: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-013 canonical B3 parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-013 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_013_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-013-vectors.json"),
    )
    .expect("read aml-013-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-013-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::reconfigurable_quorum_clock::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::reconfigurable_quorum_clock::reconfigurable_quorum_clock_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::reconfigurable_quorum_clock::allow_reconfigurable_quorum_clock(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-013 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-013 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_014_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-014-vectors.json"),
    )
    .expect("read aml-014-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-014-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);

    let b3 = ac_kernel::chained_handoff_light_client::chained_handoff_light_client_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::chained_handoff_light_client::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::chained_handoff_light_client::allow_chained_handoff_light_client(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}/B3: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-014 canonical B3 parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-014 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_014_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-014-vectors.json"),
    )
    .expect("read aml-014-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-014-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::chained_handoff_light_client::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::chained_handoff_light_client::chained_handoff_light_client_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::chained_handoff_light_client::allow_chained_handoff_light_client(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-014 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-014 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_015_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-015-vectors.json"),
    )
    .expect("read aml-015-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-015-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);

    let b3 = ac_kernel::weak_subjectivity::weak_subjectivity_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::weak_subjectivity::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::weak_subjectivity::allow_weak_subjectivity(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}/B3: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-015 canonical B3 parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-015 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_015_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-015-vectors.json"),
    )
    .expect("read aml-015-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-015-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::weak_subjectivity::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::weak_subjectivity::weak_subjectivity_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::weak_subjectivity::allow_weak_subjectivity(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-015 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-015 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}

#[test]
fn aml_016_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-016-vectors.json"),
    )
    .expect("read aml-016-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-016-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    assert_eq!(vs.len(), 30);
    let b3 = ac_kernel::adaptive_horizon::adaptive_horizon_policy_from_preset(&preset("B3").unwrap());
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::adaptive_horizon::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::adaptive_horizon::allow_adaptive_horizon(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow != exp_allow || d.code != exp_code {
            fails.push(format!("{id}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-016 B3 differential parity: {}/30", 30 - fails.len());
    assert!(fails.is_empty(), "AML-016 B3 mismatches:\n{}", fails.join("\n"));
}

#[test]
fn aml_016_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-016-vectors.json"),
    )
    .expect("read aml-016-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-016-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::adaptive_horizon::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::adaptive_horizon::adaptive_horizon_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::adaptive_horizon::allow_adaptive_horizon(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-016 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-016 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}


#[test]
fn aml_017_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-017-vectors.json"),
    )
    .expect("read aml-017-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-017-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let b3 = ac_kernel::checkpoint_advance::checkpoint_advance_policy_from_preset(&preset("B3").unwrap());
    let mut matched = 0usize;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::checkpoint_advance::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::checkpoint_advance::allow_checkpoint_advance(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow == exp_allow && d.code == exp_code {
            matched += 1;
        } else {
            fails.push(format!("{id}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-017 B3 conformance parity: {matched}/30");
    assert!(fails.is_empty(), "AML-017 B3 mismatches:\n{}", fails.join("\n"));
    assert_eq!(matched, 30);
}

#[test]
fn aml_017_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-017-vectors.json"),
    )
    .expect("read aml-017-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-017-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::checkpoint_advance::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::checkpoint_advance::checkpoint_advance_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::checkpoint_advance::allow_checkpoint_advance(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-017 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-017 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}


#[test]
fn aml_018_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-018-vectors.json"),
    )
    .expect("read aml-018-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-018-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let b3 = ac_kernel::multi_shard_compaction::multi_shard_compaction_policy_from_preset(&preset("B3").unwrap());
    let mut matched = 0usize;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::multi_shard_compaction::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::multi_shard_compaction::allow_multi_shard_compaction(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow == exp_allow && d.code == exp_code {
            matched += 1;
        } else {
            fails.push(format!("{id}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-018 B3 conformance parity: {matched}/30");
    assert!(fails.is_empty(), "AML-018 B3 mismatches:\n{}", fails.join("\n"));
    assert_eq!(matched, 30);
}

#[test]
fn aml_018_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-018-vectors.json"),
    )
    .expect("read aml-018-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-018-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::multi_shard_compaction::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::multi_shard_compaction::multi_shard_compaction_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::multi_shard_compaction::allow_multi_shard_compaction(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-018 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-018 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}


#[test]
fn aml_019_canonical_b3_parity_30_of_30() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-019-vectors.json"),
    )
    .expect("read aml-019-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-019-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let b3 = ac_kernel::transitive_shard_bridge::transitive_bridge_policy_from_preset(&preset("B3").unwrap());
    let mut matched = 0usize;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::transitive_shard_bridge::request_from_json(v.get("input").unwrap());
        let d = ac_kernel::transitive_shard_bridge::allow_transitive_shard_bridge(&req, &b3);
        let exp = v.get("expected").unwrap().get("B3").unwrap();
        let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
        let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
        if d.allow == exp_allow && d.code == exp_code {
            matched += 1;
        } else {
            fails.push(format!("{id}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
        }
    }
    println!("AML-019 B3 conformance parity: {matched}/30");
    assert!(fails.is_empty(), "AML-019 B3 mismatches:\n{}", fails.join("\n"));
    assert_eq!(matched, 30);
}

#[test]
fn aml_019_all_preset_parity_210_of_210() {
    let raw = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../conformance/vectors/aml-019-vectors.json"),
    )
    .expect("read aml-019-vectors.json");
    let doc = json::parse(&raw).expect("parse aml-019-vectors.json");
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).expect("vectors array");
    let presets = ["B2", "B3", "A1", "A2", "A3", "A4", "A5"];
    let mut total = 0;
    let mut fails = Vec::new();
    for v in vs {
        let id = v.get("id").and_then(|x| x.as_str()).unwrap();
        let req = ac_kernel::transitive_shard_bridge::request_from_json(v.get("input").unwrap());
        for p in presets {
            let cp = ac_kernel::transitive_shard_bridge::transitive_bridge_policy_from_preset(&preset(p).unwrap());
            let d = ac_kernel::transitive_shard_bridge::allow_transitive_shard_bridge(&req, &cp);
            let exp = v.get("expected").unwrap().get(p).unwrap();
            let exp_allow = exp.get("allow").and_then(|x| x.as_bool()).unwrap();
            let exp_code = exp.get("code").and_then(|x| x.as_str()).unwrap();
            total += 1;
            if d.allow != exp_allow || d.code != exp_code {
                fails.push(format!("{id}/{p}: got ({}, {}) expected ({exp_allow}, {exp_code})", d.allow, d.code));
            }
        }
    }
    println!("AML-019 all-preset differential parity: {}/210", total - fails.len());
    assert!(fails.is_empty(), "AML-019 preset mismatches:\n{}", fails.join("\n"));
    assert_eq!(total, 210);
}
