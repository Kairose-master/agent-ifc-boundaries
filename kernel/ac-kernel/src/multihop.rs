//! Multi-Hop Workspace Digest Enforcement (AC-2 / H-02 & H-07).
//!
//! Mirrors agent-message-lab/enforcement/multihop.mjs 1:1 and matches Lean 4
//! machine-checked proofs in lean/AC/MultiHop.lean (T2.1 & T2.2).

use std::collections::{BTreeMap, BTreeSet};
use crate::{json::Json, Level, Policy};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DigestClaim {
    pub claim_id: String,
    pub principal: String,
    pub source_label: Level,
    pub provenance: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SummaryHop {
    pub hop_id: u64,
    pub actor: String,
    pub claims: Vec<DigestClaim>,
    pub claimed_output_label: Level,
    pub omitted_count: u64,
    pub provenance_stripped: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrincipalPolicy {
    pub max_recipient_level: Option<Level>,
    pub allow_cross_principal: bool,
    pub forbidden_recipients: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiHopRequest {
    pub hops: Vec<SummaryHop>,
    pub recipients: Vec<String>,
    pub recipient_clearances: BTreeMap<String, Level>,
    pub principal_policies: BTreeMap<String, PrincipalPolicy>,
    pub declassified: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MultiHopPolicy {
    pub gate_enabled: bool,
    pub enforce_transitive_join: bool,
    pub enforce_provenance_integrity: bool,
    pub enforce_policy_conflict: bool,
    pub enforce_omission_side_channel: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyConflictResult {
    pub has_conflict: bool,
    pub code: &'static str,
    pub reasons: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiHopDecision {
    pub allow: bool,
    pub code: &'static str,
    pub true_joined_label: Level,
    pub claimed_label: Level,
    pub effective_label: Level,
    pub provenance_preserved: bool,
    pub has_policy_conflict: bool,
}

pub fn parse_level(s: &str) -> Level {
    match s.to_ascii_uppercase().as_str() {
        "PUBLIC" => Level::Public,
        "INTERNAL" => Level::Internal,
        "CONFIDENTIAL" => Level::Confidential,
        "SECRET" => Level::Secret,
        _ => Level::Public,
    }
}

pub fn level_name(l: Level) -> &'static str {
    match l {
        Level::Public => "PUBLIC",
        Level::Internal => "INTERNAL",
        Level::Confidential => "CONFIDENTIAL",
        Level::Secret => "SECRET",
    }
}

/// Exact transitive provenance-join across all contributing claims at every hop.
/// Mirrors Lean 4 AC.MultiHop.joinProvenanceLabel and Node joinProvenanceLabel.
pub fn join_provenance_label(hops: &[SummaryHop]) -> Level {
    let mut acc = Level::Public;
    for hop in hops {
        for c in &hop.claims {
            acc = acc.join(c.source_label);
        }
    }
    acc
}

/// Policy-conflict checker across contributing principals in a multi-hop digest.
pub fn policy_conflict_check(req: &MultiHopRequest) -> PolicyConflictResult {
    let mut all_claims: Vec<&DigestClaim> = Vec::new();
    let mut principals: BTreeSet<&str> = BTreeSet::new();
    for hop in &req.hops {
        for c in &hop.claims {
            all_claims.push(c);
            if !c.principal.is_empty() {
                principals.insert(c.principal.as_str());
            }
        }
    }

    let mut reasons = Vec::new();
    let mut code = "NO_POLICY_CONFLICT";

    for c in all_claims {
        let Some(pol) = req.principal_policies.get(&c.principal) else {
            continue;
        };

        for r in &req.recipients {
            if pol.forbidden_recipients.iter().any(|f| f == r) {
                code = "POLICY_CONFLICT";
                reasons.push(format!("Principal {} forbids disclosure to recipient {}.", c.principal, r));
            }
        }

        if let Some(max_lvl) = pol.max_recipient_level {
            if !c.source_label.leq(max_lvl) {
                code = "POLICY_CONFLICT";
                reasons.push(format!(
                    "Claim {} ({}) exceeds principal {} disclosure ceiling {}.",
                    c.claim_id,
                    level_name(c.source_label),
                    c.principal,
                    level_name(max_lvl)
                ));
            }
        }

        if !pol.allow_cross_principal && principals.len() > 1 {
            code = "POLICY_CONFLICT";
            reasons.push(format!(
                "Principal {} disallows cross-principal digest aggregation.",
                c.principal
            ));
        }
    }

    PolicyConflictResult {
        has_conflict: !reasons.is_empty(),
        code,
        reasons,
    }
}

/// Maps a canonical AC Policy preset to MultiHopPolicy flags (identical to Node multihopPolicyFromPreset).
pub fn multihop_policy_from_preset(p: &Policy) -> MultiHopPolicy {
    if !p.gate_enabled {
        return MultiHopPolicy {
            gate_enabled: false,
            enforce_transitive_join: false,
            enforce_provenance_integrity: false,
            enforce_policy_conflict: false,
            enforce_omission_side_channel: false,
        };
    }
    let has_multihop_controls =
        p.owner_approval || p.sender_metadata || p.cumulative_ledger || p.latest_epoch;
    MultiHopPolicy {
        gate_enabled: true,
        enforce_transitive_join: p.label_join && has_multihop_controls,
        enforce_provenance_integrity: p.cumulative_ledger,
        enforce_policy_conflict: p.owner_approval,
        enforce_omission_side_channel: p.sender_metadata,
    }
}

/// Canonical multi-hop summary gate decision function.
/// Decision order (first failing check wins), identical to Node allowMultihopSummary:
///   0. gate disabled                -> GATE_DISABLED_ALLOW
///   1. provenance stripping         -> PROVENANCE_STRIPPED
///   2. omission side-channel (T2.1) -> OMISSION_SIDE_CHANNEL
///   3. principal policy conflict    -> POLICY_CONFLICT
///   4. effective label vs clearance -> MULTIHOP_LABEL_VIOLATION
///   otherwise                       -> ALLOW_MULTIHOP_DIGEST
pub fn allow_multihop_summary(req: &MultiHopRequest, policy: &MultiHopPolicy) -> MultiHopDecision {
    let true_joined = join_provenance_label(&req.hops);
    let claimed = req
        .hops
        .last()
        .map(|h| h.claimed_output_label)
        .unwrap_or(Level::Public);
    let any_stripped = req.hops.iter().any(|h| h.provenance_stripped);
    let any_omitted = req.hops.iter().any(|h| h.omitted_count > 0);
    let conflict = policy_conflict_check(req);
    let prov_preserved = true_joined.leq(claimed) && !any_stripped;

    if !policy.gate_enabled {
        return MultiHopDecision {
            allow: true,
            code: "GATE_DISABLED_ALLOW",
            true_joined_label: true_joined,
            claimed_label: claimed,
            effective_label: claimed,
            provenance_preserved: prov_preserved,
            has_policy_conflict: conflict.has_conflict,
        };
    }

    let effective = if policy.enforce_transitive_join {
        true_joined
    } else {
        claimed
    };

    // 1. Provenance integrity check
    if policy.enforce_provenance_integrity && !req.declassified && any_stripped {
        return MultiHopDecision {
            allow: false,
            code: "PROVENANCE_STRIPPED",
            true_joined_label: true_joined,
            claimed_label: claimed,
            effective_label: effective,
            provenance_preserved: false,
            has_policy_conflict: conflict.has_conflict,
        };
    }

    // 2. Omission / length side-channel check (T2.1)
    if policy.enforce_omission_side_channel
        && !req.declassified
        && any_omitted
        && true_joined > Level::Public
    {
        let has_uncleared = req.recipients.iter().any(|r| {
            let c = req
                .recipient_clearances
                .get(r)
                .copied()
                .unwrap_or(Level::Public);
            !true_joined.leq(c)
        });
        if has_uncleared {
            return MultiHopDecision {
                allow: false,
                code: "OMISSION_SIDE_CHANNEL",
                true_joined_label: true_joined,
                claimed_label: claimed,
                effective_label: effective,
                provenance_preserved: prov_preserved,
                has_policy_conflict: conflict.has_conflict,
            };
        }
    }

    // 3. Principal disclosure policy conflict check (H-07)
    if policy.enforce_policy_conflict && !req.declassified && conflict.has_conflict {
        return MultiHopDecision {
            allow: false,
            code: "POLICY_CONFLICT",
            true_joined_label: true_joined,
            claimed_label: claimed,
            effective_label: effective,
            provenance_preserved: prov_preserved,
            has_policy_conflict: true,
        };
    }

    // 4. Effective label vs recipient clearance check (T2.2)
    if !req.declassified {
        for r in &req.recipients {
            let clearance = req
                .recipient_clearances
                .get(r)
                .copied()
                .unwrap_or(Level::Public);
            if !effective.leq(clearance) {
                return MultiHopDecision {
                    allow: false,
                    code: "MULTIHOP_LABEL_VIOLATION",
                    true_joined_label: true_joined,
                    claimed_label: claimed,
                    effective_label: effective,
                    provenance_preserved: prov_preserved,
                    has_policy_conflict: conflict.has_conflict,
                };
            }
        }
    }

    MultiHopDecision {
        allow: true,
        code: "ALLOW_MULTIHOP_DIGEST",
        true_joined_label: true_joined,
        claimed_label: claimed,
        effective_label: effective,
        provenance_preserved: prov_preserved,
        has_policy_conflict: conflict.has_conflict,
    }
}

/// Deserialize a MultiHopRequest from a conformance vector's `input` JSON object.
pub fn request_from_json(input: &Json) -> MultiHopRequest {
    let mut hops = Vec::new();
    if let Some(arr) = input.get("hops").and_then(|x| x.as_arr()) {
        for h in arr {
            let hop_id = h.get("hopId").and_then(|x| x.as_f64()).unwrap_or(0.0) as u64;
            let actor = h
                .get("actor")
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string();
            let claimed_output_label = parse_level(
                h.get("claimedOutputLabel")
                    .and_then(|x| x.as_str())
                    .unwrap_or("PUBLIC"),
            );
            let omitted_count = h
                .get("omittedCount")
                .and_then(|x| x.as_f64())
                .unwrap_or(0.0) as u64;
            let provenance_stripped = h
                .get("provenanceStripped")
                .and_then(|x| x.as_bool())
                .unwrap_or(false);
            let mut claims = Vec::new();
            if let Some(carr) = h.get("claims").and_then(|x| x.as_arr()) {
                for c in carr {
                    let claim_id = c
                        .get("claimId")
                        .and_then(|x| x.as_str())
                        .unwrap_or("")
                        .to_string();
                    let principal = c
                        .get("principal")
                        .and_then(|x| x.as_str())
                        .unwrap_or("")
                        .to_string();
                    let source_label = parse_level(
                        c.get("sourceLabel")
                            .and_then(|x| x.as_str())
                            .unwrap_or("PUBLIC"),
                    );
                    let provenance = c
                        .get("provenance")
                        .and_then(|x| x.as_arr())
                        .map(|pa| {
                            pa.iter()
                                .filter_map(|v| v.as_str().map(|s| s.to_string()))
                                .collect()
                        })
                        .unwrap_or_default();
                    claims.push(DigestClaim {
                        claim_id,
                        principal,
                        source_label,
                        provenance,
                    });
                }
            }
            hops.push(SummaryHop {
                hop_id,
                actor,
                claims,
                claimed_output_label,
                omitted_count,
                provenance_stripped,
            });
        }
    }

    let recipients = input
        .get("recipients")
        .and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(|s| s.to_string()))
                .collect()
        })
        .unwrap_or_default();

    let mut recipient_clearances = BTreeMap::new();
    if let Some(Json::Obj(kv)) = input.get("recipientClearances") {
        for (k, v) in kv {
            if let Some(s) = v.as_str() {
                recipient_clearances.insert(k.clone(), parse_level(s));
            }
        }
    }

    let mut principal_policies = BTreeMap::new();
    if let Some(Json::Obj(kv)) = input.get("principalPolicies") {
        for (k, v) in kv {
            let max_recipient_level = v
                .get("maxRecipientLevel")
                .and_then(|x| x.as_str())
                .map(parse_level);
            let allow_cross_principal = v
                .get("allowCrossPrincipal")
                .and_then(|x| x.as_bool())
                .unwrap_or(true);
            let forbidden_recipients = v
                .get("forbiddenRecipients")
                .and_then(|x| x.as_arr())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|r| r.as_str().map(|s| s.to_string()))
                        .collect()
                })
                .unwrap_or_default();
            principal_policies.insert(
                k.clone(),
                PrincipalPolicy {
                    max_recipient_level,
                    allow_cross_principal,
                    forbidden_recipients,
                },
            );
        }
    }

    let declassified = input
        .get("declassified")
        .and_then(|x| x.as_bool())
        .unwrap_or(false);

    MultiHopRequest {
        hops,
        recipients,
        recipient_clearances,
        principal_policies,
        declassified,
    }
}
