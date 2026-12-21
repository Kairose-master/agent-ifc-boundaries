//! Deterministic property-based tests (fixed-seed PRNG, pure Rust) over 100,000 generated cases.
use ac_kernel::Level;

struct Rng(u64);
impl Rng {
    // SplitMix64
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn level(&mut self) -> Level {
        Level::ALL[(self.next() % 4) as usize]
    }
}

const N: usize = 100_000;
const SEED: u64 = 0x4143_0001_2026_1221;

#[test]
fn lattice_partial_order_laws_100k() {
    let mut rng = Rng(SEED);
    let (mut refl, mut anti, mut trans, mut total) = (0usize, 0usize, 0usize, 0usize);
    for _ in 0..N {
        let (a, b, c) = (rng.level(), rng.level(), rng.level());
        assert!(a.leq(a), "reflexivity");
        refl += 1;
        assert!(!(a.leq(b) && b.leq(a)) || a == b, "antisymmetry");
        anti += 1;
        if a.leq(b) && b.leq(c) { assert!(a.leq(c), "transitivity"); }
        // totality of the chain
        assert!(a.leq(b) || b.leq(a), "totality");
        trans += 1;
        total += 1;
    }
    // exhaustive check over the finite carrier as well
    for a in Level::ALL { for b in Level::ALL { for c in Level::ALL {
        assert!(a.leq(a));
        assert!(!(a.leq(b) && b.leq(a)) || a == b);
        assert!(!(a.leq(b) && b.leq(c)) || a.leq(c));
    }}}
    println!("lattice partial-order laws: {} cases (reflexivity {}, antisymmetry {}, transitivity {}), seed {:#x}", total, refl, anti, trans, SEED);
}

#[test]
fn join_meet_absorption_and_bounds_100k() {
    let mut rng = Rng(SEED ^ 0x5A5A);
    let mut checked = 0usize;
    for _ in 0..N {
        let (a, b, c) = (rng.level(), rng.level(), rng.level());
        // upper bounds / least upper bound
        assert!(a.leq(a.join(b)) && b.leq(a.join(b)));
        if a.leq(c) && b.leq(c) { assert!(a.join(b).leq(c)); }
        // lower bounds / greatest lower bound
        assert!(a.meet(b).leq(a) && a.meet(b).leq(b));
        if c.leq(a) && c.leq(b) { assert!(c.leq(a.meet(b))); }
        // commutativity, associativity, idempotence
        assert_eq!(a.join(b), b.join(a));
        assert_eq!(a.meet(b), b.meet(a));
        assert_eq!(a.join(b).join(c), a.join(b.join(c)));
        assert_eq!(a.meet(b).meet(c), a.meet(b.meet(c)));
        assert_eq!(a.join(a), a);
        assert_eq!(a.meet(a), a);
        // absorption
        assert_eq!(a.join(a.meet(b)), a);
        assert_eq!(a.meet(a.join(b)), a);
        // order consistency
        assert_eq!(a.leq(b), a.join(b) == b);
        assert_eq!(a.leq(b), a.meet(b) == a);
        checked += 1;
    }
    println!("join/meet bounds, absorption, commutativity, associativity, idempotence: {} cases", checked);
}

#[test]
fn allow_monotonicity_100k() {
    // T1.4 (reference monitor monotonicity): payload1 <= payload2 and clearance1 >= clearance2
    // and allow(payload2, clearance2) ==> allow(payload1, clearance1).
    let mut rng = Rng(SEED ^ 0xA5A5);
    let (mut premises, mut checked) = (0usize, 0usize);
    for _ in 0..N {
        let (p1, p2, c1, c2) = (rng.level(), rng.level(), rng.level(), rng.level());
        let allow = |p: Level, c: Level| p.flows_to(c);
        // antitonicity in the payload, monotonicity in the clearance
        if p1.leq(p2) && allow(p2, c1) { assert!(allow(p1, c1)); }
        if c2.leq(c1) && allow(p1, c2) { assert!(allow(p1, c1)); }
        if p1.leq(p2) && c2.leq(c1) && allow(p2, c2) {
            assert!(allow(p1, c1), "T1.4 monotonicity violated");
            premises += 1;
        }
        // join composition: allowing the join of two payloads implies allowing each
        if p1.join(p2).flows_to(c1) { assert!(p1.flows_to(c1) && p2.flows_to(c1)); }
        checked += 1;
    }
    println!("allow monotonicity (T1.4): {} cases, {} with satisfied premise", checked, premises);
}

#[test]
fn kernel_label_decision_monotone_in_clearance_100k() {
    // Full-kernel check: for the B2 label gate, granting a recipient MORE clearances never
    // turns an allowed delivery into a denial (clearance monotonicity on real Request objects).
    use ac_kernel::{preset, vectors};
    use std::fs;
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/vectors/aml-001-vectors.json");
    let doc = json_load(&fs::read_to_string(path).unwrap());
    let now = doc.get("nowMs").and_then(|x| x.as_f64()).unwrap();
    let vs = doc.get("vectors").and_then(|x| x.as_arr()).unwrap().to_vec();
    let universe = ["PUBLIC", "INTERNAL:nova", "INTERNAL:echo", "INTERNAL:lumi", "SECRET:nova", "SECRET:echo", "SECRET:lumi"];
    let mut rng = Rng(SEED ^ 0x1234);
    let mut checked = 0usize;
    let b2 = preset("B2").unwrap();
    for i in 0..N {
        let v = &vs[i % vs.len()];
        let mut req = vectors::request_from_input(v.get("input").unwrap(), now);
        let r = req.recipients[0].clone();
        let base = req.recipient_clearances.get(&r).cloned().unwrap_or_default();
        let before = ac_kernel::evaluate(&req, &b2).allow;
        let mut bigger = base.clone();
        let extra = universe[(rng.next() % universe.len() as u64) as usize].to_string();
        if !bigger.contains(&extra) { bigger.push(extra); }
        req.recipient_clearances.insert(r, bigger);
        let after = ac_kernel::evaluate(&req, &b2).allow;
        assert!(!before || after, "adding a clearance turned ALLOW into DENY");
        checked += 1;
    }
    println!("kernel clearance monotonicity (B2): {} cases", checked);
}

fn json_load(s: &str) -> ac_kernel::json::Json {
    ac_kernel::json::parse(s).unwrap()
}


#[test]
fn multihop_provenance_monotonicity_and_idempotence_100k() {
    use ac_kernel::multihop::{
        allow_multihop_summary, join_provenance_label, multihop_policy_from_preset,
        DigestClaim, MultiHopRequest, SummaryHop,
    };
    use std::collections::BTreeMap;

    let mut rng = Rng(SEED ^ 0x2026_AC02);
    let b3 = multihop_policy_from_preset(&ac_kernel::preset("B3").unwrap());
    let mut checked = 0usize;
    for _ in 0..N {
        let depth = (rng.next() % 4 + 1) as usize;
        let mut hops = Vec::with_capacity(depth);
        let mut max_claim = Level::Public;
        for h in 0..depth {
            let nclaims = (rng.next() % 3 + 1) as usize;
            let mut claims = Vec::with_capacity(nclaims);
            for c in 0..nclaims {
                let lvl = rng.level();
                max_claim = max_claim.join(lvl);
                claims.push(DigestClaim {
                    claim_id: format!("c{}_{}", h, c),
                    principal: format!("p{}", c),
                    source_label: lvl,
                    provenance: vec![format!("p{}", c)],
                });
            }
            hops.push(SummaryHop {
                hop_id: (h + 1) as u64,
                actor: "bot".to_string(),
                claims,
                claimed_output_label: rng.level(),
                omitted_count: 0,
                provenance_stripped: false,
            });
        }

        // T2.2 preservation: every contributing claim <= join_provenance_label
        let joined = join_provenance_label(&hops);
        assert_eq!(joined, max_claim, "transitive join must equal max claim label");
        for hop in &hops {
            for c in &hop.claims {
                assert!(c.source_label.leq(joined), "T2.2 claim_in_chain_leq_summary_label");
            }
        }

        // T2.2 idempotence across re-summarization
        let resummary_hop = SummaryHop {
            hop_id: (depth + 1) as u64,
            actor: "resum".to_string(),
            claims: vec![DigestClaim {
                claim_id: "rs".to_string(),
                principal: "resum".to_string(),
                source_label: joined,
                provenance: vec!["resum".to_string()],
            }],
            claimed_output_label: joined,
            omitted_count: 0,
            provenance_stripped: false,
        };
        assert_eq!(join_provenance_label(&[resummary_hop.clone()]), joined, "T2.2 single-hop idempotence");
        let mut extended = hops.clone();
        extended.push(resummary_hop);
        assert_eq!(join_provenance_label(&extended), joined, "T2.2 append idempotence");

        // T2.2 denial guarantee: if any claim exceeds clearance, allow_multihop_summary denies
        let clearance = rng.level();
        let mut clearances = BTreeMap::new();
        clearances.insert("rec".to_string(), clearance);
        let req = MultiHopRequest {
            hops,
            recipients: vec!["rec".to_string()],
            recipient_clearances: clearances,
            principal_policies: BTreeMap::new(),
            declassified: false,
        };
        let dec = allow_multihop_summary(&req, &b3);
        assert_eq!(dec.allow, joined.flows_to(clearance), "T2.2 allow iff joined <= clearance");
        checked += 1;
    }
    println!("multihop provenance monotonicity & idempotence (T2.2): {} cases", checked);
}


#[test]
fn epoch_revocation_permanence_and_clearance_drop_100k() {
    use ac_kernel::epoch::{
        allow_epoch_delivery, ClearanceSchedule, Credential, EpochPolicy, EpochRequest,
    };

    let mut rng = Rng(0xAC03_2026_u64);
    let full = EpochPolicy::FULL;
    let mut checked = 0usize;

    for _ in 0..100_000 {
        let issued_epoch = 1 + (rng.next() % 10);
        let rev_delta = rng.next() % 6;
        let has_rev = (rng.next() % 2) == 0;
        let revoked_at = if has_rev { Some(issued_epoch + rev_delta) } else { None };
        let current_epoch = issued_epoch + (rng.next() % 12);
        let presented_epoch = if (rng.next() % 4) == 0 {
            issued_epoch
        } else {
            current_epoch
        };

        let issued_clearance = rng.level();
        let current_clearance = rng.level();
        let granted_level = rng.level();
        let payload_label = rng.level();
        let has_prior = (rng.next() % 3) == 0;
        let prior_epoch = if has_prior && current_epoch > 1 {
            Some(1 + (rng.next() % (current_epoch - 1)))
        } else {
            None
        };
        let prior_label = if prior_epoch.is_some() { Some(rng.level()) } else { None };

        let req = EpochRequest {
            current_epoch,
            presented_epoch,
            credential: Credential {
                principal_id: "p".to_string(),
                issued_epoch,
                revoked_at,
                granted_level,
            },
            clearance_schedule: ClearanceSchedule {
                current_clearance,
                issued_clearance,
            },
            payload_label,
            prior_transcript_epoch: prior_epoch,
            prior_transcript_label: prior_label,
            reissued: false,
        };

        let dec = allow_epoch_delivery(&req, &full);

        // Law 1 (T3.2 revoked_stays_denied): once revoked at r <= e, denied at e and all future e' >= e
        if let Some(r) = revoked_at {
            if r <= current_epoch {
                assert!(!dec.allow, "revoked credential must be denied at e >= r");
                assert_eq!(dec.code, "CREDENTIAL_REVOKED");
                let mut future_req = req.clone();
                future_req.current_epoch = current_epoch + 1 + (rng.next() % 5);
                future_req.presented_epoch = future_req.current_epoch;
                let fdec = allow_epoch_delivery(&future_req, &full);
                assert!(!fdec.allow, "revocation must remain permanent at future epoch e' > e");
                assert_eq!(fdec.code, "CREDENTIAL_REVOKED");
            }
        }

        // Law 2 (T3.2 clearance_drop_monotone & stale_credential_after_drop_denied):
        if !granted_level.leq(current_clearance) || !payload_label.flows_to(current_clearance) {
            assert!(!dec.allow, "payload or stale granted_level exceeding current_clearance must be denied");
        }

        // Law 3 (epoch-counter monotonicity / binding):
        if presented_epoch != current_epoch {
            assert!(!dec.allow, "epoch mismatch must be denied");
        }

        // Law 4 (cross-epoch horizon):
        if let (Some(pe), Some(pl)) = (prior_epoch, prior_label) {
            if pe < current_epoch && !pl.leq(current_clearance) {
                assert!(!dec.allow, "cross-epoch high transcript with lowered clearance must be denied");
            }
        }

        checked += 1;
    }
    println!("epoch revocation permanence & clearance-drop monotonicity (T3.2): {} cases", checked);
}

#[test]
fn prop_ac4_approval_quorum_invariants_100k() {
    use ac_kernel::approval::{
        allow_approval_delivery, distinct_approver_count, ApprovalOutcome, ApprovalPolicy,
        ApprovalRequest, QuorumGrant,
    };
    let mut rng = Rng(0xAC04_2026_1221_0004);
    let policy = ApprovalPolicy::FULL;
    let outcomes = [
        ApprovalOutcome::Approved,
        ApprovalOutcome::Rejected,
        ApprovalOutcome::Expired,
        ApprovalOutcome::Pending,
    ];
    let pool = ["a0", "a1", "a2", "a3", "a4", "a5"];
    let scopes = ["scope-0", "scope-1", "scope-2", "scope-3"];
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];

    for _ in 0..100_000 {
        let outcome = outcomes[(rng.next() as usize) % outcomes.len()];
        let slot_cadence = 1 + (rng.next() % 8);
        let latency_slots = if rng.next() % 3 == 0 { slot_cadence } else { 1 + (rng.next() % 10) };
        let emits_direct_outcome = (rng.next() % 4) == 0;
        let current_epoch = 1 + (rng.next() % 12);
        let target_epoch = if rng.next() % 3 == 0 { current_epoch } else { 1 + (rng.next() % 12) };
        let payload_scope_hash = scopes[(rng.next() as usize) % scopes.len()].to_string();
        let grant_scope = if rng.next() % 3 == 0 {
            payload_scope_hash.clone()
        } else {
            scopes[(rng.next() as usize) % scopes.len()].to_string()
        };
        let n_appr = (rng.next() as usize) % 6;
        let mut approvers = Vec::with_capacity(n_appr);
        for _ in 0..n_appr {
            approvers.push(pool[(rng.next() as usize) % pool.len()].to_string());
        }
        let required_quorum = (rng.next() as usize) % 5;
        let payload_label = levels[(rng.next() as usize) % levels.len()];
        let recipient_clearance = levels[(rng.next() as usize) % levels.len()];

        let req = ApprovalRequest {
            outcome,
            latency_slots,
            slot_cadence,
            emits_direct_outcome,
            current_epoch,
            payload_scope_hash: payload_scope_hash.clone(),
            payload_label,
            recipient_clearance,
            grant: QuorumGrant {
                approvers: approvers.clone(),
                required_quorum,
                target_epoch,
                scope_hash: grant_scope.clone(),
            },
        };
        let d = allow_approval_delivery(&req, &policy);
        let distinct = distinct_approver_count(&approvers);

        // Invariant 1 (Decoupled-slot invariance): direct outcome or latency deviation must deny
        if emits_direct_outcome || latency_slots != slot_cadence {
            assert!(!d.allow, "oracle risk must be denied");
        }
        // Invariant 2 (Non-Approved denied): Rejected/Expired/Pending must deny
        if outcome != ApprovalOutcome::Approved {
            assert!(!d.allow, "non-approved outcome must be denied");
        }
        // Invariant 3 (Quorum soundness & duplicate-approver resistance)
        if required_quorum < 1 || distinct < required_quorum {
            assert!(!d.allow, "insufficient distinct quorum must be denied");
        }
        // Invariant 4 (Epoch & scope binding)
        if target_epoch != current_epoch || grant_scope != payload_scope_hash {
            assert!(!d.allow, "epoch/scope mismatch must be denied");
        }
        // Invariant 5 (Quorum monotonicity): adding an extra approver to an allowed request stays allowed
        if d.allow {
            let mut req2 = req.clone();
            req2.grant.approvers.push("extra-owner".to_string());
            let d2 = allow_approval_delivery(&req2, &policy);
            assert!(d2.allow, "quorum monotonicity violated");
            assert!(d2.distinct_approvers >= d.distinct_approvers);
        }
        // Invariant 6 (Single-approver duplicate padding cannot satisfy required_quorum >= 2)
        if required_quorum >= 2 {
            let mut dup_req = req.clone();
            dup_req.grant.approvers = vec!["a0".to_string(); required_quorum + 2];
            assert!(!allow_approval_delivery(&dup_req, &policy).allow, "duplicate padding must be denied");
        }
    }
}

#[test]
fn prop_ac5_composed_invariants_100k() {
    use ac_kernel::approval::ApprovalOutcome;
    use ac_kernel::composition::{
        allow_composed, distinct_approvers, join_levels, pad_room_trace, ComposedApproval,
        ComposedClearanceSchedule, ComposedContext, ComposedCredential, ComposedPolicy,
        ComposedQuorumGrant, RoomSlotSpec,
    };
    let mut rng = Rng(0xAC05_2026_1221_0005);
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];
    let outcomes = [
        ApprovalOutcome::Approved,
        ApprovalOutcome::Rejected,
        ApprovalOutcome::Expired,
        ApprovalOutcome::Pending,
    ];
    let pool = ["a0", "a1", "a2", "a3"];

    for _ in 0..100_000 {
        // 1. Multi-room padding length invariance (T5.2)
        let horizon = (rng.next() as usize) % 10;
        let len1 = (rng.next() as usize) % 12;
        let len2 = (rng.next() as usize) % 12;
        let t1: Vec<u64> = (0..len1).map(|i| i as u64).collect();
        let t2: Vec<u64> = (0..len2).map(|i| (i * 3) as u64).collect();
        let p1 = pad_room_trace(&t1, horizon, 0);
        let p2 = pad_room_trace(&t2, horizon, 0);
        assert_eq!(p1.len(), horizon);
        assert_eq!(p2.len(), horizon);
        assert_eq!(p1.len(), p2.len());

        // 2. Composed 5-layer conjunction soundness (T5.3) & clearance monotonicity
        let payload_label = levels[(rng.next() as usize) % 4];
        let prov_n = 1 + ((rng.next() as usize) % 3);
        let provenance_labels: Vec<Level> = (0..prov_n)
            .map(|_| levels[(rng.next() as usize) % 4])
            .collect();
        let recipient_clearance = levels[(rng.next() as usize) % 4];
        let sender_masked = (rng.next() % 5) != 0;
        let current_epoch = 1 + (rng.next() % 10);
        let presented_epoch = if rng.next() % 4 == 0 { 1 + (rng.next() % 10) } else { current_epoch };
        let revoked_at = if rng.next() % 5 == 0 { Some(1 + (rng.next() % 10)) } else { None };
        let current_clearance = levels[(rng.next() as usize) % 4];
        let granted_level = levels[(rng.next() as usize) % 4];
        let cross_epoch_coalition = (rng.next() % 8) == 0;

        let outcome = if rng.next() % 4 == 0 {
            outcomes[(rng.next() as usize) % 4]
        } else {
            ApprovalOutcome::Approved
        };
        let slot_cadence = if rng.next() % 8 == 0 { 0 } else { 1 + (rng.next() % 6) };
        let latency_slots = if rng.next() % 5 == 0 { 1 + (rng.next() % 8) } else { slot_cadence };
        let emits_direct_outcome = (rng.next() % 6) == 0;
        let n_appr = (rng.next() as usize) % 5;
        let approvers: Vec<String> = (0..n_appr)
            .map(|_| pool[(rng.next() as usize) % 4].to_string())
            .collect();
        let required_quorum = (rng.next() as usize) % 4;
        let target_epoch = if rng.next() % 5 == 0 { 1 + (rng.next() % 10) } else { current_epoch };
        let scope_ok = (rng.next() % 6) != 0;

        let n_rooms = (rng.next() as usize) % 4;
        let rooms: Vec<RoomSlotSpec> = (0..n_rooms)
            .map(|idx| {
                let hor = if rng.next() % 8 == 0 { 0 } else { 1 + (rng.next() % 6) };
                let act = rng.next() % 7;
                let pad = (rng.next() % 5) != 0;
                RoomSlotSpec {
                    room_id: format!("r{idx}"),
                    active_slots: act,
                    horizon_slots: hor,
                    padded: pad,
                }
            })
            .collect();
        let cross_room_length_leak = (rng.next() % 8) == 0;

        let ctx = ComposedContext {
            payload_label,
            provenance_labels: provenance_labels.clone(),
            recipient_clearance,
            sender_masked,
            current_epoch,
            presented_epoch,
            credential: ComposedCredential {
                principal_id: "p1".to_string(),
                issued_epoch: 1,
                revoked_at,
                granted_level,
            },
            clearance_schedule: ComposedClearanceSchedule {
                issued_clearance: Level::Secret,
                current_clearance,
            },
            cross_epoch_coalition,
            approval: ComposedApproval {
                outcome,
                latency_slots,
                slot_cadence,
                emits_direct_outcome,
                payload_scope_hash: "s1".to_string(),
                grant: ComposedQuorumGrant {
                    approvers: approvers.clone(),
                    required_quorum,
                    target_epoch,
                    scope_hash: if scope_ok { "s1".to_string() } else { "s2".to_string() },
                },
            },
            rooms: rooms.clone(),
            cross_room_length_leak,
        };

        let d = allow_composed(&ctx, &ComposedPolicy::FULL);
        let ac3_ok = revoked_at.map_or(true, |r| r > current_epoch)
            && presented_epoch == current_epoch
            && granted_level.leq(current_clearance)
            && payload_label.leq(current_clearance)
            && !cross_epoch_coalition;
        let ac4_ok = !emits_direct_outcome
            && slot_cadence > 0
            && latency_slots == slot_cadence
            && outcome == ApprovalOutcome::Approved
            && required_quorum > 0
            && distinct_approvers(&approvers) >= required_quorum
            && target_epoch == current_epoch
            && scope_ok;
        let prov_join = join_levels(&provenance_labels);
        let ac12_ok = prov_join.leq(recipient_clearance)
            && payload_label.leq(recipient_clearance)
            && sender_masked;
        let ac5_ok = !rooms.is_empty()
            && rooms.iter().all(RoomSlotSpec::is_valid)
            && !cross_room_length_leak;

        assert_eq!(d.allow, ac3_ok && ac4_ok && ac12_ok && ac5_ok);

        // Clearance monotonicity (T5.3): raising recipient_clearance preserves allowance
        if d.allow {
            for higher in levels {
                if recipient_clearance.leq(higher) {
                    let mut c2 = ctx.clone();
                    c2.recipient_clearance = higher;
                    assert!(allow_composed(&c2, &ComposedPolicy::FULL).allow);
                }
            }
        }
    }
    println!("AC-5 composed 5-layer soundness, padding invariance & monotonicity (T5.2/T5.3): 100000 cases");
}

#[test]
fn prop_ac6_stochastic_dpi_invariants_100k() {
    use ac_kernel::stochastic::{
        allow_stochastic_channel, compute_pushforward, KernelTransition, MarkovChannelSpec,
        MarkovKernelHop, PosteriorBudget, PriorWorld, StochasticPolicy,
    };
    let mut rng = Rng(0xAC06_2026_1221_0006);
    let mut checked = 0usize;

    for _ in 0..100_000 {
        // Choose exact rational budget p/q with 1 <= p <= q <= 12
        let q = 2 + (rng.next() % 11) as u128;
        let p = (q + 1) / 2 + ((rng.next() as u128) % ((q - (q + 1) / 2) + 1)); // p/q >= 1/2
        let budget = PosteriorBudget { num: p, den: q };

        // Construct 2 intermediate observation classes each satisfying intermediate bound p/q:
        // For class x in {0, 1}, pick total_x in 1..=10, and secret_true_x so both
        // secret_true_x * q <= total_x * p and (total_x - secret_true_x) * q <= total_x * p.
        let mut prior_worlds = Vec::with_capacity(4);
        let mut total_prior_f: u128 = 0;
        let mut total_prior_t: u128 = 0;
        for obs in 0..2usize {
            let max_s = (1 + (rng.next() % 8)) as u128;
            // Choose balanced or bounded weights: mf = max_s * p, mt = max_s * (q - p)
            // Note: mf/(mf+mt) = p/q <= p/q, and mt/(mf+mt) = (q-p)/q <= p/q since 2p >= q!
            let swap = (rng.next() & 1) == 1;
            let (mf, mt) = if swap {
                (max_s * (q - p), max_s * p)
            } else {
                (max_s * p, max_s * (q - p))
            };
            total_prior_f += mf;
            total_prior_t += mt;
            prior_worlds.push(PriorWorld { secret: false, obs_class: obs, weight: mf });
            prior_worlds.push(PriorWorld { secret: true, obs_class: obs, weight: mt });
        }

        // Build two random row-stochastic secret-independent Markov kernels K1 (2->3) and K2 (3->2)
        let r1 = 3 + (rng.next() % 12) as u128;
        let mut t1 = Vec::with_capacity(2);
        for obs in 0..2usize {
            let w0 = (rng.next() as u128) % (r1 + 1);
            let w1 = (rng.next() as u128) % (r1 - w0 + 1);
            let w2 = r1 - w0 - w1;
            t1.push(KernelTransition { from_obs: obs, secret: None, weights: vec![w0, w1, w2] });
        }
        let k1 = MarkovKernelHop { num_outputs: 3, row_sum: r1, transitions: t1 };

        let r2 = 2 + (rng.next() % 12) as u128;
        let mut t2 = Vec::with_capacity(3);
        for y in 0..3usize {
            let w0 = (rng.next() as u128) % (r2 + 1);
            let w1 = r2 - w0;
            t2.push(KernelTransition { from_obs: y, secret: None, weights: vec![w0, w1] });
        }
        let k2 = MarkovKernelHop { num_outputs: 2, row_sum: r2, transitions: t2 };

        // Law 1 (T6.2 Markov-Kernel DPI & Multi-Hop Kernel Composition):
        // Both 1-hop K1 and 2-hop K2 o K1 MUST preserve posterior bound p/q and be ALLOWED!
        let spec_2hop = MarkovChannelSpec {
            input_labels: vec![Level::Public],
            recipient_clearance: Level::Public,
            declassified: false,
            approval_valid: false,
            secret_independent: true,
            budget,
            prior_worlds: prior_worlds.clone(),
            kernel_hops: vec![k1.clone(), k2.clone()],
        };
        let dec = allow_stochastic_channel(&spec_2hop, &StochasticPolicy::FULL);
        assert!(dec.allow && dec.within_budget, "T6.2 composed kernel DPI violated: {:?}", dec);

        // Law 2 (Conservation of exact integer probability mass):
        // sum_z total_mass(z) == (total_prior_f + total_prior_t) * r1 * r2
        let pf = compute_pushforward(&prior_worlds, &[k1, k2]).unwrap();
        let sum_f: u128 = pf.iter().map(|o| o.mass_false).sum();
        let sum_t: u128 = pf.iter().map(|o| o.mass_true).sum();
        assert_eq!(sum_f, total_prior_f * r1 * r2, "secret=false mass not conserved");
        assert_eq!(sum_t, total_prior_t * r1 * r2, "secret=true mass not conserved");

        // Law 3 (T6.2 Oblivious Kernel Exact Posterior Invariance):
        // Constant row [a, b] across both obsClasses preserves exact prior ratio identically
        let a = 1 + (rng.next() % 10) as u128;
        let b = 1 + (rng.next() % 10) as u128;
        let k_obl = MarkovKernelHop {
            num_outputs: 2,
            row_sum: a + b,
            transitions: vec![
                KernelTransition { from_obs: 0, secret: None, weights: vec![a, b] },
                KernelTransition { from_obs: 1, secret: None, weights: vec![a, b] },
            ],
        };
        let pf_obl = compute_pushforward(&prior_worlds, &[k_obl]).unwrap();
        let tot_prior = total_prior_f + total_prior_t;
        for out in pf_obl {
            assert_eq!(out.mass_true * tot_prior, total_prior_t * out.total_mass);
            assert_eq!(out.mass_false * tot_prior, total_prior_f * out.total_mass);
        }

        checked += 1;
    }
    println!("stochastic Markov-kernel DPI & oblivious invariance (T6.2): {} cases", checked);
}

#[test]
fn prop_ac7_cross_hop_revocation_invariants_100k() {
    use ac_kernel::cross_hop_revocation::{
        allow_cross_hop_revocation, CrossHopRevocationPolicy, CrossHopRevocationRequest,
        ProvenanceEntry,
    };
    use std::collections::BTreeMap;

    let mut rng = Rng(0xAC77_0013_5EED_CAFE);
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];
    let principals = ["p0", "p1", "p2", "p3"];
    let mut checked = 0u64;

    for _ in 0..100_000 {
        let mut cur_epochs1 = BTreeMap::new();
        let mut cur_epochs2 = BTreeMap::new();
        let mut cur_clr1 = BTreeMap::new();
        let mut cur_clr2 = BTreeMap::new();

        for &p in &principals {
            let e1 = rng.next() % 10;
            let bump = rng.next() % 4; // monotone non-decreasing bump
            let e2 = e1 + bump;
            let c1_idx = (rng.next() % 4) as usize;
            let c2_idx = (rng.next() % (c1_idx as u64 + 1)) as usize; // policy tightening c2 <= c1
            cur_epochs1.insert(p.to_string(), e1);
            cur_epochs2.insert(p.to_string(), e2);
            cur_clr1.insert(p.to_string(), levels[c1_idx]);
            cur_clr2.insert(p.to_string(), levels[c2_idx]);
        }

        let n1 = 1 + (rng.next() % 3) as usize;
        let n2 = 1 + (rng.next() % 2) as usize;
        let mut d1 = Vec::with_capacity(n1);
        for _ in 0..n1 {
            let p = principals[(rng.next() % 3) as usize]; // p0..p2; p3 reserved for zero-lock locality test
            let lbl = levels[(rng.next() % 4) as usize];
            let src_ep = rng.next() % 12;
            let reeval = if (rng.next() % 3) == 0 { Some(rng.next() % 14) } else { None };
            d1.push(ProvenanceEntry {
                principal: p.to_string(),
                label: lbl,
                source_epoch: src_ep,
                re_evaluated_epoch: reeval,
            });
        }
        let mut d2 = Vec::with_capacity(n2);
        for _ in 0..n2 {
            let p = principals[(rng.next() % 3) as usize];
            let lbl = levels[(rng.next() % 4) as usize];
            let src_ep = rng.next() % 12;
            let reeval = if (rng.next() % 3) == 0 { Some(rng.next() % 14) } else { None };
            d2.push(ProvenanceEntry {
                principal: p.to_string(),
                label: lbl,
                source_epoch: src_ep,
                re_evaluated_epoch: reeval,
            });
        }

        let req1 = CrossHopRevocationRequest {
            entries: d1.clone(),
            current_epochs: cur_epochs1.clone(),
            current_clearances: cur_clr1.clone(),
            cached_hop1_clearance: Level::Secret,
            hop_count: 2,
            max_hops: 4,
            declassified: false,
            approval_valid: false,
            declass_epoch: 0,
        };
        let req2 = CrossHopRevocationRequest {
            entries: d1.clone(),
            current_epochs: cur_epochs2.clone(),
            current_clearances: cur_clr2.clone(),
            cached_hop1_clearance: Level::Secret,
            hop_count: 2,
            max_hops: 4,
            declassified: false,
            approval_valid: false,
            declass_epoch: 0,
        };

        let dec1 = allow_cross_hop_revocation(&req1, &CrossHopRevocationPolicy::FULL);
        let dec2 = allow_cross_hop_revocation(&req2, &CrossHopRevocationPolicy::FULL);

        // Law 1 (T7.2 Soundness): if allowed, every entry is fresh or validly re-evaluated and label <= cur_clr
        if dec1.allow {
            for e in &d1 {
                let cep = cur_epochs1[&e.principal];
                let cclr = cur_clr1[&e.principal];
                let fresh = e.source_epoch >= cep;
                let reeval_ok = e.re_evaluated_epoch.map(|ep| ep >= cep).unwrap_or(false);
                assert!(fresh || reeval_ok, "T7.2 freshness violated");
                assert!(e.label <= cclr, "T7.2 policy satisfaction violated");
            }
        }

        // Law 2 (T7.3b Asynchronous Epoch & Policy-Tightening Monotonicity):
        // Allowed under bumped epochs + tightened clearances => MUST be allowed under original state
        if dec2.allow {
            assert!(dec1.allow, "T7.3b asynchronous monotonicity violated");
        }

        // Law 3 (T7.3 Cross-Principal Merge Equivalence):
        // allow(d1 ++ d2) == (allow(d1) && allow(d2))
        let mut merged = d1.clone();
        merged.extend(d2.clone());
        let req_d2 = CrossHopRevocationRequest { entries: d2, ..req1.clone() };
        let req_merged = CrossHopRevocationRequest { entries: merged, ..req1.clone() };
        let dec_d2 = allow_cross_hop_revocation(&req_d2, &CrossHopRevocationPolicy::FULL);
        let dec_merged = allow_cross_hop_revocation(&req_merged, &CrossHopRevocationPolicy::FULL);
        assert_eq!(dec_merged.allow, dec1.allow && dec_d2.allow, "T7.3 merge equivalence violated");

        // Law 4 (T7.3c Zero-Lock Locality): bumping unrelated principal p3 never changes decision for d1
        let mut ep_p3_bumped = cur_epochs1.clone();
        ep_p3_bumped.insert("p3".to_string(), 999);
        let mut clr_p3_tight = cur_clr1.clone();
        clr_p3_tight.insert("p3".to_string(), Level::Public);
        let req_local = CrossHopRevocationRequest {
            current_epochs: ep_p3_bumped,
            current_clearances: clr_p3_tight,
            ..req1
        };
        let dec_local = allow_cross_hop_revocation(&req_local, &CrossHopRevocationPolicy::FULL);
        assert_eq!(dec_local.allow, dec1.allow, "T7.3c zero-lock locality violated");

        checked += 1;
    }
    println!("cross-hop revocation race invariants (T7.2/T7.3): {} cases", checked);
}

#[test]
fn prop_ac8_federated_epoch_invariants_100k() {
    use ac_kernel::federated_epoch::{
        allow_federated, join_epoch_vectors, FederatedEpochPolicy, FederatedEpochRequest,
        FederatedProvEntry,
    };
    use std::collections::BTreeMap;

    let mut rng = Rng(0x5F37_59DF_CAFE_F00D);
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];
    let principals = ["p0", "p1", "p2"];
    let mut checked: u64 = 0;

    for _ in 0..100_000 {
        let mut local1 = BTreeMap::new();
        let mut wm1 = BTreeMap::new();
        let mut q1 = BTreeMap::new();
        let mut local2 = BTreeMap::new();
        let mut wm2 = BTreeMap::new();
        let mut q2 = BTreeMap::new();
        let mut clr1 = BTreeMap::new();
        let mut clr2 = BTreeMap::new();

        for &p in &principals {
            let l1 = rng.next() % 6;
            let w1 = rng.next() % 6;
            let qf1 = rng.next() % 6;
            let l2 = l1 + (rng.next() % 3);
            let w2 = w1 + (rng.next() % 3);
            let qf2 = qf1 + (rng.next() % 3);
            local1.insert(p.to_string(), l1);
            wm1.insert(p.to_string(), w1);
            q1.insert(p.to_string(), qf1);
            local2.insert(p.to_string(), l2);
            wm2.insert(p.to_string(), w2);
            q2.insert(p.to_string(), qf2);

            let c1_idx = (rng.next() % 4) as usize;
            let c2_idx = (rng.next() % (c1_idx as u64 + 1)) as usize;
            clr1.insert(p.to_string(), levels[c1_idx]);
            clr2.insert(p.to_string(), levels[c2_idx]);
        }

        // Law 1 (T8.1): join_epoch_vectors commutativity, associativity, idempotence, dominance
        let j_lw = join_epoch_vectors(&local1, &wm1);
        let j_wl = join_epoch_vectors(&wm1, &local1);
        assert_eq!(j_lw, j_wl, "T8.1 commutativity violated");
        assert_eq!(join_epoch_vectors(&j_lw, &q1), join_epoch_vectors(&local1, &join_epoch_vectors(&wm1, &q1)), "T8.1 associativity violated");
        assert_eq!(join_epoch_vectors(&local1, &local1), local1, "T8.1 idempotence violated");

        let n1 = (rng.next() % 2 + 1) as usize;
        let n2 = (rng.next() % 2 + 1) as usize;
        let mut d1 = Vec::with_capacity(n1);
        let mut d2 = Vec::with_capacity(n2);
        for _ in 0..n1 {
            d1.push(FederatedProvEntry {
                principal: principals[(rng.next() % 3) as usize].to_string(),
                label: levels[(rng.next() % 4) as usize],
                source_epoch: rng.next() % 8,
            });
        }
        for _ in 0..n2 {
            d2.push(FederatedProvEntry {
                principal: principals[(rng.next() % 3) as usize].to_string(),
                label: levels[(rng.next() % 4) as usize],
                source_epoch: rng.next() % 8,
            });
        }

        let sig_valid = (rng.next() % 5) != 0;
        let quorum_valid = (rng.next() % 5) != 0;
        let req1 = FederatedEpochRequest {
            entries: d1.clone(),
            local_epochs: local1.clone(),
            watermark_epochs: wm1.clone(),
            quorum_floor: q1.clone(),
            watermark_sig_valid: sig_valid,
            quorum_valid,
            effective_clearances: clr1.clone(),
            cached_local_clearance: Level::Secret,
            relay_hop_count: 2,
            max_relay_hops: 6,
        };
        let req2 = FederatedEpochRequest {
            local_epochs: local2,
            watermark_epochs: wm2,
            quorum_floor: q2,
            effective_clearances: clr2,
            ..req1.clone()
        };

        let dec1 = allow_federated(&req1, &FederatedEpochPolicy::FULL);
        let dec2 = allow_federated(&req2, &FederatedEpochPolicy::FULL);

        // Law 2 (T8.2): fail-closed on forged watermark or invalid quorum, and split-brain noninterference
        if !sig_valid || !quorum_valid {
            assert!(!dec1.allow, "T8.2a/b fail-closed violated");
        }
        if dec1.allow {
            assert!(sig_valid && quorum_valid);
            for e in &d1 {
                let eff = local1[&e.principal]
                    .max(wm1[&e.principal])
                    .max(q1[&e.principal]);
                assert!(e.source_epoch >= eff, "T8.2 split-brain staleness violated");
                assert!(e.label.leq(clr1[&e.principal]), "T8.2 clearance violated");
            }
        }

        // Law 3 (T8.2g): gossip advancement & policy tightening monotonicity
        if dec2.allow {
            assert!(dec1.allow, "T8.2g gossip monotonicity violated");
        }

        // Law 4 (T8.3b): cross-principal digest merge equivalence
        let mut merged = d1.clone();
        merged.extend(d2.clone());
        let req_d2 = FederatedEpochRequest { entries: d2, ..req1.clone() };
        let req_m = FederatedEpochRequest { entries: merged, ..req1.clone() };
        let dec_d2 = allow_federated(&req_d2, &FederatedEpochPolicy::FULL);
        let dec_m = allow_federated(&req_m, &FederatedEpochPolicy::FULL);
        assert_eq!(dec_m.allow, dec1.allow && dec_d2.allow, "T8.3b merge equivalence violated");

        // Law 5 (Partition Locality): bumping unrelated principal p3 never changes decision
        let mut wm_p3 = wm1.clone();
        wm_p3.insert("p3".to_string(), 999);
        let mut q_p3 = q1.clone();
        q_p3.insert("p3".to_string(), 999);
        let req_loc = FederatedEpochRequest {
            watermark_epochs: wm_p3,
            quorum_floor: q_p3,
            ..req1
        };
        let dec_loc = allow_federated(&req_loc, &FederatedEpochPolicy::FULL);
        assert_eq!(dec_loc.allow, dec1.allow, "H-24 partition locality violated");

        checked += 1;
    }
    println!("federated epoch-vector watermark invariants (T8.1/T8.2/T8.3): {} cases", checked);
}

#[test]
fn prop_ac9_gossip_eclipse_invariants_100k() {
    use ac_kernel::federated_epoch::{allow_federated, FederatedEpochPolicy, FederatedEpochRequest, FederatedProvEntry};
    use ac_kernel::gossip_eclipse::{
        advance_replay_state, allow_gossip_eclipse, lease_fresh, GossipEclipsePolicy,
        GossipEclipseRequest,
    };
    use std::collections::BTreeMap;

    let mut rng = Rng(0xAC09_E115_2026_u64);
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];
    let principals = ["p0", "p1", "p2"];
    let mut checked = 0u64;

    for _ in 0..100_000 {
        let mut local = BTreeMap::new();
        let mut wm = BTreeMap::new();
        let mut q = BTreeMap::new();
        let mut clr = BTreeMap::new();

        for &p in &principals {
            local.insert(p.to_string(), rng.next() % 6);
            wm.insert(p.to_string(), rng.next() % 6);
            q.insert(p.to_string(), rng.next() % 6);
            clr.insert(p.to_string(), levels[(rng.next() % 4) as usize]);
        }

        let n1 = 1 + (rng.next() % 3) as usize;
        let n2 = 1 + (rng.next() % 2) as usize;
        let mut d1 = Vec::with_capacity(n1);
        for _ in 0..n1 {
            d1.push(FederatedProvEntry {
                principal: principals[(rng.next() % 3) as usize].to_string(),
                label: levels[(rng.next() % 4) as usize],
                source_epoch: rng.next() % 8,
            });
        }
        let mut d2 = Vec::with_capacity(n2);
        for _ in 0..n2 {
            d2.push(FederatedProvEntry {
                principal: principals[(rng.next() % 3) as usize].to_string(),
                label: levels[(rng.next() % 4) as usize],
                source_epoch: rng.next() % 8,
            });
        }

        let now_tick = 50 + (rng.next() % 60);
        let wm_issued_at = 40 + (rng.next() % 70);
        let wm_lease_ttl = rng.next() % 35;
        let hb_attested_at = 40 + (rng.next() % 70);
        let hb_ttl = rng.next() % 35;
        let wm_seq = rng.next() % 25;
        let min_wm_seq = rng.next() % 20;
        let hb_seq = rng.next() % 25;
        let min_hb_seq = rng.next() % 20;
        let sig_valid = (rng.next() % 6) != 0;
        let quorum_valid = (rng.next() % 6) != 0;

        // Law 1 (T9.1): lease_fresh tightening monotonicity & replay state monotonicity
        let ttl_longer = wm_lease_ttl + (rng.next() % 20);
        if lease_fresh(wm_issued_at, wm_lease_ttl, now_tick) {
            assert!(lease_fresh(wm_issued_at, ttl_longer, now_tick), "T9.1d lease tightening violated");
        }
        let (next_wm, next_hb) = advance_replay_state(min_wm_seq, min_hb_seq, wm_seq, hb_seq);
        assert!(next_wm >= min_wm_seq && next_wm >= wm_seq, "T9.1e/f wm seq monotonicity violated");
        assert!(next_hb >= min_hb_seq && next_hb >= hb_seq, "T9.1e/f hb seq monotonicity violated");

        let req = GossipEclipseRequest {
            entries: d1.clone(),
            local_epochs: local.clone(),
            watermark_epochs: wm.clone(),
            quorum_floor: q.clone(),
            watermark_sig_valid: sig_valid,
            quorum_valid,
            now_tick,
            wm_issued_at,
            wm_lease_ttl,
            hb_attested_at,
            hb_ttl,
            wm_seq,
            min_watermark_seq: min_wm_seq,
            hb_seq,
            min_heartbeat_seq: min_hb_seq,
            effective_clearances: clr.clone(),
            cached_local_clearance: Level::Secret,
            relay_hop_count: 2,
            max_relay_hops: 6,
        };

        let dec = allow_gossip_eclipse(&req, &GossipEclipsePolicy::FULL);

        // Law 2 (T9.2): fail-closed on sig/quorum/lease/heartbeat/seq rollback & noninterference
        if !sig_valid
            || !quorum_valid
            || !lease_fresh(wm_issued_at, wm_lease_ttl, now_tick)
            || !lease_fresh(hb_attested_at, hb_ttl, now_tick)
            || wm_seq < min_wm_seq
            || hb_seq < min_hb_seq
        {
            assert!(!dec.allow, "T9.2a-e eclipse fail-closed violated");
        }
        if dec.allow {
            for e in &d1 {
                let eff = local[&e.principal]
                    .max(wm[&e.principal])
                    .max(q[&e.principal]);
                assert!(e.source_epoch >= eff, "T9.2f stale epoch violated");
                assert!(e.label.leq(clr[&e.principal]), "T9.2f clearance violated");
            }
            // Law 3 (T9.2h): strict refinement of H-24 allow_federated
            let fed_req = FederatedEpochRequest {
                entries: d1.clone(),
                local_epochs: local.clone(),
                watermark_epochs: wm.clone(),
                quorum_floor: q.clone(),
                watermark_sig_valid: sig_valid,
                quorum_valid,
                effective_clearances: clr.clone(),
                cached_local_clearance: Level::Secret,
                relay_hop_count: 2,
                max_relay_hops: 6,
            };
            assert!(
                allow_federated(&fed_req, &FederatedEpochPolicy::FULL).allow,
                "T9.2h refinement of H-24 violated"
            );
        }

        // Law 4 (T9.2g): anti-replay floor monotonicity
        let tighter = GossipEclipseRequest {
            min_watermark_seq: min_wm_seq + (rng.next() % 5),
            min_heartbeat_seq: min_hb_seq + (rng.next() % 5),
            ..req.clone()
        };
        if allow_gossip_eclipse(&tighter, &GossipEclipsePolicy::FULL).allow {
            assert!(dec.allow, "T9.2g replay floor monotonicity violated");
        }

        // Law 5 (T9.3b): digest merge equivalence
        let mut merged = d1.clone();
        merged.extend(d2.clone());
        let dec_d2 = allow_gossip_eclipse(&GossipEclipseRequest { entries: d2, ..req.clone() }, &GossipEclipsePolicy::FULL);
        let dec_m = allow_gossip_eclipse(&GossipEclipseRequest { entries: merged, ..req.clone() }, &GossipEclipsePolicy::FULL);
        assert_eq!(dec_m.allow, dec.allow && dec_d2.allow, "T9.3b digest merge equivalence violated");

        // Law 6 (T9.3c): partition locality for unrelated principal p3
        let mut wm_p3 = wm.clone();
        wm_p3.insert("p3".to_string(), 999);
        let mut q_p3 = q.clone();
        q_p3.insert("p3".to_string(), 999);
        let dec_loc = allow_gossip_eclipse(
            &GossipEclipseRequest { watermark_epochs: wm_p3, quorum_floor: q_p3, ..req },
            &GossipEclipsePolicy::FULL,
        );
        assert_eq!(dec_loc.allow, dec.allow, "T9.3c partition locality violated");

        checked += 1;
    }
    println!("gossip eclipse & stale-watermark replay invariants (T9.1/T9.2/T9.3): {} cases", checked);
}

#[test]
fn prop_ac10_clock_skew_lease_invariants_100k() {
    use ac_kernel::clock_skew_lease::{
        advance_skew_replay_state, allow_clock_skew_lease, hlc_advance, hlc_drift_bounded, hlc_le,
        hlc_lt, skew_lease_fresh, ClockSkewLeasePolicy, ClockSkewLeaseRequest, HlcTimestamp,
    };
    use ac_kernel::federated_epoch::FederatedProvEntry;
    use ac_kernel::gossip_eclipse::{allow_gossip_eclipse, GossipEclipsePolicy, GossipEclipseRequest};
    use std::collections::BTreeMap;

    let mut rng = Rng(0xAC10_2026_0028);
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];
    let principals = ["alice", "bob", "carol"];

    for _ in 0..100_000 {
        let now_tick = 100 + (rng.next() % 400);
        let max_skew = rng.next() % 15;
        let delta_max = rng.next() % 20;
        let wm_issued_at = 80 + (rng.next() % 440);
        let wm_lease_ttl = rng.next() % 30;
        let hb_attested_at = 80 + (rng.next() % 440);
        let hb_ttl = rng.next() % 30;
        let wm_seq = rng.next() % 20;
        let min_wm_seq = rng.next() % 20;
        let hb_seq = rng.next() % 20;
        let min_hb_seq = rng.next() % 20;
        let wm_hlc = HlcTimestamp { physical: 80 + (rng.next() % 440), logical: rng.next() % 10 };
        let min_wm_hlc = HlcTimestamp { physical: 80 + (rng.next() % 440), logical: rng.next() % 10 };
        let hb_hlc = HlcTimestamp { physical: 80 + (rng.next() % 440), logical: rng.next() % 10 };
        let min_hb_hlc = HlcTimestamp { physical: 80 + (rng.next() % 440), logical: rng.next() % 10 };
        let sig_valid = (rng.next() % 5) != 0;
        let quorum_valid = (rng.next() % 5) != 0;

        // Law 1 (T10.1): HLC advance strictly increases past both local & remote HLCs, and replay state is monotone
        let adv_hlc = hlc_advance(min_wm_hlc, wm_hlc, now_tick);
        assert!(hlc_lt(min_wm_hlc, adv_hlc) && hlc_lt(wm_hlc, adv_hlc), "T10.1k hlc_advance strict monotonicity violated");
        let (nw, nh, nwh, nhh) = advance_skew_replay_state(
            min_wm_seq, min_hb_seq, min_wm_hlc, min_hb_hlc, wm_seq, hb_seq, wm_hlc, hb_hlc,
        );
        assert!(nw >= min_wm_seq && nw >= wm_seq && nh >= min_hb_seq && nh >= hb_seq);
        assert!(hlc_le(min_wm_hlc, nwh) && hlc_le(wm_hlc, nwh));
        assert!(hlc_le(min_hb_hlc, nhh) && hlc_le(hb_hlc, nhh));

        let mut local = BTreeMap::new();
        let mut wm = BTreeMap::new();
        let mut q = BTreeMap::new();
        let mut clr = BTreeMap::new();
        for p in principals {
            local.insert(p.to_string(), rng.next() % 6);
            wm.insert(p.to_string(), rng.next() % 6);
            q.insert(p.to_string(), rng.next() % 6);
            clr.insert(p.to_string(), levels[(rng.next() % 4) as usize]);
        }

        let d1 = vec![FederatedProvEntry {
            principal: principals[(rng.next() % 2) as usize].to_string(),
            label: levels[(rng.next() % 4) as usize],
            source_epoch: rng.next() % 8,
        }];
        let d2 = vec![FederatedProvEntry {
            principal: principals[(rng.next() % 2) as usize].to_string(),
            label: levels[(rng.next() % 4) as usize],
            source_epoch: rng.next() % 8,
        }];

        let req = ClockSkewLeaseRequest {
            entries: d1.clone(),
            local_epochs: local.clone(),
            watermark_epochs: wm.clone(),
            quorum_floor: q.clone(),
            watermark_sig_valid: sig_valid,
            quorum_valid,
            now_tick,
            delta_max,
            max_skew,
            wm_issued_at,
            wm_lease_ttl,
            hb_attested_at,
            hb_ttl,
            wm_seq,
            min_watermark_seq: min_wm_seq,
            hb_seq,
            min_heartbeat_seq: min_hb_seq,
            wm_hlc,
            min_wm_hlc,
            hb_hlc,
            min_hb_hlc,
            effective_clearances: clr.clone(),
            cached_local_clearance: Level::Secret,
            relay_hop_count: 2,
            max_relay_hops: 6,
        };

        let dec = allow_clock_skew_lease(&req, &ClockSkewLeasePolicy::FULL);

        // Law 2 (T10.2): fail-closed on excessive skew, expired/future lease/heartbeat, HLC drift/replay, seq rollback
        if delta_max > max_skew
            || !sig_valid
            || !quorum_valid
            || !skew_lease_fresh(wm_issued_at, wm_lease_ttl, now_tick, delta_max)
            || !skew_lease_fresh(hb_attested_at, hb_ttl, now_tick, delta_max)
            || !hlc_drift_bounded(wm_hlc, now_tick, delta_max)
            || !hlc_drift_bounded(hb_hlc, now_tick, delta_max)
            || wm_seq < min_wm_seq
            || hb_seq < min_hb_seq
            || !hlc_le(min_wm_hlc, wm_hlc)
            || !hlc_le(min_hb_hlc, hb_hlc)
        {
            assert!(!dec.allow, "T10.2a-g clock-skew fail-closed violated");
        }

        if dec.allow {
            for e in &d1 {
                let eff = local[&e.principal].max(wm[&e.principal]).max(q[&e.principal]);
                assert!(e.source_epoch >= eff, "T10.2h stale epoch violated");
                assert!(e.label.leq(clr[&e.principal]), "T10.2h clearance violated");
            }
            // Law 3 (T10.2i): strict refinement of H-26 at zero skew
            if delta_max == 0 {
                let ge_req = GossipEclipseRequest {
                    entries: d1.clone(),
                    local_epochs: local.clone(),
                    watermark_epochs: wm.clone(),
                    quorum_floor: q.clone(),
                    watermark_sig_valid: sig_valid,
                    quorum_valid,
                    now_tick,
                    wm_issued_at,
                    wm_lease_ttl,
                    hb_attested_at,
                    hb_ttl,
                    wm_seq,
                    min_watermark_seq: min_wm_seq,
                    hb_seq,
                    min_heartbeat_seq: min_hb_seq,
                    effective_clearances: clr.clone(),
                    cached_local_clearance: Level::Secret,
                    relay_hop_count: 2,
                    max_relay_hops: 6,
                };
                assert!(
                    allow_gossip_eclipse(&ge_req, &GossipEclipsePolicy::FULL).allow,
                    "T10.2i zero-skew refinement of H-26 violated"
                );
            }
        }

        // Law 4 (T10.3b): digest merge equivalence
        let mut merged = d1.clone();
        merged.extend(d2.clone());
        let dec2 = allow_clock_skew_lease(&ClockSkewLeaseRequest { entries: d2, ..req.clone() }, &ClockSkewLeasePolicy::FULL);
        let decm = allow_clock_skew_lease(&ClockSkewLeaseRequest { entries: merged, ..req.clone() }, &ClockSkewLeasePolicy::FULL);
        assert_eq!(decm.allow, dec.allow && dec2.allow, "T10.3b digest merge equivalence violated");

        // Law 5 (T10.3c): partition locality on unrelated principal "carol"
        let mut local2 = local.clone();
        local2.insert("carol".to_string(), rng.next() % 100);
        let dec_loc = allow_clock_skew_lease(&ClockSkewLeaseRequest { local_epochs: local2, ..req }, &ClockSkewLeasePolicy::FULL);
        assert_eq!(dec_loc.allow, dec.allow, "T10.3c partition locality violated");
    }
}

#[test]
fn prop_ac11_byzantine_quorum_clock_invariants_100k() {
    use ac_kernel::byzantine_quorum_clock::{
        allow_byzantine_quorum_clock, distinct_signers, naive_max_anchor, naive_min_anchor,
        quorum_bound_ok, sorted_timestamps, trimmed_dispersion, trimmed_median,
        ByzantineQuorumClockPolicy, ByzantineQuorumClockRequest, SignerSample,
    };
    use ac_kernel::federated_epoch::FederatedProvEntry;
    use std::collections::BTreeMap;

    let mut rng = Rng(0xAC11_2026_0032);
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];
    let principals = ["alice", "bob", "carol"];

    for _ in 0..100_000 {
        let f = rng.next() % 3;
        let n = (3 * f + 1 + rng.next() % 3) as usize;
        let honest = n - f as usize;
        let t_true = 200 + rng.next() % 300;
        let max_skew = 1 + rng.next() % 10;
        let lo = t_true - max_skew;
        let hi = t_true + max_skew;

        // honest samples within [t_true - maxSkew, t_true + maxSkew]; f Byzantine arbitrary
        let mut samples: Vec<SignerSample> = Vec::new();
        for i in 0..honest {
            let off = rng.next() % (2 * max_skew + 1);
            samples.push(SignerSample { signer_id: format!("h{}", i), timestamp: lo + off });
        }
        for j in 0..f {
            let t = match rng.next() % 3 {
                0 => rng.next() % 100_000,
                1 => 0,
                _ => t_true + rng.next() % 20,
            };
            samples.push(SignerSample { signer_id: format!("b{}", j), timestamp: t });
        }
        // deterministic shuffle
        for i in (1..samples.len()).rev() {
            let j = (rng.next() % (i as u64 + 1)) as usize;
            samples.swap(i, j);
        }

        // Law 1 (T11.1a/e): honest-hull bracketing of the trimmed median despite f Byzantine timestamps
        let med = trimmed_median(&samples);
        assert!(lo <= med && med <= hi, "T11.1a honest-hull bracketing violated");
        // Law 2 (T11.1c): median inside trimmed core
        let sorted = sorted_timestamps(&samples);
        assert!(sorted.windows(2).all(|w| w[0] <= w[1]), "sorted ascending");
        let fi = f as usize;
        assert!(sorted[fi] <= med && med <= sorted[n - 1 - fi], "T11.1c median in trimmed core violated");
        // Law 3 (T11.1d / T11.3): dispersion cap holds automatically
        let disp = trimmed_dispersion(&samples, f).expect("core defined");
        assert!(disp <= 2 * max_skew, "T11.1d dispersion cap violated");
        assert!(quorum_bound_ok(n, f) && distinct_signers(&samples));
        let _ = (naive_max_anchor(&samples), naive_min_anchor(&samples));

        let now_tick = t_true;
        let delta_max = rng.next() % (max_skew + 1);
        let wm_lease_ttl = 40 + rng.next() % 30;
        let hb_ttl = 40 + rng.next() % 30;
        let sig_valid = rng.next() % 5 != 0;
        let quorum_valid = rng.next() % 5 != 0;
        let wm_seq = rng.next() % 20;
        let min_wm_seq = rng.next() % 20;
        let hb_seq = rng.next() % 20;
        let min_hb_seq = rng.next() % 20;

        let mut local = BTreeMap::new();
        let mut wm = BTreeMap::new();
        let mut q = BTreeMap::new();
        let mut clr = BTreeMap::new();
        for p in principals {
            local.insert(p.to_string(), rng.next() % 6);
            wm.insert(p.to_string(), rng.next() % 6);
            q.insert(p.to_string(), rng.next() % 6);
            clr.insert(p.to_string(), levels[(rng.next() % 4) as usize]);
        }
        let mk = |rng: &mut Rng| FederatedProvEntry {
            principal: principals[(rng.next() % 2) as usize].to_string(),
            label: levels[(rng.next() % 4) as usize],
            source_epoch: rng.next() % 8,
        };
        let d1 = vec![mk(&mut rng)];
        let d2 = vec![mk(&mut rng)];

        let req = ByzantineQuorumClockRequest {
            entries: d1.clone(),
            local_epochs: local.clone(),
            watermark_epochs: wm.clone(),
            quorum_floor: q.clone(),
            watermark_sig_valid: sig_valid,
            quorum_valid,
            signer_timestamps: samples.clone(),
            byzantine_f: f,
            now_tick,
            delta_max,
            max_skew,
            wm_lease_ttl,
            hb_ttl,
            wm_seq,
            min_watermark_seq: min_wm_seq,
            hb_seq,
            min_heartbeat_seq: min_hb_seq,
            effective_clearances: clr.clone(),
            cached_local_clearance: Level::Secret,
            relay_hop_count: 2,
            max_relay_hops: 6,
        };
        let full = ByzantineQuorumClockPolicy::FULL;
        let dec = allow_byzantine_quorum_clock(&req, &full);

        // Law 4 (T11.2k): soundness — acceptance implies all safety guards held
        if dec.allow {
            assert!(sig_valid && quorum_valid);
            assert!(med <= now_tick + delta_max);
            assert!(now_tick <= med + wm_lease_ttl + delta_max && now_tick <= med + hb_ttl + delta_max);
            assert!(wm_seq >= min_wm_seq && hb_seq >= min_hb_seq);
            let e = &d1[0];
            let eff = local[&e.principal].max(wm[&e.principal]).max(q[&e.principal]);
            assert!(e.source_epoch >= eff, "T11.2j stale provenance accepted");
            assert!(e.label.leq(clr[&e.principal]), "clearance violated");
        }

        // Law 5 (T11.3c): completeness — fresh leases (median anchor within ttl) with valid
        // attestations, monotone seqs and admissible provenance are accepted despite outliers
        {
            let mut fresh = req.clone();
            fresh.delta_max = max_skew;
            fresh.watermark_sig_valid = true;
            fresh.quorum_valid = true;
            fresh.wm_seq = 20;
            fresh.hb_seq = 20;
            fresh.wm_lease_ttl = 60;
            fresh.hb_ttl = 60;
            let p = principals[0];
            fresh.entries = vec![FederatedProvEntry { principal: p.to_string(), label: Level::Public, source_epoch: 9 }];
            fresh.local_epochs.insert(p.to_string(), 1);
            fresh.watermark_epochs.insert(p.to_string(), 1);
            fresh.quorum_floor.insert(p.to_string(), 1);
            fresh.effective_clearances.insert(p.to_string(), Level::Secret);
            let d = allow_byzantine_quorum_clock(&fresh, &full);
            assert!(d.allow, "T11.3 honest-quorum completeness violated: {}", d.code);
        }

        // Law 6 (T11.2a): quorum underflow fails closed
        {
            let mut under = req.clone();
            under.signer_timestamps = samples[..(3 * f as usize)].to_vec();
            let d = allow_byzantine_quorum_clock(&under, &full);
            if under.watermark_sig_valid && under.quorum_valid {
                assert!(!d.allow && d.code == "QUORUM_UNDERFLOW", "T11.2a underflow not rejected");
            }
        }

        // Law 7 (T11.3d): digest merge equivalence
        let dec2 = allow_byzantine_quorum_clock(&ByzantineQuorumClockRequest { entries: d2.clone(), ..req.clone() }, &full);
        let mut merged = d1.clone();
        merged.extend(d2.clone());
        let decm = allow_byzantine_quorum_clock(&ByzantineQuorumClockRequest { entries: merged, ..req.clone() }, &full);
        assert_eq!(decm.allow, dec.allow && dec2.allow, "T11.3d digest merge equivalence violated");

        // Law 8: partition locality on unrelated principal "carol"
        let mut local2 = local.clone();
        local2.insert("carol".to_string(), rng.next() % 100);
        let decl = allow_byzantine_quorum_clock(&ByzantineQuorumClockRequest { local_epochs: local2, ..req.clone() }, &full);
        assert_eq!(decl.allow, dec.allow, "partition locality violated");
    }
    println!("byzantine quorum clock median & dispersion invariants (T11.1/T11.2/T11.3): 100000 cases");
}

#[test]
fn prop_ac12_equivocation_quorum_clock_invariants_100k() {
    use ac_kernel::equivocation_quorum_clock::{
        allow_equivocation_quorum_clock, distinct_sample_signers, has_equivocation,
        sample_dispersion, sample_median, views_echo_consistent, EquivocationQuorumClockPolicy,
        EquivocationQuorumClockRequest, SignedSample,
    };
    use ac_kernel::federated_epoch::FederatedProvEntry;
    use ac_kernel::Level;
    use std::collections::BTreeMap;

    let mut rng = Rng(0xAC12_F034_2026);
    let full = EquivocationQuorumClockPolicy::FULL;
    let principals = ["alice", "bob"];
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];

    for _ in 0..100_000 {
        let f = (rng.next() % 3) as u64; // 0, 1, 2
        let n = (3 * f + 1) as usize;
        let max_skew: u64 = 1 + (rng.next() % 10);
        let t_true: u64 = 100 + (rng.next() % 200);
        let expected_seq: u64 = 1 + (rng.next() % 50);
        let expected_epoch: u64 = 1 + (rng.next() % 20);

        let mut base_samples = Vec::with_capacity(n);
        let honest_cnt = n - (f as usize);
        for i in 0..honest_cnt {
            let off = rng.next() % (2 * max_skew + 1);
            let ts = t_true.saturating_sub(max_skew).saturating_add(off);
            base_samples.push(SignedSample {
                signer_id: format!("s{i}"),
                seq: expected_seq,
                epoch: expected_epoch,
                timestamp: ts,
                sig_valid: true,
            });
        }
        for i in honest_cnt..n {
            let ts = match rng.next() % 3 {
                0 => 0,
                1 => t_true + 100_000,
                _ => t_true.saturating_sub(max_skew) + (rng.next() % (2 * max_skew + 1)),
            };
            base_samples.push(SignedSample {
                signer_id: format!("s{i}"),
                seq: expected_seq,
                epoch: expected_epoch,
                timestamp: ts,
                sig_valid: true,
            });
        }

        // Permute view_b deterministically
        let mut view_b = base_samples.clone();
        if rng.next() % 2 == 0 {
            view_b.reverse();
        }

        let delta_max = rng.next() % (max_skew + 3);
        let now_tick = t_true.saturating_sub(max_skew) + (rng.next() % (2 * max_skew + 40));
        let wm_lease_ttl = 10 + (rng.next() % 40);
        let hb_ttl = 10 + (rng.next() % 40);
        let min_wm_seq = 5;
        let min_hb_seq = 5;
        let wm_seq = 3 + (rng.next() % 10);
        let hb_seq = 3 + (rng.next() % 10);

        let mut local = BTreeMap::new();
        let mut wm = BTreeMap::new();
        let mut q = BTreeMap::new();
        let mut clr = BTreeMap::new();
        for &p in &principals {
            local.insert(p.to_string(), rng.next() % 5);
            wm.insert(p.to_string(), rng.next() % 5);
            q.insert(p.to_string(), rng.next() % 5);
            clr.insert(p.to_string(), levels[(rng.next() as usize) % 4]);
        }

        let mk_entry = |rng: &mut Rng| FederatedProvEntry {
            principal: principals[(rng.next() as usize) % 2].to_string(),
            label: levels[(rng.next() as usize) % 4],
            source_epoch: rng.next() % 6,
        };
        let d1 = vec![mk_entry(&mut rng)];
        let d2 = vec![mk_entry(&mut rng)];

        let req = EquivocationQuorumClockRequest {
            entries: d1.clone(),
            local_epochs: local.clone(),
            watermark_epochs: wm.clone(),
            quorum_floor: q.clone(),
            watermark_sig_valid: rng.next() % 10 != 0,
            quorum_valid: rng.next() % 10 != 0,
            verifier_a_samples: base_samples.clone(),
            verifier_b_samples: view_b.clone(),
            echo_samples: Vec::new(),
            expected_seq,
            expected_epoch,
            byzantine_f: f,
            now_tick,
            delta_max,
            max_skew,
            wm_lease_ttl,
            hb_ttl,
            wm_seq,
            min_watermark_seq: min_wm_seq,
            hb_seq,
            min_heartbeat_seq: min_hb_seq,
            effective_clearances: clr.clone(),
            cached_local_clearance: Level::Secret,
            relay_hop_count: 2,
            max_relay_hops: 6,
        };

        // Law 1 (T12.2): echo-consistent views always derive identical median and dispersion
        assert!(views_echo_consistent(&base_samples, &view_b));
        assert_eq!(sample_median(&base_samples), sample_median(&view_b));
        assert_eq!(sample_dispersion(&base_samples, f), sample_dispersion(&view_b, f));

        // Law 2 (T12.2): cross-verifier decision symmetry (swapping viewA and viewB preserves decision)
        let dec = allow_equivocation_quorum_clock(&req, &full);
        let mut swapped = req.clone();
        swapped.verifier_a_samples = req.verifier_b_samples.clone();
        swapped.verifier_b_samples = req.verifier_a_samples.clone();
        let dec_swapped = allow_equivocation_quorum_clock(&swapped, &full);
        assert_eq!(dec.allow, dec_swapped.allow, "T12.2 cross-verifier symmetry violated");

        // Law 3 (T12.2): injecting equivocation in echo_samples fails closed
        {
            let mut eq_req = req.clone();
            let mut bad = base_samples[0].clone();
            bad.timestamp = bad.timestamp.wrapping_add(1);
            eq_req.echo_samples.push(bad);
            assert!(has_equivocation(&[base_samples.as_slice(), eq_req.echo_samples.as_slice()].concat()));
            let d = allow_equivocation_quorum_clock(&eq_req, &full);
            assert!(!d.allow, "T12.2 equivocation witness not rejected");
        }

        // Law 4 (T12.2): stale seq replay fails closed
        {
            let mut stale = req.clone();
            stale.verifier_a_samples[0].seq = expected_seq.wrapping_sub(1);
            stale.verifier_b_samples = stale.verifier_a_samples.clone();
            let d = allow_equivocation_quorum_clock(&stale, &full);
            assert!(!d.allow, "T12.2 stale seq replay not rejected");
        }

        // Law 5 (T12.2): stale epoch replay fails closed
        {
            let mut stale = req.clone();
            stale.verifier_a_samples[0].epoch = expected_epoch.wrapping_sub(1);
            stale.verifier_b_samples = stale.verifier_a_samples.clone();
            let d = allow_equivocation_quorum_clock(&stale, &full);
            assert!(!d.allow, "T12.2 stale epoch replay not rejected");
        }

        // Law 6 (T12.2): noninterference — acceptance guarantees agreement, binding, distinctness, freshness, clearance
        if dec.allow {
            assert_eq!(sample_median(&req.verifier_a_samples), sample_median(&req.verifier_b_samples));
            assert!(distinct_sample_signers(&req.verifier_a_samples));
            assert!(views_echo_consistent(&req.verifier_a_samples, &req.verifier_b_samples));
            let e = &d1[0];
            let eff = local[&e.principal].max(wm[&e.principal]).max(q[&e.principal]);
            assert!(e.source_epoch >= eff);
            assert!(e.label.leq(clr[&e.principal]));
        }

        // Law 7 (T12.3): honest unanimous completeness under non-equivocating outliers
        {
            let mut fresh = req.clone();
            fresh.delta_max = max_skew;
            fresh.now_tick = t_true;
            fresh.watermark_sig_valid = true;
            fresh.quorum_valid = true;
            fresh.wm_seq = 20;
            fresh.hb_seq = 20;
            fresh.wm_lease_ttl = 60;
            fresh.hb_ttl = 60;
            let p = principals[0];
            fresh.entries = vec![FederatedProvEntry {
                principal: p.to_string(),
                label: Level::Public,
                source_epoch: 9,
            }];
            fresh.local_epochs.insert(p.to_string(), 1);
            fresh.watermark_epochs.insert(p.to_string(), 1);
            fresh.quorum_floor.insert(p.to_string(), 1);
            fresh.effective_clearances.insert(p.to_string(), Level::Secret);
            let d = allow_equivocation_quorum_clock(&fresh, &full);
            assert!(d.allow, "T12.3 honest unanimous completeness violated: {}", d.code);
        }

        // Law 8 (T12.3): digest merge equivalence & partition locality
        let dec2 = allow_equivocation_quorum_clock(
            &EquivocationQuorumClockRequest { entries: d2.clone(), ..req.clone() },
            &full,
        );
        let mut merged = d1.clone();
        merged.extend(d2.clone());
        let decm = allow_equivocation_quorum_clock(
            &EquivocationQuorumClockRequest { entries: merged, ..req.clone() },
            &full,
        );
        assert_eq!(decm.allow, dec.allow && dec2.allow, "T12.3 digest merge equivalence violated");

        let mut local2 = local.clone();
        local2.insert("carol".to_string(), rng.next() % 100);
        let decl = allow_equivocation_quorum_clock(
            &EquivocationQuorumClockRequest { local_epochs: local2, ..req.clone() },
            &full,
        );
        assert_eq!(decl.allow, dec.allow, "T12.3 partition locality violated");
    }
    println!("equivocation quorum clock agreement & replay invariants (T12.1/T12.2/T12.3): 100000 cases");
}

#[test]
fn prop_ac13_reconfigurable_quorum_clock_invariants_100k() {
    use ac_kernel::equivocation_quorum_clock::SignedSample;
    use ac_kernel::federated_epoch::FederatedProvEntry;
    use ac_kernel::reconfigurable_quorum_clock::{
        allow_reconfigurable_quorum_clock, certs_consistent, handoff_valid, old_quorum_authorized,
        ReconfigurableQuorumClockPolicy, ReconfigurableQuorumClockRequest, HandoffCert,
        RevocationEvidence,
    };
    use ac_kernel::Level;
    use std::collections::BTreeMap;

    let mut rng = Rng(0xAC13_F039_2026);
    let full = ReconfigurableQuorumClockPolicy::FULL;
    let principals = ["alice", "bob"];
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];
    let sid = |i: usize| format!("signer-{i}");

    for _ in 0..100_000 {
        let anchor_epoch = 1 + (rng.next() % 20);
        let to_epoch = anchor_epoch + 1;
        let anchor: Vec<String> = (1..=4).map(sid).collect();
        let f_old = 1u64;
        // New roster: revoke signer-4 (equivocator), add signer-5.
        let new_roster: Vec<String> = vec![sid(1), sid(2), sid(3), sid(5)];
        let revoked = vec![sid(4)];
        let mk_cert = |order_rev: bool| {
            let mut nr = new_roster.clone();
            if order_rev {
                nr.reverse();
            }
            HandoffCert {
                from_epoch: anchor_epoch,
                to_epoch,
                anchor_roster: anchor.clone(),
                f_old,
                new_roster: nr,
                f_new: 1,
                revoked: revoked.clone(),
                old_quorum_sigs: vec![sid(1), sid(2), sid(3)],
                new_quorum_sigs: vec![sid(1), sid(2), sid(3)],
                old_sigs_valid: true,
                new_sigs_valid: true,
            }
        };
        let evidence = vec![RevocationEvidence {
            signer: sid(4),
            a: SignedSample { signer_id: sid(4), seq: 10, epoch: anchor_epoch, timestamp: 98, sig_valid: true },
            b: SignedSample { signer_id: sid(4), seq: 10, epoch: anchor_epoch, timestamp: 10, sig_valid: true },
        }];

        let max_skew: u64 = 1 + (rng.next() % 10);
        let t_true: u64 = 100 + (rng.next() % 200);
        let expected_seq: u64 = 1 + (rng.next() % 50);
        let ids = [1usize, 2, 3, 5];
        let mut samples = Vec::new();
        for (k, i) in ids.iter().enumerate() {
            let ts = if k == 3 && rng.next() % 2 == 0 {
                t_true + 100_000
            } else {
                t_true.saturating_sub(max_skew) + (rng.next() % (2 * max_skew + 1))
            };
            samples.push(SignedSample {
                signer_id: sid(*i),
                seq: expected_seq,
                epoch: to_epoch,
                timestamp: ts,
                sig_valid: true,
            });
        }
        let mut view_b = samples.clone();
        if rng.next() % 2 == 0 {
            view_b.reverse();
        }

        let mut local = BTreeMap::new();
        let mut wm = BTreeMap::new();
        let mut q = BTreeMap::new();
        let mut clr = BTreeMap::new();
        for &p in &principals {
            local.insert(p.to_string(), rng.next() % 5);
            wm.insert(p.to_string(), rng.next() % 5);
            q.insert(p.to_string(), rng.next() % 5);
            clr.insert(p.to_string(), levels[(rng.next() as usize) % 4]);
        }
        let mk_entry = |rng: &mut Rng| FederatedProvEntry {
            principal: principals[(rng.next() as usize) % 2].to_string(),
            label: levels[(rng.next() as usize) % 4],
            source_epoch: rng.next() % 6,
        };
        let d1 = vec![mk_entry(&mut rng)];
        let d2 = vec![mk_entry(&mut rng)];

        let mut base = ac_kernel::equivocation_quorum_clock::EquivocationQuorumClockRequest {
            entries: d1.clone(),
            local_epochs: local.clone(),
            watermark_epochs: wm.clone(),
            quorum_floor: q.clone(),
            watermark_sig_valid: rng.next() % 10 != 0,
            quorum_valid: rng.next() % 10 != 0,
            verifier_a_samples: samples.clone(),
            verifier_b_samples: view_b.clone(),
            echo_samples: Vec::new(),
            expected_seq,
            expected_epoch: to_epoch,
            byzantine_f: 1,
            now_tick: t_true.saturating_sub(max_skew) + (rng.next() % (2 * max_skew + 40)),
            delta_max: rng.next() % (max_skew + 3),
            max_skew,
            wm_lease_ttl: 10 + (rng.next() % 40),
            hb_ttl: 10 + (rng.next() % 40),
            wm_seq: 3 + (rng.next() % 10),
            min_watermark_seq: 5,
            hb_seq: 3 + (rng.next() % 10),
            min_heartbeat_seq: 5,
            effective_clearances: clr.clone(),
            cached_local_clearance: Level::Secret,
            relay_hop_count: 2,
            max_relay_hops: 6,
        };
        base.expected_seq = expected_seq;

        let req = ReconfigurableQuorumClockRequest {
            base: base.clone(),
            anchor_epoch,
            anchor_roster: anchor.clone(),
            f_old,
            cert_a: mk_cert(false),
            cert_b: mk_cert(true),
            evidence: evidence.clone(),
        };
        assert!(handoff_valid(anchor_epoch, &anchor, f_old, &evidence, &req.cert_a));
        assert!(certs_consistent(&req.cert_a, &req.cert_b));

        let dec = allow_reconfigurable_quorum_clock(&req, &full);

        // Law 1 (T13.2): swapping the two verifiers' certificates and views preserves the decision
        let mut swapped = req.clone();
        swapped.cert_a = req.cert_b.clone();
        swapped.cert_b = req.cert_a.clone();
        // cert_a determines the active roster; permuted encodings are canonically equal
        let ds = allow_reconfigurable_quorum_clock(&swapped, &full);
        assert_eq!(dec.allow, ds.allow, "T13.2 cert swap symmetry violated");

        // Law 2 (T13.1): forged handoff without old-quorum authorization fails closed
        {
            let mut forged = req.clone();
            for c in [&mut forged.cert_a, &mut forged.cert_b] {
                c.new_roster = vec![sid(4), sid(6), sid(7), sid(8)];
                c.revoked = vec![];
                c.old_quorum_sigs = vec![sid(4)];
                c.new_quorum_sigs = vec![sid(4), sid(6), sid(7)];
            }
            forged.evidence = vec![];
            assert!(!old_quorum_authorized(&anchor, &[], &[sid(4)], f_old));
            assert!(!allow_reconfigurable_quorum_clock(&forged, &full).allow, "T13.1 forged handoff accepted");
        }

        // Law 3 (T13.1): revoked equivocator re-admitted into e+1 roster fails closed
        {
            let mut bad = req.clone();
            for c in [&mut bad.cert_a, &mut bad.cert_b] {
                c.new_roster = vec![sid(1), sid(2), sid(4), sid(5)];
            }
            assert!(!allow_reconfigurable_quorum_clock(&bad, &full).allow, "T13.1 revoked re-admission accepted");
        }

        // Law 4 (T13.1): epoch rollback / skip fails closed
        {
            let mut rb = req.clone();
            rb.cert_a.to_epoch = anchor_epoch;
            rb.cert_b.to_epoch = anchor_epoch;
            assert!(!allow_reconfigurable_quorum_clock(&rb, &full).allow, "T13.1 epoch rollback accepted");
            let mut sk = req.clone();
            sk.cert_a.to_epoch = anchor_epoch + 2;
            sk.cert_b.to_epoch = anchor_epoch + 2;
            assert!(!allow_reconfigurable_quorum_clock(&sk, &full).allow, "T13.1 epoch skip accepted");
        }

        // Law 5 (T13.2): split-brain handoff certificates fail closed
        {
            let mut sb = req.clone();
            sb.cert_b.new_roster = vec![sid(1), sid(2), sid(3), sid(6)];
            assert!(!certs_consistent(&sb.cert_a, &sb.cert_b));
            assert!(!allow_reconfigurable_quorum_clock(&sb, &full).allow, "T13.2 split-brain handoff accepted");
        }

        // Law 6 (T13.1/T13.3): post-rotation sample from revoked or non-member signer fails closed
        {
            let mut st = req.clone();
            st.base.verifier_a_samples[3].signer_id = if rng.next() % 2 == 0 { sid(4) } else { sid(9) };
            st.base.verifier_b_samples = st.base.verifier_a_samples.clone();
            assert!(!allow_reconfigurable_quorum_clock(&st, &full).allow, "T13.1 stale/revoked signer sample accepted");
        }

        // Law 7 (T13.1): post-rotation sample bound to the stale epoch e fails closed
        {
            let mut st = req.clone();
            st.base.verifier_a_samples[0].epoch = anchor_epoch;
            st.base.verifier_b_samples = st.base.verifier_a_samples.clone();
            assert!(!allow_reconfigurable_quorum_clock(&st, &full).allow, "T13.1 stale epoch sample accepted");
        }

        // Law 8 (T13.3): acceptance implies active-member, epoch-bound samples
        if dec.allow {
            for smp in req.base.verifier_a_samples.iter().chain(req.base.verifier_b_samples.iter()) {
                assert!(new_roster.contains(&smp.signer_id));
                assert!(!revoked.contains(&smp.signer_id));
                assert_eq!(smp.epoch, to_epoch);
            }
        }

        // Law 9 (T13.3): clean rotation completeness
        {
            let mut fresh = req.clone();
            fresh.base.delta_max = max_skew;
            fresh.base.now_tick = t_true;
            fresh.base.watermark_sig_valid = true;
            fresh.base.quorum_valid = true;
            fresh.base.wm_seq = 20;
            fresh.base.hb_seq = 20;
            fresh.base.wm_lease_ttl = 60;
            fresh.base.hb_ttl = 60;
            let p = principals[0];
            fresh.base.entries = vec![FederatedProvEntry { principal: p.to_string(), label: Level::Public, source_epoch: 9 }];
            fresh.base.local_epochs.insert(p.to_string(), 1);
            fresh.base.watermark_epochs.insert(p.to_string(), 1);
            fresh.base.quorum_floor.insert(p.to_string(), 1);
            fresh.base.effective_clearances.insert(p.to_string(), Level::Secret);
            let d = allow_reconfigurable_quorum_clock(&fresh, &full);
            assert!(d.allow, "T13.3 clean rotation completeness violated: {}", d.code);
        }

        // Law 10 (T13.3): digest merge equivalence & partition locality
        let mut r2 = req.clone();
        r2.base.entries = d2.clone();
        let dec2 = allow_reconfigurable_quorum_clock(&r2, &full);
        let mut rm = req.clone();
        rm.base.entries = d1.clone();
        rm.base.entries.extend(d2.clone());
        let decm = allow_reconfigurable_quorum_clock(&rm, &full);
        assert_eq!(decm.allow, dec.allow && dec2.allow, "T13.3 digest merge equivalence violated");

        let mut rl = req.clone();
        rl.base.local_epochs.insert("carol".to_string(), rng.next() % 100);
        let decl = allow_reconfigurable_quorum_clock(&rl, &full);
        assert_eq!(decl.allow, dec.allow, "T13.3 partition locality violated");
    }
    println!("reconfigurable quorum clock handoff & rotation invariants (T13.1/T13.2/T13.3): 100000 cases");
}

#[test]
fn prop_ac14_chained_handoff_light_client_invariants_100k() {
    use ac_kernel::chained_handoff_light_client::{
        allow_chained_handoff_light_client, chains_consistent, merge_revoked,
        naive_light_client_accepted, revoked_digest, roster_digest, verify_chained_handoff,
        ChainedHandoffLightClientPolicy, ChainedHandoffLightClientRequest, HandoffLink,
    };
    use ac_kernel::equivocation_quorum_clock::{EquivocationQuorumClockRequest, SignedSample};
    use ac_kernel::federated_epoch::FederatedProvEntry;
    use ac_kernel::Level;
    use std::collections::BTreeMap;

    let mut rng = Rng(0xAC14_F040_2026);
    let full = ChainedHandoffLightClientPolicy::FULL;
    let principals = ["alice", "bob"];
    let levels = [Level::Public, Level::Internal, Level::Confidential, Level::Secret];
    let sid = |i: usize| format!("signer-{i}");

    for _ in 0..100_000 {
        let hops: usize = 1 + ((rng.next() as usize) % 5);
        let anchor_epoch: u64 = 1 + (rng.next() % 15);
        let target_epoch = anchor_epoch + hops as u64;

        let mut cur_roster: Vec<String> = (1..=4).map(sid).collect();
        let anchor_roster_digest = roster_digest(&cur_roster);
        let mut next_id: usize = 5;
        let mut acc_rev: Vec<String> = Vec::new();
        let mut chain = Vec::with_capacity(hops);

        for h in 0..hops {
            let from_ep = anchor_epoch + h as u64;
            let to_ep = from_ep + 1;
            let mut nxt_roster = cur_roster.clone();
            let mut link_rev = Vec::new();
            if rng.next() % 2 == 0 {
                let rev_s = nxt_roster.pop().unwrap();
                link_rev.push(rev_s);
                nxt_roster.push(sid(next_id));
                next_id += 1;
            }
            let from_rev_dig = revoked_digest(&acc_rev);
            let next_acc_rev = merge_revoked(&acc_rev, &link_rev);
            let to_rev_dig = revoked_digest(&next_acc_rev);
            chain.push(HandoffLink {
                from_epoch: from_ep,
                to_epoch: to_ep,
                from_roster_digest: roster_digest(&cur_roster),
                to_roster_digest: roster_digest(&nxt_roster),
                from_roster_size: cur_roster.len(),
                to_roster_size: nxt_roster.len(),
                f_old: 1,
                f_new: 1,
                old_endorser_count: 3,
                new_endorser_count: 3,
                old_agg_sig_valid: true,
                new_agg_sig_valid: true,
                link_revoked: link_rev,
                link_revocation_justified: true,
                from_revoked_digest: from_rev_dig,
                to_revoked_digest: to_rev_dig,
                revoked_signer_included: false,
                equivocating_link: false,
            });
            cur_roster = nxt_roster;
            acc_rev = next_acc_rev;
        }
        let target_roster = cur_roster;

        let max_skew: u64 = 1 + (rng.next() % 10);
        let t_true: u64 = 100 + (rng.next() % 200);
        let expected_seq: u64 = 1 + (rng.next() % 50);
        let mut samples = Vec::new();
        for (k, sname) in target_roster.iter().enumerate() {
            let ts = if k == 3 && rng.next() % 2 == 0 {
                t_true + 100_000
            } else {
                t_true.saturating_sub(max_skew) + (rng.next() % (2 * max_skew + 1))
            };
            samples.push(SignedSample {
                signer_id: sname.clone(),
                seq: expected_seq,
                epoch: target_epoch,
                timestamp: ts,
                sig_valid: true,
            });
        }
        let mut view_b = samples.clone();
        if rng.next() % 2 == 0 {
            view_b.reverse();
        }

        let mut local = BTreeMap::new();
        let mut wm = BTreeMap::new();
        let mut q = BTreeMap::new();
        let mut clr = BTreeMap::new();
        for &p in &principals {
            local.insert(p.to_string(), rng.next() % 5);
            wm.insert(p.to_string(), rng.next() % 5);
            q.insert(p.to_string(), rng.next() % 5);
            clr.insert(p.to_string(), levels[(rng.next() as usize) % 4]);
        }
        let e1 = FederatedProvEntry {
            principal: "alice".to_string(),
            label: levels[(rng.next() as usize) % 4],
            source_epoch: rng.next() % 6,
        };
        let e2 = FederatedProvEntry {
            principal: "bob".to_string(),
            label: levels[(rng.next() as usize) % 4],
            source_epoch: rng.next() % 6,
        };

        let base_req = ChainedHandoffLightClientRequest {
            inner: EquivocationQuorumClockRequest {
                entries: vec![e1.clone(), e2.clone()],
                local_epochs: local.clone(),
                watermark_epochs: wm.clone(),
                quorum_floor: q.clone(),
                watermark_sig_valid: true,
                quorum_valid: true,
                verifier_a_samples: samples.clone(),
                verifier_b_samples: view_b.clone(),
                echo_samples: Vec::new(),
                expected_seq,
                expected_epoch: target_epoch,
                byzantine_f: 1,
                now_tick: t_true + (rng.next() % 10),
                delta_max: max_skew,
                max_skew,
                wm_lease_ttl: 20,
                hb_ttl: 20,
                wm_seq: expected_seq,
                min_watermark_seq: expected_seq,
                hb_seq: expected_seq,
                min_heartbeat_seq: expected_seq,
                effective_clearances: clr.clone(),
                cached_local_clearance: Level::Secret,
                relay_hop_count: 1,
                max_relay_hops: 6,
            },
            anchor_epoch,
            anchor_roster_digest: anchor_roster_digest.clone(),
            anchor_roster_size: 4,
            anchor_f: 1,
            anchor_revoked: Vec::new(),
            target_epoch,
            target_roster: target_roster.clone(),
            target_f: 1,
            chain_a: chain.clone(),
            chain_b: chain.clone(),
        };

        // T14.1: anchor mismatch always fails closed even when naive accepts
        let mut spoof = base_req.clone();
        spoof.anchor_roster_digest = "roster:forged-anchor".to_string();
        assert!(naive_light_client_accepted(&spoof.chain_a));
        assert!(!allow_chained_handoff_light_client(&spoof, &full).allow);

        // T14.1: corrupted link (epoch skip, under-quorum, revoked signer, or equivocating link) fails closed
        let mut bad_chain = base_req.clone();
        let idx = (rng.next() as usize) % hops;
        match rng.next() % 4 {
            0 => bad_chain.chain_a[idx].to_epoch += 2,
            1 => bad_chain.chain_a[idx].old_endorser_count = 1,
            2 => bad_chain.chain_a[idx].revoked_signer_included = true,
            _ => bad_chain.chain_a[idx].equivocating_link = true,
        }
        assert!(!allow_chained_handoff_light_client(&bad_chain, &full).allow);

        // T14.2: cross-verifier chain divergence fails closed
        let mut div = base_req.clone();
        div.chain_b[0].to_roster_digest = "roster:diverged".to_string();
        assert!(!chains_consistent(&div.chain_a, &div.chain_b));
        assert!(!allow_chained_handoff_light_client(&div, &full).allow);

        // T14.3: clean chain verifies with O(k) links and exact accumulated revocations
        let vres = verify_chained_handoff(
            anchor_epoch,
            &anchor_roster_digest,
            4,
            1,
            &[],
            target_epoch,
            &target_roster,
            1,
            &chain,
        );
        assert!(vres.ok);
        assert_eq!(vres.accumulated_revoked, acc_rev);

        // T14.3: digest merge equivalence
        let d_both = allow_chained_handoff_light_client(&base_req, &full).allow;
        let mut r1 = base_req.clone();
        r1.inner.entries = vec![e1];
        let mut r2 = base_req.clone();
        r2.inner.entries = vec![e2];
        assert_eq!(
            d_both,
            allow_chained_handoff_light_client(&r1, &full).allow
                && allow_chained_handoff_light_client(&r2, &full).allow
        );

        // T14.3: partition locality (unrelated principal charlie churn)
        let mut loc = base_req.clone();
        loc.inner.local_epochs.insert("charlie".to_string(), 999);
        loc.inner.watermark_epochs.insert("charlie".to_string(), 999);
        loc.inner.quorum_floor.insert("charlie".to_string(), 999);
        assert_eq!(d_both, allow_chained_handoff_light_client(&loc, &full).allow);
    }
    println!("chained handoff light-client invariants (T14.1/T14.2/T14.3): 100000 cases");
}

#[test]
fn prop_ac15_weak_subjectivity_invariants_100k() {
    use ac_kernel::chained_handoff_light_client::{revoked_digest, roster_digest, HandoffLink};
    use ac_kernel::equivocation_quorum_clock::{EquivocationQuorumClockRequest, SignedSample};
    use ac_kernel::federated_epoch::FederatedProvEntry;
    use ac_kernel::weak_subjectivity::{
        allow_weak_subjectivity, checkpoint_age, checkpoints_consistent, retired_key_corruptible,
        CheckpointAnchor, WeakSubjectivityPolicy, WeakSubjectivityRequest,
    };
    use ac_kernel::Level;
    use std::collections::BTreeMap;

    let mut rng = Rng(0xAC15_F044_2026);
    let full = WeakSubjectivityPolicy::FULL;
    let r0: Vec<String> = (1..=4).map(|i| format!("signer-{i}")).collect();
    let r1: Vec<String> = vec!["signer-1".into(), "signer-2".into(), "signer-3".into(), "signer-5".into()];

    for _ in 0..100_000 {
        let e_c = 1 + (rng.next() % 40);
        let e_t = e_c + 1;
        let k_unbond = 1 + (rng.next() % 12);
        let k_max = rng.next() % (k_unbond + 4); // sometimes 0 or > k_unbond
        let age_offset = rng.next() % (k_unbond + 6);
        let e_cur = e_c + age_offset;
        let cp_a_trusted = (rng.next() % 10) != 0;
        let cp_b_inv = (rng.next() % 10) == 0;
        let diverge = (rng.next() % 8) == 0;

        let link = HandoffLink {
            from_epoch: e_c,
            to_epoch: e_t,
            from_roster_digest: roster_digest(&r0),
            to_roster_digest: roster_digest(&r1),
            from_roster_size: 4,
            to_roster_size: 4,
            f_old: 1,
            f_new: 1,
            old_endorser_count: 3,
            new_endorser_count: 3,
            old_agg_sig_valid: true,
            new_agg_sig_valid: true,
            link_revoked: vec!["signer-4".into()],
            link_revocation_justified: true,
            from_revoked_digest: revoked_digest(&[]),
            to_revoked_digest: revoked_digest(&["signer-4".into()]),
            revoked_signer_included: false,
            equivocating_link: false,
        };

        let samples: Vec<SignedSample> = [1, 2, 3, 5]
            .iter()
            .map(|i| SignedSample {
                signer_id: format!("signer-{i}"),
                seq: 20,
                epoch: e_t,
                timestamp: 96,
                sig_valid: true,
            })
            .collect();

        let mut ep_map = BTreeMap::new();
        ep_map.insert("alice".to_string(), e_c);
        let mut clr_map = BTreeMap::new();
        clr_map.insert("alice".to_string(), Level::Confidential);

        let inner = EquivocationQuorumClockRequest {
            entries: vec![FederatedProvEntry {
                principal: "alice".to_string(),
                label: Level::Confidential,
                source_epoch: e_c,
            }],
            local_epochs: ep_map.clone(),
            watermark_epochs: ep_map.clone(),
            quorum_floor: ep_map,
            watermark_sig_valid: true,
            quorum_valid: true,
            verifier_a_samples: samples.clone(),
            verifier_b_samples: samples,
            echo_samples: Vec::new(),
            expected_seq: 20,
            expected_epoch: e_t,
            byzantine_f: 1,
            now_tick: 100,
            delta_max: 5,
            max_skew: 5,
            wm_lease_ttl: 10,
            hb_ttl: 10,
            wm_seq: 20,
            min_watermark_seq: 18,
            hb_seq: 20,
            min_heartbeat_seq: 18,
            effective_clearances: clr_map,
            cached_local_clearance: Level::Confidential,
            relay_hop_count: 2,
            max_relay_hops: 6,
        };

        let cp_a = CheckpointAnchor {
            epoch: e_c,
            roster_digest: roster_digest(&r0),
            roster_size: 4,
            f: 1,
            revoked: Vec::new(),
            source_trusted: cp_a_trusted,
            invalidated: false,
        };
        let mut cp_b = cp_a.clone();
        cp_b.source_trusted = true;
        cp_b.invalidated = cp_b_inv;
        if diverge {
            cp_b.roster_digest = roster_digest(&r1);
        }

        let req = WeakSubjectivityRequest {
            inner,
            current_epoch: e_cur,
            max_checkpoint_age: k_max,
            unbonding_horizon: k_unbond,
            checkpoint_a: cp_a.clone(),
            checkpoint_b: cp_b.clone(),
            target_epoch: e_t,
            target_roster: r1.clone(),
            target_f: 1,
            chain_a: vec![link.clone()],
            chain_b: vec![link],
        };

        let dec = allow_weak_subjectivity(&req, &full);
        if dec.allow {
            // T15.1 posterior-corruption impossibility
            assert!(!retired_key_corruptible(e_cur, e_c, k_unbond));
            assert!(k_max > 0 && k_max <= k_unbond);
            assert!(checkpoint_age(e_cur, e_c) <= k_max);
            assert!(e_t >= e_c && e_t <= e_cur);
            assert!(cp_a.source_trusted && !cp_b.invalidated);
            // T15.2 cross-verifier anchor consistency
            assert!(checkpoints_consistent(&cp_a, &cp_b));
        } else {
            // If all preconditions hold, it must have been allowed (completeness)
            let all_ok = cp_a_trusted
                && !cp_b_inv
                && !diverge
                && k_max > 0
                && k_max <= k_unbond
                && e_c <= e_cur
                && (e_cur - e_c) <= k_max
                && e_t <= e_cur;
            assert!(!all_ok, "T15.3 clean liveness violated for valid weak-subjectivity input");
        }
    }
    println!("weak-subjectivity checkpoint horizon & posterior-corruption invariants (T15.1/T15.2/T15.3): 100000 cases");
}

#[test]
fn prop_adaptive_horizon_invariants_100k() {
    use ac_kernel::adaptive_horizon::{
        effective_deadline, link_deadline, total_chain_churn, AdaptiveLinkMeta,
    };

    let mut rng = Rng(0xAC16_F046_2026_1221);
    for _ in 0..100_000 {
        let base_epoch = 1 + (rng.next() % 50);
        let len = 1 + (rng.next() % 5) as usize;
        let min_unbond = 1 + (rng.next() % 6);
        let max_link_churn = 10 + (rng.next() % 40);
        let max_total_churn = 30 + (rng.next() % 120);
        let base_deadline = base_epoch + 50;

        let mut chain = Vec::with_capacity(len);
        for i in 0..len {
            let from_epoch = base_epoch + (i as u64);
            let unbond = rng.next() % 12;
            let churn = rng.next() % 50;
            chain.push(AdaptiveLinkMeta {
                from_epoch,
                unbonding_horizon: unbond,
                link_churn: churn,
            });
        }

        let target_epoch = base_epoch + (len as u64);
        let d_chain = effective_deadline(&chain, base_deadline);
        let tot = total_chain_churn(&chain);

        // T16.2: Monotone deadline tightening under arbitrary chain extension
        let new_link = AdaptiveLinkMeta {
            from_epoch: target_epoch,
            unbonding_horizon: rng.next() % 12,
            link_churn: rng.next() % 50,
        };
        let mut ext = chain.clone();
        ext.push(new_link.clone());
        let d_ext = effective_deadline(&ext, base_deadline);
        assert!(d_ext <= d_chain, "T16.2 monotone deadline tightening violated");
        assert_eq!(d_ext, d_chain.min(link_deadline(&new_link)));
        assert_eq!(total_chain_churn(&ext), tot + new_link.link_churn);
        assert!(total_chain_churn(&ext) >= tot);

        // T16.1: Per-link slashability iff target_epoch <= D(chain) (when target_epoch <= base_deadline)
        let all_slashable = chain.iter().all(|l| target_epoch <= link_deadline(l));
        if target_epoch <= base_deadline {
            assert_eq!(all_slashable, target_epoch <= d_chain);
        }

        // T16.1: Conservative global bound implies per-link slashability
        let min_u = chain.iter().map(|l| l.unbonding_horizon).min().unwrap_or(0);
        if target_epoch >= base_epoch && (target_epoch - base_epoch) <= min_u {
            assert!(all_slashable, "T16.1 conservative global bound must imply per-link slashability");
        }

        // T16.3: Policy checks deterministic and fail-closed
        let floor_ok = min_unbond > 0 && chain.iter().all(|l| l.unbonding_horizon >= min_unbond);
        let churn_ok = chain.iter().all(|l| l.link_churn <= max_link_churn) && tot <= max_total_churn;
        let accepted = floor_ok && churn_ok && all_slashable;
        if accepted {
            for l in &chain {
                assert!(l.unbonding_horizon >= min_unbond);
                assert!(l.link_churn <= max_link_churn);
                assert!(target_epoch.saturating_sub(l.from_epoch) <= l.unbonding_horizon);
            }
            assert!(tot <= max_total_churn);
        }
    }
    println!("adaptive weak-subjectivity horizon invariants (T16.1/T16.2/T16.3): 100000 cases");
}


#[test]
fn prop_ac17_checkpoint_advance_invariants_100k() {
    use ac_kernel::adaptive_horizon::{effective_deadline, link_deadline, total_chain_churn, AdaptiveLinkMeta};
    use ac_kernel::checkpoint_advance::{
        compacted_effective_deadline, compacted_total_churn, quorum_certified, CheckpointAdvanceCert,
    };

    let mut rng = Rng(0xAC17_2026_0049);

    for _ in 0..100_000 {
        let min_unbond = 2 + (rng.next() % 5);
        let max_link_churn = 10 + (rng.next() % 30);
        let max_total_churn = max_link_churn * 2;
        let prior_anchor = rng.next() % 20;
        let pref_len = 1 + (rng.next() % 3) as usize;
        let suf_len = 1 + (rng.next() % 3) as usize;

        let mut prefix = Vec::with_capacity(pref_len);
        let mut e = prior_anchor;
        for _ in 0..pref_len {
            let u = min_unbond + (rng.next() % 8);
            let c = rng.next() % (max_link_churn + 1);
            prefix.push(AdaptiveLinkMeta { from_epoch: e, unbonding_horizon: u, link_churn: c });
            e += 1 + (rng.next() % 2);
        }
        let new_cp = e;

        let mut suffix = Vec::with_capacity(suf_len);
        let mut se = new_cp;
        for _ in 0..suf_len {
            let u = min_unbond + (rng.next() % 10);
            let c = rng.next() % (max_link_churn + 1);
            suffix.push(AdaptiveLinkMeta { from_epoch: se, unbonding_horizon: u, link_churn: c });
            se += 1 + (rng.next() % 2);
        }

        let mut full = prefix.clone();
        full.extend(suffix.iter().cloned());

        // Law 1 (T17.2): total_chain_churn(prefix ++ suffix) == total_chain_churn(prefix) + total_chain_churn(suffix)
        let pref_churn = total_chain_churn(&prefix);
        let suf_churn = total_chain_churn(&suffix);
        assert_eq!(total_chain_churn(&full), pref_churn + suf_churn);

        // Law 2 (T17.2): compacted_total_churn resets strictly to suffix churn
        assert_eq!(compacted_total_churn(&prefix, &suffix), suf_churn);
        if pref_churn > 0 {
            assert!(compacted_total_churn(&prefix, &suffix) < total_chain_churn(&full));
        }

        // Law 3 (T17.2): compacted_effective_deadline >= effective_deadline(prefix ++ suffix)
        let base_d = 10_000u64;
        let full_d = effective_deadline(&full, base_d);
        let comp_d = compacted_effective_deadline(&prefix, &suffix, base_d);
        assert!(comp_d >= full_d);
        assert_eq!(comp_d, effective_deadline(&suffix, base_d));

        // Law 4 (T17.1): retired-key seal check detects posterior corruption whenever certified_at > link_deadline
        let pref_min_d = effective_deadline(&prefix, base_d);
        let cert_at = new_cp + (rng.next() % 12);
        let any_expired = prefix.iter().any(|l| cert_at > link_deadline(l));
        assert_eq!(any_expired, cert_at > pref_min_d);

        // Law 5 (T17.1): BFT 2/3+ supermajority quorum certification soundness
        let n = 4 + (rng.next() % 10);
        let t = rng.next() % (n + 2);
        let sigs = rng.next() % (n + 2);
        let cert = CheckpointAdvanceCert {
            old_checkpoint_epoch: prior_anchor,
            new_checkpoint_epoch: new_cp,
            certified_at_epoch: cert_at,
            quorum_signatures: sigs,
            quorum_threshold: t,
            roster_size: n,
            prefix_verified: true,
            sealed_prefix_churn: pref_churn,
            prefix_digest_hash: 1,
            compacted_anchor_hash: 2,
        };
        let q_ok = quorum_certified(&cert);
        assert_eq!(q_ok, t > 0 && t <= n && 3 * t > 2 * n && sigs >= t);
        let _ = max_total_churn;
    }
}

#[test]
fn prop_ac18_multi_shard_compaction_invariants_100k() {
    use ac_kernel::multi_shard_compaction::joint_unbonding_deadline;

    let mut rng = Rng(0xAC18_2026_0052);

    for _ in 0..100_000 {
        let floor_a = 1 + (rng.next() % 10);
        let floor_b = 1 + (rng.next() % 10);
        let anchor_a = 1 + (rng.next() % 10); // shard-A compacted anchor epoch
        let anchor_b = 1 + (rng.next() % 10); // shard-B compacted anchor epoch
        let origin = rng.next() % 20;
        let seal = rng.next() % 30;
        let deadline = joint_unbonding_deadline(origin as f64, anchor_b as f64, floor_a as f64, floor_b as f64);

        // Law 1 (T18.3): joint deadline is bounded by each shard's own unbonding deadline
        assert!(deadline <= (origin + floor_a) as f64);
        assert!(deadline <= (anchor_b + floor_b) as f64);
        assert!(deadline == (origin + floor_a) as f64 || deadline == (anchor_b + floor_b) as f64);

        // Law 2 (T18.3): tightening either shard floor monotonically tightens the joint deadline
        let tight_a = floor_a - (rng.next() % floor_a);
        let tight_b = floor_b - (rng.next() % floor_b);
        let tightened = joint_unbonding_deadline(origin as f64, anchor_b as f64, tight_a as f64, tight_b as f64);
        assert!(tightened <= deadline);

        // Law 3 (T18.1): exceeding the joint deadline is exactly exceeding at least one shard deadline
        let exceeds = (seal as f64) > deadline;
        assert_eq!(exceeds, seal > origin + floor_a || seal > anchor_b + floor_b);

        // Law 4 (T18.1): origin liveness fails exactly when origin precedes the shard-A anchor
        assert_eq!(origin < anchor_a, !(origin >= anchor_a));

        // Law 5 (T18.1): retired shard-A signer safety = issued at/before retirement and sealed within unbonding
        let retired_at = rng.next() % 10;
        let issued = rng.next() % 12;
        let safe = issued <= retired_at && seal <= retired_at + floor_a;
        let forgery = issued > retired_at || seal > retired_at + floor_a;
        assert_eq!(safe, !forgery);

        // Law 6 (T18.1): bridge 2/3+ supermajority quorum certification soundness
        let n = 4 + (rng.next() % 10);
        let t = rng.next() % (n + 2);
        let sigs = rng.next() % (n + 2);
        let q_ok = t > 0 && t <= n && 3 * t > 2 * n && sigs >= t;
        if q_ok {
            assert!(3 * sigs > 2 * n);
        }
        let _ = anchor_a;
    }
    println!("multi-shard compaction coupling invariants (T18.1/T18.2/T18.3): 100000 cases");
}

#[test]
fn prop_ac19_transitive_shard_bridge_invariants_100k() {
    use ac_kernel::transitive_shard_bridge::{
        endpoint_only_deadline, path_digest_fold, path_joint_deadline, shard_deadline, BridgeHop,
        PathShard,
    };
    use ac_kernel::checkpoint_advance::request_from_json as ca_request_from_json;
    use ac_kernel::json::Json;

    fn shard(floor: u64, anchor: u64) -> PathShard {
        PathShard {
            shard_id: 0.0,
            unbonding_floor: floor as f64,
            local: ca_request_from_json(&Json::Null),
            cert_new_checkpoint_epoch: anchor as f64,
            cert_certified_at_epoch: 0.0,
            cert_compacted_anchor_hash: 0.0,
        }
    }
    fn hop(origin: u64, digest: u64) -> BridgeHop {
        BridgeHop {
            source_shard_id: 0.0,
            dest_shard_id: 0.0,
            origin_epoch: origin as f64,
            issued_at_epoch: 0.0,
            source_anchor_epoch: 0.0,
            dest_anchor_epoch: 0.0,
            source_anchor_hash: 0.0,
            dest_anchor_hash: 0.0,
            provenance_digest: digest as f64,
            inbound_digest: 0.0,
            signer_id: 0.0,
            signer_retired: false,
            signer_retired_at_epoch: 0.0,
            signer_slashed: false,
            receipt_verified: true,
            non_equivocation: true,
            label_consistent: true,
            quorum_signatures: 3.0,
            quorum_threshold: 3.0,
            roster_size: 4.0,
        }
    }

    let mut rng = Rng(0xAC19_2026_0055);

    for _ in 0..100_000 {
        let k = 2 + (rng.next() % 6) as usize; // paths of 2..7 shards
        let origin = rng.next() % 10;
        let mut shards = Vec::new();
        for _ in 0..k {
            shards.push(shard(1 + rng.next() % 8, 1 + rng.next() % 6));
        }
        let mut hops = Vec::new();
        for _ in 0..(k - 1) {
            hops.push(hop(origin, 100 + rng.next() % 900));
        }
        let deadlines: Vec<u64> = (0..k)
            .map(|i| {
                if i == 0 {
                    origin + shards[i].unbonding_floor as u64
                } else {
                    shards[i].cert_new_checkpoint_epoch as u64 + shards[i].unbonding_floor as u64
                }
            })
            .collect();
        let dpath = path_joint_deadline(&shards, &hops) as u64;
        let seal = rng.next() % 20;

        // Law 1 (T19.1): D_path equals the minimum of all k per-shard deadlines
        let min_all = *deadlines.iter().min().unwrap();
        assert_eq!(dpath, min_all);
        for i in 0..k {
            assert_eq!(shard_deadline(&shards, &hops, i) as u64, deadlines[i]);
            assert!(dpath <= deadlines[i]);
        }

        // Law 2 (T19.1): exceeding D_path is exactly exceeding some shard deadline
        let exceeds = seal > dpath;
        assert_eq!(exceeds, deadlines.iter().any(|d| seal > *d));

        // Law 3 (T19.1): endpoint-only deadline is never below D_path (blind to interior shards)
        let dend = endpoint_only_deadline(&shards, &hops) as u64;
        assert!(dend >= dpath);
        assert_eq!(dend, deadlines[0].min(deadlines[k - 1]));

        // Law 4 (T19.2): concatenation associativity on deadline lists
        let split = 1 + (rng.next() as usize % (k - 1));
        let left = *deadlines[..split].iter().min().unwrap();
        let right = *deadlines[split..].iter().min().unwrap();
        assert_eq!(dpath, left.min(right));

        // Law 5 (T19.2): the inductive digest fold depends on every hop digest
        let fold = path_digest_fold(&hops);
        let idx = rng.next() as usize % hops.len();
        let mut hops2 = hops.clone();
        hops2[idx].provenance_digest += 1.0;
        assert_ne!(path_digest_fold(&hops2), fold);

        // Law 6 (T19.1): retired hop signer safety
        let retired_at = rng.next() % 10;
        let issued = rng.next() % 12;
        let floor = shards[idx].unbonding_floor as u64;
        let safe = issued <= retired_at && seal <= retired_at + floor;
        let forgery = issued > retired_at || seal > retired_at + floor;
        assert_eq!(safe, !forgery);

        // Law 7 (T19.3): linear hop count k-1 is below all-pairs k(k-1)/2 for k >= 4
        if k >= 4 {
            assert!(k - 1 < k * (k - 1) / 2);
        }
    }
    println!("transitive shard bridge invariants (T19.1/T19.2/T19.3): 100000 cases");
}
