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
