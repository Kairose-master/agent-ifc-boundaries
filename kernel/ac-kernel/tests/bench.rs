//! Microbenchmark of the Rust reference monitor on the 40 AML-001 vectors.
//! Run with: cargo test --release --offline --test bench -- --nocapture
use ac_kernel::{json, preset, vectors};
use std::fs;
use std::hint::black_box;
use std::time::Instant;

fn pct(sorted: &[u64], p: f64) -> u64 {
    let idx = ((sorted.len() as f64 - 1.0) * p).round() as usize;
    sorted[idx]
}

#[test]
fn bench_allow_latency() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../conformance/vectors/aml-001-vectors.json");
    let doc = json::parse(&fs::read_to_string(path).unwrap()).unwrap();
    let now = doc.get("nowMs").and_then(|x| x.as_f64()).unwrap();
    let reqs: Vec<_> = doc.get("vectors").and_then(|x| x.as_arr()).unwrap().iter()
        .map(|v| vectors::request_from_input(v.get("input").unwrap(), now)).collect();
    let b3 = preset("B3").unwrap();

    // warm-up
    for _ in 0..2_000 { for r in &reqs { black_box(ac_kernel::evaluate(black_box(r), &b3)); } }

    // Per-decision samples: each sample times one evaluate() call.
    let rounds = 2_500usize;
    let mut samples: Vec<u64> = Vec::with_capacity(rounds * reqs.len());
    let mut per_vector: Vec<Vec<u64>> = vec![Vec::new(); reqs.len()];
    for _ in 0..rounds {
        for (i, r) in reqs.iter().enumerate() {
            let t0 = Instant::now();
            let d = ac_kernel::evaluate(black_box(r), &b3);
            let dt = t0.elapsed().as_nanos() as u64;
            black_box(d);
            samples.push(dt);
            per_vector[i].push(dt);
        }
    }
    // Batched throughput measurement (amortizes timer overhead).
    let batch_iters = 20_000usize;
    let t0 = Instant::now();
    for _ in 0..batch_iters { for r in &reqs { black_box(ac_kernel::evaluate(black_box(r), &b3)); } }
    let batch_total_ns = t0.elapsed().as_nanos() as f64;
    let mean_batch_ns = batch_total_ns / (batch_iters * reqs.len()) as f64;

    // Timer overhead calibration.
    let mut timer: Vec<u64> = (0..10_000).map(|_| { let t = Instant::now(); t.elapsed().as_nanos() as u64 }).collect();
    timer.sort_unstable();

    samples.sort_unstable();
    let (p50, p95, p99) = (pct(&samples, 0.50), pct(&samples, 0.95), pct(&samples, 0.99));
    let min = samples[0];
    let max = samples[samples.len() - 1];
    let mean = samples.iter().map(|&x| x as f64).sum::<f64>() / samples.len() as f64;
    let profile = if cfg!(debug_assertions) { "debug" } else { "release" };

    let mut vec_json = String::new();
    for (i, pv) in per_vector.iter_mut().enumerate() {
        pv.sort_unstable();
        if i > 0 { vec_json.push_str(",\n"); }
        vec_json.push_str(&format!("    {{\"index\": {}, \"p50Ns\": {}, \"p95Ns\": {}, \"p99Ns\": {}}}", i, pct(pv, 0.5), pct(pv, 0.95), pct(pv, 0.99)));
    }
    let out = format!(
        "{{\n  \"kernel\": \"ac-kernel\",\n  \"policy\": \"B3\",\n  \"profile\": \"{}\",\n  \"vectors\": {},\n  \"samples\": {},\n  \"latencyNs\": {{\"min\": {}, \"p50\": {}, \"p95\": {}, \"p99\": {}, \"max\": {}, \"mean\": {:.1}}},\n  \"latencyUs\": {{\"p50\": {:.3}, \"p95\": {:.3}, \"p99\": {:.3}}},\n  \"batchedMeanNsPerDecision\": {:.1},\n  \"timerOverheadP50Ns\": {},\n  \"perVector\": [\n{}\n  ]\n}}\n",
        profile, reqs.len(), samples.len(), min, p50, p95, p99, max, mean,
        p50 as f64 / 1000.0, p95 as f64 / 1000.0, p99 as f64 / 1000.0,
        mean_batch_ns, pct(&timer, 0.5), vec_json
    );
    println!("ac-kernel B3 latency [{}]: p50={} ns, p95={} ns, p99={} ns, mean={:.1} ns, batched mean={:.1} ns/decision, samples={}",
        profile, p50, p95, p99, mean, mean_batch_ns, samples.len());
    if !cfg!(debug_assertions) {
        let outp = if let Ok(custom) = std::env::var("AC_BENCH_OUT") {
            std::path::PathBuf::from(custom)
        } else if std::env::var("AC_BENCH_UPDATE").ok().as_deref() == Some("1") {
            std::path::PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/bench-results.json"))
        } else {
            std::env::temp_dir().join("ac-kernel-bench-results.json")
        };
        fs::write(&outp, out).unwrap();
        println!("wrote {}", outp.display());
    }
    assert!(p50 > 0 || mean_batch_ns > 0.0);
}
