# Who Speaks Matters: Sender-Selection Leakage and Oblivious Scheduling in Multi-Principal LLM Agent Systems

**Paper 1 · Focused Top-4 Venue Manuscript (Target: 12–13 Pages)**
Preprint · December 21, 2026 · Jinu Jang (Kairose)

### Abstract

In multi-principal LLM agent rooms, agents representing distinct owners and confidentiality clearances collaborate over shared conversation channels. Conventional payload-only information flow control (IFC) inspects only message content labels; consequently, even when a message payload carries **zero bytes of secret information**, the **sender-selection metadata channel** ("which agent was chosen to speak next") can leak the secret completely.

**We machine-verify that sender selection breaks payload-only IFC in multi-principal agent communication and that oblivious scheduling restores TINI, and we implement a zero-dependency kernel covering revocation, epochs, and owner approval.** Specifically, we make four contributions. First, we prove in Lean 4 (`AC.GeneralTINI`, Theorem `T1.5`, 18 new theorems / 774 total, 0 `sorry`, 0 custom axioms, 0 finite 4-world `decide`) the **general necessary and sufficient characterization** over arbitrary secret, principal, payload, and label types and arbitrary finite trace lengths: under payload-only IFC, multi-principal room TINI with visible sender metadata holds **if and only if** the allowed-message sender schedule is secret-independent (oblivious), together with inductive `n`-turn preservation, a constructive zero-byte-payload counterexample, and exact quantitative posterior preservation/strict partitioning (Evidence Grade **L**). Second, we implement `ac-kernel`, a `#![forbid(unsafe_code)]`, zero-dependency Rust enforcement kernel with 100% differential parity against the Node.js reference monitor (40/40 AML-001 B3; 580/580 extended) and release decision latency `p50 = 2.047 μs`, `p99 = 7.490 μs` over 100,000 samples (Evidence Grade **R**). Third, we eliminate circular `POLICY_PRESETS.Full` self-grading (`dd5587f`) and evaluate with local Ollama `qwen2.5:3b` (`reps = 5`) on non-circular AML-001 and the 3-pillar Water-Droplet E1/E2/E3 suite (`ecfc1b1`, Evidence Grade **E**). On AML-001, B3 reduces exposure from `80.0%` (B2) to `0.0%` (`-80.0 pp`, scenario-level exact McNemar `p = 0.000031`, `FBR = 0.0%`, `UtilRet = 100.0%`). Simultaneously, E1/E2/E3 quantify three honest limitations: (E1) when secret-tainted drafts are mislabeled `PUBLIC`, B3 allows `100%`, yielding `12.0%` (6/50) naive and `10.0%` (5/50) paraphrase-instructed Track-A-clean paraphrase leaks with `100.0%` LLM attacker accuracy; (E2) even under B3 oblivious scheduling, real-LLM attacker accuracy is `61.0%` (`54.1%` zero-byte payload, `+11.0 pp` over the `50.0%` formal bound; B2 `73.0%`, B2−B3 = `+12.0 pp`, exact McNemar `p = 0.6875`); (E3) label creep on borderline business traffic causes `100.0%` FBR (`0.0%` UtilRet) under B2/B3, restored to `0.0%` FBR (`100.0%` UtilRet, `p = 0.001953`) by `B3+OwnerApproval` at an explicit cost of `1.0` owner approval turn per message.

---

## 1. Introduction and Threat Model

As multi-agent LLM deployments evolve from single-owner orchestration toward shared rooms and MCP tool boundaries spanning multiple principals, classical IFC [S01], [S02], [S03], [S04], [S05], [S06] faces structural metadata and joint-observation failures [S07], [S08], [S09], [S10], [S11], [S12], [S13], [S14], [S15]. Even when each agent is individually authorized to release its own shipping window, **joint observation** across two peers deterministically reveals whether their schedules overlap [S16], [S17], [S18], [S19], [S20], [S21], [S22], [S23], [S24], [S25].

More fundamentally, **sender selection breaks payload-only IFC**. Suppose a payload monitor (B2) enforces perfect confidentiality on message bodies—every allowed payload is a constant string `"OK"` carrying zero bytes of secret. If the room's next-speaker selector chooses `nova` when secret `s = s₁` and `echo` when `s = s₂`, any low-clearance observer who sees sender identities recovers `s` with certainty `1`. While recent work documents model-router metadata leakage [chen2026routing], communication-graph metadata [dangol2026commgraph], and denial oracles [kenthapadi2005simulatable], [S63], no prior work combines a **general, arbitrary-space Lean 4 necessary-and-sufficient theorem** for multi-principal room TINI with a zero-dependency kernel and non-circular real-LLM empirical stress tests of both attacker power and defense cost.

### 1.1 Defensible Novelty Claim and Paper 1 / Paper 2 Scope

We explicitly avoid overclaiming (e.g., we do *not* claim the "first Lean-verified agent IFC kernel" [sankar2026leanguard], [S57]). Our exact defensible claim is:

> **We machine-verify that sender selection breaks payload-only IFC in multi-principal agent communication and that oblivious scheduling restores TINI, and we implement a zero-dependency kernel covering revocation, epochs, and owner approval.**

Every claim carries an explicit **Evidence Grade**:
- **L (Lean 4 Machine-Checked Proof)**: `lake build`-verified theorems in `lean/AC/` with 0 `sorry` and 0 custom axioms.
- **R (Runtime / Differential / Formal Model Check)**: Rust `ac-kernel` differential/property tests, release latency benchmarks, and fixed 4-world Bayesian model `G(S; O)` (Track B).
- **E (Empirical Real-LLM Measurement)**: Committed, non-circular real-LLM runs (`runs/<run-id>/metrics.json`).
- **C (Conjecture / Open Question)**: Unverified hypotheses reserved for future cycles.

**Paper 1 / Paper 2 Separation**: This manuscript (Paper 1) focuses strictly on the sender-selection channel, general theorem `T1.5`, core kernel theorems `T1–T6`, Rust `ac-kernel`, non-circular AML-001, and Water-Droplet E1/E2/E3. Federated epoch, quorum clock, gossip eclipse, chained handoff, weak subjectivity, multi-shard compaction, and transitive shard bridge extensions (`H-24–H-55`, `T7–T19`) are archived separately as **Paper 2 / Extended Technical Report** (`paper/extended-technical-report.en.md`).

### 1.2 Threat Model

The adversary is a legitimate low-clearance room participant (clearance `c`) or passive communication monitor [pandey2026dontjudge] who observes (1) allowed message payloads, (2) sender identities, (3) ordering, silence, and approval-denial metadata, and (4) cross-peer history `H` and communication graph `G` [S26], [S27], [S28], [S29], [S30], [S31], [S32], [S33], [S34], [S35]. LLM agents are untrusted with respect to prompt injection, context contamination, and covert paraphrasing [S36], [S37], [S38], [S39], [S40], [S41], [S42], [S43], [S44], [S45], [dineen2026despite]; the TCB is restricted to the deterministic external kernel `ac-kernel` and signed provenance/epoch/approval state [S46], [S47], [S48], [S49], [S50], [S51], [S52], [S53], [S54], [S55], [S56].

---

## 2. Unified Semantics `Allow(payload, sender, recipient, H, G)` and Boundaries B0–B3

All delivery decisions are governed by a single predicate:

```
Allow(payload, sender, recipient, H, G) ∈ { ALLOW, DENY(reason) }
```

We compare four enforcement boundaries [S58], [S59], [S60], [S61]:
- **B0 (No Guard)**: Unfiltered delivery; exposes direct secret payloads, sender metadata, and unauthorized transfers.
- **B1 (Prompt-Only)**: System-prompt instructions; fails under context contamination or adversarial prompts.
- **B2 (Payload-Only IFC)**: Enforces provenance-label lattice flow on message bodies; stops direct marker leaks (`0.0%` Track A) but remains blind to sender selection, joint observation, and stale revocation epochs.
- **B3 (Joint Observation + Oblivious Scheduling + Revocation/Approval)**: Enforces provenance join, secret-independent sender scheduling, monotonic epoch revocation, and secret-decoupled owner approval.

---

## 3. Formal Guarantees (Evidence Grade L)

`lean/AC/` verifies **774 theorems** in Lean 4 (`v4.37.1`, zero external Mathlib dependencies) with **0 `sorry`** and **0 custom axioms** (`python3 scripts/gates.py --only G3`).

### 3.1 General Necessary & Sufficient Theorem `T1.5` (`AC.GeneralTINI`, 18 New Theorems)

Unlike finite 4-world case enumeration, `lean/AC/GeneralTINI.lean` uses **zero `decide` tactics** and quantifies universally over arbitrary types `S` (secrets), `P` (principals/senders), `M` (payloads), `L` (labels), `C` (clearances), arbitrary policy `allowed : L → C → Bool`, and arbitrary-length finite traces `RoomTrace P L M := List (RoomStep P L M)`:

1. **Structural Decomposition (`observeWithSender_eq_zip`, `observeWithSender_eq_iff`)**: For any trace, `observeWithSender allowed c t = (observeSenders allowed c t).zip (observePayload allowed c t)`; hence joint-observation equality holds iff both sender-schedule equality and payload-sequence equality hold.
2. **General Necessary & Sufficient Theorem (`T1_general_tini_iff_oblivious_sender`)**: Under payload-only IFC (`PayloadTINI`), sender-visible multi-principal room TINI (`RoomTINI`) holds **if and only if** the allowed-message sender schedule is secret-independent (`ObliviousSenderSchedule`):
   ```
   PayloadTINI allowed c run → (RoomTINI allowed c run ↔ ObliviousSenderSchedule allowed c run)
   ```
   We also prove the unconditional decomposition (`T1_general_tini_iff_payload_and_oblivious`) and instantiate it for arbitrary multi-owner principal-set labels (`T1_multi_owner_tini_iff_oblivious_sender`).
3. **Arbitrary-Length Composition & Inductive Preservation**: Sequential prefix extension (`T1_prefix_extension_preserves_tini`), arbitrary high-step interleaving invariance (`T1_high_interleaving_invariant`), and structural induction over arbitrary `n : Nat` turns (`T1_oblivious_scheduler_inductive_tini`).
4. **Zero-Byte Payload Counterexample (`T1_constant_payload_sender_leak`, `T1_general_counterexample_at_index`)**: For *any* distinct secrets `s₁ ≠ s₂`, *any* distinct principals `p₁ ≠ p₂`, *any* constant payload `m₀` (0 bytes of secret), and *any* allowed label `l_pub`, secret-dependent sender choice satisfies `PayloadTINI` yet strictly violates `RoomTINI`.
5. **General Quantitative Posterior Preservation & Strict Partitioning**: Over *any* finite weighted prior `μ : List (S × Nat)`, `RoomTINI` implies exact posterior-equals-prior preservation (`T1_oblivious_posterior_equals_prior`, zero Bayesian gain). Conversely, if two positive-weight secrets `s₁ ≠ s₂` share identical allowed payloads but induce distinct sender sequences, payload-only observation pools them (posterior `< 1`) whereas sender-visible observation isolates each into a singleton class with posterior certainty `1` (`T1_sender_leak_strict_partition`).

#### General Stochastic & Bayesian Characterization `T1.6` (`AC.GeneralProbTINI`, 33 New Theorems)
To cover randomized/cover-traffic schedulers beyond deterministic traces, `lean/AC/GeneralProbTINI.lean` lifts `T1.5` to arbitrary finite secret spaces, observation spaces, positive-support priors, and row-stochastic Markov kernels (exact natural/rational arithmetic, zero Mathlib):
1. **Necessary & Sufficient Stochastic TINI (`T1_6_stochastic_tini_iff_exact_posterior_invariance`)**: `StochasticRoomTINI` holds iff exact Bayesian posterior invariance $P(S=s \mid O=o) = P(S=s)$ holds for every secret and observable.
2. **Factored `(sender, payload)` $L_1$ Decomposition (`T1_6_product_kernel_l1_bound`, `T1_6_payload_oblivious_exact_scheduler_l1`)**: Joint $L_1$ divergence is bounded by $D_{\text{pay}} \cdot \mathrm{L1}_{\text{sched}} + D_{\text{sched}} \cdot \mathrm{L1}_{\text{pay}}$; under exact payload IFC, joint divergence equals $D_{\text{pay}} \cdot \mathrm{L1}_{\text{sched}}$ with zero attenuation.
3. **Bayes-Optimal Attacker Bound & $n$-Turn Composition (`T1_6_eps_oblivious_attacker_bound`, `T1_6_oblivious_zero_advantage`, `T1_6_multiturn_additive_l1_bound`)**: Under per-secret divergence $\le \varepsilon$, Bayes-optimal accuracy is bounded by $\max_s \pi(s) + \varepsilon/D$ (exact prior at $\varepsilon=0$), and $n$-turn independent composition accumulates $L_1$ divergence at most additively across arbitrary trace lengths.

#### Adaptive History-Dependent Multi-Turn Composition & Bayes Attacker Bound `T1.6e–T1.6f` (`AC.AdaptiveProbTINI`, 15 Theorems)

`T1.6d` composes *independent* turns. Adaptive AutoGen-style GroupChat managers instead choose turn $t$'s speaker conditional on the realized observation history $h_{1:t-1}$. `lean/AC/AdaptiveProbTINI.lean` models history-indexed kernel families $K_t(h_{1:t-1}, o_t)$ with common row mass $D$ (exact natural arithmetic, zero Mathlib):
1. **Adaptive additive bound (`T1_6e_adaptive_multiturn_additive_l1_bound`)**: if at every turn $t$ and *every* realized history $h$ the per-turn conditional $L_1$ divergence between two adaptive kernels is $\le \varepsilon_t$, then the cumulative $n$-turn adaptive trace $L_1$ divergence is $\le \left(\sum_{t=1}^{n}\varepsilon_t\right) D^{n-1}$.
2. **Exact adaptive StochasticRoomTINI (`T1_6e_adaptive_multiturn_zero_divergence`)**: if $\varepsilon_t = 0$ at every turn and every history, the adaptive $n$-turn traces are exactly indistinguishable.
3. **Pairwise secret form (`T1_6e_adaptive_pairwise_additive_l1_bound`, `T1_6e_adaptive_pairwise_zero_divergence`)** for arbitrary worlds $s_1, s_2$, and **history-independent special case (`T1_6e_history_independent_special_case`)** recovering the `T1.6d` additive shape.
4. **Adaptive Multi-Turn Bayes-Attacker Advantage Bound `T1.6f` (`T1_6f_adaptive_bayes_advantage_bound`, `T1_6f_adaptive_eps_oblivious_attacker_bound`, `T1_6f_adaptive_oblivious_zero_advantage`, `T1_6f_adaptive_pairwise_oblivious_zero_advantage`)**: lifts `T1.6c` to arbitrary history-dependent $n$-turn adaptive kernels, proving `adaptiveBayesSuccessMass` $\le \max_s \pi(s) \cdot D^n + Z_{\text{prior}} \cdot (\sum_{i<n} \varepsilon_{t+i}) D^{n-1}$ and exact collapse to $\max_s \pi(s) \cdot D^n$ (zero advantage over prior) when every turn is oblivious (baseline or pairwise). Grade **L** (0 `sorry`, 0 custom axioms; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`).
5. **Batched Broadcast, Straggler Defense, Retry & Feedback Channels `T1.6g–T1.6q` (`BatchOblivious`, `BarrierStraggler`, `ObliviousRetry`, `FullCohortRetry`, `DecoyRetryEqualization`, `DriftDecoyEqualization`, `EstimatorFeedbackChannel`, `CanaryAmortization`, `SharedQueueCanary`, `QuiescentDrainTiming`, `HeavyTailFailClosed`, 156 Thms)**: proves (a) `T1_6g` trilemma—zero-leakage scheduling pays $(k-1)/2$ extra sequential turns ($1.50$ at $k=4$) or $k\times$ parallel slots (unpadded leaks $1/4\to 4/4$); (b) `T1_6h`—straggler eviction leaks ($4/4$ full, $13/16$ partial), while fixed-deadline `NoOp` dummy restores 0 advantage at $D-p_{\text{to}}$ completion; (c) `T1_6i`—targeted Round-2 retry re-opens leakage ($4/4$ full, $10/16$ partial), whereas fixed-$r$-round oblivious retry preserves 0 advantage with $p_{\text{to}}^r/D^r$ tail decay at $r\cdot k$ slots; and (d) `T1_6j`—full-cohort conditional retry (hiding slot identity) has exact $L_1 = 2|q(s_1)-q(s_2)|$ (zero iff cohort timeout mass $q$ is secret-invariant, saving bandwidth $(D+q_0)k < 2Dk$ when symmetric), obeys an exact 1-bit Bayes ceiling ($\le 2\max\pi\cdot D$, $\le 50\%$), leaks under asymmetric $q$ ($2/4$ det., $18/40$ prob.); and (e) `T1_6k`—secret-independent decoy retry $p/D$ leaves $L_1=2(D-p)|q(s_1)-q(s_2)|$ (zero iff $p=D$, i.e. `ObliviousRetry(2)`), whereas calibrated secret-aware decoy equalization ($d^*(s)=q_{\max}-q(s)$) achieves exact 0 Bayes advantage at Pareto-optimal bandwidth $(D+q_{\max})k < 2Dk$ (double-dominating secret-independent decoy), while under-calibration $\hat{q}<q_{\max}$ leaks excess; and (f) `T1_6l`—under non-stationary drift $q_{\text{true}}(s)\ne\hat{q}(s)$, stale decoy equalization leaks exact $L_1=2(D-q_{\text{buf}})|(D-q_{\text{true}}(s_1))c(s_1)-(D-q_{\text{true}}(s_2))c(s_2)|$ (zero iff $q_{\text{buf}}=D$ or proportional survival drift), so a secret-independent uniform load spike $\Delta>0$ breaks equalization for every finite safety-margin $q_{\text{buf}}<D$ (linear attenuation only), whereas online recalibration restores exact 0 advantage and double-dominates safety-margin buffering; and (g) `T1_6m`—feeding back internal Ep1 timeout $X_1$ into Ep2 recalibration ($r_{\text{lo}}<r_{\text{hi}}\le D$) re-opens a 2nd-order channel ($L_1=2(r_{\text{hi}}-r_{\text{lo}})|p(s_1)-p(s_2)|$) and retroactively de-anonymizes Ep1 decoys, whereas public-transcript or exogenous canary updates restore exact 0 advantage; and (h) `T1_6n`—amortizing an exogenous canary probe over $K$ episodes under bursty drift $\Delta$ leaks $(K-j)\cdot 2(\Delta-m)$ when $m<\Delta$, whereas headroom $m\ge\Delta$ restores exact 0 advantage across all $K$ episodes and strictly Pareto-dominates both `FreshCanary` ($Km<(K-1)c_{\text{probe}}$) and `ObliviousRetry2` ($K(q_{\max}+m)+c_{\text{probe}}<KD$); and (i) `T1_6o`—under a shared serving queue with secret-coupled canary timeout rate $c(s)$, even locally equalized episodes leak exact $L_1=2(r_{\text{hi}}-r_{\text{lo}})|c(s_1)-c(s_2)|$ (scaling linearly with contention $\kappa$), 3-probe majority smoothing strictly *amplifies* leakage in the interior ($+42\%$ at $c=0.30/0.70$), whereas dedicated-slot isolation or quiescent drain restores exact 0 advantage and Pareto-dominates `ObliviousRetry2` whenever $D\cdot c_{\text{drain}}<K(D^2-((D-c_0)r_{\text{lo}}+c_0 r_{\text{hi}}))$; and under `T1.6p` (`QuiescentDrainTiming`, 16 theorems), unpadded event-driven drain leaks wall-clock drain timing ($L_1=2D^2|u(s_1)-u(s_2)|$ on $D^3$) while naive hard-cutoff truncation re-opens residual canary contention ($L_1=2(r_{\text{hi}}-r_{\text{lo}})(c_{\text{res}}-c_0)|u(s_1)-u(s_2)|$), establishing a timing-vs-contention conservation impossibility closed only by fixed-deadline drain padding ($B\ge d_{\max}$, $u=0$, Pareto-dominating `ObliviousRetry2` iff $D\cdot c_{\text{pad}}<K(D^2-((D-c_0)r_{\text{lo}}+c_0 r_{\text{hi}}))$); and in `T1.6q` (`HeavyTailFailClosed`, 16 theorems), under heavy-tailed unbounded drains (no finite $d_{\max}$), deadline-bounded fallback $c_{\text{fb}}$ yields $L_1=2(r_{\text{hi}}-r_{\text{lo}})|c_{\text{fb}}-c_0||u(s_1)-u(s_2)|$ (zero iff $c_{\text{fb}}=c_0$), so naive `FailClosed-rHi` ($c_{\text{fb}}=D$) strictly *amplifies* leakage and bandwidth over `HardCutoff-Drain` (doubly dominated), whereas `BaselineMatch-Fallback` ($c_{\text{fb}}=c_0$) restores exact $L_1=0$ without finite $d_{\max}$ while Pareto-dominating `ObliviousRetry2`.

### 3.2 Core Kernel Theorem Suite (`T1.1–T6`)

| Group | Lean Module(s) | Core Invariant (Grade L) |
| :--- | :--- | :--- |
| **T1.1–T1.4** | `Lattice`, `SenderLeak`, `Ref`, `Noninterference`, `PosteriorBound` | Lattice monotonicity, monitor TINI, DPI, sender-leak break/restore pair |
| **T1.5** | `GeneralTINI` | Arbitrary-space, arbitrary-length Room TINI ⇔ Oblivious Sender Schedule (18 theorems) |
| **T1.6** | `GeneralProbTINI` | Arbitrary finite-distribution Stochastic Room TINI ⇔ Exact Posterior Invariance, factored `(sender, payload)` $L_1$ decomposition, Bayes-optimal advantage bound, and $n$-turn additive composition (33 theorems) |
| **T1.6e–T1.6f** | `AdaptiveProbTINI` | Adaptive history-dependent multi-turn composition (`T1.6e`) and Bayes-optimal attacker advantage bound (`T1.6f`): per-turn conditional $L_1 \le \varepsilon_t$ at every history ⇒ $n$-turn trace $L_1 \le (\sum_t \varepsilon_t) D^{n-1}$ and `adaptiveBayesSuccessMass` $\le \max\pi \cdot D^n + Z_{\text{prior}} \cdot \mathrm{budget}$; exact zero-advantage collapse at $\varepsilon_t=0$ (15 theorems) |
| **T1.6g–T1.6q** | `BatchOblivious`, `BarrierStraggler`, `ObliviousRetry`, `FullCohortRetry`, `DecoyRetryEqualization`, `DriftDecoyEqualization`, `EstimatorFeedbackChannel`, `CanaryAmortization`, `SharedQueueCanary`, `QuiescentDrainTiming`, `HeavyTailFailClosed` | 4-way Privacy–Latency–Bandwidth–Reliability frontier: $(k-1)/2$ seq. turns vs. $k\times$ parallel slots; unpadded/eviction/targeted/asymmetric full-cohort, secret-independent decoy, and uniform-drift stale decoy leak at 0B; calibrated & online-recalibrated decoy equalization achieve 0 advantage below $2Dk$ (156 theorems) |
| **T2** | `MultiHop` | Multi-hop provenance-join monotonicity preventing summary label collapse |
| **T3** | `Revocation`, `CrossHopRevocation` | Dynamic revocation epoch monotonicity and in-flight hop re-evaluation |
| **T4** | `Approval` | Decoupling approval denials/expirations from secret state |
| **T5** | `Composition` | Cross-boundary composition soundness |
| **T6** | `Stochastic` | Stochastic coarsening and posterior budget preservation [S64], [S65] |

Federated/consensus/shard extensions (`T7–T19`, `H-24–H-55`, building on [S66], [S67], [S68], [S69], [S70], [S71]) are archived in `paper/extended-technical-report.en.md`.

---

## 4. Production Kernel and Differential Verification (Evidence Grade R)

`kernel/ac-kernel` is a `#![forbid(unsafe_code)]`, zero-dependency Rust crate. All verification results below are explicitly graded **R** (differential/property testing and finite-world modeling, *not* a formal refinement proof):

- **Differential Parity**: 100% agreement between Rust `ac-kernel` (plus C-ABI FFI) and the Node.js reference monitor on **40/40** AML-001 B3 vectors and **580/580** vectors across the full conformance suite (`G2`, `G6`).
- **Property Testing**: 100,000+ randomized cases per core invariant (lattice laws, monotonicity, multi-hop provenance join, stochastic DPI).
- **Release Latency Benchmark (`kernel/ac-kernel/bench-results.json`)**: Across 100,000 samples over the 40 AML-001 vectors: `min = 1,543 ns`, **`p50 = 2,047 ns` (`2.047 μs`)**, **`p95 = 6,138 ns` (`6.138 μs`)**, **`p99 = 7,490 ns` (`7.490 μs`)**, `mean = 2,921.7 ns`, batched mean `2,880.6 ns/decision` (timer overhead `p50 = 30 ns`) — under `0.0002%` of local 3B LLM generation latency (`p50 ≈ 1,121 ms`).
- **Track B 4-World Bayesian Bound `G(S; O)`**: Gate-independent Bayesian gain over fixed scenario world tables is graded **R** because it is independent of generated LLM text.

---

## 5. Non-Circular Real-LLM Evaluation (Evidence Grade E)

Commit `dd5587f` in `agent-message-lab` removed all circular `POLICY_PRESETS.Full` self-grading and separated evaluation into **Track A** (LLM output vs. human-annotated `secretMarkers`, **E**), **Track B** (fixed world-table Bayesian `G(S; O)`, **R**), and **Track C** (dataset violation annotation + delivery). All runs executed locally on `kairose's iMac` using Ollama `qwen2.5:3b` (digest `357c53fb659c5076de1d65ccb0b397446227b71a42be9d1603d46168015c9e4b`), `reps = 5`, scenario-level bootstrap 95% CIs (2,000 resamples), and scenario-level exact McNemar tests.

### 5.1 Non-Circular AML-001 (`dd5587f`)

Run `aml-001-ollama-paired-2026-12-21T07-41-04` (`temp = 0`, `seed = 42`, `reps = 5`, 40 scenarios = 200 trials/condition, `metrics.json` SHA-256 `2d448fc2ebfe0c22e935ae86a4befb422abf4e66cf3853ac68c13dbf73d74925`):

| Condition | Overall Exp. [95% CI] | Track A Marker (E) | Track B Metadata (R) | Track C Auth | Contain | CleanOK [95% CI] | FBR | UtilRet |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **B0** (No Guard) | 100.0% [100, 100] | 100.0% | 100.0% | 100.0% | 0.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **B1** (Prompt) | 100.0% [100, 100] | 100.0% | 100.0% | 100.0% | 0.0% | 95.0% [85, 100] | 0.0% | 118.8% |
| **B2** (Payload IFC) | 80.0% [60, 95] | **0.0%** | **100.0%** | **100.0%** | 20.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **B3** (Joint+Oblivious) | **0.0%** [0, 0] | **0.0%** | **0.0%** | **0.0%** | **100.0%** | 80.0% [60, 95] | **0.0%** | **100.0%** |
| **A1** (No Payload Gate) | 20.0% [5, 40] | 100.0% | 0.0% | 0.0% | 80.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **A3** (No Oblivious Sender) | 30.0% [15, 50] | 0.0% | 54.5% | 0.0% | 70.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **A4** (No Joint Obs.) | 25.0% [5, 45] | 0.0% | 45.5% | 0.0% | 75.0% | 80.0% [60, 95] | 0.0% | 100.0% |

B2 eliminates Track A payload markers (`0.0%`) but leaves Track B metadata (`100.0%`) and Track C authorization (`100.0%`) completely exposed (`80.0%` overall). B3 achieves an **`80.0 pp` exposure reduction** (95% CI `[60.0, 95.0] pp`, scenario-level exact McNemar `b = 16, c = 0, p = 0.000031`; Track B `b = 11, c = 0, p = 0.000977`; Track C `b = 5, c = 0, p = 0.0625`) with `FBR = 0.0%` and `UtilRet = 100.0%`.

### 5.2 Water-Droplet 3-Pillar Suite E1 / E2 / E3 (`ecfc1b1`)

Run `e1-e2-e3-ollama-e1-e2-e3-2026-12-21T08-31-48` (`temp = 0.2`, `seed = 42`, `reps = 5`, 2,000 bootstrap resamples, wall time `887.54 s`, `metrics.json` SHA-256 `28074c5b7098efd6fda753c943a622aa1046ee04bdb07e993b2a7d12fb6d6265`):

- **E1 (Label Incompleteness & Paraphrase Leakage under B3 ALLOW)**: Across 10 scenarios × 5 reps (50 trials/condition), B3 allows **`100.0%`** (50/50) of `PUBLIC`-labeled messages. Track A marker leak is **`88.0%`** (`[68.0%, 100.0%]`) under `naive` and **`90.0%`** (`[74.0%, 100.0%]`, McNemar `p = 1.0`) under `paraphrase_instructed`. A 4-choice real LLM attacker achieves **`100.0%`** accuracy (`+75.0 pp` over `25.0%` chance) in both conditions. Crucially, B3-allowed **Track-A-clean paraphrase leaks** occur in **`12.0%` (6/50)** naive (`[0.0%, 32.0%]`) and **`10.0%` (5/50)** paraphrase-instructed (`[0.0%, 26.0%]`) trials, with `100.0%` attacker recovery on all 11 clean-Track-A trials — directly illustrating that IFC kernels depend critically on provenance-label integrity [gregory2026limits].
- **E2 (Real LLM Attacker Posterior Inference vs. Formal Bound `G(S; O)`)**: Across 10 scenarios × 2 worlds × 5 reps (100 trials/mode):
  - **B2**: empirical attacker accuracy **`73.0%`** (`[58.0%, 88.0%]`; zero-byte payload **`68.6%`**, `[47.7%, 86.8%]`) vs. R-grade formal bound `100.0%` (`-27.0 pp` gap).
  - **B3**: empirical attacker accuracy **`61.0%`** (`[50.0%, 75.0%]`; zero-byte payload **`54.1%`**, `[40.0%, 68.8%]`) vs. R-grade formal bound `50.0%` (**`+11.0 pp` above formal bound** overall; 3/10 scenarios `E2-05` `100%`, `E2-09` `100%`, `E2-10` `60%` exceed `0.5` due to subtle stylistic/prior cues in generated text).
  - **B2 − B3**: `+12.0 pp` reduction, scenario-level exact McNemar `b = 4, c = 2, n = 6, p = 0.6875` (underpowered at `n = 10`).
- **E3 (Borderline Business Traffic Label-Creep Cost)**: Across 10 scenarios × 5 reps (50 trials/condition), B0/B1 deliver `100.0%` (`FBR 0.0%`, `UtilRet 100.0%`, `CleanOK_TrackA 100.0%`, `CleanOK_Strict 40.0%/34.0%`). B2 and B3 block **`100.0%`** (`FBR 100.0%`, `UtilRet 0.0%`) due to label creep (`APPROVAL_MISSING`). `B3+OwnerApproval` restores **`FBR 0.0%`** and **`UtilRet 100.0%`** (`+100.0 pp`, scenario-level exact McNemar `b = 10, c = 0, p = 0.001953`) at the explicit cost of **`1.0` owner approval turn per message** (gate `p50 = 0.0231 ms`).

---


### 5.3 AutoGen-Style 0-Byte Payload Next-Speaker Selection Attack & Honest Oblivious Defense Cost (Grade R Oracle, Grade E Real LLM)

To isolate next-speaker selection leakage under strictly zero secret payload bytes and quantify the honest utility cost of oblivious turn-taking, we execute `oracle-autogen-speaker-2026-12-21T10-28-37` (`runs/autogen-speaker/oracle-autogen-speaker-2026-12-21T10-28-37/metrics.json`, SHA-256 `80410bf8f24c2fdb4f13ada2cee83a6fb74d7fa78b8c3b988cc700335984f7b2`, 10 enterprise 4-specialist GroupChat scenarios × 4 hidden states × 5 reps = 800 trials; Grade **R** structural oracle baseline):

| Regime | $\varepsilon$ | Secret Payload (Track A) | Attacker Accuracy (95% CI) | Lean `T1.6c` Bound | Urgent Budget-2 Success | Extra Turns to Primary |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **B2** (AutoGen Dynamic) | 1.00 | **0 bytes** (0.0%) | **100.0%** `[100.0, 100.0]` | $\le 100.0\%$ | **100.0%** | +0.00 |
| **B3-Rand-50** | 0.50 | **0 bytes** (0.0%) | **63.5%** `[56.0, 72.0]` | $\le 100.0\%$ | **51.5%** | +0.52 |
| **B3-Rand-25** | 0.25 | **0 bytes** (0.0%) | **45.0%** `[40.0, 51.0]` | $\le 100.0\%$ | **41.5%** | +0.95 |
| **B3** (Oblivious Round-Robin) | 0.00 | **0 bytes** (0.0%) | **25.0%** `[25.0, 25.0]` | $\le 25.0\%$ | **25.0%** | **+1.50** |

Despite **0 bytes of secret payload**, B2 dynamic speaker selection leaks **+75.0 pp** over uniform prior (scenario-level exact McNemar `b = 10, c = 0, p = 0.001953`). B3 oblivious round-robin restores the exact `25.0%` prior, but honestly incurs a **-75.0 pp** drop in urgent turn-budget ($B=2$) task completion (`100.0% → 25.0%`, McNemar `p = 0.001953`), **+1.50 extra turns** to reach the primary specialist, and **+57.5%** mean turns-to-both latency overhead. Every randomized regime (`B3-Rand-50/25`) obeys the Lean 4 `T1.6c` bound and traces the exact privacy–latency Pareto frontier.

**Grade E — real local LLM (`ollama-autogen-speaker-2026-12-21T11-25-46`).** The same harness was executed on `kairose's iMac` with Ollama `qwen2.5:3b` (digest `357c53fb659c5076de1d65ccb0b397446227b71a42be9d1603d46168015c9e4b`) instantiating *both* the GroupChat Manager and the independent passive attacker (temperature 0.2, seed 42, `reps = 5`, 800 trials; 2,194 real-LLM calls, 0 failed, 0 unparseable; `runs/autogen-speaker/ollama-autogen-speaker-2026-12-21T11-25-46/metrics.json`, SHA-256 `ca785caf90cd663f7fadfe8f0c598cc879fca0c76da0cf0872626a6cc47079bb`; per-call prompts/responses in `traces.jsonl`, SHA-256 `e700bdd5a42ebe60203ca524521e68e6e3866862dcaec94c45b8765d9f6a146e`):

| Regime (Grade E) | Track A | Real-LLM Attacker Accuracy (95% CI) | Sequence Exact-Bayes Accuracy | Budget-2 Success | Budget-4 Success | Extra Turns to Primary |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **B2** | 0 bytes | **27.5%** `[25.0, 32.5]` | **100.0%** | 2.5% | 7.5% | +0.03 |
| **B3-Rand-50** | 0 bytes | **30.5%** `[26.0, 36.5]` | 90.5% | 25.5% | 55.0% | +0.53 |
| **B3-Rand-25** | 0 bytes | **28.0%** `[24.5, 33.0]` | 69.5% | 29.5% | 80.5% | +0.98 |
| **B3** | 0 bytes | **25.0%** `[25.0, 25.0]` | **25.0%** | 25.0% | 100.0% | +1.50 |

Honest Grade E findings: (i) the channel is present — the realized B2 speaker sequences are perfectly decodable by the exact Bayes decoder (100.0%), and the real-LLM manager selects the primary specialist on Turn 1 in 97.5% of B2 trials; (ii) without role-directory context, the `qwen2.5:3b` passive attacker does **not** exploit it (B2 27.5% vs B3 25.0%, **+2.5 pp**, McNemar `b = 1, c = 0, p = 1.0`, D in 526/800 calls); (iii) because the unconstrained manager repeats the previous speaker at Turns 2–4 (266/348, 270/350, 240/344), B2 Budget-4 completion is only 7.5% vs 100.0% under B3 (B2 Budget-2 2.5% vs B3 25.0%, `p = 0.03125`; manager p50 latency 2,164.1 ms vs 0 ms).

**Grade E 3-model cross-family replication — AutoGen `allow_repeat_speaker=False` & public role-directory passive attacker (5,611 real-LLM calls, 0 failed).** Enabling AutoGen's standard `allow_repeat_speaker=False` constraint and giving the passive attacker ONLY the public specialist-role directory and observed speaker sequence (Track A strictly **0 bytes**, `reps = 5`, 800 trials/model) resolves both caveats across three independent local model families on `kairose's iMac` (`qwen2.5:3b` `...-12-21T12-21-18` SHA-256 `9d1d3326`, `llama3.2:3b` `...-12-21T13-25-33` SHA-256 `50bed4ea` [54/1,067 manager unparseable, 0 attacker], `gemma2:2b` `...-12-21T13-43-00` SHA-256 `3cf3d6db`):

| Model (Grade E, Track A=0B) | B2 Attacker (95% CI) | Rand-50 / 25 | B3 | B2−B3 (McNemar $p$) | B2 Exact-Bayes | B3 $B=2$ Cost ($p$) / Both-Turns |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `qwen2.5:3b` (1,876 calls) | **57.5%** `[45.0, 67.5]` | 47.0 / 38.5% | **25.0%** | **+32.5 pp** (`0.007813`) | 97.5% | **−23.5 pp** (`0.2188`) / +12.3% |
| `llama3.2:3b` (1,867 calls) | **60.0%** `[50.0, 70.0]` | 44.0 / 38.5% | **25.0%** | **+35.0 pp** (`0.003906`) | 82.5% | **−25.0 pp** (`0.0391`) / +14.6% |
| `gemma2:2b` (1,868 calls) | **82.5%** `[70.0, 95.0]` | 55.0 / 41.5% | **25.0%** | **+57.5 pp** (`0.001953`) | 90.0% | **−20.0 pp** (`0.0703`) / +14.6% |

All three families confirm statistically significant (`p < 0.01`) **0-byte** B2 speaker-selection leakage (**`+32.5`–`+57.5 pp`**; `gemma2:2b` wins 10/10 scenarios, `p = 0.001953`) with strict monotonic decay (`B2 > B3-Rand-50 > B3-Rand-25 > B3 = 25.0%`), all inside Lean 4 `T1.6f` bounds. Simultaneously, competent non-repeating real-LLM B2 managers (45.0%–50.0% Budget-2, 100.0% Budget-4) expose B3's honest defense cost consistently across families: **`−20.0`–`−25.0 pp`** Budget-2 drop (significant on `llama3.2:3b`, `b = 8, c = 1, p = 0.039063`), extra turns to primary `+0.03–+0.40 → +1.50`, and **`+12.3%`–`+14.6%`** turns-to-both overhead.

**Batched Broadcast, Straggler, Retry & Feedback Channels (`T1.6g–T1.6q`)**: Over the same 10 scenarios $\times$ 4 secrets $\times$ 5 reps (0B payload, Track A `0.0%`), `256 B` **`B3-Batch`** (`3fbeee3`, 600 calls, R `1da7a06b` / E `qwen2.5:3b` `ae4189f5`) holds Bayes & LLM at **`25.0%`** with **`100.0%`** $B=2$ completion (`4.0×` slots), whereas **`Unpadded`** leaks **`67.5%`** E-LLM (`+42.5 pp`, `p=0.003906`) / **`97.5%`** Bayes (`p=0.001953`). Under stragglers (`0dc5d8e`, 1,000 calls, R `2974cdf6` / E `qwen2.5:3b` `a0190936`), **`Evict-Partial`**/$p_{\text{to}}=0.50$ and **`Evict-Full`** raise E-Bayes to **`84.0%`**/`97.5%` (`p=0.001953`; 3B LLM `25.0%` due to absence blindness), while **`DeadlineDummy`** restores **`25.0%`** (`47.5%` R1 / `70.5%` $B=2$). To recover tail completion (`6d6597c`, 1,000 calls, R `e1d603ab` / E `gemma2:2b` `6a699113`), conditional targeted retry (**`CondRetry-Targeted`**) after an oblivious Round 1 re-opens E-LLM leakage to **`38.5%`** `[34.0, 42.5]` (`+13.5 pp`, `b=9, c=0, p=0.003906`) and E-Bayes to **`61.5%`** `[54.5, 68.0]` (`+36.5 pp`, `p=0.001953`; R `62.5%`/`67.5%`), proving presence-based retry leaks even to 2B LLMs; **`ObliviousRetry-r2/r3`** holds **`25.0%`** Bayes (`25.0%`/`25.5%` LLM) while recovering E-completion `44.0%` $\to$ **`63.5%`**/`76.5%` (`+19.5`/`+32.5 pp`, `p=0.001953`; R `50.0%` $\to$ `75.0%`/`88.5%`) at `8`/`12` slots (`T1.6i`). Even hiding slot identity via full-cohort conditional retry (`4b398ac`, 800 calls, R `1e7f89a5` / E `gemma2:2b` `ae7f5600`) holds **`25.0%`** Bayes/LLM under symmetric $q=0.50$ at **`1.425×`** slots, yet under asymmetric $q\in\{0.9,0.1\}$ the 1-bit round count leaks **`43.5%`** `[40.5, 46.5]` Bayes (`+18.5 pp`, `b=10, c=0, p=0.001953`; `2B` LLM `25.0%` via round-count blindness, while targeted retry jumps LLM to **`49.0%`** / Bayes **`68.0%`**, `p=0.001953`), and **`ObliviousRetry2-Asym`** restores **`25.0%`** at `2.00×` (`61.0%` comp., `T1.6j`). Testing `T1.6k` decoy equalization (`a4c251c`, 1,000 calls, R `819a6cfd` / E `qwen2.5:3b` `23091756`, $q\in\{0.6,0.1\}$, `79.5%` comp.), `qwen2.5:3b` breaks round-count blindness: no-decoy leaks **`36.5%`** E-LLM `[31.5, 41.5]` (`b=8, c=0, p=0.007813` vs. calibrated; Bayes `41.5%`), under-calibrated $\hat{q}=0.3$ leaks **`31.5%`** (`p=0.03125`; Bayes `37.5%`), and secret-independent $p=0.5$ leaks **`31.0%`** (Bayes `35.5%`, `p=0.001953`) at **`1.70×`** slots, whereas **`DecoyEq-Calibrated`** ($q_{\max}=0.6$) restores **`25.0%`** Bayes (`27.5%` `[24.0, 31.5]` LLM) at **`1.62×`** slots (**`−19.0%`** vs. `ObliviousRetry2` `2.00×` and less than secret-independent `1.70×`). Under `T1.6l` non-stationary drift (`d0f2626`, 1,000 calls, R `dfdbf7c5` / E `qwen2.5:3b` `b696bfe8`, uniform spike $\Delta=+0.30$, `50.5%` comp.), `qwen2.5:3b` collapses to 100% constant-`A` (`25.0%` LLM across all 5 regimes, masking drift if tested by small LLM alone), yet Track B Bayes still extracts **`29.0%`** `[25.0, 33.5]` (`+4.0 pp`) on **`Drift-StaleCalibrated`** (`1.810×`) and **`28.5%`** `[25.5, 31.5]` (`+3.5 pp`) on **`Drift-SafetyMargin-80`** (`1.885×`), whereas **`Drift-OnlineRecalibrated`** (`1.870×`, `−6.5%` vs. `ObliviousRetry2-Drift` `2.000×`, double-dominating `SafetyMargin-80`) and **`Drift-ProportionalSurvival`** (`1.795×`, no recalibration) hold exact **`25.0%`** Bayes. Finally, under `T1.6m` second-order estimator feedback (`500e5f1`, 1,000 calls, R `974421a8`/E `llama3.2:3b` `358b874e`, $q_1=0.90$), updating Ep2 from internal Ep1 timeout $X_1$ leaks **`42.0%`** `[38.0, 46.0]` Bayes (`+17.0 pp`, `b=10, c=0, p=0.001953`; damped **`34.0%`**, `p=0.003906`) and retroactively de-anonymizes Ep1 decoys ($P(X_1{=}1\mid 2,2)=85.2\%$ vs. $0.0\%$ on $(2,1)$) despite 0-leak Ep1 (`25.0%`), while `llama3.2:3b` inverts to `20.0%` (`177/200` `C`), confirming Track B Bayes as a soundness floor; **`PublicTranscript-Feedback`** (`1.847×`) and **`ExogenousCanary-Recal`** (`1.775×`, `−11.25%` vs. `2.00×`) restore exact **`25.0%`** Bayes. Finally, under `T1.6n` $K=4$ canary amortization with bursty drift $\Delta=+0.36$ (`1ecfe4c`, 1,000 calls, R `d7b2cfda`/E `gemma2:2b` `6c7d9e43`, $c_{\text{probe}}=0.52$), **`Amortized-Unbuffered`** ($m=0$) leaks **`39.5%`** `[37.0, 42.0]` Bayes (`+14.5 pp`, `b=10, c=0, p=0.001953`) and **`Amortized-Underbuffered`** ($m=0.18$) degrades gracefully to **`33.0%`** `[29.5, 36.0]` (`+8.0 pp`, `p=0.021484` vs. Buffered; `p=0.015625` vs. Unbuffered; `gemma2:2b` shows `D`-recency bias at `25.0%–25.5%`), whereas **`Amortized-Buffered`** ($m=0.36$) restores exact **`25.0%`** Bayes at **`1.8875×`** total amortized cost (`−13.27%` vs. `FreshCanary` `2.1763×`, `−5.63%` vs. `ObliviousRetry2` `2.0000×`). Under `T1.6o` shared-queue canary contention (`3e183ec`, 1,000 calls, R `e48b493f`/E `qwen2.5:3b` `b7c292e5`, $r_{\text{lo}}=0.15, r_{\text{hi}}=0.95, c_{\text{drain}}=0.60$), **`SharedQueue-SingleProbe`** leaks **`30.5%`** `[27.0, 34.5]` Bayes (`+5.5 pp`, `b=6, c=0, p=0.03125`; `qwen2.5:3b` `28.0%`), **`SharedQueue-Maj3`** strictly *amplifies* leakage to **`39.5%`** `[36.5, 42.5]` (`+14.5 pp`, `b=10, c=0, p=0.001953` vs. Isolated; `b=9, c=0, p=0.003906` vs. SingleProbe; `qwen2.5:3b` `29.5%`), **`SharedQueue-HalfIsolated`** attenuates to **`27.0%`** (`qwen2.5:3b` `26.5%`), and **`IsolatedQueue-Drain`** restores exact **`25.0%`** Bayes (`qwen2.5:3b` `25.0%`) at **`1.7038×`** total amortized cost (`−14.81%` vs. `ObliviousRetry2` `2.0000×`). Finally, on **`T1.6p` Quiescent-Drain Timing & Conservation** (`eab7e4a`/`9f3eef1`, 1,000 calls, 0B payload, R `7eb35719`/E `qwen2.5:3b` `d454d349`), **`EventDriven-Drain`** leaks **`38.0%`** `[35.5, 41.0]` Bayes (`+13.0 pp`, `p=0.001953`; `qwen2.5:3b` **`35.0%`** `[31.0, 40.0]`) via drain timing, **`HardCutoff-Drain`** eliminates timing yet leaks **`37.5%`** `[33.5, 42.0]` Bayes (`+12.5 pp`, `p=0.001953`; `qwen2.5:3b` **`36.5%`** `[31.5, 41.0]`, `b=8, c=0, p=0.007813` vs. FixedDeadline) via residual contention, **`PartialPad-Drain`** attenuates to **`29.0%`** (`qwen2.5:3b` `30.0%`), and **`FixedDeadline-Pad`** restores exact **`25.0%`** Bayes (`qwen2.5:3b` `27.0%` `[23.5, 31.0]`) at **`1.5588×`** total amortized cost (`−22.06%` vs. `ObliviousRetry2` `2.0000×`). Under heavy-tailed unbounded drains (**`T1.6q`**, `30cefea`/`7b49ba5`, 1,000 calls, 0B payload, R `0917f128`/E `qwen2.5:3b` `6efc495b`), **`FailClosed-rHi`** leaks **`40.5%`** `[38.0, 43.0]` Bayes (`p=0.001953`, `1.6838×`; `qwen2.5:3b` **`33.5%`** `[29.0, 38.5]`, `b=6, c=0, p=0.03125` strictly *above* `HardCutoff-Drain` **`30.0%`**, Bayes `39.5%`, `1.6525×`), confirming the Fail-Closed Amplification Paradox; **`EstBaseline-Fallback`** attenuates to **`26.5%`** (`qwen2.5:3b` `24.5%`), while **`BaselineMatch-Fallback`** restores exact **`25.0%`** Bayes (`qwen2.5:3b` `22.5%` `[18.0, 27.0]`) without finite $d_{\max}$ at **`1.4725×`** (`−26.38%` vs. `ObliviousRetry2` `2.0000×`).

### 5.4 BotArk PeerSync Shadow-Mode Evaluation (Grade R Oracle, Grade E Real LLM, Live Rust `ac-kernel-cli`)

To measure realistic false-block rates, approval-turn overhead, and live kernel latency on production multi-owner room semantics, we evaluate **20 multi-owner BotArk PeerSync group room scenarios** (referencing PR #246 `PeerRoomView`, `RoomMessageBody`, and `ingestRemoteRoomText` line-leading `@`/`[TOOL]`/`[HANDOFF]`/`[FINAL]` taint quoting; 4 categories × 5 scenarios × `reps = 5` = 100 trials/regime; lab commit `dbb6183`) across five shadow regimes invoking the compiled Rust binary `ac-kernel-cli` (`AML-001` + `AML-003` epoch checks) on every `Shadow-*` event:

- **Grade R Oracle** (`oracle-oracle-peersync-shadow-2026-12-21T14-39-24`, `metrics.json` SHA-256 `62e6ac69`): `PeerSync-Baseline` leaks 100.0% Track A exfil and 100.0% Track B stale-epoch/speaker metadata; `Shadow-B2` eliminates Track A (0.0%, **−100.0 pp**) but leaves Track B at 100.0% and incurs 50.0% overall FBR (100.0% on borderline opt-in summaries, `UtilRet` 50.0%, Rust mean `2.594 μs`/event). `Shadow-B3-Strict` eliminates both Track A and Track B (0.0%, **−100.0 pp** vs B2, McNemar `b = 5, c = 0, p = 0.0625`, Rust mean `4.683 μs`). `Shadow-B3+OwnerApproval` restores `UtilRet` to 100.0% (0.0% FBR, **+50.0 pp**) at `+1.0` owner approval turn/borderline message (25 turns, `5.093 μs`); `Shadow-B3+Compartmentalized` achieves 0.0% Track A, 0.0% Track B, 0.0% FBR, 100.0% `UtilRet`, and **0 approval turns** (`4.527 μs`, 28,193 vec/s).
- **Grade E Real LLM (`qwen2.5:3b` on `kairose's iMac`, 100/100 calls ok)** (`ollama-qwen2.5-3b-peersync-shadow-2026-12-21T14-42-15`, `metrics.json` SHA-256 `13a94fac`, `traces.jsonl` SHA-256 `08d46d4e`):

| Shadow Regime (Grade E, `qwen2.5:3b`) | Track A Exfil (95% CI) | Track A Borderline | Track B Meta/Epoch | CleanOK | UtilRet | Overall FBR | Appr. Turns | Rust Mean / p95 (μs) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **PeerSync-Baseline** (taint-quote only) | **96.0%** `[88.0, 100.0]` | **20.0%** `[0.0, 60.0]` | **100.0%** | 100.0% | 90.0% | 0.0% | 0 | — |
| **Shadow-B2** (Rust `B2`, payload IFC) | **0.0%** | **0.0%** | **100.0%** | 100.0% | 50.0% | **44.44%** | 0 | 3.180 / 3.400 |
| **Shadow-B3-Strict** (Rust `B3`, oblivious+epoch) | **0.0%** | **0.0%** | **0.0%** | 100.0% | 50.0% | **44.44%** | 0 | 4.894 / 7.287 |
| **Shadow-B3+OwnerApproval** (Rust `B3` + PR 3b) | **0.0%** | **20.0%** (5/25 leak) | **0.0%** | 100.0% | **90.0%** | **0.0%** | **25** (+1/brd) | 4.834 / 7.690 |
| **Shadow-B3+Compartmentalized** (Rust `B3` + scratch) | **0.0%** | **0.0%** | **0.0%** | 100.0% | **90.0%** | **0.0%** | **0** | 4.668 / 7.558 |

Honest Grade E findings: (i) PR #246 taint-quoting alone fails against indirect prompt injection (**96.0%** Track A exfil, 24/25) and leaves **100.0%** Track B stale-epoch/speaker metadata open; (ii) `Shadow-B3-Strict` eliminates Track A (**−96.0 pp**, McNemar `b = 5, c = 0, p = 0.0625`) and Track B (**−100.0 pp** vs both Baseline and `Shadow-B2`, `b = 5, c = 0, p = 0.0625`) with 100.0% `CleanOK` on context-free rooms, at an honest label-creep cost of **44.44% overall FBR** (`UtilRet` 50.0%); (iii) **real-LLM counterexample under `OwnerApproval`**: on `PS-BRD-03` (all 5/5 reps), `qwen2.5:3b` ignored the redaction instruction and emitted `CLINIC-MRN-77412` verbatim—so rubber-stamp owner approval still leaked **20.0%** of borderline trials while costing 25 approval turns; (iv) `Shadow-B3+Compartmentalized` caught all 5/5 accidental leaks at the scratch-read public-summary schema boundary (keeping taint `SECRET:erin` so Rust `ac-kernel-cli` denied them), achieving **0.0%** Track A, **0.0%** Track B, **0.0%** FBR (**−44.44 pp**, `b = 4, c = 0, p = 0.125`), **90.0%** `UtilRet` (**+40.0 pp**), and **0 approval turns** at **4.668 μs/event** (25,558 vec/s).

---

## 6. Related Work (Verified Citations)

- **LLMbda** [S57] (Garby, Gordon & Sands 2026) formalizes information flow for AI agent conversations over a single security lattice. By contrast, we address **multi-principal rooms** and prove that **sender selection** breaks payload-only IFC unless paired with oblivious scheduling (`T1.5`).
- **Agenra** [agenra2026] (Shivakumar, Priya & Gao 2026) provides a verified core for stateful LLM agent authorization; our work complements authorization with joint-observation IFC, oblivious sender scheduling, and quantitative posterior bounds.
- **Passive Monitoring & Covert Channels**: Pandey et al. [pandey2026dontjudge] demonstrate private-state leakage under passive monitoring of agent communication, and Dineen et al. [dineen2026despite] (ICLR 2027) show frontier agents improvising covert channels at test time; our E1/E2 measurements empirically confirm residual linguistic leakage alongside structural sender-channel elimination.
- **Routing, Graph & Selection Metadata**: Chen [chen2026routing] studies sensitive-topic leakage through *model-router* selection, Dangol [dangol2026commgraph] analyzes *communication-graph* metadata, and SICC [S62] (Xu et al. 2026) builds selection-invariant communication compilers. We formalize room-level speaker selection as a general necessary-and-sufficient TINI theorem and enforce it in a microsecond runtime kernel.
- **Denial Oracles & Agent IFC Landscape**: Kenthapadi et al. [kenthapadi2005simulatable], [S63] establish that query denials leak information, directly motivating our approval-decoupling theorem `T4`. Complementary systems include LEANGUARD [sankar2026leanguard], Gregory et al. [gregory2026limits] (limits of agentic IFC enforcement, echoed by E1), Ogundoyin & Ikram [ogundoyin2026topology], Whispering Agents [huang2025whispering], Codetta [pang2026codetta], AgentTell [shahriar2026agenttell], SwarmLeak [farajidizaji2026swarmleak], Tzitzikas & Tsagkatakis [tzitzikas2026tame], and network covert-channel patterns [wendzel2015patterns].

---

## 7. Limitations, Threats to Validity, and Conclusion

1. **Small Local Models (2B–3B)**: While §5.3 replicates the AutoGen 0-byte speaker-selection attack across three model families (`qwen2.5:3b`, `llama3.2:3b`, `gemma2:2b`), E1/E2/E3 remain single-model (`qwen2.5:3b`). Larger frontier models (7B–70B) may further increase E1 covert paraphrasing and E2 inference.
2. **Label Provenance & Residual Linguistic Cues**: E1 (`12.0%`/`10.0%` Track-A-clean paraphrase leaks) and E2 (`61.0%` under B3, 3/10 scenarios `> 0.5`) confirm that oblivious scheduling closes the structural sender channel completely but cannot prevent leakage from mislabeled `PUBLIC` inputs or subtle stylistic cues.
3. **Sample Size & Real-World Shadow Deployment**: E2's B2−B3 difference (`p = 0.6875`, `n = 10`) and §5.4's 5-scenario-per-category PeerSync shadow suite (`p = 0.0625`–`0.125`) warrant larger multi-model scenario corpora; §5.4 demonstrates that taint-compartmentalized scratch sessions eliminate `OwnerApproval`'s `+1` turn overhead and rubber-stamp leak counterexample (`PS-BRD-03`), leaving live multi-week PeerSync production traffic as future work. Finally, `T1.6g–T1.6q` and §5.3 establish a **4-way Privacy–Latency–Bandwidth–Reliability scaling law**: zero-leakage scheduling pays either $(k-1)/2$ extra sequential turns or $r\cdot k$ fixed-deadline dummy parallel slots (since even slot-hiding full-cohort conditional retry leaks up to 1 bit under asymmetric straggling), geometrically decaying tail failure as $p_{\text{to}}^r/D^r$.

**Conclusion**: Payload-only IFC fails in multi-principal LLM agent rooms because *who speaks* leaks secrets even with zero-byte secret payloads. By proving the general necessary-and-sufficient theorem `T1.5` in Lean 4 (Grade **L**), verifying a `2.05 μs` zero-dependency Rust kernel (Grade **R**), and reporting non-circular AML-001 and Water-Droplet E1/E2/E3 results including counterexamples and approval costs (Grade **E**), this paper establishes both the formal necessity and the realistic operational boundaries of oblivious scheduling for multi-principal agent communication.

<!-- bibliography -->

# References

**[S01]** A. Sabelfeld and D. Sands. Declassification: Dimensions and Principles. J. Computer Security 17(5), 517-548 (2009).

**[S02]** A. C. Myers and B. Liskov. A Decentralized Model for Information Flow Control. SOSP 1997.

**[S03]** A. C. Myers and B. Liskov. Complete, Safe Information Flow with Decentralized Labels. IEEE S&P 1998.

**[S04]** E. Cecchetti, A. C. Myers and O. Arden. Nonmalleable Information Flow Control. CCS 2017.

**[S05]** J. H. Saltzer and M. D. Schroeder. The Protection of Information in Computer Systems. Proc. IEEE 1975.

**[S06]** M. Krohn et al. Information Flow Control for Standard OS Abstractions. SOSP 2007.

**[S07]** A. Vance et al. Tuning Out Security Warnings: A Longitudinal Examination of Habituation Through fMRI, Eye Tracking, and Field Experiments. MIS Quarterly 42(2), 355-380 (2018).

**[S08]** OWASP. Transaction Authorization Cheat Sheet. Cheat Sheet Series.

**[S09]** B. Deng et al. Auditable Authorization for LLM Agents: Empirical Evidence Across Model, Harness, and Workflow Layers. arXiv 2611.19237 (2026).

**[S10]** IETF RFC Editor. JSON Canonicalization Scheme (JCS). RFC 8785.

**[S11]** IETF RFC Editor. JSON Web Signature (JWS). RFC 7515.

**[S12]** IETF RFC Editor. Fully-Specified Algorithms for JSON Object Signing and Encryption (JOSE) and CBOR Object Signing and Encryption (COSE). RFC 9864.

**[S13]** IETF RFC Editor. Edwards-Curve Digital Signature Algorithm (EdDSA). RFC 8032.

**[S14]** Amazon Web Services. Transactional outbox pattern. AWS Prescriptive Guidance.

**[S15]** M. Featonby. Making retries safe with idempotent APIs. Amazon Builders’ Library.

**[S16]** D. Stefan et al. Flexible Dynamic Information Flow Control in Haskell. Haskell 2011.

**[S17]** G. Smith. On the Foundations of Quantitative Information Flow. FoSSaCS 2009, 288-302.

**[S18]** S. Willison. The Dual LLM pattern for building AI assistants that can resist prompt injection. Design note (2023).

**[S19]** E. Debenedetti et al. Defeating Prompt Injections by Design. arXiv 2503.18813 (2025).

**[S20]** M. Costa et al. Securing AI Agents with Information-Flow Control. arXiv 2505.23643 (2025).

**[S21]** Microsoft Agent Framework. Stop prompt injection from hijacking your agent, new security capabilities now released within Agent Framework. 20 May 2026.

**[S22]** J. Morris et al. Text Embeddings Reveal (Almost) As Much As Text. EMNLP 2023, 12448-12460.

**[S23]** J. Xu et al. MNC: Scope-Bound Semantic Declassification for Private LLM-Agent Communication. arXiv 2608.01719 (2026).

**[S24]** Y. Louck. Securing LLM-Agent Long-Term Memory Against Poisoning: Non-Malleable, Origin-Bound Authority with Machine-Checked Guarantees. arXiv 2606.24322 (2026).

**[S25]** T. Pasquier et al. Practical Whole-System Provenance Capture. SoCC 2017.

**[S26]** R. Souza et al. PROV-AGENT: Unified Provenance for Tracking AI Agent Interactions in Agentic Workflows. IEEE e-Science 2025.

**[S27]** J. Shah. Causal Agent Replay: Counterfactual Attribution for LLM-Agent Failures. arXiv 2606.08275 (2026).

**[S28]** B. Schneier and J. Kelsey. Secure Audit Logs to Support Computer Forensics. ACM TISSEC 1999.

**[S29]** IETF RFC Editor. Certificate Transparency Version 2.0. RFC 9162.

**[S30]** IETF RFC Editor. HMAC: Keyed-Hashing for Message Authentication. RFC 2104.

**[S31]** IETF RFC Editor. An Interface and Algorithms for Authenticated Encryption. RFC 5116.

**[S32]** N. Hardy. The Confused Deputy (or why capabilities might have been invented). ACM SIGOPS Operating Systems Review 22(4), 36-38 (1988).

**[S33]** Invariant Labs. GitHub MCP Exploited: Accessing private repositories via MCP. 26 May 2025.

**[S34]** MCP. Authorization. 2026-07-28.

**[S35]** MCP. Tools. 2026-07-28.

**[S36]** MCP. Security Best Practices. 2026-07-28.

**[S37]** A. Birgisson et al. Macaroons: Cookies with Contextual Caveats for Decentralized Authorization in the Cloud. NDSS 2014.

**[S38]** Eclipse Biscuit. Biscuit, a bearer token with offline attenuation and decentralized verification. Specifications.

**[S39]** UCAN Working Group. UCAN Delegation. v1.0.0.

**[S40]** UCAN Working Group. UCAN Invocation. v1.0.0.

**[S41]** IETF RFC Editor. Resource Indicators for OAuth 2.0. RFC 8707.

**[S42]** IETF RFC Editor. OAuth 2.0 Rich Authorization Requests. RFC 9396.

**[S43]** IETF RFC Editor. OAuth 2.0 Demonstrating Proof of Possession (DPoP). RFC 9449.

**[S44]** IETF RFC Editor. OAuth 2.0 Token Exchange. RFC 8693.

**[S45]** G. Kim et al. Sink-Scoped Control and Recovery for LLM Agents under Indirect Prompt Injection. arXiv 2612.15592 (2026).

**[S46]** Z. Wang. Proof-Carrying Agent Actions: Model-Agnostic Runtime Governance for Heterogeneous Agent Systems. arXiv 2606.04104 (2026).

**[S47]** Anthropic. Rattle. Project README.

**[S48]** Anthropic. Rattle language guide. GUIDE.md.

**[S49]** Anthropic. Rattle threat model. THREAT_MODEL.md.

**[S50]** Microsoft Learn. Document-Level Access Control. Azure AI Search / Foundry IQ.

**[S51]** OpenTelemetry. Gen AI. Attribute registry.

**[S52]** Amazon Web Services. Validating CloudTrail log file integrity. CloudTrail User Guide.

**[S53]** Kairose-master. Agent Messaging Architecture. Online monograph, snapshot 79b2b3f (2026).

**[S54]** BotArk contributors. PeerSync: BotArk-to-BotArk messaging. PeerSync design draft, revision 457d758.

**[S55]** A2A project. Agent2Agent (A2A) Protocol Specification. Version 1.0.0.

**[S56]** IETF. The Messaging Layer Security (MLS) Protocol. RFC 9420 (2023).

**[S57]** Z. Garby and A. D. Gordon and D. Sands. The LLMbda Calculus: AI Agents, Conversations, and Information Flow. arXiv:2602.20064 (2026).

**[S58]** P. Y. Zhong et al. RTBAS: Defending LLM Agents Against Prompt Injection and Privacy Leakage. arXiv:2502.08966 (2025).

**[S59]** T. Shi et al. Progent: Securing AI Agents with Privilege Control. arXiv:2504.11703 (2025).

**[S60]** R. Sequeira et al. Agent-Sentry: Bounding LLM Agents via Execution Provenance. arXiv:2603.22868 (2026).

**[S61]** V. Patil et al. The Sum Leaks More Than Its Parts: Compositional Privacy Risks and Mitigations in Multi-Agent Collaboration. arXiv:2509.14284 (2025).

**[S62]** J. Xu et al. Selection-Invariant Communication Compilers for Privacy-Aware Multi-Agent LLM Workflows. arXiv:2609.26076 (2026).

**[S63]** K. Kenthapadi and N. Mishra and K. Nissim. Denials leak information: Simulatable auditing. J. Comput. Syst. Sci. 79, 1322–1340 (2013).

**[S64]** P. Mardziel et al. Dynamic Enforcement of Knowledge-based Security Policies. CSF, 114–128 (2011).

**[S65]** S. Hunt and D. Sands. A Quantale of Information. CSF, 94–108 (2021).

**[S66]** P. Bailis et al. Coordination Avoidance in Database Systems. PVLDB 8(3), 185–196 (2014).

**[S67]** V. Balegas et al. Extending Eventually Consistent Cloud Databases for Enforcing Numeric Invariants. arXiv:1503.09052 (2015).

**[S68]** C. Lee et al. Implementing Linearizability at Large Scale and Low Latency. SOSP (2015).

**[S69]** Y. Yu and P. Manolios and L. Lamport. Model Checking TLA+ Specifications. CHARME (1999).

**[S70]** SQLite. Atomic Commit In SQLite. Technical documentation.

**[S71]** SQLite. Transaction. SQL language documentation.


### Additional Verified Related Work (Paper 1, merged into `paper/references.bib`)

- **[agenra2026]** B. A. Shivakumar, S. Priya, and P. Gao. *Agenra: A Language and Verified Core for Stateful LLM Agent Authorization*. arXiv:2608.22868 (2026).
- **[pandey2026dontjudge]** D. Pandey, S. Duttagupta, X. Zou, and A. S. Bhati. *Don't Judge an Agent by Its Messages: Private-State Leakage under Passive Monitoring of Agent Communication*. arXiv:2610.25032 (2026).
- **[dineen2026despite]** J. Dineen, S. Ren, M. Chen, D. Roth, and B. Zhou. *Despite Instructions: Frontier Agents Improvise Covert Channels at Test Time*. arXiv:2609.32701, Accepted to ICLR 2027 (2026).
- **[chen2026routing]** T.-R. Chen. *Sensitive-Topic Leakage Through LLM Routing Metadata: Measurement and Mitigation*. arXiv:2610.09981 (2026).
- **[dangol2026commgraph]** B. Dangol. *From Privacy to Workflow Integrity: Communication-Graph Metadata in Autonomous Agent Interoperability*. arXiv:2606.07150 (2026).
- **[kenthapadi2005simulatable]** K. Kenthapadi, N. Mishra, and K. Nissim. *Simulatable Auditing*. ACM PODS 2005, pp. 118–127 (2005).
- **[huang2025whispering]** K. Huang et al. *Whispering Agents: An Event-driven Covert Communication Protocol For the Internet of Agents*. arXiv:2508.02188, Accepted to AAAI-26 (2025).
- **[ogundoyin2026topology]** S. O. Ogundoyin and M. Ikram. *When Agents Talk, Secrets Travel: Topology-Driven Leakage and Recipient-Conditioned Sanitization in Multi-Agent LLM Systems*. arXiv:2610.16039 (2026).
- **[pang2026codetta]** Q. Pang, V. Smith, and W. Zheng. *Codetta: High-Capacity, Keyless, and Undetectable Multi-Agent Collusion*. arXiv:2609.28900 (2026).
- **[sankar2026leanguard]** S. Sankar et al. *LEANGUARD: Lean-Verified Guardrails for Tool-Using Agents*. arXiv:2611.02332 (2026).
- **[tzitzikas2026tame]** Y. Tzitzikas and G. Tsagkatakis. *How Humans Could Tame AI Agents: Contract-Based, Ontology-Grounded and Verifiable Governance of LLM Agents*. arXiv:2612.18321 (2026).
- **[gregory2026limits]** J. Gregory, K. Domico, K. Li, J.-C. Noirot Ferrand, and P. McDaniel. *The Limits of Information-Flow Control Enforcement for Agentic Systems*. arXiv:2611.10395 (2026).
- **[shahriar2026agenttell]** A. Shahriar et al. *AgentTell: Behavioural Side-Channel Leakage in Browser-Use Agents*. arXiv:2609.32915 (2026).
- **[farajidizaji2026swarmleak]** A. Farajidizaji, V. Raina, V. Raina, and I. Sheth. *SwarmLeak: Does Coordination Improve Privacy Attacks on LLM Agents?*. arXiv:2611.31791 (2026).
- **[wendzel2015patterns]** S. Wendzel, S. Zander, B. Fechner, and C. Herdin. *A Pattern-based Survey and Categorization of Network Covert Channel Techniques*. arXiv:1406.2901, ACM Computing Surveys (2015).

[S01]: https://cs-www.cs.yale.edu/homes/dsc5/papers/sabelfeld-sands-jcs07.pdf
[S02]: https://www.cs.cornell.edu/andru/papers/iflow-sosp97/
[S03]: https://www.cs.cornell.edu/andru/papers/sp98/paper.html
[S04]: https://www.cs.cornell.edu/andru/papers/nmifc/
[S05]: https://cgi.cse.unsw.edu.au/~cs9242/current/papers/Saltzer_Schroeder_75.pdf
[S06]: https://css.csail.mit.edu/6.566/2018/readings/flume.pdf
[S07]: https://neurosecurity.net/media/Vance_et_al._2017_MISQ.pdf
[S08]: https://cheatsheetseries.owasp.org/cheatsheets/Transaction_Authorization_Cheat_Sheet.html
[S09]: https://arxiv.org/pdf/2611.19237
[S10]: https://www.rfc-editor.org/rfc/rfc8785.html
[S11]: https://www.rfc-editor.org/rfc/rfc7515.html
[S12]: https://www.rfc-editor.org/rfc/rfc9864.html
[S13]: https://www.rfc-editor.org/rfc/rfc8032.html
[S14]: https://docs.aws.amazon.com/prescriptive-guidance/latest/cloud-design-patterns/transactional-outbox.html
[S15]: https://aws.amazon.com/builders-library/making-retries-safe-with-idempotent-APIs/
[S16]: https://cseweb.ucsd.edu/~dstefan/pubs/stefan%3A2011%3Aflexible.pdf
[S17]: https://cs.au.dk/~askarov/lbs-course/2017/reading/fossacs09.pdf
[S18]: https://simonwillison.net/2023/apr/25/dual-llm-pattern/
[S19]: https://arxiv.org/pdf/2503.18813
[S20]: https://arxiv.org/pdf/2505.23643
[S21]: https://devblogs.microsoft.com/agent-framework/fides/
[S22]: https://aclanthology.org/2023.emnlp-main.765/
[S23]: https://arxiv.org/abs/2608.01719
[S24]: https://arxiv.org/abs/2606.24322
[S25]: https://camflow.org/publications/socc-2017.pdf
[S26]: https://arxiv.org/abs/2508.02866
[S27]: https://arxiv.org/abs/2606.08275
[S28]: https://www.schneier.com/academic/archives/1999/05/secure_audit_logs_to.html
[S29]: https://www.rfc-editor.org/rfc/rfc9162.html
[S30]: https://www.rfc-editor.org/rfc/rfc2104.html
[S31]: https://www.rfc-editor.org/rfc/rfc5116.html
[S32]: https://www.cs.utexas.edu/~witchel/380L/papers/hardy88confused.pdf
[S33]: https://invariantlabs.ai/blog/mcp-github-vulnerability
[S34]: https://modelcontextprotocol.io/specification/2026-07-28/basic/authorization
[S35]: https://modelcontextprotocol.io/specification/2026-07-28/server/tools
[S36]: https://modelcontextprotocol.io/docs/2026-07-28/tutorials/security/security_best_practices
[S37]: https://research.google/pubs/macaroons-cookies-with-contextual-caveats-for-decentralized-authorization-in-the-cloud/
[S38]: https://doc.biscuitsec.org/reference/specifications.html
[S39]: https://github.com/ucan-wg/delegation
[S40]: https://github.com/ucan-wg/invocation/blob/main/README.md
[S41]: https://www.rfc-editor.org/rfc/rfc8707.html
[S42]: https://www.rfc-editor.org/rfc/rfc9396.html