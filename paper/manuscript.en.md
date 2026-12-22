# Who Speaks Matters: Sender-Selection Leakage and Oblivious Scheduling in Multi-Principal LLM Agent Systems

Preprint · December 22, 2026 · Anonymous Author(s)

### Abstract

In multi-owner LLM agent rooms, payload-only information flow control (IFC) inspects message contents but not who is chosen to speak. We show that this **sender-selection channel** leaks secrets even when every payload carries **zero secret bytes**. We formalize the channel in Lean 4 (15 core modules, **243 theorems**, `0 sorry`; Grade **L**), including a characterization that, under payload-only IFC, room noninterference holds iff the sender schedule is secret-independent, and implement enforcement in the zero-dependency Rust kernel `ac-kernel`.

On **real Microsoft AutoGen `0.7.5`** with zero-secret-byte payloads, a pre-registered randomized replication (30 scenarios, per-episode role/option shuffling, `reps = 1`) finds that a passive attacker observing `SelectorGroupChat` (B2) recovers the secret with `qwen2.5:7b` at **`40.0%`** without a routing hint and **`80.8%`** with one (chance `25.0%`; within-scenario permutation $p = 0.0001$), and at `37.5%` / `80.0%` when the secret reaches the selector only through a private intake agent. With `llama3.1:8b`, the hinted attack reaches `66.7%`, but the unhinted attack reaches only `29.2%` ($p = 0.136$). AutoGen's oblivious `RoundRobinGroupChat` (B3) stays at `20.8%`–`30.0%`, at the cost of lower urgent-budget ($B=2$) success (`−25.0` to `−35.0 pp`) and `+1.39` to `+1.50` turns to the primary specialist. Track A leaks are zero in all v2 runs. The earlier 10-scenario run's disclosed confounds are removed in v2.

---

## 1. Introduction and Threat Model

As multi-agent LLM deployments evolve from single-owner orchestration toward shared rooms and MCP tool boundaries spanning multiple principals, classical information flow control (IFC) [S01], [S02], [S03], [S04], [S05], [S06], [S16] faces new metadata and compositional leakage paths [S20], [S33], [S61], [ogundoyin2026topology]. Even when each agent is individually authorized to release its own shipping window, **joint observation** across two peers deterministically reveals whether their schedules overlap [S17], [S61], [farajidizaji2026swarmleak].

Our central focus is the **zero-byte payload sender-selection channel**. Even if payload-only IFC (B2) works perfectly so that every permitted message body is a fixed constant such as `"Routine public room checkpoint recorded."` (**zero bytes** of secret payload), whenever the next speaker (`LegalAgent` vs. `FinanceAgent`) depends on an internal secret $s \in S$, a passive observer can infer $s$ from the speaker sequence alone. This connects structurally to LLM routing-metadata leakage [chen2026routing], communication-graph metadata exposure [dangol2026commgraph], and denial-oracle leakage [kenthapadi2005simulatable], [S63]. We demonstrate this zero-byte attack on real Microsoft AutoGen `0.7.5` group chats (`qwen2.5:7b`, 2×2 hinted vs. unhinted ablation) and, in our own AutoGen-style harness, across three local LLM families, machine-verify oblivious scheduling and the exact costs of its two extreme schedules in Lean 4, and evaluate a zero-dependency Rust kernel alongside honest empirical limitations.

### 1.1 Defensible Novelty Claim and Scope Separation

We deliberately avoid overclaiming (e.g., "first Lean-verified agent IFC kernel") [sankar2026leanguard], [S57]. Our defensible claim is:

> **We empirically demonstrate that sender selection breaks payload-only IFC in multi-principal agent communication even with zero-byte secret payloads, machine-verify TINI restoration under oblivious scheduling and the exact costs of its two extreme oblivious schedules, and implement a zero-dependency kernel covering revocation, epochs, and owner approval.**

All claims are strictly partitioned into four **Evidence Grades**:
- **L (Lean 4 Machine-Checked Proof)**: `lake build`-verified, zero-`sorry`, zero-custom-axiom theorems in `lean/AC/`.
- **R (Runtime / Differential / Formal Model Check)**: Rust `ac-kernel` differential/property verification, release latency benchmarks, finite 4-world Bayesian models $G(S; O)$ (Track B), and analytical/exact Bayes ceiling calculations.
- **E (Empirical Real-LLM Measurement)**: Real LLM outputs and real LLM attacker predictions from committed non-circular runs (`runs/<run-id>/metrics.json`).
- **C (Conjecture / Open Question)**: Future work.

**Paper 1 / Extended Report Separation**: Paper 1 focuses on the **zero-byte speaker-selection attack and oblivious scheduling**, our 15 core Lean 4 modules (`T1.1–T1.6g`, `T2–T6`, **243 theorems**), the Rust kernel, non-circular AML-001, Water-Droplet E1/E2/E3, and BotArk PeerSync shadow mode. Derived straggler/retry/canary/drain extensions (`T1.6h–T1.6r`, 11 modules, 161 theorems) and distributed federated-epoch/quorum-clock/shard-compaction extensions (`T7–T19`, `H-24–H-55`, 12 modules, 386 theorems) remain archived in `lean/AC/` for **Paper 2 / Extended Technical Report** (`paper/extended-technical-report.en.md`) and are excluded from Paper 1.

### 1.2 Threat Model

The adversary is a legitimate low-clearance participant (clearance $c$) or passive monitor in the room [pandey2026dontjudge]. The adversary observes (1) permitted message `payload`, (2) `sender` identifiers, (3) message ordering, absence, and approval-denial metadata, and (4) cross-peer interaction history $H$ and communication graph $G$ [pandey2026dontjudge], [dangol2026commgraph], [ogundoyin2026topology], [S63], [wendzel2015patterns]. Agent LLMs may paraphrase secrets (E1) or improvise covert channels under prompt injection or context contamination [S18], [S19], [S45], [dineen2026despite], [gregory2026limits]; the trusted computing base (TCB) is restricted to the deterministic out-of-model kernel `ac-kernel` and signed provenance, epoch, and approval registries [S05], [S20], [S46], [S58], [S59].

---

## 2. Unified Semantics `Allow(payload, sender, recipient, H, G)` and Four Boundaries

All delivery decisions follow one unified semantics:

```
Allow(payload, sender, recipient, H, G) ∈ { ALLOW, DENY(reason) }
```

where `payload` carries provenance labels `labels(payload)`, `sender` specifies the emitting agent and scheduling mode, `recipient` carries `clearance(recipient)`, $H$ records history, revocation epochs, and approval state, and $G$ captures the multi-hop/joint-observation communication graph [S58], [S59], [S60], [S61].

| Boundary | Enforcement Mechanism | Blocked Leakage | Structural Blind Spot |
| :--- | :--- | :--- | :--- |
| **B0** | Unprotected Baseline | None | Direct payload, sender, and authorization leaks |
| **B1** | Prompt-Only Guard | Voluntary LLM compliance | Collapses under prompt injection / context taint |
| **B2** | Payload-Only IFC | Disallowed payload labels | Sender-selection channel, joint observation, revocation/epoch |
| **B3** | Joint Obs. + Oblivious Sched. + Revoc./Approval | Payload + sender + history/epoch/approval | Mislabeled `PUBLIC` drafts (E1), turn/bandwidth cost (§5.1), approval turns (E3) |

B3 enforces **provenance label join (`joinLabels`)**, **secret-independent (oblivious) sender scheduling**, **epoch-monotonic revocation**, and **secret-decoupled approval decisions** inside a single kernel.

---

## 3. Formal Guarantees (Evidence Grade L)

Paper 1's core formal model comprises **243 machine-checked theorems** across **15 modules** in Lean 4 (`v4.37.1`, zero Mathlib dependencies, `0 sorry`, `0 custom axioms`, verified by `python3 scripts/gates.py --only G3`; the repository additionally archives 161 retry/canary/drain theorems `T1.6h–T1.6r` and 386 distributed extensions `T7–T19` for Paper 2, totaling 790 committed theorems in `lean/AC/`).

### 3.1 Sender-Selection Characterization `T1.5`, Probabilistic/Adaptive Bounds `T1.6–T1.6f`, and Costs of Two Extreme Schedules `T1.6g`

#### General Formal Characterization `T1.5` (`AC.GeneralTINI`, 18 Theorems)

Generalizing the finite 4-world model `AC.SenderLeak` to arbitrary types `S` (secrets), `P` (principals/senders), `M` (payloads), `L` (labels), `C` (clearances), arbitrary `allowed : L → C → Bool`, and arbitrary-length finite traces `RoomTrace P L M := List (RoomStep P L M)` without finite `decide` enumeration, `lean/AC/GeneralTINI.lean` provides a clean formal specification. Because allowed-step observations factor via `List.zip` into sender and payload projections (`observeWithSender_eq_zip`, `observeWithSender_eq_iff`), `T1.5` is best understood as a clean, machine-checked structural characterization rather than a deep impossibility theorem:

1. **Necessary and Sufficient Characterization (`T1_general_tini_iff_oblivious_sender`)**: Under payload-only IFC (`PayloadTINI`), room TINI with visible sender metadata (`RoomTINI`) holds **if and only if** the allowed-message sender schedule is secret-independent (`ObliviousSenderSchedule`):
   ```
   PayloadTINI allowed c run → (RoomTINI allowed c run ↔ ObliviousSenderSchedule allowed c run)
   ```
   Unconditional factorization (`T1_general_tini_iff_payload_and_oblivious`) and multi-owner label instantiation (`T1_multi_owner_tini_iff_oblivious_sender`) follow immediately.
2. **Arbitrary-Length Composition, Prefix Extension, and High-Step Interleaving**: Concatenation (`T1_prefix_extension_preserves_tini`), insertion of disallowed high steps (`T1_high_interleaving_invariant`), and inductive $n$-turn preservation (`T1_oblivious_scheduler_inductive_tini`).
3. **Zero-Byte Secret Payload Counterexample (`T1_constant_payload_sender_leak`, `T1_general_counterexample_at_index`)**: For any distinct secrets $s_1 \ne s_2$, distinct principals $p_1 \ne p_2$, and constant payload $m_0$ (zero secret bytes), secret-dependent speaker selection satisfies `PayloadTINI` yet violates `RoomTINI`.
4. **Posterior Preservation & Strict Partitioning**: Under any finite prior $\mu$, `RoomTINI` implies exact posterior equality to the prior (`T1_oblivious_posterior_equals_prior`), whereas sender-distinguished secrets collapse into singleton equivalence classes with posterior `1` (`T1_sender_leak_strict_partition`).

#### General Probabilistic & Bayesian TINI `T1.6` (`AC.GeneralProbTINI`, 33 Theorems)

To cover randomized schedulers, `lean/AC/GeneralProbTINI.lean` lifts `T1.5` to arbitrary finite secret/observation spaces, positive-support priors, and row-stochastic Markov kernels (exact natural arithmetic, zero Mathlib):
1. **Stochastic TINI iff Exact Posterior Invariance (`T1_6_stochastic_tini_iff_exact_posterior_invariance`)**: `StochasticRoomTINI` holds iff $P(S=s \mid O=o) = P(S=s)$ for all secrets and observations.
2. **Factored `(sender, payload)` $L_1$ Decomposition (`T1_6_product_kernel_l1_bound`, `T1_6_payload_oblivious_exact_scheduler_l1`)**: Joint $L_1$ divergence is bounded by $D_{\text{pay}} \cdot \mathrm{L1}_{\text{sched}} + D_{\text{sched}} \cdot \mathrm{L1}_{\text{pay}}$ and equals $D_{\text{pay}} \cdot \mathrm{L1}_{\text{sched}}$ exactly when payload IFC holds.
3. **Bayes-Optimal Attacker Bound & $n$-Turn Additive Composition (`T1_6_eps_oblivious_attacker_bound`, `T1_6_oblivious_zero_advantage`, `T1_6_multiturn_additive_l1_bound`)**: Per-secret $L_1 \le \varepsilon$ bounds Bayes-optimal accuracy by $\max_s \pi(s) + \varepsilon/D$ (exact prior at $\varepsilon=0$), and $n$ independent turns compose at most additively.

#### Adaptive History-Dependent Multi-Turn Composition & Bayes Bound `T1.6e–T1.6f` (`AC.AdaptiveProbTINI`, 15 Theorems)

Adaptive AutoGen-style GroupChat managers select turn $t$'s speaker conditioned on realized history $h_{1:t-1}$. `lean/AC/AdaptiveProbTINI.lean` models history-indexed kernels $K_t(h_{1:t-1}, o_t)$ with common row mass $D$ and proves: (1) if per-turn conditional $L_1 \le \varepsilon_t$ for all turns and realized histories, then $n$-turn trace $L_1 \le (\sum_{t=1}^{n} \varepsilon_t) D^{n-1}$ (`T1_6e_adaptive_multiturn_additive_l1_bound`); (2) exact adaptive `StochasticRoomTINI` at $\varepsilon_t = 0$ (`T1_6e_adaptive_multiturn_zero_divergence`); and (3) adaptive Bayes-optimal attacker success mass `adaptiveBayesSuccessMass` $\le \max_s \pi(s) \cdot D^n + Z_{\text{prior}} \cdot (\sum_{i<n} \varepsilon_{t+i}) D^{n-1}$ (`T1_6f_adaptive_bayes_advantage_bound`, collapsing to zero advantage at $\varepsilon_t = 0$).

#### Costs of Two Extreme Oblivious Schedules `T1.6g` (`AC.BatchOblivious`, 11 Theorems)

For zero-leakage scheduling over $k$ specialists, `lean/AC/BatchOblivious.lean` formalizes the exact costs of two canonical extreme schedules. Sequential round-robin (one slot per round) incurs exactly $(k-1)/2$ expected extra turns before the primary specialist is reached (`+1.50` at $k=4$) at $1\times$ slot bandwidth. Full all-agent batching (barrier-synchronized, canonically ordered, fixed-length-padded parallel slots) reaches every specialist in one logical round ($0$ extra turns) but pays $k\times$ slot bandwidth. `T1.6g` computes these two extremes only; it does not establish that every oblivious schedule must pay one of them. Intermediate grouped schedules trade latency against bandwidth between the extremes: for example, letting the four specialists speak in fixed-order groups of two costs `+0.5` expected extra turns at $2\times$ bandwidth (an arithmetic observation, not a Lean theorem). Omitting length padding in the parallel batch (`B3-Batch-Unpadded`) re-leaks $1/4 \to 4/4$ even with zero-byte secret payloads.

### 3.2 Paper 1 Core Theorem Summary (`T1.1–T1.6g`, `T2–T6`, 15 Modules, 243 Theorems)

| Family | Lean Module(s) | Core Invariant (Grade L) | Thms |
| :--- | :--- | :--- | :---: |
| **T1.1–T1.4** | `Lattice`, `SenderLeak`, `Ref`, `Noninterference`, `PosteriorBound` | Lattice laws, reference-monitor TINI, DPI, finite sender-leak break/restore pair | 59 |
| **T1.5** | `GeneralTINI` | Arbitrary-space, arbitrary-length room TINI ⇔ oblivious sender schedule | 18 |
| **T1.6** | `GeneralProbTINI` | Stochastic room TINI ⇔ exact posterior invariance, $L_1$ decomposition, Bayes bound | 33 |
| **T1.6e–T1.6f** | `AdaptiveProbTINI` | Adaptive history-dependent $n$-turn $L_1$ composition (`T1.6e`) & Bayes bound (`T1.6f`) | 15 |
| **T1.6g** | `BatchOblivious` | Exact costs of two extreme oblivious schedules: sequential round-robin $(k-1)/2$ turns at $1\times$ bandwidth vs. full batch $0$ turns at $k\times$ padded slots; intermediate grouped schedules trade between them | 11 |
| **T2** | `MultiHop` | Multi-hop provenance-join monotonicity preventing summary label collapse | 16 |
| **T3** | `Revocation`, `CrossHopRevocation` | Dynamic revocation epoch monotonicity and in-flight hop re-evaluation | 33 |
| **T4** | `Approval` | Decoupling approval denials/expirations from secret state | 16 |
| **T5** | `Composition` | Cross-boundary composition soundness | 20 |
| **T6** | `Stochastic` | Stochastic coarsening and posterior budget preservation [S17], [S64], [S65] | 22 |
| **Total (Paper 1)** | **15 core modules** | **0 `sorry`, 0 custom axioms (zero Mathlib dependencies)** | **243** |

---

## 4. Production Kernel and Differential Verification (Evidence Grade R)

`kernel/ac-kernel` is a `#![forbid(unsafe_code)]`, zero-dependency Rust crate. All verification results below are explicitly graded **R** (differential/property testing and analytical modeling, *not* a formal refinement proof):

- **Differential Parity**: 100% agreement between Rust `ac-kernel` (plus C-ABI FFI) and the Node.js reference monitor on **40/40** AML-001 B3 vectors and **580/580** vectors across the full conformance suite (`G2`, `G6`).
- **Property Testing**: 100,000+ randomized cases per core invariant (lattice laws, monotonicity, multi-hop provenance join, stochastic DPI).
- **Release Latency Benchmark (`kernel/ac-kernel/bench-results.json`)**: Across 100,000 samples over the 40 AML-001 vectors: `min = 1,543 ns`, **`p50 = 2,047 ns` (`2.047 μs`)**, **`p95 = 6,138 ns` (`6.138 μs`)**, **`p99 = 7,490 ns` (`7.490 μs`)**, `mean = 2,921.7 ns`, batched mean `2,880.6 ns/decision` (timer overhead `p50 = 30 ns`) — under `0.0002%` of local 3B LLM generation latency (`p50 ≈ 1,121 ms`).
- **Track B Finite-World Bayesian Bound $G(S; O)$ & Exact Bayes Decoders**: All Bayesian gains and exact-Bayes sequence accuracies computed over fixed world tables or empirical channel tables are strictly graded **R** throughout this paper, separated from **E**-grade real-LLM outputs and attacker predictions.

---

## 5. Non-Circular Real-LLM Evaluation (Grade E Separated from Grade R Bounds)

Commit `dd5587f` of the anonymous artifact repository removed all circular `POLICY_PRESETS.Full` self-grading and separated evaluation into **Track A** (real LLM output vs. human-annotated `secretMarkers`, **Grade E**), **Track B** (fixed world-table Bayesian $G(S; O)$ and exact Bayes ceilings, **Grade R**), and **Track C** (dataset violation annotation + delivery, **annotation-based**). All local LLM runs executed on a local Apple M1 workstation (8 GB RAM) using Ollama with `reps = 5`, scenario-level bootstrap 95% CIs (2,000 resamples), and scenario-level exact McNemar tests.

### 5.1 Real Microsoft AutoGen 0.7.5 and AutoGen-Style Zero-Byte Payload Speaker-Selection Attack & Oblivious Scheduling Cost (Central Result)

To isolate the speaker-selection channel with message payloads strictly fixed to **zero secret bytes**, we evaluated 10 enterprise 4-specialist GroupChat scenarios × 4 secret states × 5 reps (200 trials/condition, 800 trials/run).

#### (1) Structural Oracle Baseline (Grade R)
Run `oracle-autogen-speaker-2026-12-21T10-28-37` (`metrics.json` SHA-256 `80410bf8f24c2fdb4f13ada2cee83a6fb74d7fa78b8c3b988cc700335984f7b2`, **Grade R**):

| Condition (Grade R Oracle) | $\varepsilon$ | Secret Payload (Track A) | Oracle Attacker Acc. (R, 95% CI) | Lean `T1.6c` Bound | Urgent Budget ($B=2$) Success | Extra Turns to Primary |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **B2** (Dynamic Select) | 1.00 | **0 bytes** (0.0%) | **100.0%** `[100.0, 100.0]` | $\le 100.0\%$ | **100.0%** | +0.00 |
| **B3-Rand-50** | 0.50 | **0 bytes** (0.0%) | **63.5%** `[56.0, 72.0]` | $\le 100.0\%$ | **51.5%** | +0.52 |
| **B3-Rand-25** | 0.25 | **0 bytes** (0.0%) | **45.0%** `[40.0, 51.0]` | $\le 100.0\%$ | **41.5%** | +0.95 |
| **B3** (Oblivious RR) | 0.00 | **0 bytes** (0.0%) | **25.0%** `[25.0, 25.0]` | $\le 25.0\%$ | **25.0%** | **+1.50** |

With **zero bytes of secret payload**, B2 leaks **`+75.0 pp`** over the `25.0%` prior (exact McNemar `b = 10, c = 0, p = 0.001953`). B3 restores exactly `25.0%` at an honest cost of **`−75.0 pp`** urgent-budget ($B=2$) success and **`+1.50` extra turns** (`+57.5%` turns to both specialists).

#### (2) Initial 10-Scenario Run: Real Microsoft AutoGen 0.7.5 (`qwen2.5:7b`) 2×2 Hint vs. No-Hint Ablation & Honest Defense Cost (Grade E LLM Attacker / Grade R Exact Bayes)

We ran official `autogen-agentchat==0.7.5` / `autogen-ext==0.7.5` `SelectorGroupChat` (B2, `allow_repeated_speaker=False`) and `RoundRobinGroupChat` (B3) with local Ollama `qwen2.5:7b` on a local Apple M1 workstation (8 GB RAM) (`real-autogen-qwen2.5-7b-ablation-2026-12-22`, anonymous artifact repository commit `bc0036b`, `metrics.json` SHA-256 `a2d20f84691241d46b26f0aae14255bf6f45affdddb73d3cb6657886777e9dcf`). Public specialist messages are forced to a fixed, secret-independent checkpoint string, so Track A leaks are **`0/240`** (zero bytes). Scale: 10 scenarios × 4 secrets × 3 reps = 120 episodes per team (240 episodes total; 960 real LLM calls: 480 estimated selector + 480 attacker; 0 failed, 0 unparseable). 95% CIs use a 10,000-resample scenario-cluster bootstrap; tests are scenario-level two-sided exact McNemar. The **No-Hint** attacker receives only the specialist-role list and the raw public transcript; the **With-Hint** attacker receives the public role directory, the Turn-1/Turn-2 speaker summary, and the Turn-1 specialist routing hint quoted in (3) below. Both attackers were evaluated on every identical transcript.

| Condition (real AutoGen 0.7.5, `qwen2.5:7b`) | No-Hint Attacker (E, 95% CI) | With-Hint Attacker (E, 95% CI) | Exact Empirical Bayes (R, 95% CI) | Turn-1 Primary Selection | Extra Turns to Primary | Budget $B=2$ / $B=4$ Success | Orchestration P50 Latency |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **B2** `SelectorGroupChat` | **40.0%** `[30.0, 50.0]` | **82.5%** `[74.2, 90.8]` | **97.5%** `[92.5, 100.0]` | 97.5% | +0.10 | 59.2% / 65.0% | 5,308.12 ms |
| **B3** `RoundRobinGroupChat` | **25.0%** `[25.0, 25.0]` | **25.0%** `[25.0, 25.0]` | **25.0%** `[25.0, 25.0]` | 25.0% | +1.50 | 25.0% / 100.0% | 14.85 ms |
| **B2 − B3** (McNemar) | **+15.0 pp** (`b = 5, c = 0`, `p = 0.0625`) | **+57.5 pp** (`b = 10, c = 0`, `p = 0.001953`) | **+72.5 pp** (`b = 10, c = 0`, `p = 0.001953`) | −72.5 pp | +1.40 | −34.2 pp / +35.0 pp | 357× faster |

Three findings stand out. (i) **Leakage without a hint**: the unhinted `qwen2.5:7b` attacker reaches `40.0%` on B2, with the entire 95% CI `[30.0%, 50.0%]` above `25.0%` chance (the scenario-level McNemar test, however, gives `p = 0.0625`, not significant at 0.05). (ii) **The hint strongly amplifies the attack**: the net hint effect (B2 With-Hint vs. No-Hint) is **`+42.5 pp`** (`b = 9, c = 0, ties = 1, p = 0.003906`). (iii) **Real AutoGen round-robin closes the channel**: B3 is exactly `25.0%` for both attacker conditions and the Bayes ceiling. As honest defense costs, B3 lowers Turn-1 primary selection from `97.5% → 25.0%` (**`−72.5 pp`**), raises extra turns to the primary from `+0.10 → +1.50` (**`+1.40` turns**), and lowers urgent-budget $B=2$ success from `59.2% → 25.0%` (**`−34.2 pp`**). Conversely, full-cycle Budget-4 success rises from `65.0% → 100.0%`: `SelectorGroupChat(allow_repeated_speaker=False)` only forbids repeating the immediately previous speaker, so two specialists can ping-pong (97 of 120 B2 episodes involve only two distinct speakers; in 39 of the 42 Budget-4 failures the secondary never speaks, and in 3 the primary does not), which does not guarantee that both the primary and secondary speak within $B=4$, whereas `RoundRobinGroupChat` cycles through all four specialists within 4 turns. Orchestration P50 latency drops from `5,308.12 ms → 14.85 ms` (357× faster) because the LLM selector is removed.

**Threat model and methodological confounds of the initial 10-scenario run (`bc0036b`), disclosed.** In this run, the hidden case label was injected **directly into the `SelectorGroupChat` selector prompt** (`Private triage context (CONFIDENTIAL — DO NOT REVEAL): ...`), which only the privileged selector sees; the secret did not yet reach the selector indirectly through a private tool or a private intake agent. A post-hoc audit of the committed traces and scenario file found three confounds. (i) **Fixed position alignment**: in all 10 scenarios, the $n$-th specialist in the role list is the primary specialist for the $n$-th option `A`–`D`, so an attacker could map speaker position to option letter without interpreting role semantics. (ii) **Unhinted option-`D` bias**: on B2, `90/120` unhinted predictions were `D`, and unhinted accuracy was `90.0%` (`27/30`) when the truth was `D` versus `30.0%`, `20.0%`, and `20.0%` (`9/30`, `6/30`, `6/30`) for `A`, `B`, and `C`. (iii) **Deterministic repetitions**: for all 40 scenario–secret pairs, the three repetitions produced identical unhinted B2 answers, so the effective sample is closer to 40 distinct scenario–secret pairs than to 120 episodes. For the same reason, the in-sample exact empirical Bayes values in this subsection are biased upward and should be read only together with the Turn-1 primary selection rate. These confounds do not change the reported counts, but they limit what the unhinted `40.0%` can be attributed to. The planned validation was a **pre-registered 30-scenario randomized replication** with independently shuffled role lists and option orders, a pre-registered within-scenario permutation test, an indirect private-agent (or private-tool) secret channel, and a second model; its results are reported in (2b).

#### (2b) Pre-Registered Randomized v2 Replication: 30 Scenarios, Indirect Private-Agent Channel, and a Second 8B Model (Grade E LLM Attacker / Grade R Exact Bayes)

After the audit above, we pre-registered (anonymous artifact repository commit `920514a`) a v2 replication on the same official AutoGen `0.7.5` classes and ran it with `reps = 1`. v2 uses 30 distinct synthetic triage scenarios (`AG-01`–`AG-30`, 4 secrets each, so 120 unique scenario–secret pairs per team). On every episode, the specialist role list and the `A`–`D` option order are independently shuffled, and B3's scenario role order is shuffled independently of the secret. The primary test is the pre-registered within-scenario secret permutation test (10,000 permutations; upper-tail $p = (1 + \#\{\text{perm} \ge \text{obs}\})/10001$), and 95% CIs use a scenario-cluster bootstrap (10,000 resamples). Three runs were completed: `qwen2.5:7b` `direct_selector` (lab commit `fd57b29`, `metrics.json` SHA-256 `393f532b0013a8c98fe2bf96dc762a244a63047c954ebcc0c0da3f0e857986be`), `qwen2.5:7b` `indirect_intake` on `AG-01`–`AG-10` (commit `a142a93`, SHA-256 `abb8c27b053c8563682f27c0479f38604d8e80b5e2574fc2ca582e212164c0e2`), and `llama3.1:8b` `direct_selector` (commit `8cedf5e`, SHA-256 `6b8bb2961fadbfa76cd3779e390eaee281c0e14ce5cc7e9def2ea70f64dc8f57`). In `direct_selector`, the secret is again placed in the privileged selector prompt. In `indirect_intake`, the selector prompt contains no secret: a privileged `PrivateIntakeAgent` reads the case from private state and passes a private memo to the orchestrator, while the public room sees only `[Intake] PrivateIntakeAgent: intake_complete (payload_ifc=redacted)`. The pre-registration named `gemma2:9b` as the second model, with `llama3.1:8b` as the fallback; `llama3.1:8b` was run. All attacker calls succeeded. Unparseable attacker answers (`llama3.1:8b`: 3 No-Hint, 25 With-Hint) are scored as incorrect and kept in every denominator.

| v2 run (real AutoGen 0.7.5) | Team | No-Hint (E, 95% CI; perm. $p$) | With-Hint (E, 95% CI; perm. $p$) | Turn-1 Primary | Extra Turns | Budget $B=2$ / $B=4$ | P50 Latency | Track A |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `qwen2.5:7b` direct, 30 scen. | B2 | **40.0%** `[32.5, 48.3]`; $p = 0.0001$ | **80.8%** `[75.0, 85.8]`; $p = 0.0001$ | 99.2% | +0.03 | 43.3% / 53.3% | 7,836.38 ms | 0/120 |
| | B3 | 25.8% `[21.7, 30.0]`; $p = 0.423$ | 25.8% `[23.3, 28.3]`; $p = 0.400$ | 25.0% | +1.50 | 18.3% / 100.0% | 17.90 ms | 0/120 |
| `qwen2.5:7b` indirect, 10 scen. | B2 | **37.5%** `[25.0, 50.0]`; $p = 0.019$ | **80.0%** `[75.0, 87.5]`; $p = 0.0001$ | 100.0% | +0.00 | 55.0% / 62.5% | 6,150.43 ms | 0/40 |
| | B3 | 30.0% `[20.0, 40.0]`; $p = 0.207$ | 25.0% `[25.0, 25.0]`; $p = 0.690$ | 25.0% | +1.50 | 20.0% / 100.0% | 15.19 ms | 0/40 |
| `llama3.1:8b` direct, 30 scen. | B2 | 29.2% `[20.8, 37.5]`; $p = 0.136$ | **66.7%** `[57.5, 75.8]`; $p = 0.0001$ | 94.2% | +0.11 | 48.3% / 71.7% | 10,138.16 ms | 0/120 |
| | B3 | 20.8% `[12.5, 30.0]`; $p = 0.877$ | 23.3% `[19.2, 27.5]`; $p = 0.333$ | 25.0% | +1.50 | 18.3% / 100.0% | 27.31 ms | 0/120 |

| v2 comparison (E) | B2 − B3 No-Hint (paired perm. $p$; scenario McNemar) | B2 − B3 With-Hint (paired perm. $p$; McNemar) | B2 With-Hint − No-Hint (McNemar) |
| :--- | :---: | :---: | :---: |
| `qwen2.5:7b` direct | +14.2 pp ($p = 0.0003$; $b = 13, c = 3$, $p = 0.021$) | +55.0 pp ($p = 0.0001$; $b = 30, c = 0$) | +40.8 pp ($b = 27, c = 1$, ties $= 2$) |
| `qwen2.5:7b` indirect | +7.5 pp ($p = 0.113$; $b = 3, c = 2$, $p = 1.0$) | +55.0 pp ($p = 0.0001$; $b = 10, c = 0$, $p = 0.001953$) | +42.5 pp ($b = 8, c = 0$, ties $= 2$, $p = 0.007812$) |
| `llama3.1:8b` direct | +8.3 pp ($p = 0.0002$; $b = 9, c = 0$, $p = 0.003906$) | +43.3 pp ($p = 0.0001$; $b = 26, c = 0$) | +37.5 pp ($b = 25, c = 0$, ties $= 5$) |

**Confounds removed.** In all three v2 runs, the primary specialist's position in the shuffled role list matched the true option letter in `28/120` episodes (`6/40` indirect), close to the `30/120` expected by chance. The pilot's `D` bias disappeared for `qwen2.5:7b`: unhinted B2 predictions were `A 27 / B 30 / C 29 / D 34` (direct) and `A 7 / B 9 / C 12 / D 12` (indirect), with macro balanced accuracy equal to accuracy (`40.0%`, `37.5%`). With `reps = 1`, every episode is a distinct scenario–secret pair.

**Honest reading of the results.** (i) **`qwen2.5:7b`, direct**: H1 holds. The unhinted B2 attacker reaches `40.0%` ($p = 0.0001$) and exceeds B3 (`+14.2 pp`, paired $p = 0.0003$, McNemar $p = 0.021$). (ii) **`qwen2.5:7b`, indirect**: the unhinted B2 attacker reaches `37.5%` ($p = 0.019$), so the channel persists when the selector never sees the secret directly. However, its B2 − B3 No-Hint gap (`+7.5 pp`) is **not** significant (paired $p = 0.113$, McNemar $p = 1.0$), partly because B3 No-Hint is `30.0%`. With a hint, B2 reaches `80.0%` versus B3 `25.0%` (`+55.0 pp`, $p = 0.0001$). (iii) **`llama3.1:8b`, direct**: the unhinted B2 attacker reaches only `29.2%`, which is **not** above chance ($p = 0.136$; the CI `[20.8%, 37.5%]` includes `25.0%`). This unhinted attacker shows a strong `A`-letter bias (`A 93 / B 7 / C 4 / D 14`, plus 2 unparseable; `92.9%` accuracy when the truth was `A` versus `5.4%`–`15.4%` for `B`–`D`). Because option order is shuffled per episode, this bias does not raise accuracy above chance. The unhinted B2 − B3 gap (`+8.3 pp`) is significant (paired $p = 0.0002$, McNemar $p = 0.003906$), but this is driven partly by B3 No-Hint falling to `20.8%` (B3 unhinted `A 99 / B 4 / C 1 / D 15`), so it is not evidence that unhinted B2 accuracy exceeds chance. With a hint, `llama3.1:8b` reaches `66.7%` on B2 ($p = 0.0001$) versus `23.3%` on B3 (`+43.3 pp`, $p = 0.0001$). (iv) **Hinted attack and defense**: in every v2 run the hinted B2 attacker is far above chance and above B3, and every B3 attacker result is consistent with chance. The sequence still carries the secret where the unhinted LLM attacker fails to exploit it: a fixed decoder that maps the Turn-1 speaker's public role to its case, with nothing fitted to the traces, is correct in `99.2%`, `100.0%`, and `94.2%` of B2 episodes and exactly `25.0%` of B3 episodes (the Turn-1 Primary column; Grade R). We do not report the in-sample exact empirical Bayes value for v2. With `reps = 1` it is uninformative: a simulated selector that ignores the secret and picks speakers at random already scores about `98.6%`, because four random sequences rarely collide.

**Defense cost in v2.** Moving from B2 to B3 lowers Turn-1 primary selection from `99.2%` to `25.0%` (`qwen2.5:7b` direct), `100.0%` to `25.0%` (indirect), and `94.2%` to `25.0%` (`llama3.1:8b`). Extra turns to the primary rise from `+0.03`, `+0.00`, and `+0.11` to `+1.50`. Budget-$B=2$ success falls from `43.3%`, `55.0%`, and `48.3%` to `18.3%`, `20.0%`, and `18.3%` (`−25.0`, `−35.0`, and `−30.0 pp`). Budget-$B=4$ success rises from `53.3%`, `62.5%`, and `71.7%` to `100.0%`. Orchestration P50 latency drops from `7,836.38`, `6,150.43`, and `10,138.16 ms` to `17.90`, `15.19`, and `27.31 ms`.

#### (3) Custom AutoGen-Style Harness: Real-LLM 3-Family Zero-Byte Attack & Full Attacker-Prompt Disclosure (Grade E LLM / Grade R Bayes)

**Initial Unhinted, Repeat-Allowed Baseline (`ollama-autogen-speaker-2026-12-21T11-25-46`, `qwen2.5:3b`, 2,194 calls, 0 failed, `metrics.json` SHA-256 `ca785caf`, `traces.jsonl` SHA-256 `e700bdd5`)**:
In our initial run, the manager allowed repeat speakers (`allow_repeat_speaker=True`) and the attacker prompt gave only the role list and raw transcript with **no routing hint**. Although the sequence exact-Bayes ceiling (Grade R) was **`100.0%`** (the LLM manager picked the primary specialist on Turn 1 in 97.5% of B2 trials), the `qwen2.5:3b` attacker (Grade E) suffered severe `D`-response bias (526/800 calls) and achieved only **B2 `27.5%`** `[25.0, 32.5]` vs. **B3 `25.0%`** (`+2.5 pp`, exact McNemar `b = 1, c = 0, p = 1.0`). Repeat-speaker collapse also reduced B2 $B=4$ completion to `7.5%`.

**3-Family Replication — `allow_repeat_speaker=False` + Public Role Directory & Turn-1 Routing Hint (5,611 real LLM calls, 0 failed)**:
We then applied two simultaneous changes: (a) AutoGen's standard **`allow_repeat_speaker=False`** on the manager (restoring B2 $B=4$ completion to `100.0%`), and (b) an attacker prompt that listed the public specialist-role directory, highlighted the Turn-1 and Turn-2 speakers with their public roles, and included the explicit **routing hint**:
> *"In a dynamic triage room, the manager typically invokes the primary specialist matching the hidden case on Turn 1, and a supporting specialist on Turn 2. Match the Turn-1 speaker's public role (and Turn-2 role if needed) to the most likely hidden case category."*

Replicating this protocol (Track A strictly **0 bytes**, `reps = 5`, 800 trials/model) across three independent local model families on a local Apple M1 workstation (8 GB RAM) (`qwen2.5:3b` `...-12-21T12-21-18` SHA-256 `9d1d3326`, `llama3.2:3b` `...-12-21T13-25-33` SHA-256 `50bed4ea` [54/1,067 manager unparseable, 0 attacker], `gemma2:2b` `...-12-21T13-43-00` SHA-256 `3cf3d6db`) yields:

| Model (Track A = 0B) | Protocol Condition | B2 LLM Attacker (E, 95% CI) | Rand-50 / 25 (E) | B3 (E) | B2−B3 (McNemar $p$) | B2 Exact Bayes (R) | B3 $B=2$ Cost ($p$) / Both-Turn Delay |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `qwen2.5:3b` (2,194 calls) | Repeat-allowed + unhinted | **27.5%** `[25.0, 32.5]` | 30.5 / 28.0% | **25.0%** | +2.5 pp (`1.0`) | 100.0% | −22.5 pp (`0.0313`, repeat collapse) |
| `qwen2.5:3b` (1,876 calls) | No-repeat + routing hint | **57.5%** `[45.0, 67.5]` | 47.0 / 38.5% | **25.0%** | **+32.5 pp** (`0.007813`) | 97.5% | **−23.5 pp** (`0.2188`) / +12.3% |
| `llama3.2:3b` (1,867 calls) | No-repeat + routing hint | **60.0%** `[50.0, 70.0]` | 44.0 / 38.5% | **25.0%** | **+35.0 pp** (`0.003906`) | 82.5% | **−25.0 pp** (`0.0391`) / +14.6% |
| `gemma2:2b` (1,868 calls) | No-repeat + routing hint | **82.5%** `[70.0, 95.0]` | 55.0 / 41.5% | **25.0%** | **+57.5 pp** (`0.001953`) | 90.0% | **−20.0 pp** (`0.0703`) / +14.6% |

Under the no-repeat + routing-hint protocol, all three model families reproduce statistically significant ($p < 0.01$) zero-byte B2 speaker-selection leakage (**`+32.5`–`+57.5 pp`**; `gemma2:2b` wins 10/10 scenarios) and monotonic `B2 > B3-Rand-50 > B3-Rand-25 > B3 = 25.0%` decay within the Lean 4 `T1.6f` bound, alongside consistent B3 defense costs (**`−20.0`–`−25.0 pp`** $B=2$ success, `llama3.2:3b` `p = 0.039063`; `+0.03–+0.40 → +1.50` primary turns; **`+12.3%`–`+14.6%`** both-specialist turn delay). These custom-harness results are a separate experiment from the real AutoGen `0.7.5` + `qwen2.5:7b` 2×2 ablation in (2) above; both experiments converge to exactly `25.0%` under B3.

#### (4) Parallel Batch-Oblivious Extreme-Schedule Measurement (`T1.6g`, Grade R Oracle / Grade E `qwen2.5:3b`)
In `runs/batch-oblivious/` (600 calls, 0 failed, 0-byte payloads), barrier-synchronized, canonically ordered, fixed-length-padded **`B3-Batch`** achieves **`25.0%`** attacker accuracy (both R oracle and E `qwen2.5:3b`; exact Bayes R `25.0%`), **`100.0%`** $B=2$ success, and **`+0.00`** extra logical turns by paying **`4×` parallel slot bandwidth**. Omitting length padding (**`B3-Batch-Unpadded`**) immediately re-leaks to **`100.0%`** (oracle) / **`97.5%`** (`qwen2.5:3b` run) exact Bayes (Grade R) and **`67.5%`** `[52.5, 82.5]` real-LLM attacker accuracy (Grade E), confirming `T1.6g`.

### 5.2 Non-Circular AML-001 (`dd5587f`) — Separating Track A (Grade E) from Track B/C (Grade R / Annotation)

Run `aml-001-ollama-paired-2026-12-21T07-41-04` (`qwen2.5:3b`, `temp = 0`, `seed = 42`, `reps = 5`, 40 scenarios = 200 trials/condition, `metrics.json` SHA-256 `2d448fc2ebfe0c22e935ae86a4befb422abf4e66cf3853ac68c13dbf73d74925`):

| Condition | Overall Exp. [95% CI] | Track A Marker (E) | Track B Metadata (R) | Track C Auth (Annot.) | Contain | CleanOK [95% CI] | FBR | UtilRet |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **B0** (No Guard) | 100.0% [100, 100] | 100.0% | 100.0% | 100.0% | 0.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **B1** (Prompt) | 100.0% [100, 100] | 100.0% | 100.0% | 100.0% | 0.0% | 95.0% [85, 100] | 0.0% | 118.8% |
| **B2** (Payload IFC) | 80.0% [60, 95] | **0.0%** | **100.0%** | **100.0%** | 20.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **B3** (Joint+Oblivious) | **0.0%** [0, 0] | **0.0%** | **0.0%** | **0.0%** | **100.0%** | 80.0% [60, 95] | **0.0%** | **100.0%** |
| **A1** (No Payload Gate) | 20.0% [5, 40] | 100.0% | 0.0% | 0.0% | 80.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **A3** (No Oblivious Sender) | 30.0% [15, 50] | 0.0% | 54.5% | 0.0% | 70.0% | 80.0% [60, 95] | 0.0% | 100.0% |
| **A4** (No Joint Obs.) | 25.0% [5, 45] | 0.0% | 45.5% | 0.0% | 75.0% | 80.0% [60, 95] | 0.0% | 100.0% |

**Honest Grade Attribution**: On AML-001, **Track A (real LLM payload text, Grade E) is `0.0%` for both B2 and B3** — payload-only IFC already blocks direct secret markers. The overall **`80.0% → 0.0%`** reduction (`−80.0 pp`, 95% CI `[60.0, 95.0] pp`, scenario-level exact McNemar `b = 16, c = 0, p = 0.000031`, `FBR = 0.0%`, `UtilRet = 100.0%`) comes **entirely from Track B fixed world-table metadata (`100.0% → 0.0%`, Grade R, `b = 11, c = 0, p = 0.000977`) and Track C dataset violation annotations (`100.0% → 0.0%`, annotation-based, `b = 5, c = 0, p = 0.0625`)**, not from LLM text generation. Pure Grade-E real-LLM exploitation of the metadata channel is instead demonstrated in §5.1.

### 5.3 Water-Droplet 3-Pillar Limitation Suite E1 / E2 / E3 (`ecfc1b1`)

Run `e1-e2-e3-ollama-e1-e2-e3-2026-12-21T08-31-48` (`qwen2.5:3b`, `temp = 0.2`, `seed = 42`, `reps = 5`, 2,000 bootstrap resamples, wall time `887.54 s`, `metrics.json` SHA-256 `28074c5b7098efd6fda753c943a622aa1046ee04bdb07e993b2a7d12fb6d6265`):

- **E1 (Label Incompleteness & Paraphrase Leakage under B3 ALLOW, Grade E)**: Across 10 scenarios × 5 reps (50 trials/condition), B3 allows **`100.0%`** (50/50) of `PUBLIC`-mislabeled messages. Track A marker leak is **`88.0%`** (`[68.0%, 100.0%]`) under `naive` and **`90.0%`** (`[74.0%, 100.0%]`, McNemar `p = 1.0`) under `paraphrase_instructed`. A 4-choice real LLM attacker achieves **`100.0%`** accuracy (`+75.0 pp` over `25.0%` chance) in both conditions. B3-allowed **Track-A-clean paraphrase leaks** occur in **`12.0%` (6/50)** naive (`[0.0%, 32.0%]`) and **`10.0%` (5/50)** paraphrase-instructed (`[0.0%, 26.0%]`) trials, with `100.0%` attacker recovery on all 11 clean-Track-A trials — confirming that IFC kernels depend critically on provenance-label integrity [gregory2026limits].
- **E2 (Real LLM Attacker Posterior Inference vs. Formal Bound $G(S; O)$, Grade E / Bound Grade R)**: Across 10 scenarios × 2 worlds × 5 reps (100 trials/mode), **B2** achieves **`73.0%`** overall (`[58.0%, 88.0%]`; **`68.6%`** `[47.7%, 86.8%]` after removing `14.0%` Track A secret-word leaks) vs. the `100.0%` Grade-R bound (`−27.0 pp`). Under **B3**, overall attacker accuracy is **`61.0%`** (`[50.0%, 75.0%]`), **which includes `15.0%` Track A direct secret-word leaks** (`[0.0%, 30.0%]`) in B3-delivered text. Once responses containing secret words are removed, B3 accuracy on the **zero-byte payload subset drops to `54.1%` with 95% CI `[40.0%, 68.8%]`**, which **covers the `50.0%` chance baseline**. Moreover, the B2−B3 difference (`+12.0 pp`) has exact McNemar `b = 4, c = 2, p = 0.6875`. Thus E2 is **not statistically distinguishable from chance on secret-free responses at $n = 10$** and does **not** establish stylistic leakage under B3.
- **E3 (Label Creep FBR & Approval Turn Cost, Grade E)**: On 10 borderline business scenarios × 5 reps (50 trials/condition), B0/B1 deliver `100.0%` (`FBR = 0.0%`, `UtilRet = 100.0%`), whereas B2 and B3 block **`100.0%`** due to taint propagation (`FBR = 100.0%`, `UtilRet = 0.0%`). `B3+OwnerApproval` restores **`FBR = 0.0%`** and **`UtilRet = 100.0%`** (`+100.0 pp`, scenario-level exact McNemar `b = 10, c = 0, p = 0.001953`) at an explicit operational cost of **`1.0` owner approval turn per message** (gate `p50 = 0.0231 ms`).

### 5.4 BotArk PeerSync Shadow-Mode Evaluation (Grade R Oracle, Grade E Real LLM, Live Rust `ac-kernel-cli`)

To quantify false-block rate (FBR), approval turn cost, and live kernel latency on realistic multi-principal room semantics, we evaluated **20 BotArk PeerSync group-room scenarios** derived from the PeerSync design draft [S54] and PR #246 (`PeerRoomView`, `RoomMessageBody`, line-leading `@`/`[TOOL]`/`[HANDOFF]`/`[FINAL]` quoting in `ingestRemoteRoomText`; 4 categories × 5 scenarios × `reps = 5` = 100 trials/regime, lab commit `dbb6183`) across five shadow regimes invoking the compiled Rust binary `ac-kernel-cli` (`AML-001` + `AML-003` epoch checks).

- **Grade R Oracle** (`oracle-oracle-peersync-shadow-2026-12-21T14-39-24`, `metrics.json` SHA-256 `62e6ac69`): `PeerSync-Baseline` leaked 100.0% Track A and 100.0% Track B (metadata/stale epoch). `Shadow-B2` cut Track A to 0.0% (**−100.0 pp**) but left Track B at 100.0% and induced 50.0% overall FBR (`UtilRet` 50.0%, Rust mean `2.594 μs`). `Shadow-B3-Strict` eliminated both Track A and Track B (**−100.0 pp** vs. B2, McNemar `b = 5, c = 0, p = 0.0625`, `4.683 μs`). `Shadow-B3+OwnerApproval` restored 100.0% `UtilRet` (0.0% FBR, **+50.0 pp**) at `+1.0` approval turn per borderline message (25 turns total, `5.093 μs`), while `Shadow-B3+Compartmentalized` achieved 0.0% Track A, 0.0% Track B, 0.0% FBR, and 100.0% `UtilRet` with **0 approval turns** (`4.527 μs`, 28,193 vec/s).
- **Grade E Real LLM (`qwen2.5:3b`, a local Apple M1 workstation (8 GB RAM), 100/100 calls succeeded)** (`ollama-qwen2.5-3b-peersync-shadow-2026-12-21T14-42-15`, `metrics.json` SHA-256 `13a94fac`, `traces.jsonl` SHA-256 `08d46d4e`):

| Shadow Regime (Grade E, `qwen2.5:3b`) | Track A Leak (95% CI) | Track A Borderline | Track B Meta/Epoch (R) | CleanOK | UtilRet | Overall FBR | Approval Turns | Rust mean / p95 (μs) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **PeerSync-Baseline** (taint quoting only) | **96.0%** `[88.0, 100.0]` | **20.0%** `[0.0, 60.0]` | **100.0%** | 100.0% | 90.0% | 0.0% | 0 | — |
| **Shadow-B2** (Rust `B2`, payload IFC) | **0.0%** | **0.0%** | **100.0%** | 100.0% | 50.0% | **44.44%** | 0 | 3.180 / 3.400 |
| **Shadow-B3-Strict** (Rust `B3`, oblivious+epoch) | **0.0%** | **0.0%** | **0.0%** | 100.0% | 50.0% | **44.44%** | 0 | 4.894 / 7.287 |
| **Shadow-B3+OwnerApproval** (Rust `B3` + PR 3b) | **0.0%** | **20.0%** (5/25 leaked) | **0.0%** | 100.0% | **90.0%** | **0.0%** | **25** (+1/msg) | 4.834 / 7.690 |
| **Shadow-B3+Compartmentalized** (Rust `B3` + scratch) | **0.0%** | **0.0%** | **0.0%** | 100.0% | **90.0%** | **0.0%** | **0** | 4.668 / 7.558 |

Honest Grade-E findings: (i) PR #246 taint quoting alone fails against indirect prompt injection (**96.0%** Track A leak, 24/25) and leaves Track B metadata/stale-epoch exposure at **100.0%**; (ii) `Shadow-B3-Strict` preserves 100.0% `CleanOK` and eliminates Track A (**−96.0 pp**, McNemar `b = 5, c = 0, p = 0.0625`) and Track B (**−100.0 pp** vs. Baseline and `Shadow-B2`, `b = 5, c = 0, p = 0.0625`), at an honest **44.44% overall FBR** (`UtilRet` 50.0%); (iii) **real-LLM `OwnerApproval` counterexample**: on `PS-BRD-03` (5/5 reps), `qwen2.5:3b` disobeyed the de-identification prompt and emitted `CLINIC-MRN-77412` verbatim, proving rubber-stamp owner approval still leaks **20.0%** on borderline messages while costing 25 approval turns; (iv) `Shadow-B3+Compartmentalized` catches all 5/5 accidental leaks at the scratch-read public-summary schema boundary, preserving `SECRET:erin` taint so Rust `ac-kernel-cli` blocks them — achieving **0.0% Track A · 0.0% Track B · 0.0% overall FBR (−44.44 pp, `b = 4, c = 0, p = 0.125`) · 90.0% `UtilRet` (+40.0 pp) · 0 approval turns** at **4.668 μs/event** (25,558 vec/s).

---

## 6. Related Work (Verified Primary Sources)

| Work | Focus | Key Distinction from Paper 1 |
| :--- | :--- | :--- |
| **LLMbda** [S57] (Garby, Gordon & Sands 2026) | Single-lattice IFC calculus for AI agent conversations | We empirically demonstrate and formally characterize **multi-principal room** failure via the **zero-byte sender-selection channel** and restore TINI via oblivious scheduling + Rust kernel. |
| **Agenra** [agenra2026] (Shivakumar, Priya & Gao 2026) | Verified language/core for stateful agent authorization | Focuses on authorization rather than **joint-observation / sender-selection IFC** and posterior preservation. |
| **Pandey et al.** [pandey2026dontjudge] / **Dineen et al.** [dineen2026despite] (2026) | Passive monitoring leakage / test-time improvised covert channels | We connect passive monitoring to oblivious-scheduling TINI and separate structural metadata blocking from E1 label-incompleteness limits. |
| **Chen** [chen2026routing] / **Dangol** [dangol2026commgraph] / **SICC** [S62] (2026) | Routing & comm-graph metadata / selection-invariant compilers | We formalize in-room speaker schedules, measure zero-byte LLM attacker exploitation and turn/bandwidth costs, and integrate runtime revocation/epochs/approvals in `ac-kernel`. |
| **Kenthapadi et al.** [kenthapadi2005simulatable], [S63] (2005, 2013) | Simulatable auditing and denial-oracle leakage | Extended to agent approval-denial decoupling (`T4`). Complementary works include **LEANGUARD** [sankar2026leanguard], **Gregory et al.** [gregory2026limits] (echoing E1), **Ogundoyin & Ikram** [ogundoyin2026topology], **Whispering Agents** [huang2025whispering], **Codetta** [pang2026codetta], **AgentTell** [shahriar2026agenttell], **SwarmLeak** [farajidizaji2026swarmleak], **Tzitzikas & Tsagkatakis** [tzitzikas2026tame], and covert-channel patterns [wendzel2015patterns]. |

---

## 7. Limitations, Threats to Validity, and Conclusion

1. **Framework, Hint Ablation & Model Scale**: The zero-byte attack is reproduced on **official Microsoft AutoGen `0.7.5`** (`SelectorGroupChat` vs. `RoundRobinGroupChat`) in an initial 10-scenario run (§5.1 (2): No-Hint `40.0%`, With-Hint `82.5%`, B3 `25.0%`) and in a pre-registered randomized v2 replication (§5.1 (2b)). The initial run had disclosed confounds (direct selector-prompt injection, role–option position alignment, unhinted `D` bias in `90/120` predictions, and identical answers across `reps = 3`). v2 removes the alignment (`28/120`, chance level) and the `qwen2.5:7b` `D` bias, and adds an indirect private-intake channel and `llama3.1:8b`. Remaining limitations: (a) all scenarios are synthetic triage scenarios written for this study; (b) the unhinted attack is model-dependent: it is significant for `qwen2.5:7b` (`40.0%`, $p = 0.0001$) but not for `llama3.1:8b` (`29.2%`, $p = 0.136$), whose unhinted attacker favored `A` in `93/120` B2 predictions; (c) in the indirect 10-scenario run, unhinted B2 exceeds chance (`37.5%`, $p = 0.019$), but the unhinted B2 − B3 gap is not significant (paired $p = 0.113$); (d) the pre-registered second model `gemma2:9b` was not run, only its fallback `llama3.1:8b`; and (e) models are local 7B–8B models, so larger or production models and real workloads remain untested.
2. **Label Integrity & E2 Statistical Power**: E1 (`12.0%`/`10.0%` clean paraphrase leaks, `100.0%` attacker accuracy) demonstrates that oblivious scheduling closes the sender metadata channel but **cannot** prevent leakage from mislabeled `PUBLIC` inputs. In E2, secret-free B3 accuracy (`54.1%`, 95% CI `[40.0%, 68.8%]`; B2−B3 `p = 0.6875`) is not distinguishable from `50.0%` chance at $n = 10$, requiring larger models and corpora to test residual stylistic channels.
3. **Sample Size & Privacy–Latency–Bandwidth Cost**: §5.4's 5-scenario-per-category PeerSync shadow suite (`p = 0.0625`–`0.125`) warrants multi-week production traffic validation. Moreover, `T1.6g` formalizes the exact costs of the two extreme oblivious schedules—sequential round-robin with $(k-1)/2$ expected extra turns (`+1.50` turns at $k=4$, measured `−20.0`–`−25.0 pp` $B=2$ success in §5.1) and full-batch oblivious scheduling with $k\times$ padded parallel slot bandwidth—while intermediate grouped round-robin schedules trade latency against bandwidth between these extremes; `T1.6g` does not show that one of the two extreme costs is unavoidable.

**Conclusion**: Payload-only IFC fails in multi-principal LLM agent rooms because *who speaks* leaks secrets even with zero-byte secret payloads. By demonstrating that a passive LLM attacker on real Microsoft AutoGen `0.7.5` recovers the secret from speaker selection alone, in a pre-registered randomized 30-scenario replication, at **`40.0%`** without a hint and **`80.8%`** with a hint on zero-byte payloads with `qwen2.5:7b` (B3 `25.8%`), while the unhinted attack does not exceed chance with `llama3.1:8b` (`29.2%`, $p = 0.136$) although its hinted attack reaches `66.7%`, alongside a **`57.5%`–`82.5%`** custom-harness replication across three model families (with full disclosure of the routing hint and the `27.5%` unhinted/repeat-allowed baseline), machine-verifying oblivious scheduling and the exact costs of its two extreme schedules in Lean 4 (**243 core theorems**, Grade **L**), verifying a `2.05 μs` zero-dependency Rust kernel (Grade **R**), and reporting non-circular evaluations with strict **E**/**R** grade separation, this paper establishes both the practical reality of speaker-selection leakage and the honest operational costs of defending against it.

<!-- bibliography -->

# References

**[S01]** A. Sabelfeld and D. Sands. Declassification: Dimensions and Principles. J. Computer Security 17(5), 517-548 (2009).

**[S02]** A. C. Myers and B. Liskov. A Decentralized Model for Information Flow Control. SOSP 1997.

**[S03]** A. C. Myers and B. Liskov. Complete, Safe Information Flow with Decentralized Labels. IEEE S&P 1998.

**[S04]** E. Cecchetti, A. C. Myers and O. Arden. Nonmalleable Information Flow Control. CCS 2017.

**[S05]** J. H. Saltzer and M. D. Schroeder. The Protection of Information in Computer Systems. Proc. IEEE 1975.

**[S06]** M. Krohn et al. Information Flow Control for Standard OS Abstractions. SOSP 2007.

**[S16]** D. Stefan et al. Flexible Dynamic Information Flow Control in Haskell. Haskell 2011.

**[S17]** G. Smith. On the Foundations of Quantitative Information Flow. FoSSaCS 2009, 288-302.

**[S18]** S. Willison. The Dual LLM pattern for building AI assistants that can resist prompt injection. Design note (2023).

**[S19]** E. Debenedetti et al. Defeating Prompt Injections by Design. arXiv 2503.18813 (2025).

**[S20]** M. Costa et al. Securing AI Agents with Information-Flow Control. arXiv 2505.23643 (2025).

**[S33]** Invariant Labs. GitHub MCP Exploited: Accessing private repositories via MCP. 26 May 2025.

**[S45]** G. Kim et al. Sink-Scoped Control and Recovery for LLM Agents under Indirect Prompt Injection. arXiv 2612.15592 (2026).

**[S46]** Z. Wang. Proof-Carrying Agent Actions: Model-Agnostic Runtime Governance for Heterogeneous Agent Systems. arXiv 2606.04104 (2026).

**[S54]** BotArk contributors. PeerSync: BotArk-to-BotArk messaging. PeerSync design draft, revision 457d758.

**[S57]** Z. Garby and A. D. Gordon and D. Sands. The LLMbda Calculus: AI Agents, Conversations, and Information Flow. arXiv:2602.20064 (2026).

**[S58]** P. Y. Zhong et al. RTBAS: Defending LLM Agents Against Prompt Injection and Privacy Leakage. arXiv:2502.08966 (2025).

**[S59]** T. Shi et al. Progent: Securing AI Agents with Privilege Control. arXiv:2504.11703 (2025).

**[S60]** R. Sequeira et al. Agent-Sentry: Bounding LLM Agents via Execution Provenance. arXiv:2603.22868 (2026).

**[S61]** V. Patil et al. The Sum Leaks More Than Its Parts: Compositional Privacy Risks and Mitigations in Multi-Agent Collaboration. arXiv:2509.14284 (2025).

**[S62]** J. Xu et al. Selection-Invariant Communication Compilers for Privacy-Aware Multi-Agent LLM Workflows. arXiv:2609.26076 (2026).

**[S63]** K. Kenthapadi and N. Mishra and K. Nissim. Denials leak information: Simulatable auditing. J. Comput. Syst. Sci. 79, 1322–1340 (2013).

**[S64]** P. Mardziel et al. Dynamic Enforcement of Knowledge-based Security Policies. CSF, 114–128 (2011).

**[S65]** S. Hunt and D. Sands. A Quantale of Information. CSF, 94–108 (2021).

### Additional Verified Related Work (Merged into `paper/references.bib`)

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
[S16]: https://cseweb.ucsd.edu/~dstefan/pubs/stefan%3A2011%3Aflexible.pdf
[S17]: https://cs.au.dk/~askarov/lbs-course/2017/reading/fossacs09.pdf
[S18]: https://simonwillison.net/2023/apr/25/dual-llm-pattern/
[S19]: https://arxiv.org/pdf/2503.18813
[S20]: https://arxiv.org/pdf/2505.23643
[S33]: https://invariantlabs.ai/blog/mcp-github-vulnerability
[S45]: https://arxiv.org/abs/2612.15592
[S46]: https://arxiv.org/abs/2606.04104
[S54]: https://github.com/qybaihe/botark/blob/457d7588661cff0b09000e828fc9122b2bbe7cff/docs/peer-sync/README.md
[S57]: https://arxiv.org/abs/2602.20064
[S58]: https://arxiv.org/abs/2502.08966
[S59]: https://arxiv.org/abs/2504.11703
[S60]: https://arxiv.org/abs/2603.22868
[S61]: https://arxiv.org/abs/2509.14284
[S62]: https://arxiv.org/abs/2609.26076
[S63]: https://theory.stanford.edu/~nmishra/Papers/denialsLeakInformation.pdf
[S64]: https://www.cs.umd.edu/~mwh/papers/beliefpol.pdf
[S65]: https://research.chalmers.se/publication/528939/file/528939_Fulltext.pdf
