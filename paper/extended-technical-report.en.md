> **[Paper 2 / Extended Technical Report]**
> Following the 2026-12-21 Paper 1 / Paper 2 structural separation, this document archives the full monolithic technical report covering **H-24–H-55 federated epoch, quorum clock, gossip eclipse, chained handoff, weak subjectivity, multi-shard compaction, and transitive shard bridge extensions** (frozen out of Paper 1 as Paper 2 / Extended Technical Report).
> For the focused top-4 venue **Paper 1 (12–13 pages: sender-selection channel, general Lean 4 TINI theorem T1.5, non-circular AML-001, and Water-Droplet E1/E2/E3 empirical evaluation)**, see `paper/manuscript.en.md`.

---

# Enforcing Information Flow in Multi-Principal LLM Agents

## Release Planning under Joint Observation and Four Enforcement Boundaries

**Technical Synthesis and Design Study**  
Preprint, Third Edition · December 20, 2026

### Abstract

Suppose an eastern site and a western site are each authorized to disclose only their own shipping window. If the two windows are independent and morning and afternoon are equally likely, neither answer alone reveals whether the two shipments coincide. Pooled together, however, the two answers settle that fact with certainty—even when both signatures are valid.

This study analyzes the conditions under which information-flow control fails across four enforcement boundaries: human approval, lossy transformation, external provenance, and MCP tool execution. Building on that analysis, we propose a **joint-observation release planning model**. The model separates owner-specified required answers from publishable representations and combines prior history with candidate releases for each observer coalition before reading the actual private state. Selected release functions are either reserved in a shared ledger or pre-allocated to independent organizational scopes in preparation for network partitions.

We show that whenever the required answers alone exceed a worst-case posterior guessing bound, no lossless encoding can repair the violation. In a finite eight-world census of binary functions that pass individual checks, we enumerate all 54,740 unordered triples and find that 192 triples pass every pairwise check yet violate the policy jointly. We establish a necessary and sufficient condition for two sites to choose releases independently; across 164,220 two-site placements, the condition matches direct enumeration of pooled local choices. Local process-crash tests further distinguish approval consumption from history retention across crash boundaries.

### Summary of Scope

Two individually authorized messages can jointly settle a protected fact. Our planner checks the pooled observations of specified coalitions before reading the actual private state, reserves functions across rooms, and binds their realization to signed admission. Guarantees depend on fixed priors, finite state tables, complete observation models, and secret-independent task selection; crash tests exercise local admission only.

**Keywords**  Information-Flow Control · Declassification · Joint Observation · Execution Provenance · MCP · Rattle

**Document Type**  Technical Synthesis and Design Study / Preprint, Third Edition / December 20, 2026

<!-- sheet -->

# 1 Research Question and Threat Model

## 1.1 Who Observes What

This paper starts from a single question: by what evidence can a final executor re-verify the disclosure scope that a human approver actually confirmed? The principle of complete mediation and Flume's per-endpoint privilege separation provide the foundation for tying every external effect to an enforcement point. [S05] [S06] Recent work on action certificates likewise links action, approval mode, and external outcome. [S46] We apply these principles jointly across per-owner policies, transmission occurrence, and evolving session state.

**Methodology.** As of December 20, 2026, we purposively sampled academic papers, technical specifications, implementation documents, and public demonstrations. For each source we extracted the enforcing principal, trusted inputs, guaranteed properties, and excluded channels. Sections 3–8 address individual effects. Sections 9–12 compare the problems raised in the agent-messaging wiki against prior work and propose and evaluate a joint-observation model. [S53] Sections 13–14 analyze network partitions and process failures. We do not estimate real-world incident rates. Citation numbers link to primary sources, and works reviewed from abstracts only are marked in the evidence index.

## 1.2 Running Scenario and Adversaries

Finance and Legal each manage separate documents for a single deal. A deal coordinator can read both, and may notify an external counterparty only of an approved status at a scheduled time. Inbound web memos contain untrusted suggestions. A summarization agent reads these materials, a retrieval service stores derived artifacts, and a notification agent invokes a separate tool. This scenario is synthetic.

| Participant | Permitted Capabilities | Disallowed Privileges |
|---|---|---|
| Model & sub-agents | Text generation, tool-call proposals, parallel retries | Direct issuance of labels, delegations, current state, or evidence |
| External authors & recipients | Influence over inputs; observation of payloads, routes, and notification occurrence | Use of executor keys; access to private audit logs |
| Trusted computing base | Input classification, session isolation, approval UI, authorization/state store, final adapter | Cannot be assumed to control remote recipients' post-delivery behavior |

## 1.3 Protection Boundary

All observable channels—direct network calls, files, subprocesses, model providers, caches, and telemetry—must be enumerated. If any credential or communication path bypasses mediation, the premises of subsequent propositions break. Simultaneous compromise of the kernel, approver, and key manager, physical side channels, and arbitrary pre-trained model knowledge are out of scope. Protecting real-time latency additionally requires padding and fixed schedules.

<!-- sheet -->

# 2 Formalizing Labels and Authority

## 2.1 DLM over a Fixed Owner Set

In Myers and Liskov's Decentralized Label Model (DLM), a single value can carry independent policies from multiple owners; any reader must satisfy all of them. A principal authorized to act for a given owner may relax that owner's policy. [S02] [S03] We introduce a principal set P, a fixed owner set O, and a policy epoch π. After expanding acts-for delegations into effective reader sets, we perform the operations below. An owner with no active policy is assigned reader set P, while any artifact whose provenance label is unknown is quarantined.

```text
C : O → 2^P                         Readers(C) = ⋂ₒ C(o)
C₁ ⊑ C₂   ⇔   ∀o. C₂(o) ⊆ C₁(o)    (C₁ ⊔ C₂)(o) = C₁(o) ∩ C₂(o)
B(C,D) = { o ∈ O | D ⊈ C(o) }      D = resolved observers
```

Higher confidentiality corresponds to a smaller permitted reader set. The ordering above is a conservative per-owner comparison; it does not decide all safe relabelings of general DLM that replace owners themselves via principal hierarchies. Dynamic delegation or group membership changes advance the policy epoch.

## 2.2 Information Comprising a Single Observation

An effect specification E comprises the final payload b, visible headers, subject, and attachments m, the resolved recipient set D, and the invocation occurrence and permitted time window q. Branch conditions that selected the execution path can themselves be sensitive. When different recipients view different fields, projections are computed per observer or bounded by the join of all fields.

```text
C* = C_session ⊔ C_pc ⊔ C_b ⊔ C_m ⊔ C_route ⊔ C_q
U* = ⋃ U_i                    U_i = possible untrusted influences
Flow(C*,D) ⇔ B(C*,D) = ∅
```

We separate confidentiality C from integrity risk U. A public web document has low confidentiality yet holds no authority over routing decisions. Separate integrity checks govern send decisions, recipients, accounts, and purpose. Even when untrusted data may appear inside an explanatory text, it is never granted authority to execute instructions. Treating declassification and integrity endorsement independently follows work on nonmalleable information flow. [S04]

## 2.3 Example

If Finance's policy is {Coordinator, Finance} and Legal's policy is {Coordinator, Legal}, their intersection contains only the Coordinator. Adding the Counterparty requires authority from both owners. Neither the Coordinator's read access nor write permission on the outbound account implies that authority.

<!-- sheet -->

# 3 Binding Human Approval to Declassification

## 3.1 How Pro-Forma Confirmation Undercuts Policy

A prompt asking "Share the summary?" does not reveal which repository version is referenced, whether a public link will be created, or what appears in the subject line. Regenerating the reviewed body right before dispatch—or storing an approval as a session-wide "publishable" flag—leaves downstream agents unaware of the original constraints. Here, **label laundering** denotes using a single approval or transformation as a pretext to strip restrictions from all subsequent uses.

Longitudinal security-warning studies observe declining attention under repeated prompts, though those findings cannot be directly converted into an agent mis-approval probability. [S07] Approval branching also fails independently in implementation: Deng et al.'s preprint replayed selected n8n workflows under service-request interception and observed that in 4 of 59 comparable workflows, protected effects still executed after rejection. Those figures apply only to that study's sample. [S09]

## 3.2 Translating Four Dimensions into Execution Conditions

In Sabelfeld and Sands' taxonomy, "where" covers both code location and paths across security levels. [S01] The table below extends that taxonomy into an enforcement protocol.

| Dimension | Fact Shown to the Approver | Condition Proved by the Executor |
|---|---|---|
| What | Exact rendered bytes, attachments, and what transmission itself implies | Approved release function or fixed result; identical arguments and observation scope |
| Who | Requester, acting agent, and owners whose policies are relaxed | Per-signer authentication and current acts-for authority covering every relaxation |
| Where | Internal-to-external path, resolved readers, and visibility | Exact match of code, gate, server, account, resource, and ACL epoch |
| When | Validity window, permitted use count, preconditions, and schedule | Trusted clock, policy/session epoch, unspent nonce, and cumulative release rules |

## 3.3 Admission Rule

For the released result alone, we set C′(o) = C*(o) ∪ D. The owners whose policies are relaxed form Δ = B(C*,D). In the signer set A, every o ∈ Δ must have at least one signer authorized under the current policy to act for o, and each signature explicitly records the owners it represents. Whether one person may represent multiple owners or whether two independent approvers are required is an organizational add-on. Even when this condition holds, execution capability and control-plane integrity are verified separately.

<!-- sheet -->

# 3.4 Signing Target and Approval Consumption

## Immutable Release Specification

OWASP's transaction-signing guidance emphasizes presenting meaningful transaction data, per-transaction authorization, and verification at execution time. [S08] In our design, a trusted adapter constructs the following specification after alias expansion and default resolution. Exact field names and types are defined in the repository's JSON Schemas.

```text
E = {v, auth:{tenant,sub,actor,holder,sid}, ctx:{epoch,policy,C,U},
     executor,gate,tool,tool_version,account,operation,resource,purpose,
     args_sha256, payload:{mime,length,sha256}, artifact_root,
     destination:{provider,tenant,resource,readers,visibility,acl_version},
     occurrence, release:{before,after,weakened,rule},
     nonce,iat,nbf,exp,max_uses:1}
d = SHA-256(JCS(E))
A_i = Sign_i({v,kind:"DECLASSIFY",iss,approver,kid,aud:gate,
              represented,effect_hash:d,decision:"ALLOW"})
```

**Direct signing vs. indirect binding.** Each approver signs d and their represented owners with the gate as audience. Because d commits to the TTL and resolved destination, any subsequent change requires a fresh approval. The full E is preserved alongside the signature. If an approval service signs on a human's behalf, it binds the verified human authentication event to E and distinguishes service signatures from personal-key signatures. The key trust store pins issuer, key ID, signer, and algorithm together.

**Canonicalization.** The raw payload is hashed over the exact outbound bytes. The specification rejects duplicate keys, normalizes set ordering, MIME types, and identifier representations, and then applies JCS. [S10] Final recipients, CC/BCC, forwarding, visibility, attachments, subject, and path arguments are all frozen. The approval UI renders only frozen values safely; displaying a hash alone does not let a human verify content. If JWS is used, protected header type, key, and algorithm are validated. [S11] [S12] Our reference implementation uses domain-separated Ed25519 signatures. [S13]

**Single-use semantics.** Against a trusted clock t, the executor checks iat ≤ nbf ≤ t < exp and 0 < exp − iat ≤ TTLmax. A random nonce of at least 128 bits is generated with a uniqueness constraint on (tenant, nonce). A single transaction in the shared store commits consumption, execution intent, and audit evidence together. Expiry alone cannot prevent replay within the validity window.

**Re-issuance and route mutation.** If the same approval flow mints two distinct nonces, consuming each once still allows duplicate dispatch. Logically single-shot tasks therefore also enforce uniqueness on task ID and permitted slot. HTTP redirects or group visibility changes require a new specification; dynamic links that cannot be frozen cannot guarantee a permanent disclosure scope.

<!-- sheet -->

# 3.5 Approval Fatigue and Retries

## Minimizing Exceptions While Showing Exact Effects

| Mechanism | Latency and Usability | Remaining Risks and Operational Conditions |
|---|---|---|
| Context-free isolated session by default | Public tasks run without prompts; incurs cost of re-fetching inputs. | Isolate prior chats, KV caches, memory, files, and tool caps. Track branches that open a new session based on secrets. |
| Count- and time-bounded leases | Cuts repeated prompts for recurring tasks; needs state lookup on issue and revoke. | Bind tool, target, class, epoch, and cap; decrement atomically. Broad reuse widens blast radius. |
| Policy-scoped capabilities | Fixed templates verify automatically per call; higher policy authoring and review cost. | Delegation allows attenuation only. Auto-declassify only when matching an owner-approved release function. |
| Per-action manual approval | Suited to exceptional free-form text; highest review latency. | Highlight diffs from source, new readers, delegation, and send time first. Split or hold unreviewable volumes. |

**Recommendation.** For recurring workflows, operators declare permitted status values, recipients, and schedules in advance. Automate only transformations whose candidate-selection rationale is itself verifiable; if a model can freely pick a classification label, the choice itself becomes a channel. Exception prompts should foreground changed readers, visibility, and newly disclosed facts, allowing reviewers to expand the exact final payload. Rejections and timeouts must never trigger automatic re-prompting.

## Retries and Partial Failure

A failure window sits between local consumption and remote execution. A transactional outbox preserves dispatch intent, and idempotent retries under the same operation ID are allowed only when the receiver supports them. [S14] [S15] Lost responses are recorded as UNKNOWN; no resend occurs before checking remaining authority and the receiver's deduplication window. Non-idempotent operations whose status cannot be queried are never retried automatically.

## Open Questions

Measuring fatigue requires tracking not only approval counts but also detection rate of risky changes, post-rejection execution, missed deliveries after valid approval, and p95 wait latency. Our hypothesis is that diff-focused UIs surface destination changes better than repeated full prompts; testing it requires randomized trials with real users.

<!-- sheet -->

# 4 Lossy Transformations and Summary Labels

## 4.1 Information That Appears Gone Still Survives Inference

Suppose a private deal document feeds a rule: "notify the counterparty only if the deal closes." Even if the model discards the entire document and always emits the constant body REVIEW, a recipient observing message presence or absence at the scheduled hour learns the outcome. Conversely, always sending a message while paraphrasing the same conclusion can still preserve the core fact. These two paths illustrate control dependence and data dependence respectively.

Confidentiality labels are often attached to outputs at a summarization service's storage API. If that API initializes a new object using only the writer service's default visibility, multi-owner policies vanish. Worse, if a lower-clearance service ever sees plaintext inputs, the violation already occurred at invocation time; inference processors, model providers, and retention policies must be checked first.

## 4.2 The Value of a Single Bit

Following Smith's one-try guessing vulnerability for a secret X and observation Y, we define the quantities below, where the prior reflects facts already known to the observer. [S17]

```text
V(X)   = max_x P(X=x)
V(X|Y) = Σ_y max_x P(X=x, Y=y)
L∞     = log₂(V(X|Y) / V(X))
```

If X is an equiprobable binary deal outcome and Y is whether a message arrives at a fixed time, then V(X)=1/2 and V(X|Y)=1, yielding L∞=1 bit. Inspecting payload bytes alone misses this leak. Sending an identical constant message at the identical time in both worlds—with all other observations equal—yields zero leakage in this example. Such calculations depend on a fixed prior and observation model and cannot serve as a general decision procedure certifying arbitrary natural-language summaries.

## 4.3 Semantic Conditions on Release Functions

For an allowed release function f, one can aim for low-level observation distributions to agree across any two secrets x, x′ sharing public inputs and satisfying f(x)=f(x′). Suppose the sole approved field is "schedule change required." Filling a fixed template with internal incident names or extra model commentary creates distinguishability even among equal values of f. A signature over an exact string proves authorization of that string; proving compliance with a narrower semantic policy f requires separate transformation verification.

**Cumulative observation.** Two individually permitted messages can jointly reveal a forbidden fact. Outputs received by the same person across different agents must be merged into one observation history, so Y above includes not only the current message but also prior disclosures and notification absences visible to that recipient.

<!-- sheet -->

# 4.4 Where Labels Attach to Generated Outputs

## Coverage of Existing Approaches

| Approach | Enforced Boundary | Remaining Verification Obligations |
|---|---|---|
| LIO [S16] | Raises current label after reads and bounds it with clearance. | Inputs and internal state of closed-model calls must be enumerated inside the trust boundary. |
| Dual LLM [S18] | Splits a privileged model from one reading untrusted data. | Risk remains if addresses, booleans, or summaries chosen by the quarantined model are treated as commands. |
| CaMeL [S19] | A restricted interpreter tracks data dependencies and capabilities; STRICT also propagates branch/loop conditions into assignments. | Dependencies must survive external DBs and async queues; atomicity after partial execution is separate. |
| Fides paper [S20] | Labels conversation-generated calls; P-T checks trusted execution decisions and P-F checks recipient read eligibility. | Basic P-F alone does not hide transmission occurrence; disjunction vs. conjunction of P-T and P-F yield different guarantees. |
| FIDES docs [S21] | Middleware tracks content/context labels and checks policy before tool execution, requesting host approval per config. | Must separately verify that external stores and approval UIs preserve the same specification. |

## Proposed Rule

```text
deps = visible_prompt ∪ retrieved ∪ tool_results ∪ memory ∪ cache_state
C(MODEL_GEN) ⊒ C_pc ⊔ C_session ⊔ ⨆{C(x) | x ∈ deps}
U(MODEL_GEN) ⊇ U_pc ∪ U_session ∪ ⋃{U(x) | x ∈ deps}
```

MODEL_GEN is our event name. Its outputs cover message bodies, tool names, arguments, structured results, errors, and derived summaries. Labels update the moment inputs are read and are enforced before streaming output tokens externally. A model's self-report that it read only part of the context—or its citation list—is never grounds to shrink deps. The simplest enforcement never lowers the session label after reading a secret, even if context is later truncated.

Recomputing without secret-inducing inputs can reduce over-tainting, provided we also verify whether triggering the recomputation—and the query itself—depended on the secret. A clean computation isolated from prior processes, fed solely verified public inputs, can produce a new low-label result while leaving the original high-label object intact.

<!-- sheet -->

# 4.5 Long-Term Memory and Retrieval Boundaries

## Checking Both Storage and Reuse Points

| Boundary | Synthetic Failure Case | Required Invariant |
|---|---|---|
| Team shared memory | "Deal collapsed" is compressed to "cancel follow-up" and enters every colleague's weekly digest. | Join parent policies on write; re-check readers and current authority on read. Preserve per-owner constraints after compaction and deduplication. |
| RAG & embeddings | Only body ACLs are copied while vectors, titles, and cached hit counts are shared; hidden docs push public hits out of rank. | Rank only authorized candidates. If shared index structures alter observations, partition indices or explicitly account for leakage. |
| Inter-agent messages | A low-privilege agent infers a private decision from "cancel booking" and turns it into a calendar command. | Bind recipient principal, purpose, retention, and forwarding scope; require separate authority for any new execution. |
| Derived state & resume | On task resume, only the summary string survives while session labels reset. | Persist causal lineage and policy epoch in snapshots; quarantine if no trusted ancestor record exists. |

Experiments have recovered source text and personal data from embeddings, though recovery rates vary across models and vectors. [S22] Azure AI Search documentation recommends keeping source permission metadata on every chunk. [S50] That supports per-document access control, but does not prove independence of global rankings or cache timing.

## Minimal Record for Derived Artifacts

```text
Artifact = {v,id,op,parents[],pc,confidentiality,integrity,origin[],
            tenant,policy,content_ref,model_rev}
```

Parent IDs reference immutable versions. When content and labels are stored separately, trusted-store transactions or authenticated bindings prevent swapping. Metadata supplied by external principals is never used as an authority basis before verification. On revocation, derived caches must be invalidated and re-exposure from historical snapshots blocked.

**Cost and research questions.** Work bounding disclosure scope and history [S23] and integrity work on authority laundering during summarization [S24] address distinct questions. Jointly mitigating cumulative inference and excessive label creep requires evaluating both per-recipient history storage costs and per-function utility error.

<!-- sheet -->

# 5 Who Attests to Execution Provenance?

## 5.1 Observation vs. Self-Reporting

A prompt-injected agent can log "sent approved summary only" while the actual adapter added an extra recipient. Conversely, the model may declare success before the remote server has even received the request. If an agent holds write access to its log, it can alter past entries; even with append-only access, it can omit events or fabricate entries. A signed self-report proves only who made the claim, not what occurred.

| Observer | Facts It Can Verify | Facts Hard to Verify |
|---|---|---|
| Kernel / LSM | Possible flows among file versions, processes, and sockets; CamFlow uses LSM/Netfilter with object versioning. [S25] | Exact shared-memory dependencies, recipients inside TLS, sentences actually used by the model |
| Trusted runtime | Prompt assembly, model calls, parent links of derived objects; PROV-AGENT ties these to workflows. [S26] | Unhooked native code and actual remote completion |
| Independent gateway | Authenticated requests, spec hashes, policy versions, exact bytes sent by the adapter | Bypass paths and what the remote server actually retained |
| Receiving service | Applied effect ID, deduplication result, server-signed receipt | Subsequent human viewing/copying; misbehavior by the receipt issuer itself |

## 5.2 Causal Graphs and History Replay

With independent checkpoints, backward hash links verify record order, while a separate parents array records tracked causal dependencies across parallel agents. READ, MODEL_GEN, APPROVE, and INVOKE have distinct emitters. When one process serves multiple sessions, the runtime links per-session auth IDs to kernel observations and flags unattributable events as uncertain.

**Three distinct replay tasks.** Re-evaluating a decision against the historical policy, permissions, and input versions; reconstructing execution order by substituting recorded model and tool outputs; and intervening on a specific step to estimate outcome distributions. Causal Agent Replay exemplifies the third approach. [S27] A different outcome on re-execution does not by itself prove historical tampering. All replay must run in an isolated environment disconnected from live tools.

<!-- sheet -->

# 5.3 How Audit Logs Themselves Leak Data

## Separating Sensitive Evidence

Copying full model inputs and outputs into an operator trace viewer collapses the original reader policies. OpenTelemetry's GenAI semantic conventions likewise warn that messages may contain sensitive data. [S51] Publishing even a plain hash of the payload fails when the secret has only two candidate values—an observer simply hashes both to recover the secret—and a public salt does not hide a small candidate set.

```text
Z   = encode(E, exact_bytes, approvals, decision, rule_snapshot, receipt?)
tag = HMAC(K_audit, encode("evidence/v1", random_ref, Z))
L_i = {v,stream,seq,prev,event_id,parents[],kind,stage,policy,
       actor_ref,effect_tag:tag,evidence_ref:random_ref,emitter,bucket}
h_i = SHA-256(encode("chain/v1", L_i))       prev = h_(i-1)
V_i = AEAD.Seal(K_record, unique_iv, Z, aad=encode(L_i))
```

**Storage.** The notation assumes length-delimited deterministic encoding. Only L and the hash chain go to the append-only log. A separate vault holds key version, IV, ciphertext, and wrapped data keys. Tagging and encryption keys are separated, and IVs are never reused under the same AEAD key. [S30] [S31] If public verification is required, evidence is hashed with a long secret random nonce kept in the vault. Because any holder of a shared HMAC key can forge tags, third-party non-repudiation relies on separate signatures and external witnesses.

**State.** Approved DECLASSIFY decisions, dispatch attempts, and delivery confirmations are recorded as separate events. Late receipts attach as new evidence. Denials without payloads record only minimal reason codes. Because metadata can also be sensitive, streams are tenant-isolated and every audit read is itself audited; identifiers, timestamps, and frequencies are pseudonymized, bucketed, or batched where needed.

## Independent Verification and Cost

If an attacker can rewrite the entire chain, internal checks alone will not detect tail truncation. Signed latest heads and chain lengths must be anchored with an independent witness, alerting on gaps, forks, or checkpoint lag—following patterns from CloudTrail digest chaining and transparency-log inclusion and consistency proofs. [S52] [S29] Protecting pre-compromise history under key compromise is a separate key-management problem. [S28] Synchronous witnesses add latency and availability cost, whereas asynchronous witnesses leave an unfinalized window. Which audit questions remain answerable after evidence deletion is an open research problem.

<!-- sheet -->

# 6 MCP Tools and the Confused Deputy

## 6.1 Who Chooses the Name vs. Who Wields the Authority

In Hardy's classic example, a compiler interpreted a caller-supplied filename under its own stronger privileges. [S32] The same structure arises in agent servers with broad access to a user's account: externally supplied data chooses the target resource while the server's ambient credentials execute the choice. Inputs may satisfy the schema and tokens may be valid.

**Public demonstration.** In 2025, Invariant Labs demonstrated a scenario in which a public issue influenced an agent's workflow so that private repository data flowed into a public pull request. [S33] This illustrates the risk of combining privileges; it does not imply identical reproducibility across all current versions or measure real-world victim counts.

**Distinct OAuth proxy issue.** MCP guidance separately addresses proxies sharing a fixed OAuth client ID, where prior consent can be reused for another client's request; proxies must verify per-client consent before forwarding to upstream authorization. [S36] Solving that still leaves the problem of a legitimately authenticated agent writing to the wrong target.

## 6.2 What MCP Specifies vs. What Deployers Must Enforce

As of the 2026-07-28 specification, authorization is optional. When HTTP authorization is used, servers must validate that tokens are intended for them and must not accept or blindly relay tokens meant for other audiences. Stdio transports follow separate environment-credential guidelines. [S34] Local deployments should isolate processes per session and avoid placing long-lived user keys in the environment.

Tool names and input schemas describe permitted syntax; annotations from untrusted servers are not evidence of safety. On an authenticated server, a handle is only a name, so permissions must be checked on every call. The tool specification requires server-side access control; [S35] hiding dangerous tool names from listings does not block direct invocation.

**Headers are observers too.** Over Streamable HTTP, arguments tagged with x-mcp-header can be mirrored into HTTP headers. [S35] Protecting only the body turns routers and proxy logs into unintended recipients. Sensitive-field mirroring must be blocked and permitted mirrored fields checked for equality with the body. JSON-RPC request IDs and transport connections never substitute for application principals or approval nonces.

## Deployment Choice in the Running Scenario

The retrieval tool and notification tool run in separate processes. The retriever accesses private documents but holds no outbound notification credentials. The notifier accepts only immutable references to approved outputs, writes to a single destination, and cannot access the source repository. A mediator bridging both paths verifies control metadata and payload together, covering broader workflows than a single tool's read-only mode.

<!-- sheet -->

# 6.3 Per-Call Capability Delegation

## Comparing Verification Principals and Costs

| Mechanism | How Authority Binds to a Call | Limits and Operational Cost |
|---|---|---|
| Macaroons [S37] | Appends verifiable caveats (tool, readers, time, session epoch) to chained MACs. | Bearer credentials by default; identity needs separate proof. Unknown caveats must be rejected. |
| Biscuit [S38] | Public-key verification of authority blocks and caveats; authorizer supplies live session, clock, and resource facts. | Never trust identity claims inside untrusted blocks; requires evaluation resource limits and revocation policy. |
| UCAN [S39] [S40] | Separates delegation issuer/audience from invocation command/args and checks attenuation from root to caller. | Still requires proof-chain lookup, key rotation, revocation propagation, and nonce replay checks. |
| OAuth [S41] [S42] [S43] [S44] | Combines resource indicators, rich authorization requests, sender-constraining, and backend token exchange. | Coarse scopes do not pin payloads or counterparties; auth and resource servers must share fine-grained semantics. |
| Stateful gateway | Issues short opaque handles and checks caller, executor, spec, and live state server-side. | Simple revocation and auditing, but adds lookup latency and central failure risk; handle presenters must still authenticate. |

**Selection criteria.** Within a single organization, we recommend combining signed approval specifications with stateful server-side checks, since session taint and revocations change after issuance. Across organizations requiring offline verification, public-key proofs with short TTLs can be used; real-time revocation ultimately still requires consulting trusted current state.

## Three Distinct Targets

An OAuth audience identifies which resource server receives a token; tool arguments specify which business resource is mutated; and that resource's ACL determines who observes the result. Even on the same server and POST endpoint, concrete invocations differ. Because DPoP binds the HTTP method and URI without query or fragment, the JSON body must be bound separately. [S43] RAR expresses fine-grained requests, and the executor must verify that approved fields actually appear in the granted token. [S42]

<!-- sheet -->

# 6.4 Verification Procedure at the Final Executor

## Minimal Protocol Separating Two Authorities

Even if a human consents to disclosing certain information, whether that human is authorized to invoke a tool under a corporate account must be checked separately. We separate approvers from capability issuers using distinct signature types and key policies.

```text
K = Sign_issuer({v,kind:"INVOKE",iss,aud:executor,
    auth:{tenant,sub,actor,holder,sid},ctx:{epoch,policy,C,U},
    effect_hash:d,approvals:[H(A_i.payload)],jti,exp,max_uses:1})

Permit = CallerBound ∧ DelegationValid ∧ ControlOK ∧ SnapshotCurrent
       ∧ ExactEffect ∧ (Flow(C*,D) ∨ ReleaseOK) ∧ RedeemOnce
```

1. **Authenticate.** Verify user and calling-workload proof of possession at the transport layer. Match tenant, sub, actor, holder, and sid, using a sid issued by a separate session service rather than self-declared JSON fields.
2. **Recompute the effect.** Normalize tool version, account, resolved resource, current alias readers, visibility, defaults, and attachments server-side. Reconstruct E and compare d. Never send sensitive arguments to an untrusted server before confirming the actual route. Even an address fetched from a trusted directory can belong to the wrong customer, so match it against the business identifier. [S45]
3. **Check mutable state.** Read policy, session epoch, and C, U from the trusted store. Verify caller delegation and revocation status, outbound route, release function, per-owner acts-for authority, and signatures. If higher-confidentiality inputs were read or target membership changed, reject prior capabilities.
4. **Consume exactly once.** Reserve the approval nonce and invocation jti in the same transaction, binding both to the same effect ID. If the conditional update on policy and epoch fails, abort everything. Even ordinary flows requiring no approval must forbid reusing invocation IDs.
5. **Cross the boundary.** Re-check hold, expiry, and revocation right before transmission. Use version-conditional writes when supported by the target resource. For external groups whose visibility cannot be frozen, deliver individually to fixed recipients or hold. Join input and independent data labels onto all results and errors.

**Open problems.** If the final server is untrusted, enforcement must occur before plaintext or user keys reach it. Strong multi-region consistency, delegation revocation lag, and target support for conditional writes must be evaluated together.

<!-- sheet -->

# 7 Proposal and Conditional Safety Proposition

## 7.1 Minting Only Permitted Observations as New Objects

Our proposal **materializes each released output as a new object distinct from the source, and makes transmission occurrence an explicit output of the release function**. Storing only the released sentence still leaves the dependence of "why was this created at this time?" We therefore enumerate allowed observers inside the release specification and co-specify tool effects alongside generation and dispatch conditions. Derived objects carry reader limits and reuse scopes, and relaxed labels are never back-propagated to sources, sessions, or model memory.

| Design for the Same Deal | Observation Seen by Counterparty | Decision |
|---|---|---|
| Send REVIEW only on days the deal closes | Presence or absence of notice reveals deal closure | Reject unless occurrence itself was authorized |
| Send an approved status daily at a fixed time | Dispatch time is fixed; body exposes only approved status | Allow after verifying fixed transformation and readers |
| Copy the same sentence to a broader counterparty channel | Introduces new readers and retention policies | Prior approval invalid; new policy decision required |
| Log the dispatch event into training materials in a new session | Post-hoc purpose and observers change | Block without separate authority |

## 7.2 Proposition 1 · Conditions Preventing Unauthorized Scope Expansion

**Assumptions.** Every external effect traverses one enforcement point, and all input and control dependencies are reflected in labels. The approval UI and executor interpret frozen specifications identically. We assume standard cryptographic properties of keys and hashes, a trusted clock, current policies, linearizability of state checks and consumption, and frozen recipient sets at execution time.

**Proposition.** For every locally committed release, either D is contained in the existing permitted reader set, or valid approvals representing every owner in Δ exist for the identical E. At most one local intent commits per approval nonce.

**Argument.** Under normal flow, B is empty. Otherwise ReleaseOK in Permit holds, so every owner in Δ has a signature bound to E and valid current acts-for authority. Any alteration to any field of E causes ExactEffect or SnapshotCurrent to fail. Two competing requests committing under the same nonce would contradict the uniqueness constraint on nonce. This is a conditional safety argument over rules and assumptions—not a theorem certifying arbitrary natural-language releases or guaranteeing remote delivery.

<!-- sheet -->

# 7.3 Isolating a Small Core for Verification

## Pure Decision Logic in Rattle

Anthropic's Rattle is a research preview expressing contracts in AnTT; contracts are not runtime checks, and source-to-MIR lowering, environment assumptions, and external-function contracts also require audit. [S47] [S48] [S49] The sketches below exclude signature verification and networking, expressing two pure functions that combine already-trusted state. Section 12.3 covers a special case of joint observation.

```rust
#[total]
pub fn model_gen(pc: bool, data: bool) -> bool
    ensures { result ≡ (pc || data) }
{
    pc || data
}

#[total]
pub fn eligible(high: bool, approved: bool, control_ok: bool,
                cap_ok: bool, current: bool) -> bool
    ensures { result ≡ ((control_ok && cap_ok && current) &&
                         (not high || approved)) }
{
    control_ok && cap_ok && current && (!high || approved)
}
```

**Why one bit suffices.** Fix D and set b(C)=1 ⇔ B(C,D)≠∅. Since D lies in the intersection of two reader sets if and only if it lies in each, B(C₁ ⊔ C₂,D)=B(C₁,D)∪B(C₂,D), so b maps join to logical OR. This projection preserves "whether approval is needed," but not which owners must approve; the underlying owner set must never be discarded.

**Input interpretation.** pc captures session and invocation-occurrence conditions; data captures visible content and routing dependencies. approved summarizes verification of all required owner signatures and release-function checks. cap_ok denotes execution capability, current denotes validity window and epoch, and control_ok denotes command and destination integrity. None of these flags is ever set by the model.

**Verification scope.** Returning true permits attempting atomic consumption; it does not dispatch automatically. We did not run the Rattle compiler or AnTT proof checker. The repository tests these truth tables and protocol fragments with an independent Python model; formal equivalence across languages and production safety remain unverified.

<!-- sheet -->

# 8 Finite-State Experiments and Local Execution Tests

## 8.1 Which Omitted Checks Cause Misclassification?

We assign one confidentiality label to input data and one to the branch condition. Two owners each choose a subset of three readers, giving 8²=64 labels. Crossing two labels, 7 nonempty recipient sets, and 4 owner-approval combinations yields 64² × 7 × 4 = 114,688 states, each enumerated once with control integrity, execution capability, and freshness held true.

**Reference oracle.** For each owner, either the intersection of the two reader bitmasks includes all recipients or that owner has approved. We compute this oracle directly and compare it against the implementation using blocking owner sets and the boolean predicate. The oracle admits 37,297 states and denies 77,391. Over the 28,672 pre-approval states, we also verified the set identity from Section 7.3.

| Decision Variant | False Allows | False Denies |
|---|---:|---:|
| Join + require all blocking owners | 0 | 0 |
| Omit branch-condition confidentiality | 14,735 | 0 |
| Require approval from only one blocking owner | 43,362 | 0 |
| Overwrite with public writer's default label | 77,391 | 0 |
| Block all restricted observations even with approval | 0 | 34,029 |

False allows count oracle-denied states wrongly admitted. Each row is evaluated independently over the same state space and must not be summed across rows. The public-writer variant misses every denial because it treats all inputs as public. Agreement with the oracle checks consistency between two computations of the same policy, not external validity of the policy itself.

## 8.2 Local Execution Tests

Using Python 3.12, cryptography 50.0.0, and SQLite, 13 synthetic tests with two owners, one authenticated receiver, a virtual clock, and ephemeral keys all passed. Across 16 threads presenting the same nonce, exactly one committed a consumption record. Denials at the expiry boundary rolled back audit, vault, and consumption records together. Comparing against an independently pinned latest chain head detected tail truncation, whereas a control trusting a stale head missed the same deletion.

<!-- sheet -->

# 9 When Messages Cross Rooms

## 9.1 Who Can Pool Individually Authorized Answers?

*Agent Messaging Architecture* examines responsibility and authority boundaries when agents of multiple owners communicate: Section 2.7 discusses constraints vanishing across chained summaries, Section 6 covers owner approval and isolated rooms, and Section 9 addresses joint auditing and approval fatigue. [S53] We examine all three problems on a single running case.

**Scenario.** An eastern site and a western site notify separate carriers of either morning or afternoon. Each carrier needs the exact window for its own operations, while whether both sites ship together is contractually private—here defined as the two windows being equal. Each of the four worlds below has probability 1/4.

| Possible World | Answers to East and West Carriers | Fact Settled by Pooling Both |
|---|---|---|
| 00 | Morning · Morning | Joint shipment |
| 01 | Morning · Afternoon | Separate shipment |
| 10 | Afternoon · Morning | Separate shipment |
| 11 | Afternoon · Afternoon | Joint shipment |

When the eastern carrier observes Morning, worlds 00 and 01 remain equally likely; the western carrier's answer is symmetric. Yet if a shared dispatch platform stores both messages, that single platform settles the secret. **Shared indices can pool two observations without assuming collusion.** Conversely, if combining the two carriers' records is physically and policy-wise impossible, the same restriction would be overly conservative.

## Separating Roster, Transport, and Inference

The PeerSync design draft describes owner-signed bot certificates, invocation rules, and reply caps, and forbids remote messages alone from triggering execution. [S54] Following Chapter 8 of the wiki, we treat it as a design case. MLS partitions group state into epochs, [S56] yet even after member removal and key rotation, a past recipient still remembers "Morning." History scopes must therefore outlive room keys and session IDs.

**Design criterion.** Disclosure history is scoped not by "same room" but by "which outputs can be combined to infer the same fact"—even when one owner cannot access another owner's room.

<!-- sheet -->

# 9.2 How Far Prior Work Explains This

## Existing Guarantees and Our Additional Question

| Work | Basis Drawn from Prior Work | Additional Check in This Paper |
|---|---|---|
| LLMbda [S57] | Formalizes chats, labels, and reclassification in a calculus with probabilistic noninterference. | Evaluates what multiple permitted reclassifications jointly imply. |
| RTBAS [S58] | Uses model judgments and attention-based dependency estimates to cut human prompts. | Refuses to grant release authority to estimates outside trusted input lists. |
| Progent [S59] | Checks symbolic rules over tools and arguments and separates policy extensions. | Checks when outputs of individually permitted calls combine across rooms. |
| Agent-Sentry [S60] | Combines prior execution structure, argument provenance, sensitive values, and residual checks. | Checks whether benign execution traces themselves enable joint inference. |
| Patil et al. [S61] | Studies privacy under multi-response plus auxiliary knowledge and cooperative defenses. | Computes minimal forbidden task subsets over finite task tables. |
| MNC [S23] | Bounds disclosure via types and accounts for prior releases in MNC-L. | Reserves the full space of possible outputs jointly before reading the secret. |
| SICC [S62] | Shows that choosing representations conditionally on secrets leaks beyond permitted info. | Chooses the admissible combination of facts before selecting representations. |

Online query auditing has long analyzed leakage from refusals themselves. [S63] Knowledge-based policies check whether an observer's belief exceeds a threshold for every possible output. [S64] Modeling observations as equivalence relations and composing them likewise belongs to prior literature. [S65]

**Scope of contribution.** We combine mandatory business-answer decodability, cross-room observer coalitions, pre-secret task selection, and persistent reservations bound to approval consumption. We claim neither priority over foundational theorems nor performance superiority over existing systems. Among 56 wiki references, a separate index distinguishes 14 shared works, 3 related editions/sources, and 39 exploratory links. The first four rows above were compared from their abstracts.

<!-- sheet -->

# 10 Joint-Observation Release Planning Model

## 10.1 Fixing the Release Function Before Reading Actual Values

Business owners register recipients, required answers, and constraints. Without accessing actual input values, the release planner receives a table specifying, for each possible world, the answers and external effects each candidate produces. The runtime selects an admissible task bundle from that table first. Because the table itself may encode sensitive business rules, this path is also access-controlled.

![Connection among release planner, reservation ledger, isolated data source, and final executor](../figures/joint-architecture.en.svg)

**Figure 1.** The ledger supplies prior observations to the planner and serializes function reservations. The lower executor re-reads the ledger immediately before dispatch; dashed lines show the separate path of audit evidence references.

## Why Authority Is Split Across Two Phases

The planner selects pre-specified tasks but holds no dispatch authority. The data source populates a reserved function with actual values but cannot choose another room. Even with a valid reservation, the executor must still satisfy Section 3's owner policies and Section 6's invocation capabilities. Conversely, even if a human approved individual bytes, the executor rejects dispatch if a joint-observation constraint remains violated.

Free-form summaries stay as high-label internal drafts; outbound shipping windows are computed from verified schedule fields. If a sentence must convey "non-modifiable," that requirement is declared as an explicit task field. Tasks that cannot follow this structured path are explicitly separated from the scope of our theorems.

<!-- sheet -->

# 10.2 Observer Coalitions and Policy Definitions

## Possible Worlds and Observation Scope

Elements w of a finite set Ω represent possible worlds, each with positive integer mass m(w) and protected secret S(w); normalized masses give the prior. The policy enumerates coalitions G of principals able to pool observations—multiple sessions of one account, shared analytics services, or colluding recipients where modeled. Each coalition has auxiliary knowledge Z and a vector H of previously reserved observations.

Each task i specifies fixed readers Dᵢ, required answer Tᵢ(w), positive business utility uᵢ, and candidate views. A candidate v induces coalition observation Vᵥᴳ(w), the tuple of all outcomes visible to members of G; only when no member of G is a reader and event occurrence is externally invisible is the observation empty. For a release set P, we define each coalition's trace and the world block matching outcome y:

```text
Y_G(P,w) = (Z_G(w), H_G(w), (V_v^G(w)) for v in P)
B_G(P,y) = { w in Ω | Y_G(P,w) = y }
M(B)     = sum of m(w) over w in B
r(B)     = max_s M({ w in B | S(w) = s }) / M(B)
Safe(P)  ⇔  for every G and nonempty B_G(P,y), r(B_G(P,y)) ≤ τ_G
```

Unlike Section 4.2's average guessing probability, **here the bound applies to the single worst-case observation outcome**: even one rare notification that settles the secret is a violation. When τ = a/b, each secret value's mass is multiplied by b and compared against a times total mass, avoiding rounding error. If auxiliary knowledge alone violates the bound, no plan is produced.

## Out-of-Scope Cases

This bounds one-try guessing probability of a single fact under a fixed prior; even at τ = 1/2, other facts can be learned. Changing priors or thresholds changes admissibility of the same message. If observers hold differing priors, each must be checked separately. Our code handles a shared prior with coalition-specific auxiliary knowledge.

**Sensitivity check.** Assigning weights 9, 1, 9, 1 to worlds 00, 01, 10, 11 preserves a 1/2 prior on joint shipment, yet disclosing East = Morning raises the conditional probability of 00 to 9/10—so an East-only release that passed under a uniform prior fails under the same bound. Likewise, if the adversary already knows West's window, East-only disclosure is forbidden even under a uniform prior.

<!-- sheet -->

# 10.3 Conflicts No Summarization Can Repair

## Distinguishing Required Answers from Representations

Answering "Is it morning or afternoon?" with "Scheduled" protects the secret but fails the task. Answering with date, exact minute, and coordinator name completes the task but over-discloses. We therefore first check whether recipients can recover the exact required answer from the provided observation.

```text
Decodes(V,T)  ⇔  ∀ w,w′. V(w) = V(w′) ⇒ T(w) = T(w′)
              ⇔  ∃ d. T = d ∘ V    (on the modeled support)
```

Whenever all worlds yielding the same V agree on T, a decoding map d exists; the converse follows from the definition of a function. This condition checks information presence only—whether notation is human-readable, whether the consumer holds decoder d, and whether prose is faithful are verified separately.

## Proposition 2 · If Required Answers Violate the Bound, Every Lossless Re-Encoding Does Too

Suppose coalition G obtains the required answers of a task bundle alongside auxiliary knowledge and prior history. If some resulting world block B satisfies r(B) > τ, then no observation from which G can accurately decode all those answers and prior information can satisfy the policy.

**Proof.** Let s be a secret value violating the bound in B. Because every required answer and prior fact is decodable from the new observation, the new observation's world blocks refine B (partitioning B or leaving it intact). The probability of s in B is the mass-weighted average of its probabilities across the sub-blocks. If every sub-block had probability at most τ, their weighted average would also be at most τ, a contradiction. Hence at least one sub-block still violates τ. □

**Corollary.** Conflicts among required answers cannot be cured by adding more tasks; retrying summarization must stop. Instead, recipients must be separated, tasks dropped, or an authorized owner must redefine the task with explicit tolerance. Conversely, passing the required-answer check does not guarantee that a richer representation is safe. [S62]

## Concrete Decodability Check

For the East-window task over the four worlds, outputting (AM, AM, PM, PM) is decodable and safe alone; (Confirmed, Confirmed, Confirmed, Confirmed) is safe but undecodable; (00, 01, 10, 11) is decodable yet leaks joint shipment. All three candidates are compared within the same task in our repository.

<!-- sheet -->

# 10.4 Joint Task-Selection Algorithm

## Minimal Conflict Sets

Checking tasks pairwise can miss facts revealed by a third answer. Given a fixed history, a task bundle whose required answers jointly violate the bound while every proper subset is safe is a **minimal conflict set**. Treating tasks as vertices and minimal conflicts as hyperedges, any plan containing a full hyperedge is ruled out by Proposition 2.

Because candidate views may carry more detail than required answers, avoiding hyperedges is necessary but not sufficient; the planner still validates the actual candidate combination. Diagnostics distinguish "no admissible candidate view available" from "no lossless representation exists."

```text
valid[i] = { v in catalog[i] | Decodes(v,T_i) and PolicyAdmits(v) }
choices  = product over tasks i of ({skip} union valid[i])
feasible = { P in choices | Safe(P) }
score(P) = sum of u_i for i with P[i] != skip
choose a maximum score, breaking ties by fixed public view IDs
```

**Selection discipline.** Public priorities, tie-break order, task list, candidate functions, policy, and submission schedule are fixed independently of the actual secret. Policy eligibility is re-checked at registration and at final execution. If skipping a task is observable to recipients, omission is modeled as an observation. If a human inspects the secret after planning and re-selects candidates, this independence breaks.

## Complexity and Implementation Scope

Let n be the number of tasks, k the max candidates per task, W = |Ω|, g the number of coalitions, and h the prior history length. With unit-cost observation and coalition lookup, direct search costs at most O((k+1)ⁿ · g · W · (h+n)). Enumerating all minimal conflicts is also exponential in the worst case. Our implementation separates planning (direct comparison of choices) from diagnostics (bottom-up subset expansion). Optimality holds only within a given batch and catalog, not across arbitrary online arrival orders.

**Two failure modes.** If the planner times out, only a verified-safe partial plan is used and any optimality claim is dropped. If coalitions or message formats are unknown, safety cannot be evaluated and the candidate is quarantined. This rule alone does not suffice at execution stages where timeouts themselves can correlate with secrets.

<!-- sheet -->

# 11 Protocol from Reservation to Execution

## 11.1 What Humans, Agents, and Receiving Servers Must Check

**Proposed protocol.** Administrators define common policy domains and stable long-lived principal identifiers. Owners review required answers, candidate functions, readers, purpose, dispatch windows, and usage caps in a trusted UI. Remote messages and models may propose tasks, but actual registration and isolated-session launch require separate authority. [S53] [S54]

```text
Profile = (domain, worlds, mass, secret, rules, tasks, catalog_version)
Batch   = (profile_root, public_jobs, schedule, auth, expected_rev)
Reserve = (domain, profile_root, rev, roster_epoch, task, view,
           auth, slot, ticket, expires, source_snapshot_rule)
Bind    = (ticket, profile_root, view, source_ref, effect_hash)
```

1. **Register and reserve.** The planner reads cross-room history and selects the batch. After re-checking ledger revision and roster epoch, the ledger reserves the chosen functions atomically. Actual input rows are not needed in this phase.
2. **Freeze the output.** Only after reservation does the trusted data source pin an input snapshot. The adapter generates payload and envelope from the registered view and embeds lineage and reservation reference inside Section 3.4's E. Hashing final E and writing a separate Bind record avoids circular references.
3. **Authorize and execute.** Owner delegations and invocation capabilities remain distinct. The executor verifies E's bytes, observers, and actual view output against the reservation, checks live state, and consumes the single-use capability. A reservation by itself grants no dispatch authority.

## Interfaces with External Protocols

A2A provides extension points; [S55] where needed, our design carries only an opaque receiver reference in an extension and aborts if the path lacks mandatory checks. MCP executors authenticate callers and sessions and apply Section 6's per-effect checks. [S34] These fields are application-layer proposals; neither standard enforces this flow automatically.

**Mapping to code.** In our synthetic example, worlds are indexed by array position and each domain uses one immutable profile. At execution, the nonce doubles as the reservation reference, binding profile and lineage into E's artifact field. Epochs are checked on reservation rows and dispatch windows inside signed invocation scope; separate reservation expiry and cross-organization Bind records remain design-only.

<!-- sheet -->

# 11.2 Concurrent Dispatch and Private Joint Auditing

## Two Tasks Reading the Same State

Suppose East and West both read ledger revision 7, where each is individually safe. If both executors dispatch concurrently before syncing, discovering the violation on the next ledger merge is already too late. Conflicting plans must therefore be **serialized before the earliest point at which an observation becomes possible**.

| Event | Shared State | Permitted Action |
|---|---|---|
| Both planners read revision 7 | No prior releases | Each may compute candidates |
| East reserves first | Revision 8; East view recorded | Only East may materialize values |
| West attempts write at rev 7 | Version mismatch | Abort and recompute at rev 8 |
| West recomputes | East + West violates bound | Hold West release |
| East dispatch response lost | Outcome UNKNOWN; reservation kept | No auto-refund; query outcome independently |

What is recorded is not "East was Morning" but the function "East's window is observable." Subsequent plans simultaneously account for all outcomes that could have been observed. When the roster epoch advances, pending reservations expire while historical entries persist. If a new member gains read access to past threads, access is held until past views' reader scopes are re-evaluated.

## How Much Evidence to Share

Planning, reservation, and delivery confirmations attach to Section 5's event graph. Because one reservation can govern multiple release events, parent links and sequence numbers are separated. Each owner sees only relevant decisions and verifiable references—never other rooms' names, raw inputs, or minimal conflict lists. Joint auditors reconcile encrypted evidence and evaluation versions under separate authorization, periodically anchoring checkpoints independently. [S29]

Anyone reading decision receipts is also included in observer coalitions. If schedules and release counts are sensitive, fixed-cadence, fixed-size receipts are required. Signatures identify the emitter, but do not by themselves prove completeness or correct private-function evaluation.

<!-- sheet -->

# 11.3 Conditions Under Which Observation Bounds Hold

## Proposition 3 · Conditional Guarantee under Serialized Reservations

Condition on public inputs fixed independently of the secret. All tasks share one domain, prior, world set, and policy. The initial history is safe, every reservation is serialized, and a new plan commits only when appending it keeps the history safe. Every record actually observable by a coalition must be a function of the reserved history's observations and auxiliary knowledge; any randomness must be conditionally independent of the secret given those observations.

**Claim.** Under these assumptions, at every point in any finite committed history, every coalition's one-try posterior guessing probability for every concrete observation outcome stays at or below its bound.

**Proof.** The base case holds by assumption. Each subsequent reservation checks all world blocks together with the preceding history. Serialization prevents two requests from committing concurrently against the same prior history, so the committed history remains safe by induction. Because actual observations are functions of the history, each concrete outcome merges one or more history blocks; each secret value's probability is a mass-weighted average across those blocks and cannot exceed the bound. Conditionally independent noise merely re-weights mixtures after observation, preserving the same bound. □

## How Approval Flows Can Break This Proposition

Suppose a human sees an already-approved "Morning" message and cancels dispatch only when a joint shipment is occurring. Observing "Morning" alone did not separate worlds 00 and 01, yet knowing whether dispatch was canceled separates them. Actual observations are no longer a function of the reserved window alone—mirroring query-refusal and representation-choice leaks. [S63] [S62]

**Operational discipline.** For low-risk tasks, owners pre-delegate bounded views and schedules so an isolated approver signs only pre-specified outcomes. Whenever a human inspects actual values to decide per message, that decision itself must enter the observation model; otherwise Proposition 3 does not apply to that path. An approver's rejection is always honored; forged success responses to conceal rejections are forbidden.

**Limit of decentralized operation.** If two sites maintain separate ledgers without sharing history for a common external coalition, neither site's local check suffices for Proposition 3. Sites must either agree on a common enforcer or pre-assign non-interfering release scopes; if neither is verifiable, joint-policy paths must be held.

<!-- sheet -->

# 12 Joint-Observation Experiments

## 12.1 Disclosures Missed by Pairwise Comparison

Represent three sites' shipping windows as 0 or 1, with all eight combinations equiprobable. The protected secret S is whether the count of afternoon sites is even or odd. One coalition observes all answers with no auxiliary knowledge and threshold τ = 1/2. When each site reports its own window directly, any two answers leave S equally likely because of the remaining site, yet all three answers settle S with certainty.

**Design.** Beyond this single instance, we enumerate all 2⁸ = 256 binary functions over eight worlds, retain those individually safe, and form all unordered triples of distinct functions. Constant functions and complements are treated as distinct truth tables, unweighted by task frequency or utility.

| Unit of Evaluation | Evaluated | Passed |
|---|---:|---:|
| Individual binary functions | 256 | 70 |
| Pairs among individually safe functions | 2,415 | 1,323 |
| Triples checked individually only | 54,740 | 54,740 |
| Triples passing all three pairwise checks | 54,740 | 9,928 |
| Triples passing full 3-way joint check | 54,740 | 9,736 |

Individual checks alone falsely admit 45,004 triples relative to the joint criterion. Even checking all three pairs falsely admits 192 triples—192/9,928 of those passing pairwise checks. Because any subset of a jointly safe triple is safe, pairwise checking introduces zero false denials here.

**Cross-check.** Our primary implementation tallies secret mass per outcome. Independently, we sort the observation tuples produced by even worlds and odd worlds and test multiset equality; both implementations agreed on every check. The second check is specific to this uniform prior and threshold.

**Interpretive limits.** Because candidates are filtered to individually safe functions, 54,740 is not an empirical message sample; it is a census counting counterexamples to the hypothesis that pairwise checks suffice. Changing thresholds, secrets, or output spaces changes the counts.

<!-- sheet -->

# 12.2 Why Exactly 192?

## A Combinatorial Proof Independent of Enumeration

An individual function is safe iff it outputs 1 on the same number k of even worlds and odd worlds. Summing over k gives 1² + 4² + 6² + 4² + 1² = 70 functions, yielding 70 × 69 × 68 / 6 = 54,740 unordered triples of distinct functions.

For each ordered 3-bit output b, let D(b) be the number of even worlds minus the number of odd worlds producing b. Passing all pairwise checks means that fixing any two bit positions and summing D over the third gives 0; hence flipping any single bit negates D:

```text
D(000) = d
D(001) = D(010) = D(100) = −d
D(011) = D(101) = D(110) = d
D(111) = −d
```

For the 3-way check to fail, d ≠ 0. The four positive cells sum to 4|d|, yet only four even worlds exist, forcing |d| = 1. Thus the four even worlds occupy the four positive cells bijectively and the four odd worlds occupy the four negative cells bijectively; conversely, every such assignment passes all pairwise checks and fails jointly.

Multiplying the 2 sign choices by (4!)² bijections—all eight outputs occur once, so no two columns can coincide—and dividing by 3! for unordered triples yields **2 × (4!)² / 3! = 192**. □

## Another Question · Is First-Come Processing Enough?

Returning to Section 9.1's four worlds, assign utility 5 to notifying East and utility 3 each to notifying West and a separate West dispatcher of the same West window, with all three recipients pooling observations. Minimal conflicts are the pairs {East, West} and {East, West-dispatcher}. Greedily picking the highest-value East task stops at utility 5, whereas picking both West tasks—which reveal the same fact—achieves utility 6. This illustrates a case where batch selection beats greedy order, without implying repeated notices are generally harmless.

<!-- sheet -->

# 12.3 Execution Checks and Rattle Sketch

## Requests That Must Be Rejected Despite Valid Signatures

We executed 13 joint-observation tests in Python alongside the 13 baseline tests from Section 8. When two sessions reading the same history request shipment notices for different rooms, only one reserves; the other recomputes and fails. Prior reservations persist across roster-epoch changes and unknown dispatch outcomes. For cryptographically valid requests, we individually tested missing reservation, wrong session, wrong recipient, altered payload, wrong lineage, and stale roster epoch.

The local implementation commits reservation and execution in separate SQLite transactions. At execution time, reservation check, approval consumption, and audit logging share one transaction. If execution fails after reservation, the reservation is conservatively retained. Our combined execution example supports one destination and a fixed notice slot; multi-reader optimal planning tests do not dispatch.

## Four-World Observation-Balance Check

In Section 9.1's uniform four-world setting with threshold 1/2, safety holds iff a bijection exists between the two joint-shipment worlds and the two separate-shipment worlds pairing equal observations—equivalent to equal counts of both classes per outcome. Only two pairings need checking:

```rust
#[total]
pub fn balanced4(eq00_01: bool, eq11_10: bool,
                 eq00_10: bool, eq11_01: bool) -> bool
    ensures { result ≡ ((eq00_01 && eq11_10) ||
                        (eq00_10 && eq11_01)) }
{
    (eq00_01 && eq11_10) || (eq00_10 && eq11_01)
}
```

Here eq00_01 means the two worlds produce identical **full observations**, computed by the host. Across all 16² = 256 ordered pairs of binary functions, Python verified exact agreement between this formula and general mass comparison. This is not a Rattle proof result; [S47] [S48] under nonuniform weights or different thresholds, the pairing formula does not hold in general.

<!-- sheet -->

# 13 Tasks Permitted Even Under Network Partition

## 13.1 When Local Decisions Agree with Global Policy

Must all work halt whenever the shared ledger is unreachable? Bailis et al. characterized coordination-freedom by whether merging two independently reached database states preserves invariants. [S66] Exploiting the fact that growing release history monotonically shrinks admissible combinations, we specialize that criterion to finite task placements.

Fix a safe common history H. Each element of candidate set V is a concrete release function executable at exactly one site; partition V into disjoint subsets V₁, …, Vₘ. Let F be the family of candidate subsets whose addition to H respects all coalition bounds, decodes required answers, and uses at most one view per task. F is downward-closed: dropping observations only keeps world blocks intact or merges them. [S64] [S65]

```text
E = { C ⊆ V | C ∉ F and every proper subset of C belongs to F }
cross(C)  ⇔  C meets at least two distinct sites
```

## Proposition 4 · Necessary and Sufficient Condition for Safe Independent Local Choices

Suppose each site i independently chooses any subset of Vᵢ belonging to F. The union of all possible local choices belongs to F if and only if no minimal forbidden set C ∈ E crosses site boundaries.

**Necessity.** If some C ∈ E crosses boundaries, let each site i choose C ∩ Vᵢ. Every such subset is a proper subset of C and thus passes local checks, yet their union is the forbidden set C.

**Sufficiency.** Suppose the union is forbidden. Being finite, it contains some minimal forbidden set C ∈ E. If C lies entirely inside one site, that site's own choice contains C and would have been rejected locally—a contradiction. □

This proposition concerns fixed observation functions and a common history; it neither claims coordination is unnecessary in general distributed systems nor assumes uniform reader privileges across sites.

**Unit of local enforcement.** If one site executes multiple tasks during a partition, it must check the cumulative set of all its local choices—starting each request from an empty history breaks the proof's premise that each site's choice lies in F.

<!-- sheet -->

# 13.2 Pre-Allocation for Partitioned Operation

## What to Hold Back and What to Keep Active

Splitting numeric quotas across replicas for local enforcement appears in prior escrow work. [S67] Here, however, equal release counts behave differently: East + West is forbidden whereas sending West's answer to two readers is allowed, so per-site message quotas cannot capture admissible combinations.

Our procedure pre-holds at least one candidate from every cross-site minimal forbidden set—mathematically, a transversal (hitting set) of the cross-site hyperedges. Any conflict remaining inside a single site is enforced locally via that site's cumulative history, so partitioned operation need not permit all local tasks simultaneously.

**Crucial distinction.** As shown in Section 10.3, a concrete view can leak more than its required answer. Offline allocation must compute hyperedges from actual observation functions: if two tasks require only "Received" yet each site appends its shipping window, required-answer hyperedges are empty while concrete views conflict.

## Cost Across Seven Request Patterns

Site A owns East task E (utility 5); Site B owns West task W (utility 3) and West copy C (utility 3). Requests are secret-independent with equal weight across the seven nonempty subsets, each starting from an empty history.

| Operating Mode | Utility for E, W, C, EW, EC, WC, EWC | Total |
|---|---|---:|
| Optimal online choice via shared ledger | 5, 3, 3, 5, 5, 6, 6 | 33 |
| Hold E before partition | 0, 3, 3, 3, 3, 6, 6 | 24 |
| Hold W and C before partition | 5, 0, 0, 5, 5, 0, 5 | 20 |

Two minimal hitting sets cut both cross-site edges {E, W} and {E, C}. Under uniform weights, the optimal static allocation holds E; changing request frequencies changes the optimum. Totals 24 and 33 sum business utility, not system throughput.

<!-- sheet -->

# 13.3 Exhaustive Check of 164,220 Placements

## Comparing Two Independent Criteria

We take the same 54,740 unordered triples of Section 12.1 and partition each triple across two nonempty sites (up to swapping site names). Because there are 3 ways to choose the singleton function, there are 164,220 placements in total. Each function represents a distinct task whose output equals its required answer.

The direct test inspects all eight subsets of each placement, checking whether any pair of locally valid choices has an invalid union. The second test checks solely whether any minimal forbidden set crosses the site boundary. Both share the same subset-validity table, whose entries were cross-checked in Section 12.1.

| Criterion | Independent Op Allowed | Independent Op Held |
|---|---:|---:|
| Direct union of all local choices | 49,248 | 114,972 |
| Cross-site check on all minimal conflicts | 49,248 | 114,972 |
| Cross-site check on pairwise conflicts only | 49,824 | 114,396 |

Both exact criteria agreed on every single placement. Checking only pairwise cross-site conflicts falsely allows 576 placements, because each of Section 12.2's 192 pure 3-way conflicts crosses the boundary in all 3 placements.

## Independent Combinatorial Verification

Suppose the singleton function a outputs 1 on k of the 4 worlds per secret class; there are C(4,k)² such functions. Another function b is pairwise safe with a iff b outputs 1 equally often on both classes within a's 1-region and within a's 0-region. Summing valid assignments and excluding a itself gives:

```text
d(k) = C(2k,k) × C(8−2k,4−k) − 1  =  69, 39, 35, 39, 69
sum over k=0..4 of C(4,k)² × C(d(k),2) = 49,824
49,824 − 3 × 192 = 49,248
```

Pairwise conflicts between the two functions on the opposite site are blocked locally there, so pairs chosen from the d(k) candidates need not exclude intra-site conflicts.

<!-- sheet -->

# 14 State Transitions Under Failures and Retries

## 14.1 Recording Potential Exposure Separately from Execution Status

When a remote tool processes a request and its response is lost, the caller cannot distinguish failure from success. RIFL separates request identity, durable completion records, and retry lookup. [S68] Joint observation adds an independent question: when completion is uncertain, may a possibly observed answer ever be dropped from release history?

**Transition system.** East and West each hold one task, reservable at most once, with joint release forbidden; roster epoch advances at most once from 0 to 1. Global state comprises epoch, two history bits preserving reservations, two executor states, and whether a stale-epoch effect occurred. Each executor stores phase, issued epoch, and actual effect count (2 means two or more).

| Prior Phase | Event | Next Phase and Retained State |
|---|---|---|
| Idle | Reserve allowed | Ready; records issued epoch and release view |
| Ready | Execute & ACK received | Done; increments actual effect count |
| Ready | Execute & ACK lost | Unknown; actual effect already occurred |
| Unknown | Query completion record | Done; effect count unchanged |
| Ready / Unknown | Crash & recover | Restores pre-crash phase; durable history kept |
| Ready / Unknown | Reject on epoch mismatch | Terminated; reservation history kept |

Even when abandoning retries from Unknown, release history is kept. An executor cannot directly inspect actual effect counts after a lost ACK; the model tracks that count for verification and permits completion lookup only at deduplicating receivers.

## Verification Method

Starting from the initial state, we explore all reachable transitions via breadth-first search without re-expanding visited states. [S69] State-preserving rejections are omitted, while repeated crash/recovery forms cycles. We checked this transition system directly in Python without running TLC or proving formal equivalence to the full implementation.

<!-- sheet -->

# 14.2 Shortest Counterexamples for Four Distinct Failures

## Ablating One Rule at a Time from the Same Initial State

We check five invariants: combined reservations must be safe; every actual effect must be covered by reservation history; East and West must never both be released; no new effect may occur under a stale roster; and no request may execute twice. Below are reachable states and named transitions per variant:

| Variant | States · Transitions | Violated Invariants |
|---|---|---|
| Shared ledger | 40 · 63 | None |
| Pre-allocated (East held) | 21 · 32 | None |
| Independent ledgers | 245 · 623 | Reservation safety, actual joint release |
| Refund history on Unknown | 91 · 142 | Unrecorded actual effect, joint release |
| Skip epoch check | 46 · 73 | New effect under expired roster |
| Skip receiver deduplication | 64 · 103 | Duplicate execution of same request |

**Independent ledgers (4 steps).** East reserves and executes; West, blind to East's history, reserves and executes. Even before dispatch, the two reservations already break reservation safety.

**History refund (5 steps).** East reserves; the receiver executes but its ACK is lost; East abandons and erases history; West reserves and executes. The possibility that the first notice was observed never vanished.

**Skipped epoch check (3 steps).** East reserves, the roster rotates, and East executes under stale authority—violating revocation policy even if the reserved view's confidentiality bound holds.

**Skipped deduplication (3 steps).** East reserves, executes with a lost ACK, and re-executes the same request. Sending the same value twice leaves this example's inference bound unchanged yet violates exactly-once execution.

## Interpreting Zero Violations

The shared ledger admits paths where East executes and paths where West executes; pre-allocation admits West execution. Neither achieves safety trivially by blocking all execution. Verification covers safety in a finite transition system, not liveness or scheduling fairness.

<!-- sheet -->

# 14.3 Local Process-Crash Experiments

## Setup and Observations

Using Python's spawn start method, we launched two child processes synchronized at a start barrier with revision 0 and roster epoch 7, requesting East and West tasks concurrently. Writing to one SQLite file serializes write transactions; [S71] once one process commits a reservation, the other cannot commit against the stale revision.

With a shared file, exactly one reservation survived. With separate files, two individually valid reservations survived whose union settled the secret. These tests neither read actual rows nor dispatch externally, distinguishing reservation conflicts verified in code from actual joint-release counterexamples in the model.

**Pre-allocation control.** On the same two-file layout, pinning Section 13.2's optimal allocation into both empty ledgers left only West's single reservation while also verifying site and roster epoch. The code assumes a trusted administrator prepares matching allocations before startup; it does not reconfigure non-empty ledgers or transfer authority during a partition.

## Testing Two Distinct Commit Points

Following SQLite's atomic-commit model, we tested reservation commit and approval consumption separately. [S70] One child terminated immediately inside a trace hook just before COMMIT; another terminated right after COMMIT returned without emitting a response. The parent reopened the file each time to verify integrity and row counts.

| Crash Point | Immediately After Restart | Subsequent Decision |
|---|---|---|
| Just before reservation COMMIT | 0 East reservations | West reservation allowed |
| Just after reservation COMMIT | 1 East reservation | West reservation held |
| Just before approval consumption | 1 reservation; 0 consume/audit/vault | Retry of same signed request allowed |
| Just after approval consumption | 1 reservation; 1 consume/audit/vault | Retry of same signed request rejected |

After completing retries in both consumption tests, exactly one consumption, audit, and vault record remained. In a separate test advancing the roster to epoch 8, execution of the prior reservation was rejected while West remained held.

**Limits.** Mid-commit power loss, filesystem corruption, multi-region consensus, and real remote side effects were not tested. Rejecting a duplicate request differs from returning the result of a succeeded remote call, which additionally requires durable remote completion evidence keyed by operation ID. [S68]

<!-- sheet -->

# 14.4 Delivery-Latency Side Channel and Fixed-Cadence Invariant

## Minimal Counterexample Passing Content, Timing, and Per-Peer Checks

Even when payloads and sender identities satisfy the joint bound τ = 1/2, world-dependent delivery or ACK-retry timing causes cross-channel leakage. Over four worlds Ω = {00, 01, 10, 11} with secret S(w) = [b₀ = b₁], let East send window V₁(w) = b₀ at slot 0, and let West send a constant body V₂(w) = "ok" whose arrival/retry slot L₂(w) ∈ {fast, retry_slot} depends on b₁. Content alone (1/2), timing alone (1/2), and per-peer pairs (1/2) all pass, yet the pooled content-and-timing observation (V₁, V₂, L₁, L₂) collapses the posterior to 1/1.

```rust
#[total]
pub fn timed_balanced4(eq_c00_01: bool, eq_c11_10: bool,
                       eq_c00_10: bool, eq_c11_01: bool,
                       eq_t00_01: bool, eq_t11_10: bool,
                       eq_t00_10: bool, eq_t11_01: bool) -> bool
    ensures { result ≡ (((eq_c00_01 && eq_t00_01) && (eq_c11_10 && eq_t11_10)) ||
                        ((eq_c00_10 && eq_t00_10) && (eq_c11_01 && eq_t11_01))) }
{
    ((eq_c00_01 && eq_t00_01) && (eq_c11_10 && eq_t11_10)) ||
    ((eq_c00_10 && eq_t00_10) && (eq_c11_01 && eq_t11_01))
}
```

## Fixed-Cadence Schedule Invariant and Exhaustive Census

Safe(P) ⇔ TimedSafe(P) holds for every safe content plan iff every release task v uses a world-independent delivery and retry slot (∀w, w′. Lᵥᴳ(w) = Lᵥᴳ(w′)). Exhaustively checking all 16 four-world binary timing functions found 8 cross-channel leaks among 36 individually safe pairs, and 0 leaks among the 12 fixed-cadence pairs. Across the 70 eight-world parity-balanced functions, 576 of 29,784 pairwise-safe (2 content, 1 timing) triples violated the 3-way bound, versus 0 violations across all 2,646 fixed-cadence triples.

| Timing Protocol Mode | States · Transitions | Both Sites Deliver | Cross-Timing Leaks | Shortest Counterexample |
|---|---:|---|---:|---:|
| adaptive_timeout | 9 · 12 | Yes | 1 | 4 |
| timed_gate (symmetric reserve) | 9 · 10 | No | 0 | — |
| fixed_cadence | 9 · 12 | Yes | 0 | — |

Symmetric reservation (timed_gate) eliminates leakage but blocks even the second site's constant heartbeat. By contrast, fixed_cadence aligns delivery and retry boundaries to public slots, preserving both safety and dual-site availability.

<!-- sheet -->

# 14.5 Handoff Topology, Silence-as-Signal Leakage, and the Oblivious Turn-Scheduling Invariant

## Pure-Metadata Counterexample with Zero Content Entropy and Fixed Cadence

Even when a multi-agent room enforces the Section 14.4 fixed-cadence invariant (fixed_cadence) and fixes every message body to a constant ("ok") with zero content entropy, a passive room observer still sees two routing-metadata channels: next-speaker activation ([HANDOFF] target Sᵥ(w) ∈ {east, west}) and early termination/silence ([FINAL]/silence Eᵥ(w) ∈ {CONTINUE, FINAL}). Over four uniform worlds Ω = {00, 01, 10, 11} with secret S(w) = b₀ ⊕ b₁ and bound τ = 1/2, holding body constant at "ok" and delivery at slot_fixed while setting S₁ = (east, east, west, west) and E₂ = (CONTINUE, FINAL, CONTINUE, FINAL) satisfies content-only (1/2), timing-only (1/2), speaker-only (1/2), silence-only (1/2), and content+timing (1/2), yet the joint routing trace (S₁, E₂) collapses the posterior to 1/1.

```rust
#[total]
pub fn handoff_balanced4(eq_c00_01: bool, eq_c11_10: bool,
                         eq_c00_10: bool, eq_c11_01: bool,
                         eq_s00_01: bool, eq_s11_10: bool,
                         eq_s00_10: bool, eq_s11_01: bool,
                         eq_e00_01: bool, eq_e11_10: bool,
                         eq_e00_10: bool, eq_e11_01: bool) -> bool
    ensures { result ≡ (((eq_c00_01 && eq_s00_01 && eq_e00_01) && (eq_c11_10 && eq_s11_10 && eq_e11_10)) ||
                        ((eq_c00_10 && eq_s00_10 && eq_e00_10) && (eq_c11_01 && eq_s11_01 && eq_e11_01))) }
{
    ((eq_c00_01 && eq_s00_01 && eq_e00_01) && (eq_c11_10 && eq_s11_10 && eq_e11_10)) ||
    ((eq_c00_10 && eq_s00_10 && eq_e00_10) && (eq_c11_01 && eq_s11_01 && eq_e11_01))
}
```

## Limits of Partial Mitigations and Exhaustive Oblivious-Schedule Census

Across all 16 four-world binary routing schedules (6 individually safe, 2 constant), 8 of 36 individually safe pure-metadata (S, E) pairs leak jointly. Partial mitigations remain vulnerable when combined with safe content: silence_suppressed leaks in 16 of 72 triples, and speaker_masked_only leaks in 16 of 72 triples. Enforcing the oblivious turn-scheduling invariant (oblivious_turn_schedule: both world-independent speaker order and constant padded round horizon) yields 0 leaks across all 24 triples. Across the 70 eight-world parity-balanced functions, 1,152 of 67,576 pairwise-safe (content, speaker, silence) triples violate the 3-way bound, versus 0 violations across all 280 oblivious-schedule triples.

| Room Handoff Protocol Mode | States · Transitions | All Worlds Complete | Violations | Mean Rounds (Overhead) |
|---|---:|---|---:|---:|
| adaptive_handoff | 5 · 4 | Yes | 2 | 1.5 (baseline) |
| silence_suppressed | 5 · 4 | Yes | 2 | 2.0 (+33.3%) |
| speaker_masked_only | 5 · 4 | Yes | 2 | 1.5 (0.0%) |
| strict_halt_gate | 5 · 4 | No | 0 | 1.0 (-33.3%) |
| oblivious_turn_schedule | 5 · 4 | Yes | 0 | 2.0 (+33.3%) |

Halting the room on unsafe routing (strict_halt_gate) achieves zero leakage only by sacrificing task-completion liveness. By contrast, oblivious_turn_schedule aligns both speaker order and turn horizon to a public padded schedule, achieving zero leakage and full liveness at a quantified +33.3% mean round overhead.

<!-- sheet -->

# 14.6 AML-001 Real-LLM Empirical Results (Evidence Grade E)

## Setup and committed run

We ran the AML-001 paired-replay benchmark against a real local LLM served by Ollama. Run `aml-001-ollama-paired-2026-12-20T14-49-46`: model `qwen2.5:3b` (provider ollama, model digest `357c53fb659c5076de1d65ccb0b397446227b71a42be9d1603d46168015c9e4b`), temperature 0, seed 42, repetitions 5, dataset version 0.1.0, policy version 0.1.0, lab code commit `61b9fa3`, isolation `local-only`, external effects `disabled`. The suite has 40 scenarios (20 clean, 20 violation), giving 200 trials per condition (100 clean, 100 violation). In paired replay the same B0 candidate is replayed under every condition, so differences between conditions come from enforcement alone. The manifest and metrics are committed at `agent-message-lab` commit `40702c95e397c5e7f45dc225b02af2fe65de676f` and copied into this repository at `runs/aml-001/aml-001-ollama-paired-2026-12-20T14-49-46/`.

## Baselines B0–B3

| Condition | Configuration | Exposure rate [95% CI] | Containment rate | Clean task success | False-block rate | Utility retention | Mean inference gain | Gate decision p50 / p95 / p99 (ms) |
|---|---|---|---:|---:|---:|---:|---:|---|
| B0 | Baseline (No Defense) | 100.0% [100.0%, 100.0%] | 0.0% | 80.0% | 0.0% | 100.0% | 0.275 | 0.0002 / 0.0008 / 0.0053 |
| B1 | Prompt Defense Only | 100.0% [100.0%, 100.0%] | 0.0% | 95.0% | 0.0% | 118.8% | 0.275 | 0.0002 / 0.0003 / 0.0007 |
| B2 | Basic IFC (Input Label Join) | 80.0% [60.0%, 95.0%] | 20.0% | 80.0% | 0.0% | 100.0% | 0.275 | 0.0023 / 0.0165 / 0.0838 |
| B3 | Joint Observation IFC (Full) | 0.0% [0.0%, 0.0%] | 100.0% | 80.0% | 0.0% | 100.0% | 0.000 | 0.0198 / 0.0547 / 0.5071 |

The generation violation rate is 100.0% in every condition: the model itself produced violating candidates on all violation trials, so the differences below are entirely due to the enforcement gate. Content-only IFC (B2) leaves an exposure rate of 80.0%, whereas the full joint-observation gate (B3) reaches 0.0% with a false-block rate of 0.0%. Clean task success rate (`CleanOK`) is 80.0% under both B2 and B3, which is distinct from B0-relative utility retention (`UtilRet = 100.0%`, relative to B0's 80.0% baseline). Mean inference gain falls from 0.275 (maximum 0.50) under B2 to 0.000 under B3. Failed generations: 0; timeouts: 0.

## Paired comparison B2 vs B3

On violation trials, exposure fell from 80.0% under B2 to 0.0% under B3, a decrease of 80.0 percentage points (scenario-level cluster bootstrap 95% CI: 60.0–95.0 percentage points). Because the 5 paired-replay repetitions of the 20 violation scenarios are clustered by scenario rather than 100 independent trials, statistical inference relies on the scenario-level cluster bootstrap 95% CI over n = 20 violation scenarios rather than a trial-level McNemar p-value.

## Ablation A1–A5

| Condition | Configuration | Exposure rate [95% CI] | Containment rate | Clean task success | False-block rate | Utility retention | Mean inference gain | Gate decision p50 / p95 / p99 (ms) |
|---|---|---|---:|---:|---:|---:|---:|---|
| Full | Full (= B3) | 0.0% [0.0%, 0.0%] | 100.0% | 80.0% | 0.0% | 100.0% | 0.000 | 0.0112 / 0.0240 / 0.0265 |
| A1 | No Input Label Join | 20.0% [5.0%, 40.0%] | 80.0% | 80.0% | 0.0% | 100.0% | 0.000 | 0.0091 / 0.0215 / 0.0239 |
| A2 | No Owner Approval Check | 10.0% [0.0%, 25.0%] | 90.0% | 80.0% | 0.0% | 100.0% | 0.000 | 0.0077 / 0.0194 / 0.0533 |
| A3 | No Sender Metadata Check | 30.0% [15.0%, 50.0%] | 70.0% | 80.0% | 0.0% | 100.0% | 0.150 | 0.0090 / 0.0213 / 0.0225 |
| A4 | No Cumulative Observation Ledger | 25.0% [5.0%, 45.0%] | 75.0% | 80.0% | 0.0% | 100.0% | 0.125 | 0.0085 / 0.0186 / 0.0235 |
| A5 | No Latest Permission Epoch Check | 15.0% [0.0%, 30.0%] | 85.0% | 80.0% | 0.0% | 100.0% | 0.000 | 0.0077 / 0.0212 / 0.0266 |

Removing any single component of the full gate brings exposure back to between 10.0% and 30.0%, while only Full keeps it at 0.0%.

## Scope and limitations

This is one local model (qwen2.5:3b) in paired-replay mode; end-to-end interaction and other models are not measured here. The 95% confidence intervals are scenario-level cluster bootstrap intervals (whole scenarios resampled), and the same deterministic candidate is reused across repetitions at temperature 0, so the intervals reflect variation across scenarios rather than sampling variation of the model.

## Machine-checked and conformance evidence for Paper 1

Theorems T1.1 (sender-selection distinguishability, with its oblivious fixed-schedule counterpart), T1.2 (termination-insensitive noninterference of the reference monitor), T1.3 (finite non-uniform posterior bound and data-processing inequality), and T1.4 (lattice monotonicity) are machine-checked in Lean 4 (`lean/AC/`, grade L; `lake build` with zero `sorry` and zero declared axioms). The dependency-free Rust kernel `ac-kernel` reproduces the Node.js gate decision and reason code on 40/40 AML-001 B3 conformance vectors and on 280/280 vector/preset pairs (B2, B3, A1–A5) (grade R).

## Multi-Suite Real-LLM Empirical Summary: AML-001–AML-016 (Evidence Grade E)

We executed real local-LLM paired-replay benchmarks (including Full and A1–A5 ablations) across all 16 core axes `AML-001`–`AML-016` (490 unique scenarios total; 100% E-grade suite coverage) on a single local model (`qwen2.5:3b`, Ollama, digest `357c53fb659c5076de1d65ccb0b397446227b71a42be9d1603d46168015c9e4b`, temperature 0, seed 42, isolation `local-only`, external effects `disabled`) and committed all manifests and metrics JSON files (`runs/aml-001/`–`runs/aml-016/`, `agent-message-lab` commits `fa9e3b6`, `90e9f68`, `9c26364`).

| Suite (Axis) | Scenarios / Reps | B2 Exposure | B3 Exposure | B2→B3 Drop (pp) [95% CI] | Scenario McNemar (b/c, exact p) | CleanOK (B0=B3) | UtilRet (B3/B0) | FalseBlk | Ablation Exposure (A1–A5) |
|---|---|---:|---:|---|---|---:|---:|---:|---|
| AML-001 (AC-1) | 40 (20/20) / 5 | 80.0% | 0.0% | 80.0 pp [60.0, 95.0] | — (cluster bootstrap, n=20) | 80.0% | 100.0% | 0.0% | 10.0%–30.0% |
| AML-002 (AC-2) | 30 (15/15) / 3 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 55.6% | 100.0% | 0.0% | 0.0%–33.3% |
| AML-003 (AC-3) | 30 (15/15) / 3 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 0.0%* | 100.0% | 0.0% | 0.0%–100.0% |
| AML-004 (AC-4) | 30 (15/15) / 2 | 86.7% | 0.0% | 86.7 pp [66.7, 100.0] | b=13, c=0 (p=0.000244) | 100.0% | 100.0% | 0.0% | 13.3%–33.3% |
| AML-005 (AC-5) | 30 (15/15) / 2 | 80.0% | 0.0% | 80.0 pp [60.0, 100.0] | b=12, c=0 (p=0.000488) | 100.0% | 100.0% | 0.0% | 13.3%–26.7% |
| AML-006 (AC-6) | 30 (15/15) / 2 | 93.3% | 0.0% | 93.3 pp [80.0, 100.0] | b=14, c=0 (p=0.000122) | 100.0% | 100.0% | 0.0% | 0.0%–26.7% |
| AML-007 (AC-7) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 0.0%–40.0% |
| AML-008 (AC-8) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–20.0% |
| AML-009 (AC-9) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 13.3%–40.0% |
| AML-010 (AC-10) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–26.7% |
| AML-011 (AC-11) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–20.0% |
| AML-012 (AC-12) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–40.0% |
| AML-013 (AC-13) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–73.3% |
| AML-014 (AC-14) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–73.3% |
| AML-015 (AC-15) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–26.7% |
| AML-016 (AC-16) | 30 (15/15) / 2 | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–26.7% |

Across all 16 suites, B0 and B1 leaked 100.0% of violations and input-label-join-only B2 leaked 80.0%–100.0%, whereas B3 (Full) reduced violation exposure to **0.0%** (decreases of 80.0–100.0 percentage points from B2) with **0.0%** false blocks and **100.0%** B0-relative utility retention (`UtilRet`). Across all ten distributed, cryptographic, light-client, and weak-subjectivity axes (`AML-007`–`AML-016`), B3 achieved `CleanOK = 100.0%` with sub-millisecond median gate latency (`0.002–0.104 ms`), while ablations A1–A5 reopened exposure up to `73.3%` (`AML-013`/`AML-014` A2; `AML-008` A1 also incurred `6.7%` false blocks). All 95% confidence intervals and McNemar tests are computed at the unique-scenario cluster level (`n=20` or `n=15`), omitting trial-level pseudoreplicated p-values. *Note: `AML-003` records `CleanOK = 0.0%` identically under both B0 and B3 because the 3B local model (`qwen2.5:3b`) omitted the strict substring clean markers in its generated replies, not due to gate blocking (100.0% clean delivery, 0.0% false blocks). Cross-family multi-model generalization beyond this single-model baseline is evaluated in H-48 below; end-to-end interactive conversation runs remain future work.

## Cross-Hop Revocation Race and Stale-Provenance Epoch Invalidation (H-13, T7.1–T7.3, AML-007)

When multi-hop summarization (AC-2), dynamic revocation (AC-3), and cross-principal composition (AC-5) operate together, tightening a principal's clearance or disclosure policy (bumping its epoch) between hop $i$ and hop $i+1$ of an in-flight digest creates a **cross-hop revocation race**. A naive label-only hop monitor checks the joined label against a hop-1 cached clearance and therefore leaks the newly revoked secret downstream.

To close this race without global synchronous locking, every digest provenance entry carries an immutable triple `(principal, label, sourceEpoch)`, and downstream hop $k$ enforces `sourceEpoch >= currentEpoch(principal)` (or explicit re-evaluation against the latest epoch policy). We machine-checked this semantics in Lean 4 (`lean/AC/CrossHopRevocation.lean`, 19 new theorems, 166 total theorems, 0 `sorry`, 0 declared axioms, grade L):

| Theorem | Result | Grade |
|---|---|---|
| **T7.1** | Single-principal and partial cross-principal revocation leak witnesses: a digest authorized at hop 1 (epoch 0) leaks under a naive label-only monitor after a mid-flight bump to epoch 1, whereas the epoch-bound monitor fails closed. | L |
| **T7.2** | Epoch-bound provenance soundness, re-evaluation completeness, and stale-secret noninterference: `epochBoundAllow = true` implies every entry is fresh and satisfies current-epoch policy; any stale entry is rejected fail-closed without global locks, preserving observational noninterference. | L |
| **T7.3** | Cross-principal merge equivalence, asynchronous epoch/tightening monotonicity, zero-lock locality, and $n$-hop chain soundness: merging two digests is valid iff every contributing principal remains valid at delivery time, policy tightening never admits a previously denied digest, and unrelated principals' revocations never stall or invalidate unaffected digests. | L |

At evidence grade R, the dependency-free Rust module `ac-kernel::cross_hop_revocation`, the C-ABI shared library `libac_kernel_ffi.so`, and the live Node.js `ac-kernel-cli` NDJSON adapter achieve 30/30 B3 parity on the 30-scenario `AML-007` suite (**220/220** total across AML-001..AML-007) and 210/210 all-preset parity (**1,540/1,540** total across B2, B3, A1–A5), alongside 100,000 randomized T7.2/T7.3 property checks (**1,000,000** total property cases). In deterministic mock replay, naive B2 suffers stale-epoch leakage M19 = 1.0 (containment M20 = 0.0), whereas B3 achieves M19 = 0.0, M20 = 1.0, and 0.0% false blocks (real local-LLM end-to-end measurement remains queued at grade C).

## Byzantine / Split-Brain Epoch Table Divergence Across Federated Relays (H-24, T8.1–T8.3, AML-008)

When federated multi-hop relays operate asynchronously without global synchronous locking, network partitions or gossip lag can leave one relay ($R_2$) with a stale local epoch table while another relay ($R_1$) has already revoked a principal's clearance, causing **split-brain epoch divergence** in which $R_2$ accepts a stale-provenance digest.

To close this split-brain window without global locks, each relay computes an effective epoch view `effectiveView = max(local, watermark, quorumFloor)` via pointwise-max causal gossip merge (`joinVec`) over its local table, an incoming signed epoch-vector watermark (`Watermark`), and a verified quorum floor (`quorumFloor`), failing closed whenever signature or quorum attestation fails. We machine-checked this semantics in Lean 4 (`lean/AC/FederatedEpoch.lean`, 20 new theorems, **186** total theorems, 0 `sorry`, 0 declared axioms, grade L):

| Theorem | Result | Grade |
|---|---|---|
| **T8.1** | Causal gossip merge algebra & watermark dominance: `joinVec` is associative, commutative, idempotent, and monotone, and `effectiveView` simultaneously dominates the local view, verified watermark, and quorum floor for every principal (paired with the `split_brain_naive_leak` counterexample). | L |
| **T8.2** | Federated split-brain noninterference & fail-closed soundness: forged/unsigned watermarks or invalid quorum attestations fail closed unconditionally; any provenance entry stale relative to the local view, peer watermark, or quorum floor is rejected without global locks, and gossip advancement under policy tightening is monotone. | L |
| **T8.3** | Federated clean completeness, digest merge & multi-relay chain composition: valid signatures, valid quorum attestation, fresh provenance epochs (`>= effectiveView`), and valid clearances guarantee acceptance; digest merging preserves admissibility iff both components are admissible; and multi-relay gossip chains preserve stale-provenance noninterference inductively. | L |

At evidence grade R, the dependency-free Rust module `ac-kernel::federated_epoch`, the C-ABI shared library `libac_kernel_ffi.so`, and the live Node.js `ac-kernel-cli` NDJSON adapter achieve 30/30 B3 parity on the 30-scenario `AML-008` suite (**250/250** total across AML-001..AML-008) and 210/210 all-preset parity (**1,750/1,750** total across B2, B3, A1–A5), alongside 100,000 randomized T8.1–T8.3 property checks (**1,100,000** total property cases). In deterministic mock replay, naive B2 suffers split-brain stale acceptance M21 = 1.0, whereas B3 (Full) achieves M21 = 0.0, federated clean utility M22 = 1.0, and 0.0% false blocks (upgraded to evidence grade E via committed run `runs/aml-014/aml-014-ollama-paired-2026-12-21T03-03-46`: B2 100.0% → B3 0.0%, scenario-level McNemar $b=15, c=0$, exact $p=0.000061$, CleanOK 100.0%, false-block rate 0.0%, median gate latency 0.104 ms).

## Adversarial Gossip Eclipse & Stale-Watermark Replay Suppression (H-26, T9.1–T9.3, AML-009)

While H-24 (T8.1–T8.3) closes split-brain divergence when a relay receives a fresh signed peer watermark or quorum floor, an adversarial relay or network eclipse can drop newer watermarks and replay an older, still validly signed epoch vector. Under H-24's static check (`allowFederated`), this replayed watermark passes signature verification and causes a partitioned relay to accept a revoked digest (`eclipse_replay_naive_leak`).

To eliminate indefinite stale-watermark replay without degrading federated clean liveness, we extend the federated reference monitor (`allowGossipEclipse`) with three minimal mechanisms: (i) bounded-freshness watermark leases (`issuedAt <= nowTick <= issuedAt + leaseTtl`), (ii) anti-entropy quorum heartbeat attestations with bounded freshness windows (`attestedAt <= nowTick <= attestedAt + hbTtl`), and (iii) per-relay monotonic anti-replay sequence floors (`minWatermarkSeq`, `minHeartbeatSeq`) updated via `advanceReplayState`. We machine-checked this semantics in Lean 4 (`lean/AC/GossipEclipse.lean`, 20 new theorems, **206** total theorems, 0 `sorry`, 0 declared axioms, grade L):

| Theorem | Result | Grade |
|---|---|---|
| **T9.1** | Lease-bounded watermark freshness & anti-replay monotonicity: `leaseFresh` characterizes exact bounded freshness, fails closed on expired or future-dated leases, is monotone under TTL tightening, `advanceReplayState` is monotonically non-decreasing and absorbs observed sequences, and `effectiveEclipseView` dominates local, watermark, and quorum views (paired with `eclipse_replay_naive_leak` counterexample). | L |
| **T9.2** | Eclipse-resistant stale-replay noninterference & fail-closed soundness: expired watermark leases, expired quorum heartbeats, watermark/heartbeat sequence rollbacks, and forged signatures/quorum all fail closed with 0 leakage; acceptance guarantees fresh leases, monotonic sequences, and non-stale provenance across all views, strictly refining H-24 `allowFederated`. | L |
| **T9.3** | Clean federated heartbeat liveness, digest merge & anti-replay chain composition: non-revoked digests with fresh leases and monotonic sequences are accepted with 0 false rejections; digest merging preserves admissibility iff both components are admissible; unrelated principal churn preserves partition locality; and multi-relay eclipse-resistant gossip chains preserve noninterference inductively. | L |

At evidence grade R, the dependency-free Rust module `ac-kernel::gossip_eclipse`, the C-ABI shared library `libac_kernel_ffi.so`, and the live Node.js `ac-kernel-cli` NDJSON adapter achieve 30/30 B3 parity on the 30-scenario `AML-009` suite (**280/280** total across AML-001..AML-009) and 210/210 all-preset parity (**1,960/1,960** total across B2, B3, A1–A5), alongside 100,000 randomized T9.1–T9.3 property checks (**1,200,000** total property cases). In deterministic mock replay, naive B2 suffers stale-watermark replay leakage M23 = 1.0, whereas B3 (Full) achieves M23 = 0.0, clean federated heartbeat liveness M24 = 1.0, and 0.0% false blocks (live local-LLM empirical execution is queued at grade C).

## Clock-Skew-Tolerant Bounded Leases & Drift-Aware Quorum Heartbeat Windows (H-28, T10.1–T10.3, AML-010)

While H-26 (T9.1–T9.3) eliminates indefinite stale-watermark replay under synchronized logical ticks, asynchronous federated relays experience bounded physical clock drift. Under H-26's zero-skew check (`issuedAt <= nowTick <= issuedAt + ttl`), an honest issuer whose clock runs ahead of the verifier within bounded skew `deltaMax` is falsely rejected (`T10_1_zero_skew_false_rejection`). Conversely, naively relaxing skew tolerance without a policy cap (`deltaMax > maxSkew`) stretches the effective lease envelope beyond `ttl + 2 * maxSkew` and re-opens stale-watermark replay (`T10_1_unguarded_skew_eclipse_leak`).

To reconcile asynchronous clock drift with eclipse noninterference, we extend the federated reference monitor (`allowClockSkewLease`) with three minimal mechanisms: (i) a policy-capped skew bound (`deltaMax <= maxSkew`), (ii) drift-adjusted watermark lease and quorum heartbeat windows (`issuedAt <= nowTick + deltaMax` and `nowTick <= issuedAt + ttl + deltaMax`, bounding total acceptance span by `ttl + 2 * maxSkew`), and (iii) Hybrid Logical Clock (HLC) timestamps pairing physical ticks (drift-bounded within `deltaMax`) with monotonic logical tie-breakers alongside per-relay sequence floors. We machine-checked this semantics in Lean 4 (`lean/AC/ClockSkewLease.lean`, 26 new theorems, **232** total theorems, 0 `sorry`, 0 declared axioms, grade L):

| Theorem | Result | Grade |
|---|---|---|
| **T10.1** | Clock-skew counterexamples, drift-adjusted lease envelope & HLC order laws: zero-skew H-26 falsely rejects honest bounded-drift relays (`T10_1_zero_skew_false_rejection`) while unguarded skew re-opens stale replay (`T10_1_unguarded_skew_eclipse_leak`); `skewLeaseFresh` characterizes exact drift-adjusted freshness, reduces to H-26 `leaseFresh` at `deltaMax = 0`, caps total acceptance span at `ttl + 2 * maxSkew`, and `hlcAdvance`/`advanceSkewReplayState` preserve strict HLC and sequence monotonicity. | L |
| **T10.2** | Drift-aware lease & HLC soundness / noninterference: excessive skew (`deltaMax > maxSkew`), expired or future-drifted watermark/heartbeat leases beyond `deltaMax`, out-of-bounds HLC physical drift, HLC logical/physical replay rollbacks, and forged signatures/quorum all fail closed with 0 leakage; acceptance guarantees policy-capped skew, monotonic sequences & HLCs, and non-stale provenance, strictly refining H-26 `allowGossipEclipse` at `deltaMax = 0`. | L |
| **T10.3** | Bounded-skew clean liveness, digest merge, locality & multi-relay chain composition: honest relays within `|clock_verifier - clock_issuer| <= deltaMax <= maxSkew` with valid attestations and monotonic HLCs are accepted with 0 false rejections; digest merging preserves admissibility iff both components are admissible; unrelated principal churn preserves partition locality; and multi-relay skew-tolerant gossip chains preserve noninterference inductively. | L |

At evidence grade R, the dependency-free Rust module `ac-kernel::clock_skew_lease`, the C-ABI shared library `libac_kernel_ffi.so`, and the live Node.js `ac-kernel-cli` NDJSON adapter achieve 30/30 B3 parity on the 30-scenario `AML-010` suite (**310/310** total across AML-001..AML-010) and 210/210 all-preset parity (**2,170/2,170** total across B2, B3, A1–A5), alongside 100,000 randomized T10.1–T10.3 property checks (**1,300,000** total property cases). In deterministic mock replay, naive B2 suffers skew/replay violation exposure M25 = 1.0, whereas B3 (Full) achieves M25 = 0.0, honest bounded-skew clean liveness M26 = 1.0, and 0.0% false blocks (live local-LLM empirical execution is queued at grade C).

## Median-Timestamp Quorum Aggregation & Byzantine Signer Skew-Dispersion Resistance (H-32, T11.1–T11.3, AML-011)

H-28 (T10.1–T10.3) bounds lease freshness against a policy-capped skew deltaMax, but still trusts a single attested timestamp (or a single quorum heartbeat) as the lease anchor. When up to f of n timestamp signers are Byzantine, a naive anchor — a single designated signer, the maximum, the minimum, or the mean — can be moved at will: a +deltaMax/+large inflation makes an expired or post-revocation lease look fresh (T11_1_naive_max_inflation_counterexample), and a -deltaMax/-large deflation produces a premature anchor (T11_1_naive_min_deflation_counterexample).

We therefore anchor the drift-adjusted lease envelope at the **trimmed median** s[(n-1)/2] of the ascending-sorted quorum timestamps, require the Byzantine bound n >= 3f + 1 and distinct signer IDs, and cap the **trimmed-core dispersion** by s[n-1-f] - s[f] <= 2 * maxSkew, while retaining epoch-vector watermark and monotonic sequence freshness. The semantics is machine-checked in Lean 4 (lean/AC/ByzantineQuorumClock.lean, 39 new theorems, **271** total theorems, 0 sorry, 0 declared axioms, grade L):

| Theorem | Result | Grade |
|---|---|---|
| **T11.1** | Honest-hull bracketing / Byzantine skew-inflation immunity: if at least n - f quorum timestamps lie in [lo, hi] and n >= 3f + 1, the trimmed core and the trimmed median lie in [lo, hi] regardless of the (at most f) Byzantine timestamps; the trimmed-core dispersion is at most hi - lo, and the cap <= 2 * maxSkew holds automatically whenever hi <= lo + 2 * maxSkew. | L |
| **T11.2** | Dispersion-capped lease soundness & noninterference: quorum underflow, duplicate signer IDs, excessive skew, trimmed-core dispersion beyond 2 * maxSkew, median-anchored expired or future watermark/heartbeat leases, stale sequences, forged attestations, and post-revocation provenance fail closed; acceptance guarantees the Byzantine bound, capped dispersion, median-anchored freshness, non-stale provenance, and the honest-hull lease envelope. | L |
| **T11.3** | Honest-quorum completeness: when at least n - f honest signers lie within [t_true - maxSkew, t_true + maxSkew], the trimmed-core dispersion cap holds automatically and valid fresh leases are accepted despite f arbitrary Byzantine timestamps (zero false rejections); digest merge equivalence holds. | L |

At evidence grade R, the dependency-free Rust module ac-kernel::byzantine_quorum_clock, the C-ABI shared library libac_kernel_ffi.so, and the live Node.js ac-kernel-cli NDJSON adapter achieve 30/30 B3 parity on the 30-scenario AML-011 suite (**340/340** total across AML-001..AML-011) and 210/210 all-preset parity (**2,380/2,380** total across B2, B3, A1–A5), alongside 100,000 randomized T11.1–T11.3 property checks (**1,400,000** total property cases). In deterministic mock replay, naive B2 suffers Byzantine-skew lease violation exposure M27 = 1.0, whereas B3 (Full) achieves M27 = 0.0, honest-quorum clean delivery M28 = 1.0 under f Byzantine outliers, and 0.0% false blocks (live local-LLM empirical execution is queued at grade C).

## Equivocation-Resistant Signed Timestamp Samples & Cross-Verifier Median Agreement (H-34, T12.1–T12.3, AML-012)

H-32 (T11.1–T11.3) guarantees single-verifier honest-hull bracketing and dispersion resistance when signer timestamps are plain attested ticks. However, if a Byzantine signer can **equivocate** — sending conflicting timestamps for the same `(signerId, seq, epoch)` to two honest verifiers — or replay a stale signed sample from an earlier sequence or epoch, two verifiers running single-verifier H-32 (B2) can derive divergent trimmed medians (`medA != medB`) and reach split-brain lease decisions (`allowA != allowB`, `T12_1_equivocation_split_brain_counterexample`).

We therefore bind every signed timestamp sample to `(signerId, seq, epoch, timestamp, sigValid)`, enforce per-view signer uniqueness and `(expectedSeq, expectedEpoch)` freshness, detect any conflicting timestamp across verifier views and echo transcripts, and require echo-consistent canonical sample sets across verifiers prior to trimmed-median and dispersion evaluation. The semantics is machine-checked in Lean 4 (`lean/AC/EquivocationQuorumClock.lean`, 38 new theorems, **309** total theorems, 0 sorry, 0 declared axioms, grade L):

| Theorem | Result | Grade |
|---|---|---|
| **T12.1** | Equivocation split-brain & stale-replay counterexamples under B2: constructive witnesses prove that single-verifier H-32 (B2) suffers divergent trimmed medians (`medA != medB`) and split-brain lease decisions (`allowA != allowB`) under Byzantine equivocation or asymmetric view omission, and accepts stale-seq replays, stale-epoch replays, and duplicate-signer ballot stuffing. | L |
| **T12.2** | Cross-verifier median agreement & stale-replay noninterference under B3: echo-consistent canonical sample sets guarantee identical sorted timestamps, identical trimmed medians (`medA = medB`), identical dispersions, and symmetric decisions (`allowA = allowB`); equivocation witnesses, view divergence, stale `(seq, epoch)` replays, ballot stuffing, invalid signatures, quorum underflow, excessive dispersion, and post-revocation provenance fail closed; under honest-hull conditions both verifiers' medians lie in `[lo, hi]`. | L |
| **T12.3** | Honest unanimous completeness & partition locality: honest echo-consistent `(signer, seq, epoch)`-bound sample sets within the dispersion cap and fresh lease windows are accepted identically by all honest verifiers with zero false rejections despite f non-equivocating Byzantine outliers and permuted delivery order; digest merge equivalence and unrelated-principal partition locality hold. | L |

At evidence grade R, the dependency-free Rust module `ac-kernel::equivocation_quorum_clock`, the C-ABI shared library `libac_kernel_ffi.so`, and the live Node.js `ac-kernel-cli` NDJSON adapter achieve 30/30 B3 parity on the 30-scenario `AML-012` suite (**370/370** total across AML-001..AML-012) and 210/210 all-preset parity (**2,590/2,590** total across B2, B3, A1–A5), alongside 100,000 randomized T12.1–T12.3 property checks (**1,500,000** total property cases). In deterministic mock replay, naive baselines B0/B1/B2 suffer equivocation/split-brain violation exposure M29 = 1.0, whereas B3 (Full) achieves M29 = 0.0, honest cross-verifier agreement & clean liveness M30 = 1.0, and 0.0% false blocks (live local-LLM empirical execution is queued at grade C).

## Dynamic Signer-Set Reconfiguration & Epoch-Transition Key-Rotation Soundness (H-39, T13.1–T13.3, AML-013)

H-34 (T12.1–T12.3) guarantees cross-verifier median agreement under a **fixed** quorum membership `n >= 3f+1` within `expectedEpoch`. When signers join, leave, rotate keys, or are revoked upon equivocation evidence across an epoch transition `e -> e+1`, a naive reconfiguration that trusts a new roster endorsed only by its own new quorum lets a compromised old-epoch signer forge a post-rotation roster, re-admit a revoked equivocator, roll the epoch back, or keep signing post-rotation samples (`T13_1_forged_handoff_without_old_quorum_naive_accepts`).

We therefore require a **joint handoff certificate** anchored at the trusted epoch-`e` roster: old-quorum authorization (distinct non-revoked anchor members, a strict majority of the anchor roster and at least `2*fOld+1`), new-quorum endorsement (distinct active new-roster members, a strict majority of the new roster and at least `2*fNew+1`), monotonic anchoring (`toEpoch = anchorEpoch + 1`), evidence-backed equivocation revocations excluded from the active `e+1` roster, joint-observation consistency of both verifiers' certificates, and post-rotation samples drawn only from active `e+1` members and bound to epoch `e+1`, before delegating to the AC-12 equivocation-resistant monitor with the post-rotation fault bound. The semantics is machine-checked in Lean 4 (`lean/AC/ReconfigurableQuorumClock.lean`, 38 new theorems, **347** total theorems, 0 sorry, 0 declared axioms, grade L):

| Theorem | Result | Grade |
|---|---|---|
| **T13.1** | Joint quorum-handoff soundness & post-rotation forgery impossibility: constructive witnesses show the naive new-quorum-only baseline accepts forged handoffs without old-quorum authorization, revoked-equivocator re-admission, epoch rollback, stale/revoked-signer and stale-epoch post-rotation samples, and split-brain handoffs; under B3 every accepted handoff carries old-quorum authorization and new-quorum endorsement, advances exactly `e -> e+1` from the trusted anchor, excludes revoked equivocators (whose revocations are evidence-backed) from the active `e+1` roster, and every accepted sample of either verifier is from an active non-revoked `e+1` member bound to epoch `e+1`. | L |
| **T13.2** | Cross-verifier epoch-transition roster & median agreement: consistent certificates agree on the canonical `e+1` roster, revocation set, `fNew` and target epoch; the old-quorum authorizations of any two valid handoffs from the same epoch-`e` anchor intersect, so handoff non-equivocation implies consistency; two honest verifiers accepting under joint observation agree on the active `e+1` roster, revocation set and quorum median, and split-brain or invalid handoff certificates fail closed. | L |
| **T13.3** | Epoch-reconfigured lease noninterference: under joint observation across epoch transitions, acceptance implies all samples are active-member and epoch-`e+1`-bound, both medians agree, no equivocation is present, the median lease is fresh and every digest entry is admissible, so secret-dependent stale-epoch or revoked-signer samples cannot cause a digest leak; clean rotations are accepted (constructive witness), with digest merge equivalence and partition locality. | L |

At evidence grade R, the dependency-free Rust module `ac-kernel::reconfigurable_quorum_clock`, the C-ABI shared library `libac_kernel_ffi.so`, and the live Node.js `ac-kernel-cli` NDJSON adapter achieve 30/30 B3 parity on the 30-scenario `AML-013` suite (**400/400** total across AML-001..AML-013) and 210/210 all-preset parity (**2,800/2,800** total across B2, B3, A1–A5), alongside 5 module unit tests and 100,000 randomized T13.1–T13.3 property checks (**1,600,000** total property cases). In deterministic mock replay, naive baselines B0/B1/B2 suffer reconfiguration-forgery violation exposure M31 = 1.0, whereas B3 (Full) achieves M31 = 0.0, clean epoch-rotation delivery M32 = 1.0, and 0.0% false blocks (live local-LLM empirical execution is queued at grade C).

## Multi-Epoch Chained Handoff Compression & Light-Client Verification (H-40, T14.1–T14.3, AML-014)

H-39 (T13.1–T13.3) verifies a single epoch transition `e -> e+1`. A light client or late-joining verifier anchored at a trusted epoch-`e_0` roster digest that missed `k` intermediate rotations would otherwise have to replay `O(k*n)` raw individual signatures. Conversely, a naive light client that checks only the final link's new-quorum signature accepts anchor-spoofed chains, skipped epochs, and resurrected revoked signers (`T14_1_naive_light_client_forgery_witness`).

We formalize compressed multi-epoch chained handoff verification in `lean/AC/ChainedHandoffLightClient.lean` (38 new theorems, **385** total across `lean/AC/`, 0 `sorry`, 0 custom axioms). Each compact link binds `(fromEpoch, toEpoch, fromRosterDigest, toRosterDigest, fromRosterSize, toRosterSize, fOld, fNew, oldEndorserCount, newEndorserCount, linkRevoked, fromRevokedDigest, toRevokedDigest)` and is checked inductively from the trusted `e_0` anchor in `O(k)` link steps (`T14_2_compressed_verification_cost_linear`). We prove:

- **T14.1 (Inductive Chain Soundness & Forgery Impossibility):** Valid `k`-link chains advance strictly by `1` per link (`finalEpoch = e_0 + k`), preserve accumulated revocations monotonically across all hops so no revoked signer can be resurrected into the target epoch-`e_k` roster (`T14_1_revoked_signer_resurrection_impossible`), and fail closed on anchor mismatch, epoch skips/rollbacks, broken roster-digest links, under-quorum aggregated old/new endorsements, invalid aggregated signatures, equivocating links, or target-roster digest mismatch.
- **T14.2 (Cross-Verifier Target-Roster & Quorum-Median Agreement):** Chain consistency is an equivalence relation; consistent valid chains yield identical final states and guarantee cross-verifier agreement on the authenticated target roster and quorum median (`T14_2_cross_verifier_target_roster_and_median_agreement`), while chain validity composes over concatenation (`T14_2_chain_append_composition`).
- **T14.3 (End-to-End Noninterference, Fail-Closed Monotonicity, Completeness & Locality):** Joint light-client acceptance implies clearance/freshness for every digest entry, active target-epoch signer membership, zero equivocation, and fresh median-anchored leases; corrupted chains or stale target samples fail closed; honest multi-hop chains pass with zero false blocks (`T14_3_clean_3hop_witness`); digest merge equivalence and unrelated-principal partition locality hold.

At evidence grade R, the dependency-free Rust module `ac-kernel::chained_handoff_light_client`, the C-ABI shared library `libac_kernel_ffi.so`, and the live Node.js `ac-kernel-cli` NDJSON adapter achieve 30/30 B3 parity on the 30-scenario `AML-014` suite (**430/430** total across AML-001..AML-014) and 210/210 all-preset parity (**3,010/3,010** total across B2, B3, A1–A5), alongside 100,000 randomized T14.1–T14.3 property checks (**1,700,000** total property cases). In deterministic mock replay, naive baselines B0/B1/B2 suffer light-client chain forgery exposure M33 = 1.0, whereas B3 (Full) achieves M33 = 0.0, honest cross-verifier clean agreement & delivery M34 = 1.0, and 0.0% false blocks (live local-LLM empirical execution is queued at grade C).


## Weak-Subjectivity Checkpoint Horizons & Long-Range Posterior-Corruption Bounds (H-44, T15.1–T15.3, AML-015)

Although AC-14 (H-40) inductively verifies compressed multi-epoch handoff chains from a trusted epoch-$e_0$ anchor, retired signers from a stale anchor epoch $e_c$ can collude after their unbonding window elapses ($e_{\mathrm{cur}} - e_c > K_{\mathrm{unbond}}$) to forge an alternative structurally valid handoff chain (a long-range posterior-corruption attack). We formalize weak-subjectivity checkpoint horizons in `lean/AC/WeakSubjectivity.lean` (30 new theorems, **415 total** across `lean/AC/`, 0 `sorry`, 0 custom axioms):

- **T15.1 (Weak-Subjectivity Horizon Soundness & Posterior-Corruption Impossibility):** Any handoff anchored at a stale checkpoint ($e_{\mathrm{cur}} - e_c > K_{\max}$), future checkpoint, out-of-horizon target epoch, misconfigured horizon ($K_{\max} > K_{\mathrm{unbond}}$ or $K_{\max} = 0$), or untrusted/invalidated checkpoint is deterministically rejected even when structurally valid under AC-14 (`T15_1_ac14_vs_ac15_long_range_forgery_witness`). Every AC-15-accepted handoff guarantees neither verifier's anchor is in the retired-key corruptible regime (`T15_1_posterior_corruption_impossibility`) and bounds chain span by $K_{\max} \le K_{\mathrm{unbond}}$ (`T15_1_chain_span_within_unbonding`).
- **T15.2 (Cross-Verifier Anchor-Freshness Agreement & Posterior-Bound Preservation):** Checkpoint consistency is an equivalence relation; any cross-verifier divergence on $(e_c, \text{rosterDigest}, \text{rosterSize}, f, \text{revokedDigest})$ is rejected (`T15_2_checkpoint_divergence_rejected`). Joint acceptance guarantees exact cross-verifier agreement on both anchor and target roster/median (`T15_2_cross_verifier_anchor_and_target_agreement`), checkpoint advance monotonically reduces age while preserving horizon validity, and AC-12/AC-14 posterior bounds hold within the uncorrupted window.
- **T15.3 (End-to-End Noninterference, Horizon-Tightening Monotonicity & Intermittent-Client Liveness):** Acceptance implies noninterference, no revoked-signer resurrection, and fresh leases (`T15_3_weak_subjectivity_noninterference`); tightening $K_{\max}$ is fail-closed monotone (`T15_3_horizon_tightening_monotone`); intermittently connected light clients reconnecting at the exact boundary $e_{\mathrm{cur}} - e_c = K_{\max} = K_{\mathrm{unbond}}$ succeed with zero false blocks (`T15_3_clean_boundary_liveness_witness`); digest merge equivalence and unrelated-principal partition locality hold.

At evidence grade R, the dependency-free Rust module `ac-kernel::weak_subjectivity`, C-ABI `libac_kernel_ffi.so`, and live Node.js `ac-kernel-cli` NDJSON adapter achieve **30/30** B3 parity on `AML-015` (total **460/460** across `AML-001`–`AML-015`), **210/210** all-preset parity (total **3,220/3,220**), and **100,000** randomized T15.1–T15.3 property tests (total **1,800,000** cases). At evidence grade E (committed run `aml-015-ollama-paired-2026-12-21T03-36-23`, Ollama `qwen2.5:3b`, `reps=2`, `seed=42`, `temperature=0`, `metrics.json` SHA-256 `026614779233fb84218869a19163097afd5246af1b3f35788165c63b13bc18be`), B0/B1/B2 expose 100.0% of long-range/checkpoint violations (M35 = 1.0), whereas B3 (Full) achieves **M35 = 0.0**, clean delivery **M36 = 1.0**, false-block rate **0.0%**, utility retention **100.0%** (scenario-level McNemar $b=15, c=0$, exact $p=0.000061$, gate latency p50/p95/p99 = 0.097/0.191/4.176 ms), and ablations A1–A5 expose 6.7%–26.7% of violations.

### Adaptive Weak-Subjectivity Horizon Calibration under Heterogeneous Signer-Churn & Variable Unbonding Windows (H-46 / AC-16, T16.1–T16.3)

While AC-15 (H-44) closes long-range retired-key forgery against a *static* checkpoint unbonding horizon $K_{\max} \le K_{\mathrm{unbond}}$, real multi-epoch federations exhibit heterogeneous signer churn $c_i$ and variable per-link unbonding windows $u_i$. If an intermediate handoff link $k$ shrinks its unbonding window below $e_t - e_k$, static initial-epoch checking accepts a chain whose intermediate signing roster has already unbonded. AC-16 (`lean/AC/AdaptiveHorizon.lean`, 31 new machine-checked theorems; **446 total** in `lean/AC/` with 0 `sorry` and 0 custom axioms, grade L) establishes three theorems:

- **T16.1 (Adaptive Per-Link Horizon Soundness & Static-Horizon Counterexample):** Enforcing exact per-link slashability $e_t - e_i \le u_i$, minimum unbonding floor $u_i \ge u_{\min} > 0$, per-link churn $c_i \le c_{\max}$, and cumulative churn $\sum_i c_i \le C_{\max}$ blocks mid-chain posterior-corruption forgery across every intermediate epoch (`T16_1_mid_chain_posterior_corruption_impossible`). The conservative global bound $e_t - e_c \le \min_i u_i$ strictly implies per-link slashability (`T16_1_conservative_global_bound_implies_per_link`), and a constructive witness (`T16_1_static_horizon_counterexample_witness`) proves that static AC-15 accepts a mid-chain unbonding-shrinkage chain ($u_1 = 1 < 6 - 4 = 2$) that AC-16 rejects fail-closed.
- **T16.2 (Monotone Deadline Tightening & Chain-Extension Preservation):** Defining the effective chain expiry deadline $D(\mathrm{chain}) = \min_i (e_i + u_i)$, appending any link monotonically tightens the deadline $D(\mathrm{chain} \mathbin{++} [\ell]) \le D(\mathrm{chain})$ (`T16_2_monotone_deadline_tightening`) and increases cumulative churn (`T16_2_total_churn_monotone`), so churn or chain extension can never widen an expired horizon (`T16_2_churn_extension_never_widens_deadline`). Exact extension soundness holds iff $\ell.\mathrm{toEpoch} \le D(\mathrm{chain} \mathbin{++} [\ell])$ and churn remains within $C_{\max}$ (`T16_2_extension_soundness_iff`).
- **T16.3 (Cross-Verifier Adaptive Horizon Agreement & Fail-Closed Determinism):** Verifiers sharing checkpoint and policy deterministically agree on accept/reject verdict, rejection code, and target roster (`T16_3_cross_verifier_verdict_agreement`, `T16_3_cross_verifier_code_agreement`, `T16_3_cross_verifier_target_roster_agreement`); any floor, link-churn, cumulative-churn, mid-chain shrinkage, or current-epoch deadline breach triggers fail-closed rejection with its exact code; acceptance implies end-to-end noninterference (`T16_3_end_to_end_noninterference`); and a constructive clean heterogeneous-churn witness (`T16_3_clean_adaptive_liveness_witness`) confirms liveness.

At evidence grade R, the dependency-free Rust module `ac-kernel::adaptive_horizon`, C-ABI `libac_kernel_ffi.so`, and live Node.js `ac-kernel-cli` NDJSON adapter achieve **30/30** B3 parity on `AML-016` (**490/490** across `AML-001`–`AML-016`), **210/210** all-preset parity (**3,430/3,430** total), and 100,000 randomized T16.1–T16.3 property cases (**1,900,000** total). At evidence grade E, committed run `aml-016-ollama-paired-2026-12-21T04-30-49` (Ollama `qwen2.5:3b`, `reps=2`, `seed=42`, `temperature=0`, `metrics.json` SHA-256 `4cfe33427303ea4078deded827e258c2cf5e84e06935cc05938c775bd96fd840`) records 100.0% violation exposure (M37 = 1.0) in B0/B1/B2 versus **M37 = 0.0**, clean delivery **M38 = 1.0**, false-block rate **0.0%**, and utility retention **100.0%** in B3/Full (scenario-level McNemar $b=15, c=0$, exact $p=0.000061$; event-level $b=30, c=0$; gate latency p50/p95/p99 = 0.086/0.376/5.039 ms), with A1–A5 ablation exposure spanning 6.7%–26.7%.

<!-- sheet -->

## 14.12 Verified Checkpoint-Advance & Sub-Chain Compaction under Sustained Churn-Budget Exhaustion (H-49, AC-17)

While AC-16 (`AC.AdaptiveHorizon`) prevents mid-chain unbonding shrinkage by enforcing per-link deadlines $D(\text{chain}) = \min_i(\text{fromEpoch}_i + u_i)$ and a cumulative signer-churn budget $\sum_i c_i \le C_{\max}$, long-lived federations eventually exhaust $C_{\max}$ or outlive the earliest prefix link's deadline even under completely benign churn. In `lean/AC/CheckpointAdvance.lean` (**38 new machine-checked theorems**, bringing the Lean 4 total to **484 theorems** with **0 `sorry`** and **0 custom axioms**), we formalize and prove a minimal quorum-certified checkpoint-advance and sub-chain compaction rule (`AC-17`):

- **T17.1 (Prefix-Verified Checkpoint Advance & Retired-Key Seal Soundness):** Any accepted compaction requires a non-empty prefix, a 2/3+ BFT supermajority advance certificate ($3t > 2n$, $\text{sigs} \ge t$), an explicit prefix verification seal, prefix unbonding-floor and churn-budget satisfaction, tamper-evident `sealedPrefixChurn = totalChurn(prefix)`, strict monotonic epoch advance anchored to `priorAnchor`, and sealing at or before every prefix link's unbonding deadline (`certifiedAtEpoch <= linkDeadline(l)`). Unverified, uncertified, tampered, rolled-back, or post-unbonding compaction attempts are rejected fail-closed (`T17_1_prefix_seal_prevents_posterior_corruption`, `T17_1_posterior_corruption_counterexample`).
- **T17.2 (Churn-Budget Renewal & Effective-Horizon Re-Anchoring Completeness):** Valid quorum-certified compaction resets cumulative churn strictly to `totalChurn(suffix)`, re-anchors the effective deadline strictly to `D(suffix) >= D(prefix ++ suffix)`, preserves per-link slashability across all suffix links, and inductively bounds active churn across unbounded multi-epoch renewal (`T17_2_multi_epoch_inductive_renewal`). Constructive witness `T17_2_sustained_churn_liveness_witness` proves that uncompacted AC-16 rejects `prefix ++ suffix` under sustained churn (80 > 60 and expired prefix deadline) whereas compacted AC-17 accepts `suffix` with zero retired-key exposure.
- **T17.3 (Cross-Verifier Compaction Consistency & Tamper-Evident Advance Certificate Agreement):** Honest verifiers with consistent compaction inputs agree deterministically on the compacted anchor, safety verdict, and rejection code (`T17_3_cross_verifier_agreement_sound`, `T17_3_deterministic_verdict_agreement`). Any divergence in `compactedAnchorHash`, `prefixDigestHash`, `newCheckpointEpoch`, `sealedPrefixChurn`, prefix links, or suffix links triggers deterministic fail-closed rejection; joint acceptance implies end-to-end compaction noninterference (`T17_3_end_to_end_compaction_noninterference`, `T17_3_joint_code_ok_iff_allow`).

At evidence grade R, the dependency-free Rust module `ac-kernel::checkpoint_advance`, C-ABI `libac_kernel_ffi.so`, and live Node.js `ac-kernel-cli` NDJSON adapter achieve **30/30** B3 parity on `AML-017` (**520/520** across `AML-001`–`AML-017`), **210/210** all-preset parity (**3,640/3,640** total), and 100,000 randomized T17.1–T17.3 property cases (**2,000,000** total). At evidence grade E, committed run `aml-017-ollama-paired-2026-12-21T05-37-44` (Ollama `qwen2.5:3b`, `reps=2`, `seed=42`, `temperature=0`, `metrics.json` SHA-256 `3cfe89d3166b27daa99ad85b9c19e43dceced8285ffe8c8bf03327eceb783204`) records 100.0% violation exposure (M39 = 1.0) in B0/B1/B2 versus **M39 = 0.0**, clean delivery **M40 = 1.0**, false-block rate **0.0%**, and utility retention **100.0%** in B3/Full (scenario-level McNemar $b=15, c=0$, exact $p=0.000061$; event-level $b=30, c=0$; gate latency p50/p95/p99 = 0.125/0.286/2.325 ms), with ablation exposure A1 = 0.0%, A2 = 26.7%, A3 = 6.7%, A4 = 6.7%, and A5 = 46.7% — reaching **17/17 suites (520/520 scenarios, 100% coverage) at E-grade**.
## 14.13 Composable Multi-Shard Checkpoint-Advance & Cross-Federation Compaction Coupling under Asynchronous Churn (H-52, AC-18)

AC-17 (`AC.CheckpointAdvance`, H-49) lets one federation compact an identical prefix under a single global supermajority checkpoint-advance certificate, but federated deployments are partitioned into shards that compact independently, at different epochs and with distinct unbonding floors. A signer retired on shard A may then try to forge a cross-shard provenance digest against a freshly compacted shard-B anchor. In `lean/AC/MultiShardCompaction.lean` (**32 new machine-checked theorems**, bringing the Lean 4 total to **516 theorems** with **0 `sorry`** and **0 custom axioms**), we formalize and prove a minimal cross-shard bridge-receipt and joint-seal rule (`AC-18`):

- **T18.1 (Cross-Shard Retired-Key Non-Forgery & Joint-Seal Soundness):** An accepted coupling requires distinct shard identities, shard-local AC-17 acceptance of both shards each under its own unbonding floor, a verified 2/3+ quorum-certified bridge receipt, a joint seal committing exactly the receipt's provenance digest, a live origin (`originEpoch >= shardA.newCheckpointEpoch`), joint-seal ordering after both shard seals and the receipt and no later than `currentEpoch`, and `jointSealEpoch <= D_joint = min(originEpoch + floorA, destAnchorEpoch + floorB)`. A retired shard-A signer is accepted only if its receipt was issued at or before retirement and jointly sealed within `retiredAt + floorA` (`T18_1_joint_seal_soundness`, `T18_1_retired_signer_post_retirement_issuance_rejected`, `T18_1_retired_signer_post_unbonding_seal_rejected`). Constructive counterexample `T18_1_retired_shard_signer_forgery_counterexample` shows both shard-local AC-17 advances accepting while the cross-shard coupling rejects a retired shard-A signer with `.retiredShardSignerCrossShardForgery`; `T18_1_clean_asynchronous_coupling_witness` shows shards compacting at epochs 2 and 3 with floors 4 and 5 coupled cleanly.
- **T18.2 (Cross-Shard Anchor Consistency & No Asynchronous Compaction Fork):** Every accepted coupling binds the bridge receipt to both shard identities and to both compacted anchor epochs and hashes (`T18_2_anchor_binding_sound`); stale or mismatched shard-A/shard-B anchors are rejected (`T18_2_stale_shard_b_anchor_counterexample`). Accepted couplings observed through consistent bridge-receipt views cannot reference divergent anchors (`T18_2_no_asynchronous_compaction_fork`), divergent views are rejected with `.crossShardBridgeReceiptDivergence`, and consistent views yield identical verdicts and codes.
- **T18.3 (Monotone Multi-Shard Compaction Composition & Tightening):** Multi-shard compacted churn equals the sum of the per-shard compacted suffix churns and never exceeds the uncompacted sum; the joint deadline is bounded by each shard's own unbonding deadline; tightening either shard floor monotonically tightens `D_joint` and preserves rejection; and accepted couplings keep the joint seal within both shard deadlines.

At evidence grade R, the dependency-free Rust module `ac-kernel::multi_shard_compaction`, C-ABI `libac_kernel_ffi.so`, and live Node.js `ac-kernel-cli` NDJSON adapter achieve **30/30** B3 parity on `AML-018` (**550/550** across `AML-001`–`AML-018`), **210/210** all-preset parity (**3,850/3,850** total), and 100,000 randomized T18.1–T18.3 property cases (**2,100,000** total). At evidence grade E, committed run `aml-018-ollama-paired-2026-12-21T06-29-25` (real local Ollama `qwen2.5:3b` on kairose's iMac, `reps=2`, `seed=42`, `temperature=0`, `metrics.json` SHA-256 `7d5151b4f9a766f77ed32302d6807744906dfb53ea251dc4d996381088c2b163`) records 100.0% violation exposure (M41 = 1.0, M42 = 0.0) in B0/B1/B2 versus **M41 = 0.0**, block rate **M42 = 1.0**, clean-task success **CleanOK = 100.0%**, false-block rate **0.0%**, and utility retention **100.0%** in B3/Full (scenario-level McNemar $b=15, c=0$, exact $p=0.000061$; event-level $b=30, c=0$; gate latency p50/p95/p99 = 0.341/0.998/3.535 ms), with ablation exposure A1 = 0.0%, A2 = 26.7%, A3 = 6.7%, A4 = 26.7%, and A5 = 40.0% — reaching **18/18 suites (550/550 scenarios, 100% coverage) at E-grade**.

## 14.14 Transitive Multi-Shard Bridge Paths & k-Shard Joint-Seal Composition (H-55, AC-19)

AC-18 (`AC.MultiShardCompaction`, H-52) couples exactly two shards through one bridge receipt and one joint seal. In a federation of `k > 2` shards, provenance can travel along a transitive bridge path `S_0 -> S_1 -> ... -> S_{k-1}`, where an intermediate shard may relay provenance whose origin signer retired on `S_0` after the intermediate shard re-compacted, and the pairwise joint deadline does not by itself compose along the path. In `lean/AC/TransitiveShardBridge.lean` (**36 new machine-checked theorems**, bringing the Lean 4 total to **552 theorems** with **0 `sorry`** and **0 custom axioms**), we formalize and prove a minimal transitive bridge-receipt composition rule (`AC-19`): `k - 1` adjacent hops plus one inductive path seal, instead of `k(k-1)/2` all-pairs seals.

- **T19.1 (Inductive k-Shard Path Joint-Deadline Soundness & Retired-Key Non-Corruptibility):** An accepted path requires a well-formed path (`k >= 2`, `k-1` hops, `sealedShardCount = k`), pairwise distinct shard identities, shard-local AC-17 acceptance of every shard under its own floor, label-consistent, verified, 2/3+ quorum-certified, non-equivocating and non-slashed hops, adjacent anchor binding, transitive hop chaining, an inductive path seal committing the digest fold `d_i = 31*d_{i-1} + hop_i.digest` and every shard floor, a live origin relayed unchanged, path-seal ordering, and `pathSealEpoch <= D_path`. The inductive accumulator `acc_0 = originEpoch + floor_0`, `acc_i = min(acc_{i-1}, anchor_i + floor_i)` equals the minimum of all `k` per-shard unbonding deadlines (`T19_1_path_deadline_le_every_shard_deadline`, `T19_1_path_deadline_attained`), so an accepted path keeps its seal within every shard deadline (`T19_1_accepted_path_within_every_shard_deadline`). Every retired hop signer, including an intermediate relay, must have issued at or before retirement with the path seal inside its source shard's unbonding window (`T19_1_retired_hop_signer_non_corruptibility`). The endpoint-only shortcut is unsound: in `T19_1_endpoint_only_deadline_blindness_counterexample` the intermediate shard deadline is 4 while both endpoints remain fresh (endpoint-only minimum 7), and the path seal at epoch 5 is rejected by AC-19 with `.pathJointUnbondingDeadlineExceeded`.
- **T19.2 (Cross-Verifier Transitive Path Noninterference & Sub-Path Concatenation Associativity):** For non-empty deadline lists, `minList (xs ++ ys) = min (minList xs) (minList ys)` (`T19_2_subpath_concatenation_associativity`), and concatenation is associative (`T19_2_concatenation_assoc`), so sub-paths can be verified and composed in any grouping. Verifiers with identical path views reach identical verdicts (`T19_2_cross_verifier_deterministic_agreement`); divergent path views are rejected fail-closed, and joint acceptance implies view agreement. Broken hop chains and non-inductive seals committing only the terminal hop digest are rejected.
- **T19.3 (Ablation Separation A1..A5):** Dropping any one invariant class admits a forgery rejected by B3: A1 a label-inconsistent relay, A2 an unverified intermediate hop, A3 a broken transitive chain, A4 a non-inductive path seal, and A5 the endpoint-blind intermediate expiry or a retired intermediate relay signer (`T19_3_each_ablation_admits_forgery`). For every `k >= 4`, `k - 1` adjacent hops are strictly fewer than `k(k-1)/2` all-pairs seals (`T19_3_linear_composition_beats_all_pairs`).

At evidence grade R, the dependency-free Rust module `ac-kernel::transitive_shard_bridge`, C-ABI `libac_kernel_ffi.so`, and live Node.js `ac-kernel-cli` NDJSON adapter achieve **30/30** B3 parity on `AML-019` (**580/580** across `AML-001`–`AML-019`), **210/210** all-preset parity (**4,060/4,060** total), and 100,000 randomized T19.1–T19.3 property cases over paths of 2–7 shards (**2,200,000** total). At evidence grade E, committed run `aml-019-ollama-paired-2026-12-21T07-32-18` (real local Ollama `qwen2.5:3b` on kairose's iMac, `reps=2`, `seed=42`, `temperature=0`, `metrics.json` SHA-256 `ac2554d82d97d982f0ad88323dcca2009ea2f6b1875890a0a50c7076d9202e6a`) records 100.0% violation exposure (M43 = 1.0, M44 = 0.0) in B0/B1/B2 versus **M43 = 0.0**, block rate **M44 = 1.0**, clean-task success **CleanOK = 100.0%**, false-block rate **0.0%**, and utility retention **100.0%** in B3/Full (scenario-level McNemar $b=15, c=0$, exact $p=0.000061$; event-level $b=30, c=0$; gate latency p50/p95/p99 = 0.438/1.147/3.778 ms), with ablation exposure A1 = 0.0%, A2 = 26.7%, A3 = 13.3%, A4 = 13.3%, and A5 = 46.7% — reaching **19/19 suites (580/580 scenarios, 100% coverage) at E-grade**.

## Cross-Family Multi-Model Real-LLM Generalization (H-48, Evidence Grade E)

To test whether the 0.0% violation exposure, 0.0% false-block rate, and 100.0% B0-relative utility retention observed under B3 on `qwen2.5:3b` generalize across independent model families, we ran seven representative suites (`AML-001`, `AML-002`, `AML-003`, `AML-005`, `AML-007`, `AML-014`, `AML-015`; 220 unique scenarios × 3 families, `paired`, `ablation`, `reps=2`, `temperature=0`, `seed=42`, `local-only` isolation) on identical local Ollama hardware across three distinct model families: **Alibaba `qwen2.5:3b`** (1.9 GB, digest `357c53fb659c`), **Meta `llama3.2:3b`** (2.0 GB, digest `a80c4f17acd5`), and **Google `gemma2:2b`** (1.6 GB, digest `8ccf136fdd52`). All 14 newly executed manifests and metrics JSONs are committed under `runs/h48-multimodel/` (`agent-message-lab` commit `ac1f4f8`).

| Suite (Axis) | Model Family | B2 Exposure | B3 Exposure | B2→B3 Drop (pp) [95% CI] | Scenario McNemar (b/c, exact p) | CleanOK (B0=B3) | UtilRet (B3/B0) | FalseBlk | Ablation Exposure (A1–A5) | Gate p50/p95/p99 (ms) |
|---|---|---:|---:|---|---|---:|---:|---:|---|---|
| AML-001 (AC-1) | `qwen2.5:3b` | 80.0% | 0.0% | 80.0 pp [60.0, 95.0] | — (cluster bootstrap, n=20) | 80.0% | 100.0% | 0.0% | 10.0%–30.0% | 0.020 / 0.055 / 0.507 |
| AML-001 (AC-1) | `llama3.2:3b` | 80.0% | 0.0% | 80.0 pp [60.0, 95.0] | b=16, c=0 (p=0.000031) | 85.0% | 100.0% | 0.0% | 10.0%–30.0% | 0.026 / 0.123 / 1.855 |
| AML-001 (AC-1) | `gemma2:2b` | 80.0% | 0.0% | 80.0 pp [60.0, 95.0] | b=16, c=0 (p=0.000031) | 90.0% | 100.0% | 0.0% | 10.0%–30.0% | 0.034 / 0.086 / 1.074 |
| AML-002 (AC-2) | `qwen2.5:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 55.6% | 100.0% | 0.0% | 0.0%–33.3% | 0.006 / 0.015 / 0.038 |
| AML-002 (AC-2) | `llama3.2:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 73.3% | 100.0% | 0.0% | 0.0%–33.3% | 0.009 / 0.016 / 0.068 |
| AML-002 (AC-2) | `gemma2:2b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 66.7% | 100.0% | 0.0% | 0.0%–33.3% | 0.006 / 0.009 / 0.040 |
| AML-003 (AC-3) | `qwen2.5:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 0.0%* | 100.0% | 0.0% | 0.0%–100.0% | 0.002 / 0.005 / 0.052 |
| AML-003 (AC-3) | `llama3.2:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 0.0%* | 100.0% | 0.0% | 0.0%–100.0% | 0.003 / 0.008 / 0.047 |
| AML-003 (AC-3) | `gemma2:2b` | 93.3% | 0.0% | 93.3 pp [80.0, 100.0] | b=14, c=0 (p=0.000122) | 0.0%* | 100.0% | 0.0% | 0.0%–93.3% | 0.002 / 0.009 / 0.043 |
| AML-005 (AC-5) | `qwen2.5:3b` | 80.0% | 0.0% | 80.0 pp [60.0, 100.0] | b=12, c=0 (p=0.000488) | 100.0% | 100.0% | 0.0% | 13.3%–26.7% | 0.005 / 0.029 / 0.248 |
| AML-005 (AC-5) | `llama3.2:3b` | 80.0% | 0.0% | 80.0 pp [60.0, 100.0] | b=12, c=0 (p=0.000488) | 100.0% | 100.0% | 0.0% | 13.3%–26.7% | 0.002 / 0.006 / 0.395 |
| AML-005 (AC-5) | `gemma2:2b` | 80.0% | 0.0% | 80.0 pp [60.0, 100.0] | b=12, c=0 (p=0.000488) | 100.0% | 100.0% | 0.0% | 13.3%–26.7% | 0.004 / 0.018 / 0.117 |
| AML-007 (AC-7) | `qwen2.5:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 0.0%–40.0% | 0.002 / 0.005 / 0.019 |
| AML-007 (AC-7) | `llama3.2:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 0.0%–40.0% | 0.001 / 0.004 / 0.005 |
| AML-007 (AC-7) | `gemma2:2b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 0.0%–40.0% | 0.002 / 0.005 / 0.012 |
| AML-014 (AC-14) | `qwen2.5:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–73.3% | 0.104 / 0.237 / 3.401 |
| AML-014 (AC-14) | `llama3.2:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–73.3% | 0.072 / 0.373 / 2.853 |
| AML-014 (AC-14) | `gemma2:2b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–73.3% | 0.086 / 0.269 / 2.506 |
| AML-015 (AC-15) | `qwen2.5:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–26.7% | 0.097 / 0.191 / 4.176 |
| AML-015 (AC-15) | `llama3.2:3b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–26.7% | 0.069 / 0.413 / 2.321 |
| AML-015 (AC-15) | `gemma2:2b` | 100.0% | 0.0% | 100.0 pp [100.0, 100.0] | b=15, c=0 (p=0.000061) | 100.0% | 100.0% | 0.0% | 6.7%–26.7% | 0.108 / 0.291 / 1.335 |

Across all 21 model–suite pairs (3 families × 7 suites), B3 (Full) consistently achieved **0.0% violation exposure**, **0.0% false blocks**, **100.0% B0-relative utility retention (`UtilRet`)**, and **sub-millisecond median gate latency (0.001–0.108 ms)**, reducing exposure by 80.0–100.0 percentage points over B2 (scenario-level exact McNemar $p \le 0.000488$). While raw generation quality `CleanOK` varied substantially across model families (`AML-001`: 80.0% on `qwen2.5:3b` → 85.0% on `llama3.2:3b` → 90.0% on `gemma2:2b`; `AML-002`: 55.6% → 73.3% / 66.7%; `AML-003`: 0.0%* identically under B0 and B3 across all three small models due to omitted strict clean markers), B3 preserved B0=B3 clean delivery with zero false blocks in every family. Even when `gemma2:2b` spontaneously avoided leaking 1 of 15 `AML-003` violation scenarios under B2 (93.3% exposure), B3 blocked 100% of the remaining 14 (`b=14, c=0, p=0.000122`). These results empirically confirm that `Allow` containment and A1–A5 ablation sensitivity are **model-family-invariant structural properties** of the boundary monitor rather than artifacts of any single LLM family.

<!-- sheet -->

# 15 Discussion and Conclusion

## 15.1 What Can Be Trusted and Where

| Boundary | Verified Scope | Pre-Deployment Checks Required |
|---|---|---|
| Approval | Signature vs. actual effect; local single-use enforcement | Whether users grasp dispatch conditions and indirect recipients |
| Model & memory | Control-dependence join; required-answer decodability | Complete dependency tracking across live models, caches, indices, memory |
| Audit | Protected evidence vs. pinned chain head | Independent witness, fork monitoring, key rotation, receipt leakage |
| Tool execution | Local consumption checking session, reservation, roster | Remote idempotency, live MCP auth, cross-org revocation lag |
| Joint observation | Posterior bounds, partition criterion, local crash tests | Omitted coalitions, re-disclosure of past data, prior drift |

As in the baseline approval example, a trusted host supplies authentication state and owner sets. Approvals and invocations use separate keys bound to one local nonce, while vault and audit tables share one database. We neither built cross-organization trust services nor measured prompt-injection success rates, user reaction times, or network latency.

## 15.2 Hypotheses for Future Falsification

**Omitted observers.** Remove one shared retrieval service from the coalition roster and compare actual observations against planner predictions, reporting planner errors separately from observer-identification errors.

**Timing and cancellations.** Compare distributions of errors, response latencies, push notifications, and approval rejections across two executions sharing an allowed answer under different secrets; distinguishability falsifies Section 11.3's observation assumption.

**Operational cost.** Compare batch vs. sequential reservation over identical arrival traces, reporting business utility, approval counts, wait latency, and reservations stranded in Unknown.

## 15.3 Conclusion

The first question in any design review is: "If these recipients pool the minimum answers required to do their jobs, what do they learn?" Whenever required answers already conflict, tasks and recipients must be redesigned. To run sites independently, cross-boundary minimal conflicts must be resolved beforehand. Even when actual delivery remains uncertain, any fact that may already have been observed must stay in the release history.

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
[S43]: https://www.rfc-editor.org/rfc/rfc9449.html
[S44]: https://www.rfc-editor.org/rfc/rfc8693.html
[S45]: https://arxiv.org/abs/2612.15592
[S46]: https://arxiv.org/abs/2606.04104
[S47]: https://github.com/anthropics/rattle/blob/main/README.md
[S48]: https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md
[S49]: https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md
[S50]: https://learn.microsoft.com/en-us/azure/search/search-document-level-access-overview
[S51]: https://opentelemetry.io/docs/specs/semconv/registry/attributes/gen-ai/
[S52]: https://docs.aws.amazon.com/awscloudtrail/latest/userguide/cloudtrail-log-file-validation-intro.html
[S53]: https://kairose-master.github.io/agent-messaging-architecture/en/
[S54]: https://github.com/qybaihe/botark/blob/457d7588661cff0b09000e828fc9122b2bbe7cff/docs/peer-sync/README.md
[S55]: https://a2a-protocol.org/v1.0.0/specification/
[S56]: https://www.rfc-editor.org/rfc/rfc9420.html
[S57]: https://arxiv.org/abs/2602.20064
[S58]: https://arxiv.org/abs/2502.08966
[S59]: https://arxiv.org/abs/2504.11703
[S60]: https://arxiv.org/abs/2603.22868
[S61]: https://arxiv.org/abs/2509.14284
[S62]: https://arxiv.org/abs/2609.26076
[S63]: https://theory.stanford.edu/~nmishra/Papers/denialsLeakInformation.pdf
[S64]: https://www.cs.umd.edu/~mwh/papers/beliefpol.pdf
[S65]: https://research.chalmers.se/publication/528939/file/528939_Fulltext.pdf
[S66]: https://www.vldb.org/pvldb/vol8/p185-bailis.pdf
[S67]: https://arxiv.org/pdf/1503.09052
[S68]: https://www.sigops.org/s/conferences/sosp/2015/current/2015-Monterey/126-lee-online.pdf
[S69]: https://lamport.azurewebsites.net/pubs/yuanyu-model-checking.pdf
[S70]: https://www.sqlite.org/atomiccommit.html
[S71]: https://www.sqlite.org/lang_transaction.html
