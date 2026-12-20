# Independent execution under a fixed disclosure policy

See §§13–14 of the paper and claims P01–P07. All workloads are synthetic. An analysis result gives no authority to call a service.

## Safe independent choice

Fix a valid prior disclosure history H. Each concrete view belongs to exactly one site and specifies the full observable output, including metadata. A legal subset satisfies decodability, at most one view per task, and all observer bounds after H. Legality is downward closed in this finite model. A **minimal forbidden set** is illegal while each of its proper subsets is legal.

Every union of independently chosen legal local subsets is legal if and only if each minimal forbidden set lies within one site.

- A crossing minimal set is a witness. Its projection on each site is a proper subset, so every site can choose its projection legally even though the union is illegal.
- Any illegal union contains a minimal forbidden set. If it belongs to one site, that site's local decision was illegal, contradicting the premise.

The statement needs arbitrary independent choices over the full allowed local subsets and a fixed common history. A protocol that restricts choices further, observes live feedback or transfers rights defines a different problem. The test applies to the union of **all** local decisions across the offline interval. It must not be restarted at every request.

The required-answer conflicts of §10 are necessary diagnostics. Actual encodings may have more conflicts. Use [minimal_edges](../src/partition.py) on the full concrete columns. Its singletons include either missing task information or too much information. A same-task conflict also prevents concurrently choosing two encodings of one business operation.

## How to inspect an allocation

Run from the repository root with the pinned example profile.

```python
from src.joint import Profile
from src.partition import minimal_edges, crossing, static_allocation

p = Profile.load("examples/joint-profile.json")
placement = {"east-slot": "site-A", "west-slot": "site-B", "copy-slot": "site-B"}
edges = minimal_edges(p, (), tuple(placement))
print(crossing(edges, placement))
print(static_allocation(p, (), placement))
```

The fixed assignment withholds east and keeps both western views. It scores 24 across seven equally weighted nonempty requests. A centralized optimizer can score 33 by varying its choices. The objective uses one admissible view per task. Keeping two views within one site does not permit using both if their union is unsafe. The allocator enumerates subsets and is intended for small inputs.

### Trusted provisioning and cutover

1. Enumerate stable readers and relevant coalitions. Freeze a common profile, placement, roster epoch and public workload assumptions. Check all relevant constraints and preserve protected side information.
2. In the fixture, the host creates a blank database per tenant and installs the same plan through `provision_site` **before any worker gets a handle**. That function refuses a nonempty ledger. In a deployed design the rollout must prevent unprovisioned hosts, stale writers and concurrent overlapping assignments. The fixture cannot perform a live cutover.
3. The original shared mode uses no site table. In offline mode the site table limits the authenticated tenant, profile, epoch and exact allowed views. A missing or compromised file is outside the trusted-host model. A changed epoch blocks new offline reservations. Admission checks the ticket against the same scope and the signed local sink.
4. After connectivity returns, freeze writers before combining histories. Carry forward every potentially observed function, including timeouts. Recompute eligibility under the new reader model. The offline fixture provides no automatic reconciliation, revocation broadcast or secure migration. Delayed revocation needs its own risk policy. The posterior bound alone never grants fresh authority.

## Protocol exploration

[The state model](../src/protocol_model.py) contains one east and one west request, each issued at most once, one possible epoch transition and saturating effect counts. A worker can crash before sending, crash after a lost reply, recover, retry or abandon an unknown result. Every graph contains cycles. The checker uses exact Python value equality and breadth-first exploration until no unseen state remains. Self-transitions without state change are omitted. It checks five distinct properties, including charge coverage, duplicate suppression and freshness.

```mermaid
stateDiagram-v2
    [*] --> Ready: Reserve
    Ready --> Acknowledged: Apply and reply
    Ready --> Unknown: Apply and lose reply
    Ready --> DownReady: Crash
    DownReady --> Ready: Recover
    Unknown --> DownUnknown: Crash
    DownUnknown --> Unknown: Recover
    Unknown --> Acknowledged: Read durable receipt
    Unknown --> Closed: Abandon and keep charge
    Ready --> Closed: Reject stale grant
    Unknown --> Closed: Reject stale grant
```

The model exposes failures as transition traces. This reproduces one witness.

```python
from src.protocol_model import explore, replay, violations

mode = "refund_unknown"
trace = explore(mode)["shortest_witness"]["joint_disclosure"]
print(trace)
assert violations(replay(mode, trace))["joint_disclosure"]
```

| Mode | Invariant at risk | Witness summary |
|---|---|---|
| shared | None in this graph | East and west can each run on separate traces |
| preallocated | None in this graph | East is withheld during the offline interval |
| independent | Joint disclosure | Both sites reserve and apply |
| refund_unknown | Charge coverage and joint disclosure | First receipt is lost, recorded exposure is erased and the second job applies |
| skip_epoch | Freshness | A stale grant applies after a roster change |
| no_dedup | Single execution | A lost receipt triggers a second effect |

The receipt lookup is an abstract cooperating destination. The local gate in the implementation denies a spent nonce. An ambiguous remote effect still requires destination-specific reconciliation. No progress or fairness property has been proved.

## Reproduction and raw records

- `python3 scripts/partition_experiment.py` emits [the schedule, census and six state graphs](../examples/partition-results.json). Null witnesses mean the graph was exhausted without the corresponding violation.
- `python3 scripts/process_experiment.py` emits [worker outcomes](../examples/process-results.json). These tests use separate Python processes and local SQLite files, with abrupt child exits before or after a commit. The fixed clock and temporary signing keys isolate local admission. The race tests reserve functions without sending messages.
- `python3 scripts/check.py` reruns both, checks values against the manuscript and executes the unit suite, including [partition tests](../tests/test_partition.py).

The state graphs and process experiments are complementary evidence. No refinement relation between the transition model and arbitrary Python implementations is claimed. The exact 164,220 layouts use binary tables on eight equiprobable rows and two nonempty unlabeled sites. They do not estimate deployment risk.
