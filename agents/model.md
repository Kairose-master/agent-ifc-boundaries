# Release Planning under Joint Observation

Use this note with §§9–12 of the Korean manuscript and claims J01–J08. It specifies a finite research model. Treat example utilities as public inputs for a synthetic batch. No CLI output conveys execution authority.

## What the designer supplies

- A nonempty finite set of possible worlds indexed by **row position**. Columns must share exactly the same row order. The planner never takes the realized row index.
- A protected attribute `secret` and positive integer prior weights `mass`. The normalized weights define one shared prior. One profile has one secret. A second protected fact needs its own policy check before a common reservation.
- Each rule gives a set of stable principals who may pool observations, a side-information column and a positive rational threshold `num/den`. Include entities such as shared indexes, receipt readers and cloud processors. A principal appearing in a rule does not imply every relevant coalition was included.
- Each task has a public value, recipients, a required answer column and alternative view columns. Each column represents the **entire** deterministic view of this task visible to any listed reader. Invisible tasks have a fixed empty view for outsiders. Reader-dependent metadata, partial views, cancellation, timing and different error codes need an expanded model.
- The catalog is trusted and authorized separately. A model cannot author the history, select its own profile or supply the observed world. Any high-dependent job selection, including retries, can invalidate the guarantee.

## Decision procedure

1. Reject a profile if side information alone violates a rule. For a candidate plan, create a tuple for each world from the side information, reserved views and new views observed by each coalition. One member who sees the view is enough. Partition worlds by equal tuples.
2. In **each** nonempty cell and for **each** possible secret, check `den × mass(cell ∩ secret) ≤ num × mass(cell)`. This is the maximum posterior guessing probability per cell. It does not bound all attributes, the sender's intent or arbitrary priors.
3. A view can serve a task only when equal view entries imply equal required answers. A release is useful in this model if a deterministic decoder exists. The host must separately supply a usable decoder, preserve provenance and validate the final semantics.
4. Find the maximum public utility over at most one view per task, with skipping allowed. Tasks are sorted by ID. Equal scores are resolved by lexicographic order of the remaining view IDs. Exact search is exponential in the number of tasks.
5. For internal diagnostics, compute minimal sets whose **required answers** alone violate a rule. Finer views cannot repair these conflicts. In a violating coarse cell the posterior for one secret value is a weighted average of the finer posteriors. At least one still exceeds the bound. Empty conflict lists do not certify the actual views.

The safe planning problem is distinct from a byte-level approval. A joint decision is necessary alongside the individual owner and invocation checks. The bound is conditional on the actual observation being a postprocessing of the modeled view with randomness conditionally independent of the secret.

## Trace through the sample

The [four-world profile](../examples/joint-profile.json) orders the worlds as 00, 01, 10, 11. A bit identifies a shipping window. The protected fact is whether both windows are equal.

| View | Decodes the requested answer | Individually safe at 1/2 | Interpretation |
|---|---|---|---|
| east-erased | No | Yes | The constant does not distinguish slots |
| east-slot | Yes | Yes | Each answer leaves one same and one different row |
| east-extra | Yes | No | Each answer names a unique row |
| west-slot, copy-slot considered together | Yes, for both west tasks | Jointly safe | They report the same column to the modeled coalition |
| east-slot, west-slot considered together | Yes, for both tasks | Jointly unsafe | Their tuple names a unique row |

Run `python3 scripts/plan.py` to reproduce [the private diagnostic report](../examples/joint-plan.json). With `--prior-view east-slot` the remaining west tasks each form a singleton conflict. The script accepts only small trusted fixtures for offline analysis. Use no real secrets. Do not send the output, especially conflict sets, to requesters.

## State machine and failure contract

| Operation | Trusted precondition | Persistent result |
|---|---|---|
| Provision | One protected file shared across the knowledge domain | Profile digest, revision zero, roster epoch |
| Reserve | Expected revision and epoch, authenticated requester and preselected batch | Entire chosen view IDs, per-task opaque nonce and full requester binding |
| Realize | Trusted stable row, lineage and fixed destination | Joint artifact digest in the effect signed separately for invocation and release |
| Admit | Same profile, requester, roster epoch, slot, exact rendered bytes, live authority, fresh nonce | One local spent row and protected audit evidence in the same transaction |
| Fail after reserve | Any ambiguous outcome | Historical capacity remains consumed, even without a local admission |
| Rotate | Strictly increasing roster epoch, unchanged profile | Invalidate old pending tickets while retaining all historical views |

The two database transactions serve different purposes. Reservation linearizes knowledge commitments across tasks. Admission binds a particular signed effect to one reservation. Further reservations do not invalidate older nonconflicting tickets. Rotation does. The implemented adapter covers one fixed mailbox and slot. The ledger stores **private** IDs and requester metadata in SQLite and assumes a trusted database administrator. It is neither a replicated log nor a public transparency service. Plan failures are not comprehensive signed audit events in this prototype.

A new room member who can read backscroll needs a replay of historical **functions** under a new access model. A changed profile is rejected here. A production migration must conservatively transfer all exposure, fence stale writers, and guard against rollback. Concurrent domains cannot independently spend the same policy budget without coordination. No silent reset on policy change, new session, exposure deletion, delivery timeout or user revocation. See [independent site placement](partitions.md) for the separate pre-service allocation experiment and its stronger assumptions.

## Files to verify

- [Model and ledger](../src/joint.py), [gate](../src/gate.py), [profile schema](../schemas/joint-profile.schema.json)
- [Reproduction](../scripts/joint_experiment.py), [results](../examples/joint-results.json), [tests](../tests/test_joint.py)
- [Rattle sketch](../rattle/src/lib.rt) and [verification limits](../rattle/README.md)

The 192 misses concern a separate census over three binary inputs and three distinct output functions. Two checks agree on every decision. For a third check, the difference of the two output-count cubes alternates sign across every neighboring cell if all pair margins agree. With four worlds per secret an actual mismatch forces magnitude one throughout. Two orientations, two bijections on four elements and six column orders give 192. This argument says nothing about the frequency of these tables in real traffic.
