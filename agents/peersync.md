# PeerSync bot.v1 adversarial profile

Use this note with [the profile schema](../schemas/peersync-profile.schema.json), the [profile fixture](../examples/peersync-profile.json), the [nine vectors](../conformance/vectors/peersync-3b-vectors.json) and [tests/test_peersync.py](../tests/test_peersync.py). It describes the protocol guarantees that `qybaihe/botark` **PR #256** (PeerSync PR 3b) enforces for peer-room bots, after its security review. The vectors are **protocol conformance checks**, not a formal proof and not a measurement of model behaviour; §5.4 of the manuscript measures the separate `Shadow-B3+OwnerApproval` policy using PR 3b's owner-approval gate.

## Provenance

| Item | Value |
| :--- | :--- |
| Pull request | [qybaihe/botark#256](https://github.com/qybaihe/botark/pull/256) — *feat(peersync): PR 3b — BotCert, isolated Gemini bot dispatch, Decision Inbox & guardrails* |
| Merged | 2026-12-22T04:51:33Z as merge commit `88b0db2871d41932d9794a06a3ea324de1d3265f` |
| First PR 3b commit ("initial") | `b1aeefff82416c28b69a0c2c086e2b6c07556d11` |
| Review fixes ("final") | `c4904ac16f967f0a147a3a564f51e8d37b4df377` (8 review items) and `5dcc4a8417fc1e2b756be1dfeec3a3f5939f6590` (follow-up hardening) |
| Maintainer commit | `a7936acfe6dc311d99e92ac587ee28374465618f` — routes approval clicks only to real PeerSync rooms |
| Review comment (8 items) | [#issuecomment-7920867396](https://github.com/qybaihe/botark/pull/256#issuecomment-7920867396) |
| Author fix comment | [#issuecomment-7935245837](https://github.com/qybaihe/botark/pull/256#issuecomment-7935245837) |
| Re-review and merge comment | [#issuecomment-7937563382](https://github.com/qybaihe/botark/pull/256#issuecomment-7937563382) |

The merged implementation is the reference. This profile and its Python evaluator ([src/peersync.py](../src/peersync.py)) restate its bot-gate rules over synthetic peers so the vectors can be replayed offline, without keys or sockets. Signatures are modelled as valid/invalid flags on symbolic frames; roster hashes use the real canonical JSON and base64url SHA-256 of `room.ts`, so `prevHash` links are genuine.

## What the profile covers

1. **`BotCert`** (`bot-cert.ts`): an owner-signed Ed25519 certificate with domain tag `botark/peer-sync/bot-cert/v1\0`, RFC 8032 key checks, `exp > iat`, lifetime at most `certMaxTtlMs` (30 days), and forbidden fields (`botId`, `accountId`, `sessionId`, `hermesSessionKey`, `seed`) rejected so local identifiers never reach the wire.
2. **`RoomRoster`** (`room.ts`, `envelope.ts`): epoch chain with `prevHash`, exactly one admin, members + bots at most `roomParticipantCap` (16). `revokedCertIds` is monotonic, sorted, unique, capped at `MAX_REVOKED_CERT_IDS = 1024` **identically** on wire decode (`parseRevoked`) and in state (`assertRosterShape`, `revokeBotCert`), and omitted when empty so PR 3a roster hashes are unchanged. A revoked cert cannot be listed in `bots`; a bot row must name a current member.
3. **Bot-authored `room.msg`**: `certId` and `hop` are inside the canonical signed payload; inbound frames are checked against quarantine, revocation, roster membership, owner cert validity, bot signature and `BOT_HOP_LIMIT = 3`. Remote text never starts a run; dispatch is strictly local-owner initiated.
4. **`botHop`** (`room-hub.ts`, `room-store.ts`): a persisted monotonic field on the stored room. Transcript eviction (2,000 rows) does not reset it; only a validly signed human message resets it to 0. `nextBotHop = botHop + 1` is recomputed at approval time, so concurrent pending approvals share the limit of 3.
5. **Outbound owner approval** (`outbound-approval.ts`, `service.ts`): every generated reply becomes a local Decision Inbox card bound to the tuple `(approvalId, nonce, roomId, rosterEpoch, certId, sha256(exactOutboundBytes), expiresAt)`. `take()` is single-use and atomic; a mismatch leaves the card pending; `releaseApprovedReply` re-validates guardrails, quarantine, roster membership, revocation, expiry and epoch (`botDispatchState`) before signing. Refusal, denial, expiry, tamper, replay and epoch change emit **zero** remote status frames (no approval oracle). `dispatchBot` repeats the state check after `await runIsolatedDispatch` so a stale card is never created.
6. **`BotGuardrails`** (`bot-guardrails.ts`): per (room, cert) rolling one-hour window (10 replies, 4 KiB per reply, 32 KiB per hour) with a monotonic `lastSeenAt`; a fixed wall-clock bucket or a clock rollback cannot reopen the budget.
7. **`ingestCert` and the remote cert store** (`room-hub.ts`, `bot-cert-store.ts`): unknown, left and quarantined rooms return `PERMANENT`; a known room whose admitting roster has not delivered the owner returns `RETRY` without persisting (a departed owner is `PERMANENT`); the first certificate for a `certId` wins; at most 4 per owner and 16 per room; expired entries are evicted and rejected.
8. **Notification click routing** (`desktopNotifications.ts`): an `approval` click goes to `PeerRoomView` only when `isPeerSyncRoom(roomId)` is true; local collaboration-room Password Vault approvals also carry `kind: 'approval'` + `roomId` and must still open the local Decision Inbox (`openCanvas()`). Non-approval clicks select local rooms by id and open known PeerSync rooms.

## Threat model

| Adversary | Capability | Target |
| :--- | :--- | :--- |
| Compromised bot key | Holds a revoked bot signing key, or a paired admin tries to re-admit it via a checkpoint | Resurrection of `certId` (vector 01) |
| Departing owner | Owns an admitted bot, then leaves or hands off admin | Next roster that fails shape validation and stalls the room (02) |
| Revocation flood | Many distinct certificates retired over the room lifetime | Wire/state cap mismatch that bricks roster sync (03) |
| Malicious paired peer | Sends arbitrary `bot.cert` frames without being in the room | Unbounded persisted certs, id overwrite, disk churn (04) |
| Replying bot owner | Spams replies, or keeps a stale card across revocation/expiry/epoch change | Hop bypass, stale Decision Inbox card (05) |
| Clock manipulation | Boundary burst or clock rollback | Guardrail budget reopened (06) |
| Skewed issuer/receiver clocks | `iat` seconds in the future, or expired `exp` | Permanent drop of an honest cert; acceptance of an expired one (07) |
| Tampering UI / replay | Edits bytes, reuses a card, changes any bound field | Unapproved outbound frame or approval oracle (08) |
| Local notification confusion | Local credential approval shares `kind` + `roomId` with PeerSync | Wrong screen opened, credential prompt lost (09) |

## Invariants and vectors

Each vector in `conformance/vectors/peersync-3b-vectors.json` has `id`, `threat`, `precondition`, an executable `sequence`, `expected_verdict`, `expected` observations, `rationale` and `source_ref`. `source_ref` points to the review item, fix commit, file and line range, and the regression test in PR #256. The `regression` block stores what the same sequence produces under the **initial** PR 3b rules (`b1aeefff`); vector 08 holds in both variants because the outbound binding was already correct before review.

| # | Invariant (`profile.invariants[].id`) | Transition | Expected verdict | Pre-fix failure |
| :-- | :--- | :--- | :--- | :--- |
| 01 | `reanchor_keeps_locally_known_revocations` | `ingestRoster` → `reanchorOk` | `REANCHOR_REJECTED` | checkpoint applied; revoked `certId` back on the roster |
| 02 | `departing_owner_bots_removed` | `leave` / `ingestLeave` | `LEAVE_STRIPS_OWNER_BOTS` | `assertRosterShape` throws; `ingestLeave` never ACKs |
| 03 | `revoked_cert_cap_aligned` | `parseRevoked` / `assertRosterShape` / `revokeBotCert` | `CAP_ALIGNED` | 65th entry seals locally, fails decode on peers |
| 04 | `ingest_cert_fail_closed_and_bounded` | `ingestCert` / `saveRemote` | `INGEST_CERT_FAIL_CLOSED` | unsolicited certs persisted unbounded |
| 05 | `monotonic_bot_hop_and_post_await_revalidation` | `nextBotHop` / `botDispatchState` / `approveBot` | `HOP_PERSISTED_RECHECKED` | eviction resets hop; stale card after mid-run revocation |
| 06 | `rolling_hour_monotonic_guardrails` | `BotGuardrails.assert` / `commit` / `prune` | `BURST_BLOCKED` | 2× burst at hour boundary; rollback reopens budget |
| 07 | `exp_fail_closed_iat_retry` | `certArrival` / `certUsable` | `EXP_REJECT_IAT_RETRY` | 2 s-ahead `iat` rejected `PERMANENT` |
| 08 | `single_use_bound_outbound_approval` | `OutboundApprovalGate.take` / `releaseApprovedReply` | `NO_WIRE_FRAME` | holds in both variants (regression guard) |
| 09 | `approval_click_room_kind_routing` | `routeNotificationClick` | `ROUTED_BY_ROOM_KIND` | local vault approval routed to PeerRoomView |

### Reproduce

From the repository root:

```sh
python3 -m unittest tests.test_peersync -v
python3 -m src.peersync conformance/vectors/peersync-3b-vectors.json
```

The test validates the schema, the fixture, every vector's required fields, source references, and replays each `sequence` under both variants (`final` must match `expected`, `initial` must match `regression.outcome`). No network, keys or wall clock are used; vector time is pinned (`clock` = 2026 example epoch or 2026-01-01T10:59:59Z for vector 06).

## Out of scope

- **Cryptography.** Ed25519 verification, domain-separated signing, RFC 8032 key checks, Noise XX transport and key zeroization are implementation properties; the evaluator substitutes validity flags.
- **Isolated Gemini dispatch and taint.** `runIsolatedDispatch`, `ingestRemoteRoomText` framing, stateless calls and credential handling are PR 3b features but are not modelled by these vectors.
- **Storage format, debouncing and file permissions.** `0600` atomic writes and debounce delays (`FLUSH_MS = 50`) are not represented; the cert-store caps and eviction order are.
- **UI behaviour beyond routing.** Button pending states, locale parity and layout are not covered.
- **Formal proof and empirical frequency.** No Lean theorem or Rattle sketch is attached; the vectors describe protocol conformance on synthetic state, not incident rates. §5.4's shadow numbers are a separate experiment with its own data.
- **PR 3a/2b protocol.** Handshake, invite tokens, DM channels and the human-message roster chain are assumed to behave as merged; only the bot extension and its interaction with `leave`, `reanchor` and notifications are in scope.

## Files to verify

- [Profile schema](../schemas/peersync-profile.schema.json) · [profile fixture](../examples/peersync-profile.json) · [schema notes](../schemas/README.md)
- [Vectors](../conformance/vectors/peersync-3b-vectors.json) · [reference evaluator](../src/peersync.py) · [tests](../tests/test_peersync.py)
- Implementation: `qybaihe/botark@88b0db2` — `src/main/peersync/{bot-cert.ts, bot-cert-store.ts, bot-guardrails.ts, outbound-approval.ts, room-hub.ts, room.ts, room-store.ts, envelope.ts, service.ts, ipc.ts}`, `src/renderer/src/services/desktopNotifications.ts`
- Upstream regression tests: `src/main/peersync/bot.security.test.ts`, `src/renderer/src/services/desktopNotifications.test.ts`
