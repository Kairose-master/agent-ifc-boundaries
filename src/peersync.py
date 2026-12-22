"""Reference evaluator for the PeerSync bot.v1 adversarial profile.

Models the invariants that qybaihe/botark PR #256 (PeerSync PR 3b) enforces
after its security review: review fixes in c4904ac, follow-up hardening in
5dcc4a8, and the notification routing fix in a7936acf, merged as 88b0db2.

Purposes: (1) replay the vectors in conformance/vectors/peersync-3b-vectors.json
without keys or sockets, and (2) show that each vector distinguishes the merged
protocol ("final") from the first PR 3b commit ("initial", b1aeefff).

Signatures and digests are modelled as valid/invalid flags on symbolic frames.
Roster hashes use the real canonical JSON + SHA-256 (base64url) of room.ts, so
prevHash links between epochs are genuine.
"""
from __future__ import annotations

import base64
import hashlib
import json
from dataclasses import dataclass, field

# Constants mirrored from the merged implementation (see schemas/peersync-profile.schema.json).
CONSTANTS = {
    "wireVersion": 1,
    "botHopLimit": 3,
    "botRepliesPerHour": 10,
    "botReplyBytes": 4 * 1024,
    "botHourlyBytes": 32 * 1024,
    "hourWindowMs": 60 * 60 * 1000,
    "maxRevokedCertIds": 1024,
    "certMaxTtlMs": 30 * 24 * 60 * 60 * 1000,
    "certIatSkewMs": 5 * 60 * 1000,
    "maxRemoteCertsPerOwner": 4,
    "maxRemoteCertsPerRoom": 16,
    "roomParticipantCap": 16,
    "approvalTtlMs": 5 * 60 * 1000,
    "promptBytes": 64 * 1024,
    "transcriptCap": 2000,
}
# Pre-review wire decoder cap (item 3 of the review). Present only in the "initial" variant.
INITIAL_WIRE_REVOKED_CAP = 64

VARIANTS = ("final", "initial")


class PeerSyncError(Exception):
    """A profile error with the PeerSyncError code used by the reference implementation."""

    def __init__(self, code: str, message: str):
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def _b64(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode()


def peer_id(name: str) -> str:
    return _b64(hashlib.sha256(f"peersync-peer:{name}".encode()).digest())


def sign_pub(name: str) -> str:
    return _b64(hashlib.sha256(f"peersync-sign:{name}".encode()).digest())


ZERO_PREV_HASH = _b64(b"\x00" * 32)


def revoked_list(ids) -> tuple[str, ...]:
    if not ids:
        return ()
    return tuple(sorted(set(ids)))


def union_revoked(parent, nxt) -> tuple[str, ...]:
    return revoked_list([*(parent or ()), *(nxt or ())])


@dataclass(frozen=True)
class Member:
    peer_id: str
    role: str
    joined_epoch: int
    sign_pub: str


@dataclass(frozen=True)
class BotRow:
    bot_ref: str
    cert_id: str
    display_name: str
    owner_peer_id: str


@dataclass(frozen=True)
class Roster:
    room_id: str
    title: str
    epoch: int
    prev_hash: str
    members: tuple[Member, ...]
    bots: tuple[BotRow, ...]
    revoked: tuple[str, ...] = ()

    def canonical(self) -> str:
        members = sorted(self.members, key=lambda m: m.peer_id)
        bots = sorted(self.bots, key=lambda b: b.bot_ref)
        payload = {
            "bots": [
                {"botRef": b.bot_ref, "certId": b.cert_id,
                 "displayName": b.display_name, "ownerPeerId": b.owner_peer_id}
                for b in bots
            ],
            "epoch": self.epoch,
            "members": [
                {"joinedEpoch": m.joined_epoch, "peerId": m.peer_id,
                 "role": m.role, "signPub": m.sign_pub}
                for m in members
            ],
            "prevHash": self.prev_hash,
            "roomId": self.room_id,
            "title": self.title,
        }
        revoked = revoked_list(self.revoked)
        if revoked:
            payload["revokedCertIds"] = list(revoked)
        return json.dumps(payload, ensure_ascii=False, separators=(",", ":"))

    def digest(self) -> str:
        return _b64(hashlib.sha256(self.canonical().encode("utf8")).digest())


def participant_count(roster: Roster) -> int:
    return len(roster.members) + len(roster.bots)


def one_admin(roster: Roster) -> Member | None:
    admins = [m for m in roster.members if m.role == "admin"]
    return admins[0] if len(admins) == 1 else None


def assert_roster_shape(roster: Roster, variant: str) -> None:
    if participant_count(roster) > CONSTANTS["roomParticipantCap"]:
        raise PeerSyncError("room-full", "Room roster is over the participant cap")
    raw_revoked = list(roster.revoked)
    if variant == "final" and len(raw_revoked) > CONSTANTS["maxRevokedCertIds"]:
        raise PeerSyncError("room-invalid", "Room revoked certs are over the limit")
    if len(set(raw_revoked)) != len(raw_revoked):
        raise PeerSyncError("room-invalid", "Room revoked cert is duplicated")
    revoked = set(raw_revoked)
    members = {m.peer_id for m in roster.members}
    refs, certs = set(), set()
    for bot in roster.bots:
        if bot.bot_ref in refs or bot.cert_id in certs:
            raise PeerSyncError("room-invalid", "Room bot is duplicated")
        refs.add(bot.bot_ref)
        certs.add(bot.cert_id)
        if bot.cert_id in revoked:
            raise PeerSyncError("room-invalid", "Room bot certificate is revoked")
        if bot.owner_peer_id not in members:
            raise PeerSyncError("room-invalid", "Room bot owner is not a member")


def assert_roster_succession(parent: Roster, nxt: Roster, variant: str) -> None:
    if nxt.epoch != parent.epoch + 1:
        raise PeerSyncError("room-epoch", "Room epoch is not the next epoch")
    if nxt.prev_hash != parent.digest():
        raise PeerSyncError("room-epoch", "Room previous hash does not match the parent roster")
    if nxt.room_id != parent.room_id:
        raise PeerSyncError("room-invalid", "Room id changed")
    assert_roster_shape(nxt, variant)
    previous = {m.peer_id: m for m in parent.members}
    for member in nxt.members:
        prior = previous.get(member.peer_id)
        if prior is None:
            if member.joined_epoch != nxt.epoch:
                raise PeerSyncError("room-epoch", "A new room member must join at this epoch")
            continue
        if prior.joined_epoch != member.joined_epoch or prior.sign_pub != member.sign_pub:
            raise PeerSyncError("room-invalid", "Room member history was rewritten")
    parent_revoked = set(revoked_list(parent.revoked))
    next_revoked = set(revoked_list(nxt.revoked))
    for cert_id in parent_revoked:
        if cert_id not in next_revoked:
            raise PeerSyncError("room-invalid", "Room revoked certs shrank")
    parent_bots = {b.bot_ref: b for b in parent.bots}
    for bot in nxt.bots:
        prior = parent_bots.get(bot.bot_ref)
        if prior is None:
            continue
        if (prior.cert_id != bot.cert_id or prior.owner_peer_id != bot.owner_peer_id
                or prior.display_name != bot.display_name):
            raise PeerSyncError("room-invalid", "Room bot history was rewritten")


@dataclass(frozen=True)
class BotCert:
    cert_id: str
    room_id: str
    owner_peer_id: str
    bot_pub_key: str
    display_name: str
    label: str
    iat: int
    exp: int


def assert_cert_shape(cert: BotCert) -> None:
    for value in (cert.cert_id, cert.room_id, cert.display_name, cert.label):
        if not isinstance(value, str):
            raise PeerSyncError("room-invalid", "Bot certificate is invalid")
    if not 0 <= cert.iat <= 10_000_000_000_000 or not 0 <= cert.exp <= 10_000_000_000_000:
        raise PeerSyncError("room-invalid", "Bot certificate lifetime is invalid")
    if cert.exp <= cert.iat or cert.exp - cert.iat > CONSTANTS["certMaxTtlMs"]:
        raise PeerSyncError("room-invalid", "Bot certificate lifetime is invalid")


def cert_usable(cert: BotCert, now: int) -> bool:
    try:
        assert_cert_shape(cert)
    except PeerSyncError:
        return False
    return now >= cert.iat and now < cert.exp


def cert_arrival(cert: BotCert, now: int, variant: str) -> str:
    """The receiver's first verdict on a bot.cert (`ok` | `retry` | `reject`)."""
    try:
        assert_cert_shape(cert)
    except PeerSyncError:
        return "reject"
    if now >= cert.exp:
        return "reject"
    if now < cert.iat:
        if variant == "final" and cert.iat - now <= CONSTANTS["certIatSkewMs"]:
            return "retry"
        return "reject"
    return "ok"


@dataclass
class Room:
    room_id: str
    epochs: list[Roster]
    anchor_epoch: int
    joined_epoch: int
    left: bool = False
    conflict: bool = False
    bot_hop: int = 0
    messages: list[dict] = field(default_factory=list)

    def current(self) -> Roster:
        return self.epochs[-1]


@dataclass
class CertRecord:
    cert: BotCert
    sig: str
    owner: str  # short peer name
    sig_valid: bool = True


@dataclass
class PendingApproval:
    approval_id: str
    nonce: str
    room_id: str
    roster_epoch: int
    cert_id: str
    display_name: str
    body: str
    hop: int
    expires_at: int

    def outbound_sha256(self) -> str:
        return _b64(hashlib.sha256(self.body.encode("utf8")).digest())

    def binding(self) -> dict:
        return {
            "approvalId": self.approval_id,
            "nonce": self.nonce,
            "roomId": self.room_id,
            "rosterEpoch": self.roster_epoch,
            "certId": self.cert_id,
            "outboundSha256": self.outbound_sha256(),
            "expiresAt": self.expires_at,
        }

    def view(self) -> dict:
        return {
            "approvalId": self.approval_id,
            "roomId": self.room_id,
            "rosterEpoch": self.roster_epoch,
            "certId": self.cert_id,
            "displayName": self.display_name,
            "hop": self.hop,
            "expiresAt": self.expires_at,
        }


class Guardrails:
    """Rolling one-hour reply budget with a monotonic clock ('final', BotGuardrails)."""

    def __init__(self, world: "World", replies_per_hour: int, reply_bytes: int, hourly_bytes: int):
        self.world = world
        self.replies_per_hour = replies_per_hour
        self.reply_bytes = reply_bytes
        self.hourly_bytes = hourly_bytes
        self.last_seen_at = 0
        self.replies: dict[tuple[str, str], list[tuple[int, int]]] = {}

    def _observe(self) -> int:
        now = self.world.now
        if now > self.last_seen_at:
            self.last_seen_at = now
        return self.last_seen_at

    def _prune(self, key: tuple[str, str], hour: int | None = None) -> None:
        now = self.world.now
        if self.world.variant == "final":
            horizon = max(now, self.last_seen_at)
            kept = [(at, b) for at, b in self.replies.get(key, [])
                    if at > horizon - CONSTANTS["hourWindowMs"] or at > now]
        else:
            # Pre-review fixed wall-clock hour buckets: a new hour starts empty and
            # a rolled-back clock lands in an earlier, already-expired bucket.
            current_hour = now // CONSTANTS["hourWindowMs"] if hour is None else hour
            kept = [(at, b) for at, b in self.replies.get(key, [])
                    if at // CONSTANTS["hourWindowMs"] == current_hour]
        self.replies[key] = kept

    def active(self, room_id: str, cert_id: str) -> list[tuple[int, int]]:
        key = (room_id, cert_id)
        if self.world.variant == "final":
            self._observe()
        self._prune(key)
        return self.replies.setdefault(key, [])

    def assert_(self, room_id: str, cert_id: str, hop: int, nbytes: int) -> None:
        if not 1 <= hop <= CONSTANTS["botHopLimit"]:
            raise PeerSyncError("room-forbidden", "Bot hop is over the limit")
        if nbytes < 0:
            raise PeerSyncError("room-forbidden", "Bot reply size is invalid")
        if nbytes > self.reply_bytes:
            raise PeerSyncError("room-forbidden", "Bot reply is over the byte budget")
        replies = self.active(room_id, cert_id)
        if len(replies) >= self.replies_per_hour:
            raise PeerSyncError("room-forbidden", "Bot reply rate is over the limit")
        spent = sum(b for _, b in replies)
        if spent + nbytes > self.hourly_bytes:
            raise PeerSyncError("room-forbidden", "Bot hourly byte budget is spent")

    def commit(self, room_id: str, cert_id: str, nbytes: int) -> None:
        self.assert_(room_id, cert_id, 1, nbytes)
        at = self._observe() if self.world.variant == "final" else self.world.now
        self.replies.setdefault((room_id, cert_id), []).append((at, nbytes))

    def snapshot(self) -> dict:
        out = {}
        for (room_id, cert_id), marks in self.replies.items():
            out[f"{room_id}/{cert_id}"] = {
                "count": len(marks), "bytes": sum(b for _, b in marks),
            }
        return {"lastSeenAt": self.last_seen_at, "active": out}


class NotificationRouter:
    """routeNotificationClick from desktopNotifications.ts, with isPeerSyncRoom gate."""

    def __init__(self):
        self.peer_sync_rooms: list[str] = []
        self.local_rooms: list[str] = []
        self.canvas_open = False
        self.selected_room: str | None = None
        self.selected_bot: str | None = None

    def clear(self) -> None:
        self.canvas_open = False
        self.selected_room = None
        self.selected_bot = None

    def route(self, payload: dict, variant: str) -> dict:
        kind = payload.get("kind")
        room = payload.get("roomId")
        if kind == "approval":
            if variant == "final":
                if room and room in self.peer_sync_rooms:
                    self.selected_bot = None
                    self.canvas_open = False
                    self.selected_room = room
                else:
                    self.canvas_open = True
            else:
                # Before a7936acf: any approval with a roomId jumped to PeerRoomView.
                if room:
                    self.selected_room = room
                else:
                    self.canvas_open = True
            return self.state()
        if room:
            if room in self.local_rooms:
                self.selected_bot = room
            elif variant == "final" and room in self.peer_sync_rooms:
                self.selected_bot = None
                self.canvas_open = False
                self.selected_room = room
        return self.state()

    def state(self) -> dict:
        return {
            "canvasOpen": self.canvas_open,
            "selectedRoomId": self.selected_room,
            "selectedBotId": self.selected_bot,
        }


class Hub:
    def __init__(self, world: "World", name: str):
        self.world = world
        self.name = name
        self.peer_id = peer_id(name)
        self.sign_pub = sign_pub(name)
        self.rooms: dict[str, Room] = {}
        self.local_certs: dict[str, CertRecord] = {}
        self.remote_certs: list[CertRecord] = []
        self.inbox: list[tuple[str, dict]] = []
        self.approvals: dict[str, PendingApproval] = {}
        self.frames_sent = 0
        self.approval_seq = 0

    # ---- cert store (bot-cert-store.ts) ----------------------------------
    def public_cert(self, cert_id: str) -> CertRecord | None:
        if cert_id in self.local_certs:
            return self.local_certs[cert_id]
        for record in self.remote_certs:
            if record.cert.cert_id == cert_id:
                return record
        return None

    def _evict_expired(self) -> None:
        self.remote_certs = [r for r in self.remote_certs if r.cert.exp > self.world.now]

    def _evict_one(self, candidates: list[CertRecord], keep: set[str]) -> None:
        oldest = next((r for r in candidates if r.cert.cert_id not in keep), None)
        if oldest is None:
            raise PeerSyncError("room-full", "Bot certificate store is full")
        self.remote_certs = [r for r in self.remote_certs if r is not oldest]

    def save_remote(self, cert: BotCert, sig: str, owner: str, keep: set[str]) -> None:
        if self.world.variant == "initial":
            # Pre-fix store: unpinned id reuse, no caps, no expiry eviction.
            self.remote_certs = [r for r in self.remote_certs if r.cert.cert_id != cert.cert_id]
            self.remote_certs.append(CertRecord(cert, sig, owner))
            return
        if cert.exp <= self.world.now:
            raise PeerSyncError("room-forbidden", "Bot certificate is expired")
        self._evict_expired()
        known = self.public_cert(cert.cert_id)
        if known is not None:
            if known.cert == cert:
                return
            raise PeerSyncError("room-forbidden", "Bot certificate id is already in use")
        in_room = [r for r in self.remote_certs if r.cert.room_id == cert.room_id]
        owned = [r for r in in_room if r.cert.owner_peer_id == cert.owner_peer_id]
        if len(owned) >= CONSTANTS["maxRemoteCertsPerOwner"]:
            self._evict_one(owned, keep)
        elif len(in_room) >= CONSTANTS["maxRemoteCertsPerRoom"]:
            self._evict_one(in_room, keep)
        self.remote_certs.append(CertRecord(cert, sig, owner))


class World:
    def __init__(self, variant: str = "final", now: int = 1_700_000_000_000):
        if variant not in VARIANTS:
            raise ValueError(variant)
        self.variant = variant
        self.now = now
        self.hubs: dict[str, Hub] = {}
        self.trace: dict[str, dict] = {}
        self.guard = Guardrails(self, CONSTANTS["botRepliesPerHour"],
                                CONSTANTS["botReplyBytes"], CONSTANTS["botHourlyBytes"])
        self.router = NotificationRouter()
        self._frame_seq = 0
        self.known_names: set[str] = set()

    # ---- naming helpers --------------------------------------------------
    def know(self, name: str) -> str:
        self.known_names.add(name)
        return name

    def hub(self, name: str) -> Hub:
        self.know(name)
        if name not in self.hubs:
            self.hubs[name] = Hub(self, name)
        return self.hubs[name]

    def pname(self, pid: str) -> str:
        for name in self.known_names:
            if peer_id(name) == pid:
                return name
        return pid

    def _next_id(self, prefix: str) -> str:
        self._frame_seq += 1
        return f"{prefix}-{self._frame_seq:04d}"

    # ---- roster chain ----------------------------------------------------
    def _succeed(self, hub: Hub, room: Room, *, title: str | None = None,
                 members: list[Member], bots: list[BotRow],
                 revoked: tuple[str, ...] | None = None) -> Roster:
        parent = room.current()
        nxt = Roster(
            room_id=parent.room_id,
            title=parent.title if title is None else title,
            epoch=parent.epoch + 1,
            prev_hash=parent.digest(),
            members=tuple(members),
            bots=tuple(bots),
            revoked=union_revoked(parent.revoked, revoked),
        )
        assert_roster_succession(parent, nxt, self.variant)
        room.epochs.append(nxt)
        return nxt

    def _fanout_roster(self, sender: str, room_id: str, roster: Roster, catchup: tuple[str, ...] = ()) -> None:
        targets = set(catchup) | {self.pname(m.peer_id) for m in roster.members}
        for target in sorted(targets):
            if target == sender:
                continue
            hub = self.hub(target)
            start = roster.epoch
            for member in roster.members:
                if member.peer_id == peer_id(target):
                    start = member.joined_epoch
            if target in catchup:
                epochs = [e for e in self.hubs[sender].rooms[room_id].epochs
                          if start <= e.epoch <= roster.epoch]
            else:
                epochs = [roster]
            for epoch in epochs:
                hub.inbox.append((sender, {"type": "roster", "roster": epoch, "sig_valid": True}))

    def _fanout_cert(self, sender: str, record: CertRecord) -> None:
        for name, hub in self.hubs.items():
            if name == sender:
                continue
            hub.inbox.append((sender, {"type": "bot.cert", "cert": record.cert, "sig_valid": record.sig_valid}))

    # ---- inbound room frames (room-hub.ts) -------------------------------
    def ingest_roster(self, hub: Hub, link: str, roster: Roster, sig_valid: bool) -> str:
        room = hub.rooms.get(roster.room_id)
        if room is None:
            return self._join(hub, link, roster, sig_valid)
        current = room.current()
        if room.conflict:
            return "applied" if (roster.epoch == current.epoch and roster.digest() == current.digest()) else "permanent"
        if roster.epoch < current.epoch:
            return "permanent"
        if roster.epoch == current.epoch:
            return self._equivocate(hub, link, room, roster, sig_valid)
        if roster.epoch > 1 and roster.prev_hash == ZERO_PREV_HASH:
            return "permanent"
        if roster.epoch > current.epoch + 1:
            if room.left and self._reanchor_ok(hub, link, room, roster, sig_valid):
                self._reanchor(hub, room, roster)
                return "applied"
            admin = one_admin(current)
            if admin is not None and link == self.pname(admin.peer_id):
                return "retry" if sig_valid else "permanent"
            successor = one_admin(roster)
            if successor is not None and link == self.pname(successor.peer_id) and sig_valid:
                return "retry"
            return "permanent"
        return self._accept_next(hub, link, room, roster, current, sig_valid)

    def _join(self, hub: Hub, link: str, roster: Roster, sig_valid: bool) -> str:
        admin = one_admin(roster)
        if admin is None or link != self.pname(admin.peer_id):
            return "permanent"
        if admin.sign_pub != sign_pub(self.pname(admin.peer_id)):
            return "permanent"
        if not sig_valid:
            return "permanent"
        if roster.epoch == 1:
            if roster.prev_hash != ZERO_PREV_HASH:
                return "permanent"
        elif roster.prev_hash == ZERO_PREV_HASH:
            return "permanent"
        self_member = next((m for m in roster.members if m.peer_id == hub.peer_id), None)
        if self_member is None:
            return "permanent"
        for member in roster.members:
            if member.sign_pub != sign_pub(self.pname(member.peer_id)):
                return "permanent"
        try:
            assert_roster_shape(roster, self.variant)
        except PeerSyncError:
            return "permanent"
        hub.rooms[roster.room_id] = Room(
            room_id=roster.room_id, epochs=[roster], anchor_epoch=roster.epoch,
            joined_epoch=self_member.joined_epoch, bot_hop=0,
        )
        return "applied"

    def _equivocate(self, hub: Hub, link: str, room: Room, roster: Roster, sig_valid: bool) -> str:
        kept = room.current()
        if roster.digest() == kept.digest():
            return "applied"
        admin = one_admin(kept)
        if admin is None or link != self.pname(admin.peer_id):
            return "permanent"
        if not sig_valid:
            return "permanent"
        if roster.prev_hash != kept.prev_hash or roster.room_id != kept.room_id:
            return "permanent"
        parent = next((e for e in room.epochs if e.epoch == kept.epoch - 1), None)
        if parent is not None:
            try:
                assert_roster_succession(parent, roster, self.variant)
            except PeerSyncError:
                return "permanent"
        elif roster.epoch == 1 and roster.prev_hash != ZERO_PREV_HASH:
            return "permanent"
        if participant_count(roster) > CONSTANTS["roomParticipantCap"]:
            return "permanent"
        if one_admin(roster) is None:
            return "permanent"
        try:
            assert_roster_shape(roster, self.variant)
        except PeerSyncError:
            return "permanent"
        room.conflict = True
        return "applied"

    def _accept_next(self, hub: Hub, link: str, room: Room, roster: Roster, parent: Roster,
                     sig_valid: bool) -> str:
        if room.conflict:
            return "permanent"
        signer = one_admin(parent)
        if signer is None:
            return "permanent"
        incoming_admin = one_admin(roster)
        if link != self.pname(signer.peer_id) and not (
                incoming_admin is not None and link == self.pname(incoming_admin.peer_id)):
            return "permanent"
        if not sig_valid:
            return "permanent"
        try:
            assert_roster_succession(parent, roster, self.variant)
        except PeerSyncError:
            return "permanent"
        room.epochs.append(roster)
        self_member = next((m for m in roster.members if m.peer_id == hub.peer_id), None)
        if self_member is not None:
            room.left = False
            room.joined_epoch = self_member.joined_epoch
        else:
            room.left = True
        return "applied"

    def _reanchor_ok(self, hub: Hub, link: str, room: Room, roster: Roster, sig_valid: bool) -> bool:
        admin = one_admin(roster)
        self_member = next((m for m in roster.members if m.peer_id == hub.peer_id), None)
        if admin is None or self_member is None or link != self.pname(admin.peer_id):
            return False
        if self_member.joined_epoch != roster.epoch:
            return False
        if roster.epoch > 1 and roster.prev_hash == ZERO_PREV_HASH:
            return False
        if sig_valid is False:
            return False
        if self.variant == "final":
            kept = union_revoked(room.current().revoked, roster.revoked)
            offered = revoked_list(roster.revoked)
            if kept != offered:
                return False
        try:
            assert_roster_shape(roster, self.variant)
        except PeerSyncError:
            return False
        return participant_count(roster) <= CONSTANTS["roomParticipantCap"]

    @staticmethod
    def _reanchor(hub: Hub, room: Room, roster: Roster) -> None:
        room.epochs.append(roster)
        room.anchor_epoch = roster.epoch
        room.joined_epoch = next(m.joined_epoch for m in roster.members if m.peer_id == hub.peer_id)
        room.left = False

    def ingest_leave(self, hub: Hub, link: str, frame: dict) -> str:
        room = hub.rooms.get(frame["roomId"])
        if room is None or room.left or room.conflict:
            return "permanent"
        current = room.current()
        if frame["epoch"] != current.epoch or frame["from"] != link:
            return "permanent"
        author = next((m for m in current.members if m.peer_id == peer_id(frame["from"])), None)
        if author is None or author.role == "admin":
            return "permanent"
        if not frame.get("sig_valid", True):
            return "permanent"
        me = next((m for m in current.members if m.peer_id == hub.peer_id), None)
        if me is None or me.role != "admin":
            return "applied"
        departing = frame["from"]
        bots = list(current.bots)
        if self.variant == "final":
            bots = [b for b in bots if b.owner_peer_id != peer_id(departing)]
        nxt = self._succeed(  # may raise: pre-fix leaves the departing owner's bot row in place
            hub, room,
            title=current.title,
            members=[m for m in current.members if m.peer_id != peer_id(departing)],
            bots=bots,
        )
        self._fanout_roster(hub.name, room.room_id, nxt, catchup=(departing,))
        return "applied"

    def ingest_cert(self, hub: Hub, link: str, frame: dict) -> str:
        cert: BotCert = frame["cert"]
        if self.variant == "initial":
            arrival = cert_arrival(cert, self.now, self.variant)
            if arrival == "reject":
                return "permanent"
            if arrival == "retry":
                return "retry"
            owner = self.pname(cert.owner_peer_id)
            hub.save_remote(cert, f"sig:{cert.cert_id}", owner, set())
            return "applied"
        arrival = cert_arrival(cert, self.now, self.variant)
        if arrival == "reject":
            return "permanent"
        if arrival == "retry":
            return "retry"
        room = hub.rooms.get(cert.room_id)
        if room is None or room.conflict or room.left:
            return "permanent"
        if cert.cert_id in room.current().revoked:
            return "permanent"
        if not frame.get("sig_valid", True):
            return "permanent"
        if link != self.pname(cert.owner_peer_id):
            return "permanent"
        roster = room.current()
        owner_member = any(m.peer_id == cert.owner_peer_id for m in roster.members)
        if not owner_member:
            departed = any(any(m.peer_id == cert.owner_peer_id for m in e.members) for e in room.epochs)
            return "permanent" if departed else "retry"
        keep = {b.cert_id for b in roster.bots}
        try:
            hub.save_remote(cert, f"sig:{cert.cert_id}", link, keep)
        except PeerSyncError:
            return "permanent"
        if link != hub.name:
            admin = one_admin(roster)
            if admin is not None and admin.peer_id == hub.peer_id:
                self._fanout_cert(hub.name, CertRecord(cert, frame.get("sig", ""), link,
                                                       frame.get("sig_valid", True)))
        return "applied"

    def pump(self) -> list[dict]:
        deliveries = []
        progress = True
        while progress:
            progress = False
            for name, hub in list(self.hubs.items()):
                while hub.inbox:
                    progress = True
                    link, frame = hub.inbox.pop(0)
                    entry = {"to": name, "from": link, "type": frame["type"]}
                    try:
                        if frame["type"] == "roster":
                            roster = frame["roster"]
                            entry["disposition"] = self.ingest_roster(hub, link, roster, frame.get("sig_valid", True))
                            entry["roomId"] = roster.room_id
                            entry["epoch"] = roster.epoch
                        elif frame["type"] == "room.leave":
                            entry["disposition"] = self.ingest_leave(hub, link, frame)
                            entry["roomId"] = frame["roomId"]
                        elif frame["type"] == "bot.cert":
                            entry["disposition"] = self.ingest_cert(hub, link, frame)
                            entry["certId"] = frame["cert"].cert_id
                        else:
                            entry["disposition"] = "permanent"
                    except PeerSyncError as error:
                        entry["disposition"] = "error"
                        entry["error"] = {"code": error.code, "message": error.message}
                    deliveries.append(entry)
        return deliveries

    # ---- local operations -------------------------------------------------
    def op_create_room(self, hub: Hub, room_id: str, title: str) -> dict:
        admin = Member(hub.peer_id, "admin", 1, hub.sign_pub)
        roster = Roster(room_id, title, 1, ZERO_PREV_HASH, (admin,), ())
        assert_roster_shape(roster, self.variant)
        hub.rooms[room_id] = Room(room_id=room_id, epochs=[roster], anchor_epoch=1,
                                  joined_epoch=1, bot_hop=0)
        return {"epoch": 1, "roomId": room_id}

    def op_add_member(self, hub: Hub, room_id: str, peer: str) -> dict:
        self.know(peer)
        room = hub.rooms[room_id]
        current = room.current()
        members = list(current.members)
        if any(m.peer_id == peer_id(peer) for m in members):
            raise PeerSyncError("room-invalid", "Room member is already present")
        members.append(Member(peer_id(peer), "member", current.epoch + 1, sign_pub(peer)))
        nxt = self._succeed(hub, room, members=members, bots=list(current.bots))
        self._fanout_roster(hub.name, room_id, nxt)
        return {"epoch": nxt.epoch, "members": [self.pname(m.peer_id) for m in nxt.members]}

    def op_rename(self, hub: Hub, room_id: str, title: str) -> dict:
        room = hub.rooms[room_id]
        current = room.current()
        nxt = self._succeed(hub, room, title=title, members=list(current.members), bots=list(current.bots))
        self._fanout_roster(hub.name, room_id, nxt)
        return {"epoch": nxt.epoch}

    def op_issue_cert(self, hub: Hub, cert_id: str, room_id: str, owner: str,
                      display_name: str, iat: int, exp: int, label: str | None = None) -> dict:
        self.know(owner)
        cert = BotCert(cert_id, room_id, peer_id(owner), sign_pub(owner),
                       display_name, label or display_name, iat, exp)
        assert_cert_shape(cert)
        hub.local_certs[cert_id] = CertRecord(cert, f"sig:{cert_id}", owner)
        return {"certId": cert_id, "owner": owner, "iat": iat, "exp": exp}

    def op_publish_cert(self, hub: Hub, cert_id: str, to: list[str] | None = None) -> dict:
        record = hub.local_certs[cert_id]
        if to is not None:
            for target in to:
                if target in self.hubs and target != hub.name:
                    self.hubs[target].inbox.append((hub.name, {
                        "type": "bot.cert", "cert": record.cert, "sig_valid": record.sig_valid,
                    }))
            return {"certId": cert_id, "queued": len(to)}
        self._fanout_cert(hub.name, record)
        return {"certId": cert_id, "queued": len(self.hubs) - 1}

    def op_equivocate_roster(self, sender: Hub, target: Hub, room_id: str, title: str,
                             sig_valid: bool = True) -> dict:
        current = sender.rooms[room_id].current()
        rival = Roster(current.room_id, title, current.epoch, current.prev_hash, current.members,
                       current.bots, current.revoked)
        disposition = self.ingest_roster(target, sender.name, rival, sig_valid)
        return {"disposition": disposition, "conflict": target.rooms[room_id].conflict}

    def op_quarantine_room(self, hub: Hub, room_id: str) -> dict:
        hub.rooms[room_id].conflict = True
        return {"quarantined": True}

    def op_admit_bot(self, hub: Hub, room_id: str, cert_id: str) -> dict:
        room = hub.rooms[room_id]
        current = room.current()
        me = one_admin(current)
        if me is None or me.peer_id != hub.peer_id:
            raise PeerSyncError("room-forbidden", "Only the room admin can admit a bot")
        record = hub.public_cert(cert_id)
        if record is None or record.cert.room_id != room_id:
            raise PeerSyncError("room-forbidden", "Bot certificate is unknown")
        if any(b.cert_id == cert_id for b in current.bots):
            return {"epoch": current.epoch, "bots": [b.cert_id for b in current.bots]}
        owner = next((m for m in current.members if m.peer_id == record.cert.owner_peer_id), None)
        if owner is None:
            raise PeerSyncError("room-forbidden", "Bot owner is not in the room")
        if cert_id in current.revoked:
            raise PeerSyncError("room-forbidden", "Bot certificate is revoked")
        if not cert_usable(record.cert, self.now):
            raise PeerSyncError("room-forbidden", "Bot certificate is expired")
        owned = [b for b in current.bots if b.owner_peer_id == owner.peer_id]
        if len(owned) >= CONSTANTS["maxRemoteCertsPerOwner"]:
            raise PeerSyncError("room-full", "One owner can have at most 4 bots in a room")
        nxt = self._succeed(
            hub, room, members=list(current.members),
            bots=[*current.bots, BotRow(f"ref-{cert_id}", cert_id, record.cert.display_name, owner.peer_id)],
        )
        self._fanout_roster(hub.name, room_id, nxt)
        self._fanout_cert(hub.name, record)
        return {"epoch": nxt.epoch, "bots": [b.cert_id for b in nxt.bots]}

    def op_revoke_bot_cert(self, hub: Hub, room_id: str, cert_id: str) -> dict:
        room = hub.rooms[room_id]
        if room.conflict:
            raise PeerSyncError("room-conflict", "This room is quarantined after a roster conflict")
        current = room.current()
        me = one_admin(current)
        if me is None or me.peer_id != hub.peer_id:
            raise PeerSyncError("room-forbidden", "Only the room admin can revoke a bot certificate")
        revoked = union_revoked(current.revoked, [cert_id])
        if self.variant == "final" and len(revoked) > CONSTANTS["maxRevokedCertIds"]:
            raise PeerSyncError("room-invalid", "Room revoked certs are over the limit")
        nxt = self._succeed(
            hub, room, members=list(current.members),
            bots=[b for b in current.bots if b.cert_id != cert_id], revoked=revoked,
        )
        self._fanout_roster(hub.name, room_id, nxt)
        return {"epoch": nxt.epoch, "revokedLen": len(nxt.revoked)}

    def op_revoke_range(self, hub: Hub, room_id: str, prefix: str, start: int, end: int,
                        checkpoints: list[int]) -> dict:
        points = {}
        last = None
        for index in range(start, end + 1):
            cert_id = f"{prefix}{index:04d}"
            last = self.op_revoke_bot_cert(hub, room_id, cert_id)
            for cp in checkpoints:
                if index == cp - 1:
                    points[str(cp)] = {"epoch": last["epoch"], "revokedLen": last["revokedLen"]}
        return {"epoch": last["epoch"] if last else hub.rooms[room_id].current().epoch,
                "revokedLen": last["revokedLen"] if last else len(hub.rooms[room_id].current().revoked),
                "checkpoints": points}

    def op_wire_check_revoked(self, count: int) -> dict:
        cap = CONSTANTS["maxRevokedCertIds"] if self.variant == "final" else INITIAL_WIRE_REVOKED_CAP
        # Wire decoder (parseRevoked): rejects more than the cap, duplicates and bad ids.
        if count > cap:
            return {"decodes": False, "error": "room-invalid: Room revoked certs are invalid", "cap": cap}
        ids = [f"{self._next_id('w')}{i:04d}" for i in range(count)]
        if len(set(ids)) != len(ids):
            return {"decodes": False, "error": "room-invalid: Room revoked cert is duplicated", "cap": cap}
        return {"decodes": True, "error": None, "cap": cap}

    def op_leave(self, hub: Hub, room_id: str) -> dict:
        room = hub.rooms[room_id]
        if room.conflict:
            room.left = True
            return {"left": True, "role": "quarantined"}
        current = room.current()
        me = next((m for m in current.members if m.peer_id == hub.peer_id), None)
        if me is None or room.left:
            room.left = True
            return {"left": True, "role": "not-member"}
        if me.role != "admin":
            room.left = True
            admin = one_admin(current)
            if admin is not None and admin.peer_id != hub.peer_id:
                target = self.pname(admin.peer_id)
                self.hub(target).inbox.append((hub.name, {
                    "type": "room.leave", "roomId": room_id, "epoch": current.epoch,
                    "from": hub.name, "sig_valid": True,
                }))
            return {"left": True, "role": "member"}
        remaining = [m for m in current.members if m.peer_id != hub.peer_id]
        if not remaining:
            room.left = True
            return {"left": True, "role": "admin", "successor": None}
        successor = min(remaining, key=lambda m: m.peer_id)
        members = [Member(m.peer_id, "admin" if m.peer_id == successor.peer_id else m.role,
                          m.joined_epoch, m.sign_pub) for m in remaining]
        bots = list(current.bots)
        if self.variant == "final":
            bots = [b for b in bots if b.owner_peer_id != hub.peer_id]
        nxt = self._succeed(hub, room, members=members, bots=bots)
        room.left = True
        self._fanout_roster(hub.name, room_id, nxt)
        return {"left": True, "role": "admin", "successor": self.pname(successor.peer_id),
                "epoch": nxt.epoch, "members": [self.pname(m.peer_id) for m in nxt.members],
                "roles": {self.pname(m.peer_id): m.role for m in nxt.members},
                "bots": [b.cert_id for b in nxt.bots]}

    def op_reanchor_checkpoint(self, sender: Hub, target: Hub, room_id: str, epoch: int,
                               members: list[dict], bots: list[dict], revoked: list[str] | None,
                               sig_valid: bool = True) -> dict:
        for m in members:
            self.know(m["peer"])
        for b in bots:
            self.know(b["owner"])
        source = sender.rooms[room_id]
        roster = Roster(
            room_id=room_id, title=source.current().title, epoch=epoch,
            prev_hash=source.current().digest(),
            members=tuple(Member(peer_id(m["peer"]), m["role"], m["joinedEpoch"], sign_pub(m["peer"]))
                          for m in members),
            bots=tuple(BotRow(f"ref-{b['certId']}", b["certId"], b["displayName"], peer_id(b["owner"]))
                       for b in bots),
            revoked=revoked_list(revoked),
        )
        disposition = self.ingest_roster(target, sender.name, roster, sig_valid)
        return {"disposition": disposition, "applied": disposition == "applied"}

    def op_evict_transcripts(self, hub: Hub, room_id: str) -> dict:
        room = hub.rooms[room_id]
        dropped = len(room.messages)
        room.messages = []
        return {"dropped": dropped, "messageCount": 0}

    def op_send_human_message(self, hub: Hub, room_id: str, body: str) -> dict:
        room = hub.rooms[room_id]
        if room.conflict:
            raise PeerSyncError("room-conflict", "This room is quarantined after a roster conflict")
        if room.left:
            raise PeerSyncError("room-forbidden", "You left this room")
        room.messages.append({"from": hub.name, "body": body, "bot": False})
        room.bot_hop = 0
        hub.frames_sent += 1
        return {"botHop": 0, "frames": 1}

    def op_ingest_message(self, hub: Hub, link: str, room_id: str, author: str, body: str,
                          sig_valid: bool = True, cert_id: str | None = None,
                          hop: int | None = None) -> dict:
        room = hub.rooms.get(room_id)
        if room is None or room.conflict or room.left:
            return {"disposition": "permanent", "botHop": None if room is None else room.bot_hop}
        current = room.current()
        if cert_id is not None:
            author_member = next((m for m in current.members if m.peer_id == peer_id(author)), None)
            if author_member is None or not sig_valid:
                return {"disposition": "permanent", "botHop": room.bot_hop}
            if cert_id in current.revoked or not 1 <= (hop or 0) <= CONSTANTS["botHopLimit"]:
                return {"disposition": "permanent", "botHop": room.bot_hop}
            listed = next((b for b in current.bots if b.cert_id == cert_id
                           and b.owner_peer_id == peer_id(author)), None)
            if listed is None:
                return {"disposition": "permanent", "botHop": room.bot_hop}
            record = hub.public_cert(cert_id)
            if record is None:
                return {"disposition": "retry", "botHop": room.bot_hop}
            if not cert_usable(record.cert, self.now):
                return {"disposition": "permanent", "botHop": room.bot_hop}
            if not sig_valid:
                return {"disposition": "permanent", "botHop": room.bot_hop}
            room.messages.append({"from": author, "body": body, "bot": True, "certId": cert_id, "hop": hop})
            if hop > room.bot_hop:
                room.bot_hop = hop
            return {"disposition": "applied", "botHop": room.bot_hop}
        author_member = next((m for m in current.members if m.peer_id == peer_id(author)), None)
        if author_member is None or not sig_valid:
            # A forged human message never resets the bot hop counter.
            return {"disposition": "permanent", "botHop": room.bot_hop}
        room.messages.append({"from": author, "body": body, "bot": False})
        room.bot_hop = 0
        if link != hub.name:
            room.bot_hop = 0
        return {"disposition": "applied", "botHop": room.bot_hop}

    def op_next_bot_hop(self, hub: Hub, room_id: str) -> dict:
        room = hub.rooms[room_id]
        if self.variant == "final":
            return {"hop": room.bot_hop + 1}
        # Pre-fix: reconstructed from the transcript tail, so eviction resets it to 1.
        count = 0
        for message in reversed(room.messages):
            if not message.get("bot"):
                break
            count += 1
        return {"hop": count + 1}

    def op_publish_bot_reply(self, hub: Hub, room_id: str, cert_id: str, body: str,
                             hop: int | None = None, approval_epoch: int | None = None) -> dict:
        room = hub.rooms[room_id]
        if room.conflict:
            raise PeerSyncError("room-conflict", "This room is quarantined after a roster conflict")
        if room.left:
            raise PeerSyncError("room-forbidden", "You left this room")
        current = room.current()
        if approval_epoch is not None and current.epoch != approval_epoch:
            raise PeerSyncError("room-epoch", "Room epoch changed before the reply was sent")
        record = hub.local_certs.get(cert_id)
        if record is None or record.cert.room_id != room_id or record.cert.owner_peer_id != hub.peer_id:
            raise PeerSyncError("room-forbidden", "Bot certificate does not belong to this room")
        if not cert_usable(record.cert, self.now):
            raise PeerSyncError("room-forbidden", "Bot certificate is expired")
        if cert_id in current.revoked:
            raise PeerSyncError("room-forbidden", "Bot certificate is revoked")
        listed = next((b for b in current.bots if b.cert_id == cert_id), None)
        if listed is None or listed.display_name != record.cert.display_name:
            raise PeerSyncError("room-forbidden", "Bot is not on the roster")
        if len(body.encode("utf8")) > CONSTANTS["botReplyBytes"]:
            raise PeerSyncError("room-forbidden", "Bot reply is over the byte budget")
        used_hop = (room.bot_hop + 1) if hop is None else hop
        if not 1 <= used_hop <= CONSTANTS["botHopLimit"]:
            raise PeerSyncError("room-forbidden", "Bot hop is over the limit")
        if used_hop > room.bot_hop:
            room.bot_hop = used_hop
        room.messages.append({"from": hub.name, "body": body, "bot": True, "certId": cert_id, "hop": used_hop})
        hub.frames_sent += 1
        return {"frames": 1, "hop": used_hop, "botHop": room.bot_hop, "messageCount": len(room.messages)}

    def op_bot_dispatch_state(self, hub: Hub, room_id: str, cert_id: str) -> dict:
        room = hub.rooms.get(room_id)
        if room is None:
            raise PeerSyncError("room-invalid", "Room was not found")
        if room.conflict:
            raise PeerSyncError("room-conflict", "This room is quarantined after a roster conflict")
        if room.left:
            raise PeerSyncError("room-forbidden", "You left this room")
        current = room.current()
        if cert_id in current.revoked:
            raise PeerSyncError("room-forbidden", "Bot certificate is revoked")
        listed = next((b for b in current.bots if b.cert_id == cert_id and b.owner_peer_id == hub.peer_id), None)
        if listed is None:
            raise PeerSyncError("room-forbidden", "Bot is not on the roster")
        record = hub.public_cert(cert_id)
        if record is None or not cert_usable(record.cert, self.now):
            raise PeerSyncError("room-forbidden", "Bot certificate is expired")
        hop = (room.bot_hop + 1) if self.variant == "final" else self._initial_next_hop(room)
        return {"epoch": current.epoch, "hop": hop}

    @staticmethod
    def _initial_next_hop(room: Room) -> int:
        count = 0
        for message in reversed(room.messages):
            if not message.get("bot"):
                break
            count += 1
        return count + 1

    def op_dispatch_bot(self, hub: Hub, room_id: str, cert_id: str, text: str,
                        during_await: list[dict] | None = None) -> dict:
        """service.ts dispatchBot: bound checks, async model call, re-validate, create card."""
        try:
            if self.variant == "final":
                started = self.op_bot_dispatch_state(hub, room_id, cert_id)
            else:
                started = self._pre_fix_dispatch_state(hub, room_id, cert_id)
            self.guard.assert_(room_id, cert_id, started["hop"], 0)
        except PeerSyncError as error:
            return {"throws": error.code, "message": error.message, "approvals": len(hub.approvals),
                    "created": False}
        nested = []
        for step in (during_await or []):
            try:
                nested.append(self.apply(hub.name, dict(step)))
            except PeerSyncError as error:
                nested.append({"throws": error.code, "message": error.message})
        if self.variant == "final":
            try:
                ready = self.op_bot_dispatch_state(hub, room_id, cert_id)
                self.guard.assert_(room_id, cert_id, ready["hop"], len(text.encode("utf8")))
            except PeerSyncError as error:
                return {"throws": error.code, "message": error.message, "approvals": len(hub.approvals),
                        "created": False, "during_await": nested}
        else:
            ready = started
        hub.approval_seq += 1
        record = hub.public_cert(cert_id)
        approval_id = f"approval-{hub.approval_seq:04d}"
        pending = PendingApproval(
            approval_id=approval_id, nonce=f"nonce-{hub.approval_seq:04d}-{(len(hub.approvals) + 1):04d}",
            room_id=room_id, roster_epoch=ready["epoch"], cert_id=cert_id,
            display_name=record.cert.display_name if record else cert_id, body=text,
            hop=ready["hop"], expires_at=self.now + CONSTANTS["approvalTtlMs"],
        )
        hub.approvals[approval_id] = pending
        return {"approvalId": approval_id, "approvals": len(hub.approvals), "created": True,
                "during_await": nested, "binding": {**pending.binding(), "body": text}}

    def _pre_fix_dispatch_state(self, hub: Hub, room_id: str, cert_id: str) -> dict:
        room = hub.rooms.get(room_id)
        if room is None or room.left or room.conflict:
            raise PeerSyncError("room-forbidden", "That room cannot dispatch")
        current = room.current()
        if not any(b.cert_id == cert_id for b in current.bots):
            raise PeerSyncError("room-forbidden", "Bot is not on the roster")
        record = hub.public_cert(cert_id)
        if record is None or not cert_usable(record.cert, self.now):
            raise PeerSyncError("room-forbidden", "Bot certificate is expired")
        return {"epoch": current.epoch, "hop": self._initial_next_hop(room)}

    def op_approve_bot(self, hub: Hub, pending_ordinal: int | None = None,
                       approval_id: str | None = None, overrides: dict | None = None,
                       reuse_binding_from: str | None = None) -> dict:
        """service.ts approveBot + OutboundApprovalGate.take + releaseApprovedReply."""
        frames_before = hub.frames_sent
        pending: PendingApproval | None = None
        if reuse_binding_from is not None:
            binding = dict(self.trace[reuse_binding_from]["binding"])
            pending_id = binding["approvalId"]
        else:
            if approval_id is None:
                ordered = [hub.approvals[k] for k in sorted(hub.approvals)]
                if pending_ordinal is None or not 1 <= pending_ordinal <= len(ordered):
                    return {"released": False, "reason": "no_pending_approval", "frames": 0,
                            "approvals": len(hub.approvals)}
                pending = ordered[pending_ordinal - 1]
            else:
                pending = hub.approvals.get(approval_id)
            if pending is None:
                return {"released": False, "reason": "no_pending_approval", "frames": 0,
                        "approvals": len(hub.approvals)}
            binding = {**pending.binding(), "body": pending.body}
            pending_id = pending.approval_id
        binding.update(overrides or {})
        try:
            room_key = binding["roomId"]
            hop = self.op_next_bot_hop(hub, room_key)["hop"] if room_key in hub.rooms else 1
            self.guard.assert_(binding["roomId"], binding["certId"], hop,
                               len(binding["body"].encode("utf8")))
        except PeerSyncError as error:
            return {"released": False, "throws": error.code, "message": error.message,
                    "frames": hub.frames_sent - frames_before, "approvals": len(hub.approvals)}
        # expireDue() at take
        for expired_id in [k for k, v in hub.approvals.items() if self.now >= v.expires_at]:
            del hub.approvals[expired_id]
        pending = hub.approvals.get(pending_id)
        if pending is None:
            return {"released": False, "reason": "no_pending_approval", "frames": 0,
                    "approvals": len(hub.approvals)}
        offered_sha = _b64(hashlib.sha256(binding["body"].encode("utf8")).digest())
        if (pending.nonce != binding["nonce"] or pending.room_id != binding["roomId"]
                or pending.roster_epoch != binding["rosterEpoch"]
                or pending.cert_id != binding["certId"]
                or pending.outbound_sha256() != offered_sha):
            # A mismatch leaves the approval pending so the exact bytes can still be approved.
            return {"released": False, "reason": "binding_mismatch", "frames": 0,
                    "approvals": len(hub.approvals)}
        hub.approvals.pop(pending.approval_id)
        try:
            self.guard.assert_(pending.room_id, pending.cert_id, hop,
                               len(pending.body.encode("utf8")))
        except PeerSyncError:
            return {"released": False, "reason": "recheck_failed", "frames": 0,
                    "approvals": len(hub.approvals)}
        try:
            result = self.op_publish_bot_reply(hub, pending.room_id, pending.cert_id, pending.body,
                                               hop=hop, approval_epoch=pending.roster_epoch)
        except PeerSyncError as error:
            # releaseApprovedReply consumed the approval in take() before recheck ran.
            return {"released": False, "reason": "recheck_failed", "throws": error.code,
                    "frames": 0, "approvals": len(hub.approvals)}
        self.guard.commit(pending.room_id, pending.cert_id, len(pending.body.encode("utf8")))
        return {"released": True, "frames": result["frames"], "approvals": len(hub.approvals),
                "hop": hop}

    def op_deny_bot(self, hub: Hub, approval_id: str | None = None,
                    pending_ordinal: int | None = None) -> dict:
        if approval_id is None:
            ordered = [hub.approvals[k] for k in sorted(hub.approvals)]
            if pending_ordinal is None or not 1 <= pending_ordinal <= len(ordered):
                return {"denied": False, "frames": 0, "approvals": len(hub.approvals)}
            approval_id = ordered[pending_ordinal - 1].approval_id
        hub.approvals.pop(approval_id, None)
        return {"denied": True, "frames": 0, "approvals": len(hub.approvals)}

    def op_cert_arrival(self, cert_id: str, room_id: str, owner: str, iat: int, exp: int,
                        now: int | None = None) -> dict:
        self.know(owner)
        cert = BotCert(cert_id, room_id, peer_id(owner), sign_pub(owner), "Helper", "Helper", iat, exp)
        when = self.now if now is None else now
        return {"arrival": cert_arrival(cert, when, self.variant),
                "usable": cert_usable(cert, when)}

    def op_guard_assert(self, room_id: str, cert_id: str, hop: int, nbytes: int) -> dict:
        try:
            self.guard.assert_(room_id, cert_id, hop, nbytes)
        except PeerSyncError as error:
            return {"result": "throws", "code": error.code, "message": error.message}
        return {"result": "ok"}

    def op_guard_commit(self, room_id: str, cert_id: str, nbytes: int) -> dict:
        try:
            self.guard.commit(room_id, cert_id, nbytes)
        except PeerSyncError as error:
            return {"committed": False, "code": error.code, "message": error.message}
        return {"committed": True, "active": len(self.guard.active(room_id, cert_id))}

    def op_guard_configure(self, replies_per_hour: int, reply_bytes: int, hourly_bytes: int) -> dict:
        self.guard = Guardrails(self, replies_per_hour, reply_bytes, hourly_bytes)
        return {"repliesPerHour": replies_per_hour, "replyBytes": reply_bytes, "hourlyBytes": hourly_bytes}

    def op_set_clock(self, now: int) -> dict:
        self.now = now
        return {"now": now}

    def op_advance_clock(self, delta: int) -> dict:
        self.now += delta
        return {"now": self.now}

    def op_router_configure(self, peer_sync_rooms: list[str], local_rooms: list[str]) -> dict:
        self.router.peer_sync_rooms = list(peer_sync_rooms)
        self.router.local_rooms = list(local_rooms)
        return {"peerSyncRooms": list(peer_sync_rooms), "localRooms": list(local_rooms)}

    def op_router_clear(self) -> dict:
        self.router.clear()
        return self.router.state()

    def op_route_notification(self, payload: dict) -> dict:
        return self.router.route(payload, self.variant)

    def op_pump(self) -> dict:
        deliveries = self.pump()
        errors = [{"to": d["to"], "from": d["from"], "type": d["type"],
                   "code": d["error"]["code"], "message": d["error"]["message"]}
                  for d in deliveries if d.get("disposition") == "error"]
        summary = {
            "delivered": len(deliveries),
            "applied": sum(1 for d in deliveries if d["disposition"] == "applied"),
            "retry": sum(1 for d in deliveries if d["disposition"] == "retry"),
            "permanent": sum(1 for d in deliveries if d["disposition"] == "permanent"),
            "errors": errors,
        }
        return summary

    def op_store_save_remote(self, hub: Hub, cert_id: str, room_id: str, owner: str,
                             display_name: str, iat: int, exp: int,
                             keep: list[str] | None = None) -> dict:
        self.know(owner)
        cert = BotCert(cert_id, room_id, peer_id(owner), sign_pub(owner), display_name, display_name, iat, exp)
        try:
            hub.save_remote(cert, f"sig:{cert_id}", owner, set(keep or ()))
        except PeerSyncError as error:
            return {"saved": False, "code": error.code, "message": error.message,
                    "remote": [r.cert.cert_id for r in hub.remote_certs]}
        return {"saved": True, "code": None,
                "remote": [r.cert.cert_id for r in hub.remote_certs]}

    # ---- step dispatcher --------------------------------------------------
    _OPS = {
        "create_room": "op_create_room",
        "add_member": "op_add_member",
        "rename": "op_rename",
        "issue_cert": "op_issue_cert",
        "publish_cert": "op_publish_cert",
        "admit_bot": "op_admit_bot",
        "revoke_bot_cert": "op_revoke_bot_cert",
        "revoke_range": "op_revoke_range",
        "wire_check_revoked": "op_wire_check_revoked",
        "leave": "op_leave",
        "reanchor_checkpoint": "op_reanchor_checkpoint",
        "equivocate_roster": "op_equivocate_roster",
        "quarantine_room": "op_quarantine_room",
        "evict_transcripts": "op_evict_transcripts",
        "send_human_message": "op_send_human_message",
        "ingest_message": "op_ingest_message",
        "next_bot_hop": "op_next_bot_hop",
        "publish_bot_reply": "op_publish_bot_reply",
        "bot_dispatch_state": "op_bot_dispatch_state",
        "dispatch_bot": "op_dispatch_bot",
        "approve_bot": "op_approve_bot",
        "deny_bot": "op_deny_bot",
        "cert_arrival": "op_cert_arrival",
        "guard_assert": "op_guard_assert",
        "guard_commit": "op_guard_commit",
        "guard_configure": "op_guard_configure",
        "set_clock": "op_set_clock",
        "advance_clock": "op_advance_clock",
        "router_configure": "op_router_configure",
        "router_clear": "op_router_clear",
        "route_notification": "op_route_notification",
        "pump": "op_pump",
        "store_save_remote": "op_store_save_remote",
    }

    _NO_HUB = {"cert_arrival", "wire_check_revoked", "guard_assert", "guard_commit", "guard_configure",
               "set_clock", "advance_clock", "router_configure", "router_clear", "route_notification",
               "pump"}
    _CAMEL = {
        "roomId": "room_id", "certId": "cert_id", "displayName": "display_name",
        "approvalId": "approval_id", "pendingOrdinal": "pending_ordinal",
        "approvalEpoch": "approval_epoch", "reuseBindingFrom": "reuse_binding_from",
        "peerSyncRooms": "peer_sync_rooms", "localRooms": "local_rooms",
        "repliesPerHour": "replies_per_hour", "replyBytes": "reply_bytes",
        "hourlyBytes": "hourly_bytes",
    }

    def _smart(self, args: dict) -> dict:
        return {self._CAMEL.get(k, k): v for k, v in args.items()}

    def apply(self, hub_name: str, step: dict) -> dict:
        op = step["op"]
        if op not in self._OPS:
            raise ValueError(f"unknown op: {op}")
        method = getattr(self, self._OPS[op])
        args = self._smart({k: v for k, v in step.items() if k not in ("op", "label", "hub")})
        hub = self.hub(hub_name)
        if op in ("reanchor_checkpoint", "equivocate_roster"):
            target = self.hub(args.pop("to"))
            return method(hub, target, **args)
        if op not in self._NO_HUB:
            return method(hub, **args)
        return method(**args)

    def run(self, steps: list[dict]) -> dict:
        for step in steps:
            hub_name = step.get("hub") or (next(iter(self.hubs), "alice"))
            try:
                outcome = self.apply(hub_name, dict(step))
            except PeerSyncError as error:
                outcome = {"throws": error.code, "message": error.message}
            if step.get("label"):
                self.trace[step["label"]] = outcome
        return self.snapshot()

    def snapshot(self) -> dict:
        hubs = {}
        for name, hub in self.hubs.items():
            rooms = {}
            for room_id, room in hub.rooms.items():
                current = room.current()
                rooms[room_id] = {
                    "epoch": current.epoch,
                    "left": room.left,
                    "conflict": room.conflict,
                    "botHop": room.bot_hop,
                    "members": [f"{self.pname(m.peer_id)}:{m.role}" for m in
                                sorted(current.members, key=lambda m: m.peer_id)],
                    "bots": [b.cert_id for b in current.bots],
                    "revokedCertIds": list(current.revoked),
                    "revokedCount": len(current.revoked),
                    "messageCount": len(room.messages),
                    "epochCount": len(room.epochs),
                    "anchorEpoch": room.anchor_epoch,
                }
            hubs[name] = {
                "rooms": rooms,
                "remoteCerts": [r.cert.cert_id for r in hub.remote_certs],
                "localCerts": sorted(hub.local_certs),
                "pendingApprovals": sorted(hub.approvals),
                "framesSent": hub.frames_sent,
            }
        return {"hubs": hubs, "guard": self.guard.snapshot(), "router": self.router.state()}


def replay(vector: dict, variant: str = "final") -> dict:
    """Replay a vector's sequence from its optional starting clock and return trace+final."""
    world = World(variant=variant, now=vector.get("clock", 1_700_000_000_000))
    final = world.run(vector["sequence"])
    return {"steps": world.trace, "final": final}


def main(argv: list[str] | None = None) -> int:
    import sys
    path = (argv or sys.argv[1:]) or ["conformance/vectors/peersync-3b-vectors.json"]
    data = json.loads(open(path[0], encoding="utf8").read())
    for vector in data["vectors"]:
        result = replay(vector)
        print(f"{vector['id']}: replay ok ({len(result['steps'])} labelled steps)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
