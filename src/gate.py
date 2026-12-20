"""Offline model of a single trusted executor. No live tools or credentials.

The only sink is one local, authenticated test mailbox with fixed ACLs.
Inputs State, Effect, Auth and policy/key maps are supplied by the trusted host,
never deserialized from model output. SQL stores commitments, not payloads.
"""
from __future__ import annotations

import base64
import hashlib
import hmac
import json
import secrets
import sqlite3
from contextlib import closing
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Callable

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

Label = frozenset[str]  # owners blocking this particular, already-resolved observer
MAX_TTL = 120           # local example policy, seconds


class Denied(Exception):
    pass


def require(ok: bool):
    if not ok:
        raise Denied("effect denied")


def enc(x) -> bytes:
    # Local subset only. ASCII field names, string values, small integral counters.
    # This is not a general implementation of RFC 8785.
    return json.dumps(x, ensure_ascii=True, sort_keys=True, allow_nan=False,
                      separators=(",", ":")).encode("ascii")


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def model_gen(pc: Label, *inputs: Label) -> Label:
    if any(type(x) is not frozenset for x in (pc, *inputs)):
        raise Denied("unlabeled")
    return pc.union(*inputs)


def eligible(high: bool, approved: bool, control_ok: bool, cap_ok: bool, current: bool):
    return control_ok and cap_ok and current and (not high or approved)


@dataclass(frozen=True)
class Auth:
    tenant: str
    sub: str
    actor: str
    holder: str  # verified transport key thumbprint, not a self-asserted identity
    sid: str


@dataclass(frozen=True)
class Effect:
    body: bytes
    destination: str       # resolved immutable mailbox ID, not alias
    account: str
    tool: str
    tool_version: str
    purpose: str
    occurrence: str        # frozen, user-authorized single notification slot
    artifact: str          # immutable, trusted reference to derivation DAG
    label: Label           # includes metadata and control dependencies
    control_ok: bool       # independently trusted route and action choice


@dataclass(frozen=True)
class State:
    epoch: int
    policy: int
    acl: int
    taint: Label
    active: bool = True


@dataclass(frozen=True)
class Scope:
    nonce: str
    issued: int
    expiry: int


@dataclass(frozen=True)
class Seal:
    kind: str
    kid: str
    principal: str
    signature: bytes


def manifest(a: Auth, e: Effect, s: State, scope: Scope) -> dict:
    return dict(v=1, aud="test-mailbox", auth=asdict(a),
                epoch=s.epoch, policy=s.policy, acl=s.acl,
                session_taint=sorted(s.taint), scope=asdict(scope),
                tool=e.tool, tool_version=e.tool_version, account=e.account,
                purpose=e.purpose, occurrence=e.occurrence, artifact=e.artifact,
                from_blockers=sorted(model_gen(s.taint, e.label)),
                to_blockers=[], destination=e.destination,
                mime="text/plain;charset=utf-8", length=len(e.body),
                payload_sha256=sha(e.body), max_uses=1)


def signing_bytes(kind, kid, principal, doc):
    return enc(["ifc-local-v1", kind, kid, principal, doc])


def seal(sk: Ed25519PrivateKey, kind: str, kid: str, principal: str, doc: dict):
    return Seal(kind, kid, principal, sk.sign(signing_bytes(kind, kid, principal, doc)))


def verifies(s: Seal, kind, doc, keys):
    pk = keys.get((kind, s.kid, s.principal))
    if not pk or s.kind != kind:
        return False
    try:
        pk.verify(s.signature, signing_bytes(kind, s.kid, s.principal, doc))
        return True
    except (InvalidSignature, ValueError):
        return False


def state_wire(st: State):
    return enc({**asdict(st), "taint": sorted(st.taint)})


def state_read(raw):
    v = json.loads(raw)
    return State(**{**v, "taint": frozenset(v["taint"])})


def initialize(path, a, s):
    with closing(sqlite3.connect(path)) as db, db:
        db.executescript("""
        CREATE TABLE live (auth BLOB PRIMARY KEY, state BLOB NOT NULL);
        CREATE TABLE spent (tenant TEXT, nonce TEXT, PRIMARY KEY(tenant, nonce));
        CREATE TABLE audit (seq INTEGER PRIMARY KEY, event BLOB, head TEXT);
        CREATE TABLE evidence (ref TEXT PRIMARY KEY, iv BLOB, ciphertext BLOB);
        """)
        db.execute("INSERT INTO live VALUES (?,?)", (enc(asdict(a)), state_wire(s)))


def advance(path, a, s):
    """Trusted state writer. Every change must advance the non-reusable epoch."""
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        who = enc(asdict(a))
        prev = state_read(db.execute("SELECT state FROM live WHERE auth=?", (who,)).fetchone()[0])
        require(s.epoch > prev.epoch and s.taint >= prev.taint)
        db.execute("UPDATE live SET state=? WHERE auth=?", (state_wire(s), who))


@dataclass(frozen=True)
class Monitor:
    db: Path
    keys: dict[tuple[str, str, str], Ed25519PublicKey]
    acts_for: dict[str, Label]
    audit_key: bytes
    vault_key: bytes
    clock: Callable[[], int]
    # Installed by the host, never a request option. A provisioned joint
    # database rejects legacy monitors even if the caller holds valid seals.
    binding: object | None = None

    def redeem(self, a: Auth, e: Effect, scope: Scope, cap: Seal, approvals: tuple[Seal, ...]):
        # PRE: a is from authenticated transport. e is immutable and host-resolved.
        # The sole protected effect is a local admission row. No network is modeled.
        with closing(sqlite3.connect(self.db, timeout=10)) as db, db:
            db.execute("BEGIN IMMEDIATE")
            row = db.execute("SELECT state FROM live WHERE auth=?", (enc(asdict(a)),)).fetchone()
            require(row is not None)
            state = state_read(row[0])
            joint = db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='domain'").fetchone()
            require(bool(joint) == (self.binding is not None))
            if self.binding is not None:
                self.binding.check(db, a, e, scope)
            doc = manifest(a, e, state, scope)
            need = set(doc["from_blockers"])
            require(e.destination == "mailbox:partner-17" and e.account == "ops"
                    and e.tool == "notify" and e.tool_version == "v1"
                    and e.purpose == "status" and e.occurrence == "slot-3")
            require(len(scope.nonce) == 32 and all(c in "0123456789abcdef" for c in scope.nonce))
            cap_ok = cap.principal == "issuer" and verifies(cap, "INVOKE", doc, self.keys)
            owners = set()
            for item in approvals:
                require(verifies(item, "DECLASSIFY", doc, self.keys))
                owners.update(self.acts_for.get(item.principal, frozenset()))
            now = self.clock()
            current = (state.active and 0 < scope.expiry - scope.issued <= MAX_TTL
                       and scope.issued <= now < scope.expiry)
            require(eligible(bool(need), need <= owners, e.control_ok, cap_ok, current))
            try:
                db.execute("INSERT INTO spent VALUES (?,?)", (a.tenant, scope.nonce))
            except sqlite3.IntegrityError:
                raise Denied("effect denied") from None
            # Seal raw evidence under an independent key. Tables share the database
            # for crash atomicity in this example only. No operational ACL isolation.
            ref, iv = secrets.token_hex(16), secrets.token_bytes(12)
            kind = "DECLASSIFY" if need else "FLOW"
            data = enc(dict(manifest=doc, body=base64.b64encode(e.body).decode(),
                            seals=[{**asdict(x), "signature": x.signature.hex()}
                                   for x in (cap, *approvals)]))
            tag = hmac.digest(self.audit_key, b"ifc-audit-v1/" + ref.encode() + data, "sha256").hex()
            prev = db.execute("SELECT seq, head FROM audit ORDER BY seq DESC LIMIT 1").fetchone()
            seq, parent = (prev[0] + 1, prev[1]) if prev else (1, "0" * 64)
            event = enc(dict(v=1, seq=seq, prev=parent, ref=ref, tag=tag, kind=kind, stage="ADMITTED"))
            ciphertext = AESGCM(self.vault_key).encrypt(iv, data, event)
            head = sha(b"ifc-chain-v1/" + event)
            db.execute("INSERT INTO evidence VALUES (?,?,?)", (ref, iv, ciphertext))
            db.execute("INSERT INTO audit VALUES (?,?,?)", (seq, event, head))
            require(now <= self.clock() < scope.expiry)
        return seq, head  # Pin off-host in a real deployment, outside adversary control.


def check_chain(rows, pinned):
    """Verify an exact checkpoint snapshot against an independently stored head."""
    n, last = 0, "0" * 64
    for i, raw, head in rows:
        event = json.loads(raw)
        require(i == event["seq"] == n + 1 and event["prev"] == last)
        require(head == sha(b"ifc-chain-v1/" + raw))
        n, last = i, head
    require((n, last) == pinned)
