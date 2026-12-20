"""Regenerate the illustrative wire schemas and unsigned, synthetic instance.

These are payloads BEFORE signing. No secrets and no real recipients.
Run from the repository root with Python 3.11+.
"""
import hashlib
import json
from pathlib import Path

def encode(v):
    return json.dumps(v, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()

def digest(v):
    return hashlib.sha256(v if isinstance(v, bytes) else encode(v)).hexdigest()

def save(path, obj):
    Path(path).write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

def obj(**fields):
    return dict(type="object", properties=fields, required=list(fields), additionalProperties=False)

def fixed(value):
    return {"const": value}

def array(item, minimum=0):
    return dict(type="array", items=item, minItems=minimum, uniqueItems=True)

def schema(name, spec):
    save(f"schemas/{name}.schema.json",
         {"$schema": "https://json-schema.org/draft/2020-12/schema", "title": name, **spec})

S = dict(type="string", minLength=1, maxLength=256)
N = dict(type="integer", minimum=0, maximum=9007199254740991)
H = dict(type="string", pattern="^[a-f0-9]{64}$", minLength=64, maxLength=64)
R = dict(type="string", pattern="^[a-f0-9]{32}$", minLength=32, maxLength=32)
A = array(S, 1)
principal = obj(tenant=S, sub=S, actor=S, holder=S, sid=S)
context = obj(epoch=N, policy=H, confidentiality=H, integrity=H)
destination = obj(provider=S, tenant=S, resource=S, readers=A, visibility=S, acl_version=S)
label = obj(owner=S, readers=A)
decl = obj(before=array(label, 1), after=array(label, 1), weakened=A, rule=S)
schema("effect", obj(v=fixed(1), auth=principal, ctx=context, executor=S, gate=S, tool=S,
    tool_version=S, account=S, operation=S, resource=S, purpose=S, args_sha256=H,
    payload=obj(mime=S, length=N, sha256=H), destination=destination, occurrence=S,
    artifact_root=H, release=decl, nonce=R, iat=N, nbf=N, exp=N, max_uses=fixed(1)))
schema("approval", obj(v=fixed(1), kind=fixed("DECLASSIFY"), iss=S, approver=S, kid=S,
    aud=S, represented=A, effect_hash=H, decision=fixed("ALLOW")))
schema("capability", obj(v=fixed(1), kind=fixed("INVOKE"), iss=S, aud=S, auth=principal,
    ctx=context, effect_hash=H, approvals=array(H), jti=R, exp=N, max_uses=fixed(1)))
schema("artifact", obj(v=fixed(1), id=S, op=S, parents=A, pc=H, confidentiality=H,
    integrity=H, origin=A, tenant=S, policy=H, content_ref=R, model_rev=S))
schema("event", obj(v=fixed(1), stream=S, seq=N, prev=H, event_id=R, parents=array(R),
    kind=S, stage={"enum":["DENIED","RESERVED","DISPATCHED","CONFIRMED","UNKNOWN","CANCELLED"]},
    policy=H, actor_ref=R, effect_tag=H, evidence_ref=R, emitter=S, bucket=N))
before = [{"owner": x, "readers": ["inside"]} for x in ("Finance","Legal")]
after = [{"owner": x["owner"], "readers":["inside","partner17"]} for x in before]
auth = dict(tenant="corp", sub="user4", actor="agent7", holder="key3", sid="sid8")
ctx = dict(epoch=8, policy=digest(b"synthetic-policy"), confidentiality=digest(before), integrity=digest(["web"]))
art = dict(v=1, id="sum9", op="MODEL_GEN", parents=["memo2","web7"], pc=digest(b"pc"),
           confidentiality=ctx["confidentiality"], integrity=ctx["integrity"], origin=["web","finance","legal"],
           tenant="corp", policy=ctx["policy"], content_ref="2"*32, model_rev="mock-1")
args = dict(text="REVIEW", target="partner17", cc=[], bcc=[], attachments=[])
eff = dict(v=1, auth=auth, ctx=ctx, executor="mailbox.test", gate="gate.test", tool="notify",
    tool_version="v1", account="ops", operation="send", resource="box:17", purpose="status",
    args_sha256=digest(args), payload=dict(mime="text/plain", length=6, sha256=digest(b"REVIEW")),
    destination=dict(provider="test", tenant="partner", resource="box:17", readers=["partner17"],
                     visibility="private", acl_version="34"), occurrence="one notification in slot 3",
    artifact_root=digest(art), release=dict(before=before, after=after, weakened=["Finance","Legal"],
    rule="status-v2"), nonce="a"*32, iat=100, nbf=100, exp=160, max_uses=1)
def approval(owner):
    return dict(v=1, kind="DECLASSIFY", iss="approval.test", approver="reviewer-"+owner, kid="key-"+owner,
                aud=eff["gate"], represented=[owner], effect_hash=digest(eff), decision="ALLOW")
approvals = list(map(approval, ["Finance", "Legal"]))
cap = dict(v=1, kind="INVOKE", iss="issuer.test", aud=eff["executor"], auth=auth, ctx=ctx,
           effect_hash=digest(eff), approvals=[digest(x) for x in approvals], jti="b"*32, exp=155, max_uses=1)
event = dict(v=1, stream="restricted-log", seq=1, prev="0"*64, event_id="c"*32, parents=[],
             kind="DECLASSIFY", stage="RESERVED", policy=ctx["policy"], actor_ref="d"*32,
             effect_tag="e"*64, evidence_ref="f"*32, emitter="gate.test", bucket=10)
save("examples/unsigned.json", dict(effect=eff, arguments=args, artifact=art, approvals=approvals,
                                    capability=cap, event=event))
