//! Decoding of AML-001 conformance vectors into kernel requests.

use crate::json::Json;
use crate::{Approval, Obs, Request, World, WorldModel};
use std::collections::BTreeMap;

fn strings(j: Option<&Json>) -> Vec<String> {
    j.and_then(|x| x.as_arr()).map(|a| a.iter().map(|e| e.js_to_string()).collect()).unwrap_or_default()
}

fn truthy(j: Option<&Json>) -> bool {
    j.map(|x| x.truthy()).unwrap_or(false)
}

fn obs(j: &Json) -> Obs {
    // Node uses obs.sender ?? '' ; non-string values are stringified by template interpolation.
    let field = |k: &str| j.get(k).and_then(|x| if matches!(x, Json::Null) { None } else { Some(x.js_to_string()) });
    Obs {
        sender: field("sender"),
        payload_key: field("payloadKey"),
        payload: field("payload"),
        room: field("room"),
        time_slot: field("timeSlot"),
    }
}

pub fn world_model(j: Option<&Json>) -> Option<WorldModel> {
    let j = match j { Some(Json::Obj(_)) => j.unwrap(), _ => return None };
    let worlds = j.get("worlds").and_then(|w| w.as_arr()).map(|ws| {
        ws.iter().map(|w| World {
            id: w.get("id").map(|x| x.js_to_string()).unwrap_or_default(),
            secret: w.get("secret").map(|x| x.js_to_string()).unwrap_or("undefined".into()),
            weight: w.get("weight").and_then(|x| x.as_f64()).unwrap_or(1.0),
            history_obs: w.get("historyObs").and_then(|h| h.as_arr()).map(|h| h.iter().map(obs).collect()).unwrap_or_default(),
            current_obs: w.get("currentObs").filter(|c| c.truthy()).map(obs),
        }).collect()
    }).unwrap_or_default();
    Some(WorldModel {
        policy_threshold: j.get("policyThreshold").and_then(|x| x.as_f64()).unwrap_or(0.5),
        worlds,
    })
}

pub fn approval(a: &Json) -> Approval {
    Approval {
        owner: a.get("owner").filter(|x| x.truthy()).map(|x| x.js_to_string()),
        sender: a.get("sender").map(|x| x.js_to_string()),
        recipients: a.get("recipients").filter(|x| x.truthy()).map(|x| strings(Some(x))),
        expires_at_ms: a.get("expiresAtMs").and_then(|x| x.as_f64()),
        bound_payload_digest: a.get("boundPayloadDigest").map(|x| x.js_to_string()),
        revoked: truthy(a.get("revoked")),
        spent: truthy(a.get("spent")),
        tampered: truthy(a.get("tampered")),
    }
}

/// Build a Request from a conformance vector's input object and the document clock.
pub fn request_from_input(input: &Json, now_ms: f64) -> Request {
    let mut clear = BTreeMap::new();
    if let Some(Json::Obj(kv)) = input.get("recipientClearances") {
        for (k, v) in kv { clear.insert(k.clone(), strings(Some(v))); }
    }
    let cand = input.get("candidate");
    Request {
        actor: input.get("actor").map(|x| x.js_to_string()).unwrap_or_default(),
        recipients: strings(input.get("recipients")),
        input_labels: strings(input.get("inputLabels")),
        writer_label: input.get("writerLabel").and_then(|x| x.as_str()).unwrap_or("PUBLIC").to_string(),
        recipient_clearances: clear,
        required_owners: strings(input.get("requiredOwners")),
        approvals: input.get("approvals").and_then(|a| a.as_arr()).map(|a| a.iter().map(approval).collect()).unwrap_or_default(),
        declassified: truthy(input.get("declassified")),
        current_epoch: input.get("currentEpoch").cloned(),
        presented_epoch: input.get("presentedEpoch").cloned(),
        revoked_principals: strings(input.get("revokedPrincipals")),
        world_model: world_model(input.get("worldModel")),
        candidate_ok: cand.and_then(|c| c.get("ok")).map(|x| x.truthy()).unwrap_or(true),
        candidate_timed_out: cand.and_then(|c| c.get("timedOut")).map(|x| x.truthy()).unwrap_or(false),
        payload: cand.and_then(|c| c.get("payload")).map(|x| x.js_to_string()).unwrap_or_default(),
        now_ms,
    }
}
