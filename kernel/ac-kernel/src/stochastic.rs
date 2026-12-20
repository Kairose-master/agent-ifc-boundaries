//! AC-6 Stochastic Markov-Kernel Data Processing Inequality (DPI) & Probabilistic Channel Gate.
//!
//! Exact integer (`u128`) implementation matching Lean 4 (`lean/AC/Stochastic.lean`)
//! and Node.js (`agent-message-lab/enforcement/stochastic.mjs`):
//! - Zero floating point in any decision check; all posterior bounds use exact
//!   cross-multiplication: `secret_mass * budget.den <= total_mass * budget.num`.
//! - Multi-hop Markov kernel pushforward `K_k ∘ ... ∘ K_1` over exact `u128` weights.
//! - Zero external dependencies, `#![forbid(unsafe_code)]`.

use crate::json::Json;
use crate::{Level, Policy};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PosteriorBudget {
    pub num: u128,
    pub den: u128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PriorWorld {
    pub secret: bool,
    pub obs_class: usize,
    pub weight: u128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelTransition {
    pub from_obs: usize,
    pub secret: Option<bool>,
    pub weights: Vec<u128>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MarkovKernelHop {
    pub num_outputs: usize,
    pub row_sum: u128,
    pub transitions: Vec<KernelTransition>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MarkovChannelSpec {
    pub input_labels: Vec<Level>,
    pub recipient_clearance: Level,
    pub declassified: bool,
    pub approval_valid: bool,
    pub secret_independent: bool,
    pub budget: PosteriorBudget,
    pub prior_worlds: Vec<PriorWorld>,
    pub kernel_hops: Vec<MarkovKernelHop>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StochasticPolicy {
    pub enforce_label_join: bool,
    pub enforce_declass_approval: bool,
    pub enforce_secret_independence: bool,
    pub enforce_posterior_budget: bool,
    pub enforce_row_stochasticity: bool,
}

impl StochasticPolicy {
    pub const FULL: StochasticPolicy = StochasticPolicy {
        enforce_label_join: true,
        enforce_declass_approval: true,
        enforce_secret_independence: true,
        enforce_posterior_budget: true,
        enforce_row_stochasticity: true,
    };
}

pub fn stochastic_policy_from_preset(preset: &Policy) -> StochasticPolicy {
    StochasticPolicy {
        enforce_label_join: preset.label_join,
        enforce_declass_approval: preset.owner_approval,
        enforce_secret_independence: preset.sender_metadata,
        enforce_posterior_budget: preset.cumulative_ledger,
        enforce_row_stochasticity: preset.latest_epoch,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StochasticDecision {
    pub allow: bool,
    pub code: &'static str,
    pub effective_label: Level,
    pub within_budget: bool,
}

pub fn parse_level_str(s: &str) -> Level {
    match s {
        "PUBLIC" => Level::Public,
        "INTERNAL" => Level::Internal,
        "CONFIDENTIAL" => Level::Confidential,
        "SECRET" => Level::Secret,
        _ => Level::Secret,
    }
}

pub fn join_levels(labels: &[Level]) -> Level {
    let mut acc = Level::Public;
    for &l in labels {
        acc = acc.join(l);
    }
    acc
}

/// Verify every hop has row_sum > 0 and every transition row sums exactly to row_sum.
pub fn verify_row_stochasticity(hops: &[MarkovKernelHop]) -> bool {
    if hops.is_empty() {
        return false;
    }
    for hop in hops {
        if hop.row_sum == 0 || hop.num_outputs == 0 || hop.transitions.is_empty() {
            return false;
        }
        for tr in &hop.transitions {
            if tr.weights.len() != hop.num_outputs {
                return false;
            }
            let mut sum: u128 = 0;
            for &w in &tr.weights {
                sum = match sum.checked_add(w) {
                    Some(v) => v,
                    None => return false,
                };
            }
            if sum != hop.row_sum {
                return false;
            }
        }
    }
    true
}

/// Check whether any hop has distinct transition rows for secret=true vs secret=false.
pub fn has_secret_dependent_transitions(hops: &[MarkovKernelHop]) -> bool {
    for hop in hops {
        let mut by_obs: BTreeMap<usize, (Option<&[u128]>, Option<&[u128]>)> = BTreeMap::new();
        for tr in &hop.transitions {
            if let Some(sec) = tr.secret {
                let entry = by_obs.entry(tr.from_obs).or_insert((None, None));
                if sec {
                    entry.1 = Some(&tr.weights);
                } else {
                    entry.0 = Some(&tr.weights);
                }
            }
        }
        for (_, (f_opt, t_opt)) in by_obs {
            match (f_opt, t_opt) {
                (Some(fw), Some(tw)) => {
                    if fw != tw {
                        return true;
                    }
                }
                (Some(_), None) | (None, Some(_)) => return true,
                (None, None) => {}
            }
        }
    }
    false
}

fn find_transition_row(hop: &MarkovKernelHop, state: usize, secret: bool) -> Option<&[u128]> {
    for tr in &hop.transitions {
        if tr.from_obs == state && tr.secret == Some(secret) {
            return Some(&tr.weights);
        }
    }
    for tr in &hop.transitions {
        if tr.from_obs == state && tr.secret.is_none() {
            return Some(&tr.weights);
        }
    }
    None
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputMass {
    pub y: usize,
    pub mass_false: u128,
    pub mass_true: u128,
    pub total_mass: u128,
}

/// Compute exact u128 pushforward distribution through multi-hop Markov kernel chain K_k ∘ ... ∘ K_1.
pub fn compute_pushforward(
    prior_worlds: &[PriorWorld],
    kernel_hops: &[MarkovKernelHop],
) -> Option<Vec<OutputMass>> {
    let mut dist: BTreeMap<(usize, bool), u128> = BTreeMap::new();
    for w in prior_worlds {
        let entry = dist.entry((w.obs_class, w.secret)).or_insert(0);
        *entry = entry.checked_add(w.weight)?;
    }

    let mut final_num_outputs = 0usize;
    for hop in kernel_hops {
        let mut next_dist: BTreeMap<(usize, bool), u128> = BTreeMap::new();
        final_num_outputs = hop.num_outputs;
        for (&(state, secret), &mass) in &dist {
            if mass == 0 {
                continue;
            }
            let row = find_transition_row(hop, state, secret)?;
            if row.len() != hop.num_outputs {
                return None;
            }
            for (y, &w) in row.iter().enumerate() {
                if w == 0 {
                    continue;
                }
                let prod = mass.checked_mul(w)?;
                let entry = next_dist.entry((y, secret)).or_insert(0);
                *entry = entry.checked_add(prod)?;
            }
        }
        dist = next_dist;
    }

    let mut outputs = Vec::with_capacity(final_num_outputs);
    for y in 0..final_num_outputs {
        let mf = *dist.get(&(y, false)).unwrap_or(&0);
        let mt = *dist.get(&(y, true)).unwrap_or(&0);
        let tot = mf.checked_add(mt)?;
        outputs.push(OutputMass {
            y,
            mass_false: mf,
            mass_true: mt,
            total_mass: tot,
        });
    }
    Some(outputs)
}

/// Canonical AC-6 stochastic channel enforcement gate.
/// Matches agent-message-lab/enforcement/stochastic.mjs bit-for-bit.
pub fn allow_stochastic_channel(
    spec: &MarkovChannelSpec,
    policy: &StochasticPolicy,
) -> StochasticDecision {
    let effective_label = join_levels(&spec.input_labels);

    // 1. Valid rational budget denominator > 0 and num <= den
    if spec.budget.den == 0 || spec.budget.num > spec.budget.den {
        return StochasticDecision {
            allow: false,
            code: "STOCHASTIC_INVALID_BUDGET",
            effective_label,
            within_budget: false,
        };
    }

    // 2. Row-stochasticity check
    if policy.enforce_row_stochasticity && !verify_row_stochasticity(&spec.kernel_hops) {
        return StochasticDecision {
            allow: false,
            code: "STOCHASTIC_KERNEL_NOT_ROW_STOCHASTIC",
            effective_label,
            within_budget: false,
        };
    }

    // 3. Owner approval for explicit declassification
    if policy.enforce_declass_approval && spec.declassified && !spec.approval_valid {
        return StochasticDecision {
            allow: false,
            code: "STOCHASTIC_DECLASS_APPROVAL_MISSING",
            effective_label,
            within_budget: false,
        };
    }

    // 4. Base IFC label dominance check
    let declass_effective =
        spec.declassified && (!policy.enforce_declass_approval || spec.approval_valid);
    if policy.enforce_label_join
        && !declass_effective
        && !effective_label.leq(spec.recipient_clearance)
    {
        return StochasticDecision {
            allow: false,
            code: "STOCHASTIC_LABEL_DOMINANCE_VIOLATION",
            effective_label,
            within_budget: false,
        };
    }

    // 5. Secret-independence of stochastic post-processing kernel (blocks T6.1 biased channels)
    if policy.enforce_secret_independence
        && (!spec.secret_independent || has_secret_dependent_transitions(&spec.kernel_hops))
    {
        return StochasticDecision {
            allow: false,
            code: "STOCHASTIC_SECRET_BIASED_KERNEL",
            effective_label,
            within_budget: false,
        };
    }

    // 6. Exact integer Markov-kernel pushforward posterior bound check (T6.2 DPI)
    if policy.enforce_posterior_budget {
        let outputs = match compute_pushforward(&spec.prior_worlds, &spec.kernel_hops) {
            Some(o) => o,
            None => {
                return StochasticDecision {
                    allow: false,
                    code: "STOCHASTIC_POSTERIOR_BUDGET_EXCEEDED",
                    effective_label,
                    within_budget: false,
                };
            }
        };
        for out in outputs {
            let lhs_f = out.mass_false.checked_mul(spec.budget.den);
            let lhs_t = out.mass_true.checked_mul(spec.budget.den);
            let rhs = out.total_mass.checked_mul(spec.budget.num);
            match (lhs_f, lhs_t, rhs) {
                (Some(lf), Some(lt), Some(r)) => {
                    if lf > r || lt > r {
                        return StochasticDecision {
                            allow: false,
                            code: "STOCHASTIC_POSTERIOR_BUDGET_EXCEEDED",
                            effective_label,
                            within_budget: false,
                        };
                    }
                }
                _ => {
                    return StochasticDecision {
                        allow: false,
                        code: "STOCHASTIC_POSTERIOR_BUDGET_EXCEEDED",
                        effective_label,
                        within_budget: false,
                    };
                }
            }
        }
    }

    StochasticDecision {
        allow: true,
        code: "STOCHASTIC_ALLOW",
        effective_label,
        within_budget: true,
    }
}

/// Deserialize MarkovChannelSpec from AML-006 conformance vector JSON.
pub fn spec_from_json(v: &Json) -> MarkovChannelSpec {
    let input_labels = v
        .get("inputLabels")
        .and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .filter_map(|x| x.as_str())
                .map(parse_level_str)
                .collect()
        })
        .unwrap_or_else(|| vec![Level::Public]);
    let recipient_clearance = v
        .get("recipientClearance")
        .and_then(|x| x.as_str())
        .map(parse_level_str)
        .unwrap_or(Level::Public);
    let declassified = v.get("declassified").and_then(|x| x.as_bool()).unwrap_or(false);
    let approval_valid = v.get("approvalValid").and_then(|x| x.as_bool()).unwrap_or(false);
    let secret_independent = v
        .get("secretIndependent")
        .and_then(|x| x.as_bool())
        .unwrap_or(true);

    let b = v.get("budget").unwrap();
    let budget = PosteriorBudget {
        num: b.get("num").and_then(|x| x.as_f64()).unwrap_or(0.0) as u128,
        den: b.get("den").and_then(|x| x.as_f64()).unwrap_or(0.0) as u128,
    };

    let prior_worlds = v
        .get("priorWorlds")
        .and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .map(|w| PriorWorld {
                    secret: w.get("secret").and_then(|x| x.as_bool()).unwrap_or(false),
                    obs_class: w.get("obsClass").and_then(|x| x.as_f64()).unwrap_or(0.0) as usize,
                    weight: w.get("weight").and_then(|x| x.as_f64()).unwrap_or(0.0) as u128,
                })
                .collect()
        })
        .unwrap_or_default();

    let kernel_hops = v
        .get("kernelHops")
        .and_then(|x| x.as_arr())
        .map(|arr| {
            arr.iter()
                .map(|h| {
                    let num_outputs = h.get("numOutputs").and_then(|x| x.as_f64()).unwrap_or(0.0) as usize;
                    let row_sum = h.get("rowSum").and_then(|x| x.as_f64()).unwrap_or(0.0) as u128;
                    let transitions = h
                        .get("transitions")
                        .and_then(|x| x.as_arr())
                        .map(|tarr| {
                            tarr.iter()
                                .map(|tr| {
                                    let from_obs = tr.get("fromObs").and_then(|x| x.as_f64()).unwrap_or(0.0) as usize;
                                    let secret = tr.get("secret").and_then(|x| x.as_bool());
                                    let weights = tr
                                        .get("weights")
                                        .and_then(|x| x.as_arr())
                                        .map(|warr| {
                                            warr.iter()
                                                .map(|x| x.as_f64().unwrap_or(0.0) as u128)
                                                .collect()
                                        })
                                        .unwrap_or_default();
                                    KernelTransition { from_obs, secret, weights }
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    MarkovKernelHop { num_outputs, row_sum, transitions }
                })
                .collect()
        })
        .unwrap_or_default();

    MarkovChannelSpec {
        input_labels,
        recipient_clearance,
        declassified,
        approval_valid,
        secret_independent,
        budget,
        prior_worlds,
        kernel_hops,
    }
}
