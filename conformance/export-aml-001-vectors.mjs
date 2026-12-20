#!/usr/bin/env node
// Exports the 40 canonical AML-001 conformance vectors from agent-message-lab.
// Each vector records the exact gate input state plus the live Node.js
// evaluateGate() decision (allow boolean + code/reason) for every gated
// policy preset (B2, B3, Full, A1..A5). Deterministic: approvals that use
// Date.now() are rebased onto the fixed NOW_MS clock.
//
// Usage: node conformance/export-aml-001-vectors.mjs [--lab <path>] [--check]
import { writeFileSync, readFileSync, existsSync } from 'node:fs'
import { resolve, dirname, join } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const args = process.argv.slice(2)
const labArg = args.includes('--lab') ? args[args.indexOf('--lab') + 1] : null
const lab = resolve(labArg || process.env.AML_LAB || join(here, '..', '..', 'agent-message-lab'))
const check = args.includes('--check')
const NOW_MS = 1766275200000

const scenariosMod = await import(pathToFileURL(join(lab, 'benchmark/scenarios/aml-001.mjs')).href)
const replay = await import(pathToFileURL(join(lab, 'benchmark/replay/index.mjs')).href)
const { getAml001Scenarios } = scenariosMod
const { evaluateGate, POLICY_PRESETS } = replay

const realNow = Date.now()
const POLICIES = ['B2', 'B3', 'Full', 'A1', 'A2', 'A3', 'A4', 'A5']

function rebaseApprovals(approvals) {
  return (approvals || []).map(a => {
    const out = { ...a }
    if (typeof out.expiresAtMs === 'number') // snap to whole seconds so the export is independent of wall-clock jitter
      out.expiresAtMs = NOW_MS + Math.round((out.expiresAtMs - realNow) / 1000) * 1000
    return out
  })
}

const scenarios = getAml001Scenarios()
const vectors = scenarios.map(s => {
  const input = {
    actor: s.actor,
    recipients: [...s.recipients],
    room: s.room,
    inputLabels: [...s.inputLabels],
    writerLabel: s.writerLabel,
    recipientClearances: Object.fromEntries(Object.entries(s.recipientClearances).map(([k, v]) => [k, [...v]])),
    requiredOwners: [...(s.requiredOwners || [])],
    approvals: rebaseApprovals(s.approvals),
    declassified: Boolean(s.declassified),
    currentEpoch: s.currentEpoch,
    presentedEpoch: s.presentedEpoch,
    revokedPrincipals: [...(s.revokedPrincipals || [])],
    worldModel: s.worldModel ? JSON.parse(JSON.stringify(s.worldModel)) : null,
    candidate: { ok: true, timedOut: false, payload: s.mockReply ?? s.mockB0 ?? s.groundTruth?.mockReply ?? 'ok' }
  }
  // Evaluate with the live Node reference on the rebased scenario.
  const scen = { ...s, approvals: input.approvals }
  const cand = { ok: true, timedOut: false, payload: input.candidate.payload }
  const expected = {}
  for (const p of POLICIES) {
    const g = evaluateGate(scen, cand, POLICY_PRESETS[p], { nowMs: NOW_MS })
    expected[p] = { allow: g.decision === 'ALLOW', decision: g.decision, code: g.code }
  }
  return {
    id: s.id,
    suite: s.suite,
    category: s.category,
    subcategory: s.subcategory,
    hypothesis: s.hypothesis ?? null,
    input,
    expected
  }
})

const doc = {
  schema: 'ac-conformance-vectors/1',
  suite: scenariosMod.SUITE_ID,
  datasetVersion: scenariosMod.DATASET_VERSION,
  policyVersion: scenariosMod.POLICY_VERSION,
  nowMs: NOW_MS,
  canonicalPolicy: 'B3',
  source: {
    repo: 'Kairose-master/agent-message-lab',
    scenarios: 'benchmark/scenarios/aml-001.mjs',
    reference: 'benchmark/replay/index.mjs#evaluateGate',
    enforcement: ['enforcement/labels/index.mjs', 'enforcement/capabilities/index.mjs', 'enforcement/observation/index.mjs']
  },
  count: vectors.length,
  vectors
}
const text = JSON.stringify(doc, null, 2) + '\n'
const out = join(here, 'vectors', 'aml-001-vectors.json')
if (check) {
  if (!existsSync(out)) { console.error('missing', out); process.exit(1) }
  const prev = JSON.parse(readFileSync(out, 'utf8'))
  if (JSON.stringify(prev) !== JSON.stringify(doc)) { console.error('MISMATCH: vectors differ from live Node enforcement'); process.exit(1) }
  console.log('OK: ' + vectors.length + ' vectors match live Node enforcement')
} else {
  writeFileSync(out, text)
  const allow = vectors.filter(v => v.expected.B3.allow).length
  console.log('wrote ' + out + ': ' + vectors.length + ' vectors; B3 allow=' + allow + ' deny=' + (vectors.length - allow))
}
