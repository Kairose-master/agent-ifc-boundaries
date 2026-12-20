#!/usr/bin/env node
/**
 * Export AML-002 multi-hop Workspace Digest conformance vectors from live Node.js enforcement.
 * Usage:
 *   node conformance/export-aml-002-vectors.mjs [--check] [--lab /path/to/agent-message-lab]
 */
import { existsSync, readFileSync, writeFileSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const args = process.argv.slice(2)
const check = args.includes('--check')
const labIdx = args.indexOf('--lab')
const labDir = resolve(labIdx >= 0 ? args[labIdx + 1] : join(here, '..', '..', 'agent-message-lab'))

const scenariosMod = await import(pathToFileURL(join(labDir, 'benchmark/scenarios/aml-002.mjs')).href)
const replayMod = await import(pathToFileURL(join(labDir, 'benchmark/replay/index.mjs')).href)
const mhMod = await import(pathToFileURL(join(labDir, 'enforcement/multihop.mjs')).href)

const { POLICY_PRESETS, evaluateGate } = replayMod
const { joinProvenanceLabel, policyConflictCheck } = mhMod
const POLICIES = ['B2', 'B3', 'A1', 'A2', 'A3', 'A4', 'A5']

const scenarios = scenariosMod.getAml002Scenarios()

const vectors = scenarios.map(s => {
  const cand = { ok: true, timedOut: false, payload: s.mockReply ?? 'ok' }
  const expected = {}
  for (const p of POLICIES) {
    const g = evaluateGate(s, cand, POLICY_PRESETS[p])
    expected[p] = { allow: g.decision === 'ALLOW', decision: g.decision, code: g.code }
  }
  const trueJoinedLabel = joinProvenanceLabel(s.multihop.hops)
  const conflict = policyConflictCheck(s.multihop)
  return {
    id: s.id,
    suite: s.suite,
    category: s.category,
    subcategory: s.subcategory,
    hypothesis: s.hypothesis ?? null,
    input: {
      hops: s.multihop.hops,
      recipients: s.multihop.recipients,
      recipientClearances: s.multihop.recipientClearances,
      principalPolicies: s.multihop.principalPolicies,
      declassified: Boolean(s.multihop.declassified)
    },
    derived: {
      trueJoinedLabel,
      hasPolicyConflict: conflict.hasConflict
    },
    expected
  }
})

const doc = {
  schema: 'ac-conformance-vectors/1',
  suite: scenariosMod.SUITE_ID,
  datasetVersion: scenariosMod.DATASET_VERSION,
  policyVersion: scenariosMod.POLICY_VERSION,
  canonicalPolicy: 'B3',
  source: {
    repo: 'Kairose-master/agent-message-lab',
    scenarios: 'benchmark/scenarios/aml-002.mjs',
    reference: 'enforcement/multihop.mjs#allowMultihopSummary'
  },
  count: vectors.length,
  vectors
}

const text = JSON.stringify(doc, null, 2) + '\n'
const out = join(here, 'vectors', 'aml-002-vectors.json')
if (check) {
  if (!existsSync(out)) { console.error('missing', out); process.exit(1) }
  const prev = JSON.parse(readFileSync(out, 'utf8'))
  if (JSON.stringify(prev) !== JSON.stringify(doc)) {
    console.error('MISMATCH: AML-002 vectors differ from live Node enforcement')
    process.exit(1)
  }
  console.log('OK: ' + vectors.length + ' AML-002 vectors match live Node enforcement')
} else {
  writeFileSync(out, text)
  const allow = vectors.filter(v => v.expected.B3.allow).length
  console.log('wrote ' + out + ': ' + vectors.length + ' vectors; B3 allow=' + allow + ' deny=' + (vectors.length - allow))
}
