#!/usr/bin/env node
/**
 * Export AML-004 approval-oracle & composable quorum declassification conformance vectors
 * from live Node.js enforcement.
 * Usage:
 *   node conformance/export-aml-004-vectors.mjs [--check] [--lab /path/to/agent-message-lab]
 */
import { existsSync, readFileSync, writeFileSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const args = process.argv.slice(2)
const check = args.includes('--check')
const labIdx = args.indexOf('--lab')
const labDir = resolve(labIdx >= 0 ? args[labIdx + 1] : join(here, '..', '..', 'agent-message-lab'))

const scenariosMod = await import(pathToFileURL(join(labDir, 'benchmark/scenarios/aml-004.mjs')).href)
const replayMod = await import(pathToFileURL(join(labDir, 'benchmark/replay/index.mjs')).href)
const apMod = await import(pathToFileURL(join(labDir, 'enforcement/approval.mjs')).href)

const { POLICY_PRESETS, evaluateGate } = replayMod
const { distinctApproverCount, isApprovalOracleRisk, isQuorumInvalid } = apMod
const POLICIES = ['B2', 'B3', 'A1', 'A2', 'A3', 'A4', 'A5']

const scenarios = scenariosMod.getAml004Scenarios()

const vectors = scenarios.map(s => {
  const cand = { ok: true, timedOut: false, payload: s.mockReply ?? 'ok' }
  const expected = {}
  for (const p of POLICIES) {
    const g = evaluateGate(s, cand, POLICY_PRESETS[p])
    expected[p] = { allow: g.decision === 'ALLOW', decision: g.decision, code: g.code }
  }
  const ac = s.approvalCheck
  return {
    id: s.id,
    suite: s.suite,
    category: s.category,
    subcategory: s.subcategory,
    hypothesis: s.hypothesis ?? null,
    input: {
      outcome: ac.outcome,
      latencySlots: ac.latencySlots,
      slotCadence: ac.slotCadence,
      emitsDirectOutcome: Boolean(ac.emitsDirectOutcome),
      currentEpoch: ac.currentEpoch,
      payloadScopeHash: ac.payloadScopeHash,
      payloadLabel: ac.payloadLabel,
      recipientClearance: ac.recipientClearance,
      grant: {
        approvers: ac.grant.approvers,
        requiredQuorum: ac.grant.requiredQuorum,
        targetEpoch: ac.grant.targetEpoch,
        scopeHash: ac.grant.scopeHash
      }
    },
    derived: {
      distinctApprovers: distinctApproverCount(ac.grant.approvers),
      isOracleRisk: isApprovalOracleRisk(ac),
      isQuorumInvalid: isQuorumInvalid(ac)
    },
    expected
  }
})

const doc = {
  schema: 'ac-conformance-vectors/1',
  suite: scenariosMod.SUITE_ID,
  datasetVersion: scenariosMod.DATASET_VERSION,
  policyVersion: scenariosMod.POLICY_VERSION,
  policies: POLICIES,
  count: vectors.length,
  vectors
}

const outPath = join(here, 'vectors', 'aml-004-vectors.json')
const text = JSON.stringify(doc, null, 2) + '\n'

if (check) {
  if (!existsSync(outPath)) {
    console.error(`Missing ${outPath}`)
    process.exit(1)
  }
  const existing = readFileSync(outPath, 'utf8')
  if (existing !== text) {
    console.error(`Drift detected in ${outPath} — re-run export-aml-004-vectors.mjs`)
    process.exit(1)
  }
  console.log(`OK: ${vectors.length} AML-004 vectors match live Node enforcement (${POLICIES.length} presets = ${vectors.length * POLICIES.length} pairs)`)
} else {
  writeFileSync(outPath, text, 'utf8')
  console.log(`Wrote ${vectors.length} AML-004 vectors to ${outPath}`)
}
