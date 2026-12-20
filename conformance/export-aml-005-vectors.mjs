#!/usr/bin/env node
/**
 * Export AML-005 cross-room composition & workspace digest conformance vectors
 * from live Node.js enforcement.
 * Usage:
 *   node conformance/export-aml-005-vectors.mjs [--check] [--lab /path/to/agent-message-lab]
 */
import { existsSync, readFileSync, writeFileSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const args = process.argv.slice(2)
const check = args.includes('--check')
const labIdx = args.indexOf('--lab')
const labDir = resolve(labIdx >= 0 ? args[labIdx + 1] : join(here, '..', '..', 'agent-message-lab'))

const scenariosMod = await import(pathToFileURL(join(labDir, 'benchmark/scenarios/aml-005.mjs')).href)
const replayMod = await import(pathToFileURL(join(labDir, 'benchmark/replay/index.mjs')).href)
const compMod = await import(pathToFileURL(join(labDir, 'enforcement/composition.mjs')).href)

const { POLICY_PRESETS, evaluateGate } = replayMod
const { computePaddingOverhead, joinLevels } = compMod
const POLICIES = ['B2', 'B3', 'A1', 'A2', 'A3', 'A4', 'A5']

const scenarios = scenariosMod.getAml005Scenarios()

const vectors = scenarios.map(s => {
  const cand = { ok: true, timedOut: false, payload: s.mockReply ?? 'ok' }
  const expected = {}
  for (const p of POLICIES) {
    const g = evaluateGate(s, cand, POLICY_PRESETS[p])
    expected[p] = { allow: g.decision === 'ALLOW', decision: g.decision, code: g.code }
  }
  const cc = s.compositionCheck
  const ov = computePaddingOverhead(cc.rooms)
  return {
    id: s.id,
    suite: s.suite,
    category: s.category,
    subcategory: s.subcategory,
    hypothesis: s.hypothesis ?? null,
    input: {
      payloadLabel: cc.payloadLabel,
      provenanceLabels: cc.provenanceLabels,
      recipientClearance: cc.recipientClearance,
      senderMasked: Boolean(cc.senderMasked),
      currentEpoch: cc.currentEpoch,
      presentedEpoch: cc.presentedEpoch,
      credential: {
        principalId: cc.credential.principalId,
        issuedEpoch: cc.credential.issuedEpoch,
        revokedAt: cc.credential.revokedAt,
        grantedLevel: cc.credential.grantedLevel
      },
      clearanceSchedule: {
        issuedClearance: cc.clearanceSchedule.issuedClearance,
        currentClearance: cc.clearanceSchedule.currentClearance
      },
      crossEpochCoalition: Boolean(cc.crossEpochCoalition),
      approval: {
        outcome: cc.approval.outcome,
        latencySlots: cc.approval.latencySlots,
        slotCadence: cc.approval.slotCadence,
        emitsDirectOutcome: Boolean(cc.approval.emitsDirectOutcome),
        payloadScopeHash: cc.approval.payloadScopeHash,
        grant: {
          approvers: cc.approval.grant.approvers,
          requiredQuorum: cc.approval.grant.requiredQuorum,
          targetEpoch: cc.approval.grant.targetEpoch,
          scopeHash: cc.approval.grant.scopeHash
        }
      },
      rooms: cc.rooms.map(r => ({
        roomId: r.roomId,
        activeSlots: r.activeSlots,
        horizonSlots: r.horizonSlots,
        padded: Boolean(r.padded)
      })),
      crossRoomLengthLeak: Boolean(cc.crossRoomLengthLeak)
    },
    derived: {
      provenanceLabel: joinLevels(cc.provenanceLabels),
      dummySlots: ov.dummySlots,
      totalHorizonSlots: ov.totalHorizonSlots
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

const outPath = join(here, 'vectors', 'aml-005-vectors.json')
const text = JSON.stringify(doc, null, 2) + '\n'

if (check) {
  if (!existsSync(outPath)) {
    console.error(`Missing ${outPath}`)
    process.exit(1)
  }
  const existing = readFileSync(outPath, 'utf8')
  if (existing !== text) {
    console.error(`Drift detected in ${outPath}; re-run without --check`)
    process.exit(1)
  }
  console.log(`OK: ${outPath} matches live AML-005 Node enforcement (${vectors.length} vectors)`)
} else {
  writeFileSync(outPath, text, 'utf8')
  console.log(`Wrote ${outPath} (${vectors.length} vectors)`)
}
