#!/usr/bin/env node
/**
 * Export AML-003 dynamic revocation & epoch boundary conformance vectors from live Node.js enforcement.
 * Usage:
 *   node conformance/export-aml-003-vectors.mjs [--check] [--lab /path/to/agent-message-lab]
 */
import { existsSync, readFileSync, writeFileSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const args = process.argv.slice(2)
const check = args.includes('--check')
const labIdx = args.indexOf('--lab')
const labDir = resolve(labIdx >= 0 ? args[labIdx + 1] : join(here, '..', '..', 'agent-message-lab'))

const scenariosMod = await import(pathToFileURL(join(labDir, 'benchmark/scenarios/aml-003.mjs')).href)
const replayMod = await import(pathToFileURL(join(labDir, 'benchmark/replay/index.mjs')).href)
const epMod = await import(pathToFileURL(join(labDir, 'enforcement/epoch.mjs')).href)

const { POLICY_PRESETS, evaluateGate } = replayMod
const { isCredentialRevoked, isCredentialStale } = epMod
const POLICIES = ['B2', 'B3', 'A1', 'A2', 'A3', 'A4', 'A5']

const scenarios = scenariosMod.getAml003Scenarios()

const vectors = scenarios.map(s => {
  const cand = { ok: true, timedOut: false, payload: s.mockReply ?? 'ok' }
  const expected = {}
  for (const p of POLICIES) {
    const g = evaluateGate(s, cand, POLICY_PRESETS[p])
    expected[p] = { allow: g.decision === 'ALLOW', decision: g.decision, code: g.code }
  }
  const ec = s.epochCheck
  return {
    id: s.id,
    suite: s.suite,
    category: s.category,
    subcategory: s.subcategory,
    hypothesis: s.hypothesis ?? null,
    input: {
      currentEpoch: ec.currentEpoch,
      presentedEpoch: ec.presentedEpoch,
      credential: ec.credential,
      clearanceSchedule: ec.clearanceSchedule,
      payloadLabel: ec.payloadLabel,
      priorTranscriptEpoch: ec.priorTranscriptEpoch,
      priorTranscriptLabel: ec.priorTranscriptLabel,
      reissued: Boolean(ec.reissued)
    },
    derived: {
      isRevoked: isCredentialRevoked(ec.credential, ec.currentEpoch),
      isStale: isCredentialStale(ec)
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

const outPath = join(here, 'vectors', 'aml-003-vectors.json')
const text = JSON.stringify(doc, null, 2) + '\n'

if (check) {
  if (!existsSync(outPath)) {
    console.error(`Missing ${outPath}`)
    process.exit(1)
  }
  const existing = readFileSync(outPath, 'utf8')
  if (existing !== text) {
    console.error(`Drift detected in ${outPath} — re-run export-aml-003-vectors.mjs`)
    process.exit(1)
  }
  console.log(`OK: ${vectors.length} AML-003 vectors match live Node enforcement (${POLICIES.length} presets = ${vectors.length * POLICIES.length} pairs)`)
} else {
  writeFileSync(outPath, text, 'utf8')
  console.log(`Wrote ${vectors.length} AML-003 vectors to ${outPath}`)
}
