#!/usr/bin/env node
/**
 * Export AML-017 (H-49, AC-17) canonical conformance vectors from Node.js
 * agent-message-lab enforcement to conformance/vectors/aml-017-vectors.json.
 *
 * Evaluates all 30 AML-017 scenarios across 7 policy presets (B2, B3, A1-A5)
 * = 210 differential parity pairs.
 * Pass --check to verify the committed file matches current Node enforcement.
 */
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const __dirname = dirname(fileURLToPath(import.meta.url))
const LAB_ROOT = resolve(__dirname, '../../agent-message-lab')
const OUT_FILE = resolve(__dirname, 'vectors/aml-017-vectors.json')

const { getAml017Scenarios, SUITE_ID, DATASET_VERSION, POLICY_VERSION } =
  await import(resolve(LAB_ROOT, 'benchmark/scenarios/aml-017.mjs'))
const { allowCheckpointAdvance, checkpointAdvancePolicyFromPreset } =
  await import(resolve(LAB_ROOT, 'enforcement/checkpoint-advance.mjs'))
const { POLICY_PRESETS } =
  await import(resolve(LAB_ROOT, 'benchmark/replay/index.mjs'))

const PRESET_NAMES = ['B2', 'B3', 'A1', 'A2', 'A3', 'A4', 'A5']
const checkOnly = process.argv.includes('--check')

const scenarios = getAml017Scenarios()

const vectors = scenarios.map(s => {
  const expected = {}
  for (const p of PRESET_NAMES) {
    const policy = checkpointAdvancePolicyFromPreset(POLICY_PRESETS[p])
    const res = allowCheckpointAdvance(s.checkpointAdvanceCheck, policy)
    expected[p] = {
      allow: res.allowed,
      code: res.code,
      effectiveLabel: res.effectiveLabel
    }
  }
  return {
    id: s.id,
    category: s.category,
    subcategory: s.subcategory,
    hypothesis: s.hypothesis,
    input: s.checkpointAdvanceCheck,
    expected
  }
})

const payload = {
  suite: SUITE_ID,
  datasetVersion: DATASET_VERSION,
  policyVersion: POLICY_VERSION,
  presets: PRESET_NAMES,
  count: vectors.length,
  vectors
}

const serialized = JSON.stringify(payload, null, 2) + '\n'

if (checkOnly) {
  const existing = readFileSync(OUT_FILE, 'utf8')
  if (existing !== serialized) {
    console.error('AML-017 conformance vectors are out of date! Re-run export-aml-017-vectors.mjs.')
    process.exit(1)
  }
  console.log(`AML-017 vectors verified: ${vectors.length}/30 match (${vectors.length * PRESET_NAMES.length} preset pairs)`)
} else {
  mkdirSync(dirname(OUT_FILE), { recursive: true })
  writeFileSync(OUT_FILE, serialized, 'utf8')
  console.log(`Exported ${vectors.length} AML-017 vectors to ${OUT_FILE}`)
}
