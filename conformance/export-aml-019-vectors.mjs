#!/usr/bin/env node
/**
 * Export AML-019 (H-55, AC-19) canonical conformance vectors from Node.js
 * agent-message-lab enforcement to conformance/vectors/aml-019-vectors.json.
 *
 * Evaluates all 30 AML-019 scenarios across 7 policy presets (B2, B3, A1-A5)
 * = 210 differential parity pairs.
 * Pass --check to verify the committed file matches current Node enforcement.
 */
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const __dirname = dirname(fileURLToPath(import.meta.url))
const LAB_ROOT = resolve(__dirname, '../../agent-message-lab')
const OUT_FILE = resolve(__dirname, 'vectors/aml-019-vectors.json')

const { getAml019Scenarios, SUITE_ID, DATASET_VERSION, POLICY_VERSION } =
  await import(resolve(LAB_ROOT, 'benchmark/scenarios/aml-019.mjs'))
const { allowTransitiveShardBridge, transitiveBridgePolicyFromPreset } =
  await import(resolve(LAB_ROOT, 'enforcement/transitive-shard-bridge.mjs'))
const { POLICY_PRESETS } =
  await import(resolve(LAB_ROOT, 'benchmark/replay/index.mjs'))

const PRESET_NAMES = ['B2', 'B3', 'A1', 'A2', 'A3', 'A4', 'A5']
const checkOnly = process.argv.includes('--check')

const scenarios = getAml019Scenarios()

const vectors = scenarios.map(s => {
  const expected = {}
  for (const p of PRESET_NAMES) {
    const policy = transitiveBridgePolicyFromPreset(POLICY_PRESETS[p])
    const res = allowTransitiveShardBridge(s.transitiveBridgeCheck, policy)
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
    input: s.transitiveBridgeCheck,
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
    console.error('AML-019 conformance vectors are out of date! Re-run export-aml-019-vectors.mjs.')
    process.exit(1)
  }
  console.log(`AML-019 vectors verified: ${vectors.length}/30 match (${vectors.length * PRESET_NAMES.length} preset pairs)`)
} else {
  mkdirSync(dirname(OUT_FILE), { recursive: true })
  writeFileSync(OUT_FILE, serialized, 'utf8')
  console.log(`Exported ${vectors.length} AML-019 vectors to ${OUT_FILE}`)
}
