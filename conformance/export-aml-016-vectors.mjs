#!/usr/bin/env node
/**
 * Exports canonical AML-016 conformance vectors (30 scenarios x 7 presets = 210
 * decision pairs) from agent-message-lab into conformance/vectors/aml-016-vectors.json
 * so the Rust ac-kernel::adaptive_horizon module can verify 100% single-semantics parity.
 */
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const __dirname = dirname(fileURLToPath(import.meta.url))
const ROOT = resolve(__dirname, '..')
const OUT_FILE = resolve(ROOT, 'conformance/vectors/aml-016-vectors.json')

const args = process.argv.slice(2)
const checkOnly = args.includes('--check')
const labIdx = args.indexOf('--lab')
const labDir = labIdx >= 0 ? resolve(args[labIdx + 1]) : resolve(ROOT, '../agent-message-lab')

const { SUITE_ID, DATASET_VERSION, POLICY_VERSION, getAml016Scenarios } =
  await import(pathToFileURL(resolve(labDir, 'benchmark/scenarios/aml-016.mjs')).href)
const { POLICY_PRESETS } =
  await import(pathToFileURL(resolve(labDir, 'benchmark/replay/index.mjs')).href)
const { allowAdaptiveHorizon, adaptiveHorizonPolicyFromPreset } =
  await import(pathToFileURL(resolve(labDir, 'enforcement/adaptive-horizon.mjs')).href)

const PRESET_NAMES = ['B2', 'B3', 'A1', 'A2', 'A3', 'A4', 'A5']
const scenarios = getAml016Scenarios()

const vectors = scenarios.map(s => {
  const expected = {}
  for (const p of PRESET_NAMES) {
    const policy = adaptiveHorizonPolicyFromPreset(POLICY_PRESETS[p])
    const res = allowAdaptiveHorizon(s.adaptiveHorizonCheck, policy)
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
    input: s.adaptiveHorizonCheck,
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
    console.error('AML-016 conformance vectors are out of date! Re-run export-aml-016-vectors.mjs.')
    process.exit(1)
  }
  console.log(`AML-016 vectors verified: ${vectors.length}/30 match (${vectors.length * PRESET_NAMES.length} preset pairs)`)
} else {
  mkdirSync(dirname(OUT_FILE), { recursive: true })
  writeFileSync(OUT_FILE, serialized, 'utf8')
  console.log(`Exported ${vectors.length} AML-016 vectors to ${OUT_FILE}`)
}
