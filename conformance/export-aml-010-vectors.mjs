#!/usr/bin/env node
/**
 * Export canonical AML-010 conformance vectors from agent-message-lab's
 * allowClockSkewLease (H-28, AC-10) for all 7 presets (B2, B3, A1..A5).
 * Pass --check to verify the committed vector file matches live JS output.
 */
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'

const __dirname = dirname(fileURLToPath(import.meta.url))
const ROOT = resolve(__dirname, '..')
const OUT_FILE = resolve(__dirname, 'vectors/aml-010-vectors.json')

const args = process.argv.slice(2)
const checkOnly = args.includes('--check')
const labIdx = args.indexOf('--lab')
const labDir = labIdx >= 0 && args[labIdx + 1]
  ? resolve(args[labIdx + 1])
  : resolve(ROOT, '../agent-message-lab')

const { getAml010Scenarios, SUITE_ID, DATASET_VERSION, POLICY_VERSION } =
  await import(pathToFileURL(resolve(labDir, 'benchmark/scenarios/aml-010.mjs')).href)
const { POLICY_PRESETS } =
  await import(pathToFileURL(resolve(labDir, 'benchmark/replay/index.mjs')).href)
const { allowClockSkewLease, clockSkewLeasePolicyFromPreset } =
  await import(pathToFileURL(resolve(labDir, 'enforcement/clock-skew-lease.mjs')).href)

const PRESET_NAMES = ['B2', 'B3', 'A1', 'A2', 'A3', 'A4', 'A5']
const scenarios = getAml010Scenarios()

const vectors = scenarios.map(s => {
  const expected = {}
  for (const p of PRESET_NAMES) {
    const policy = clockSkewLeasePolicyFromPreset(POLICY_PRESETS[p])
    const res = allowClockSkewLease(s.clockSkewLeaseCheck, policy)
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
    input: s.clockSkewLeaseCheck,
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
    console.error('AML-010 conformance vectors are out of date! Re-run export-aml-010-vectors.mjs.')
    process.exit(1)
  }
  console.log(`AML-010 vectors verified: ${vectors.length}/30 match (${vectors.length * PRESET_NAMES.length} preset pairs)`)
} else {
  mkdirSync(dirname(OUT_FILE), { recursive: true })
  writeFileSync(OUT_FILE, serialized, 'utf8')
  console.log(`Exported ${vectors.length} AML-010 vectors to ${OUT_FILE}`)
}
