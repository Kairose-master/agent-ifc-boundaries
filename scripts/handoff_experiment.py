"""Reproduce H-06 handoff topology & silence-as-signal results."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.handoff import run_handoff_experiment

if __name__ == "__main__":
    print(json.dumps(run_handoff_experiment(), indent=2, sort_keys=True))
