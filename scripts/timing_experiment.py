"""Run H-01 timing side-channel counterexample, censuses, and protocol model."""
from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from src.timing import (
    TIMED_MODES,
    census_4world,
    census_8world,
    explore_timed_protocol,
    minimal_counterexample,
)


def main():
    out = {
        "counterexample_4world": minimal_counterexample(),
        "census_4world": census_4world(),
        "census_8world": census_8world(),
        "protocol_graphs": {m: explore_timed_protocol(m) for m in TIMED_MODES},
    }
    print(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
