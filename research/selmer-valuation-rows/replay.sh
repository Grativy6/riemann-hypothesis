#!/usr/bin/env bash
# Run from this checkout. Pass a second checkout's root to test its unchanged source.
set -euo pipefail
sources=$(cd -- "$(dirname -- "$0")" && pwd)
project=$(git -C "$sources" rev-parse --show-toplevel)
if [[ $# -eq 1 ]]; then project=$(cd -- "$1" && pwd); fi
cd "$project"
lake env python3 - "$sources" <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

sources = Path(sys.argv[1])
modules = [
    "PushPull", "ValuationRows", "CyclicCharacter", "ThickPoint", "SelmerObservation",
    "ArithmeticGap", "LossOfOneReading", "NormalObservers", "IntegralOrder",
    "SameArithmeticInput", "FiniteRows", "UnboundedRows", "LengthReadings", "ImportBoundary",
]
with TemporaryDirectory(prefix="selmer-valuation-rows-") as output:
    env = os.environ.copy()
    env["LEAN_PATH"] = output + os.pathsep + env.get("LEAN_PATH", "")
    for name in modules:
        subprocess.run(["lean", "-R", str(sources), "-o", str(Path(output) / (name + ".olean")),
                        name + ".lean"], cwd=sources, env=env, check=True)
        print("Checked", name, flush=True)
subprocess.run([sys.executable, str(sources / "count_readings.py")], check=True)
PY
