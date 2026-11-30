"""Run the Lean files under this checkout's toolchain and print the exact arithmetic examples."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
project = here.parents[1]
search_path = subprocess.check_output(
    ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"],
    cwd=project, text=True,
).strip()
with TemporaryDirectory(prefix="power-specialization-") as build:
    env = dict(os.environ, LEAN_PATH=build + os.pathsep + search_path)
    for name in ["PowerSpecialization", "ReducedTargets", "TraceApplication"]:
        subprocess.run(
            ["lean", "-R", str(here), "-DautoImplicit=false", "-DwarningAsError=true",
             "-o", str(Path(build) / (name + ".olean")), str(here / (name + ".lean"))],
            cwd=project, env=env, check=True,
        )
        print(name + " checked", flush=True)
subprocess.run([sys.executable, str(here / "examples.py")], cwd=project, check=True)
