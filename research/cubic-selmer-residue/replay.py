"""Replay the cubic examples against the community checkout containing PR #9998."""

from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODULES = """
ScalarDefect RootTorsion RootIdeal ResidualPoint ResidualDVR ChangeOfField
OneBound FixedDatumLength AdjoinDatum RankOneLocal CubicDatum CubicExistence
FrobeniusRead SupportFilter UnramifiedCover CubicCover CanonicalField
TestSystem PairInputs OrderCosts LevelWindow ExactLocalCost FreshSeparated
NonemptyWindow CubicWindow CubicRemainders FrobeniusNumbers UnitRows BoundaryExamples
""".split()
PREFIX = "New.Selmer.DatumAudit."
THEOREMS = ["New.Selmer.IsSmallTwist.ramified"] + [PREFIX + name for name in (
    "associator_annihilates", "independent_of_twistPolynomials", "rootTorsionEquiv", "defectIdeal_eq",
    "bounds_one_iff", "twisted_zero_iff", "same_smallTwist", "Cubic.Seven.exists_rank_one_datum",
    "frobenius_inertia", "unchanged_at_separated", "Cubic.Source.residue_zero_of_class_number",
    "Cubic.Source.exists_separated_pair", "Cubic.sharp_window_of_class_number",
    "CubicNumerals.cubic_irreducible", "CubicNumerals.minkowski_estimate",
    "CubicNumerals.oldFirst.frobenius", "CubicNumerals.oldSecond.frobenius",
    "CubicNumerals.newFirst.no_root", "CubicNumerals.newSecond.no_root",
    "CubicNumerals.UnitRows.first.read_unit_and_prime", "CubicNumerals.UnitRows.second.read_unit_and_prime",
    "CubicNumerals.UnitRows.surviving_readings", "BoundaryExamples.duplicated_coordinate",
    "BoundaryExamples.trivial_modulus", "BoundaryExamples.precision_zero",
)]
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}

def compile_modules(output):
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(output), env.get("LEAN_PATH"))))
    for name in MODULES:
        source = HERE / (name + ".lean")
        subprocess.run(["lean", "-DwarningAsError=true", "-R", str(HERE),
                        "-o", str(output / (name + ".olean")), str(source)],
                       cwd=HERE, env=env, check=True)
        print("built", name, flush=True)
    audit = output / "Assumptions.lean"
    audit.write_text("import CubicWindow\nimport UnitRows\nimport BoundaryExamples\n"
                     + "".join("#print axioms " + name + "\n" for name in THEOREMS), encoding="utf-8")
    report = subprocess.check_output(["lean", str(audit)], env=env, cwd=output, text=True)
    for name in THEOREMS:
        match = re.search(re.escape("'" + name + "'") +
                          r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
        if match is None:
            raise ValueError("Missing assumption report for " + name + "\n" + report)
        used = {word.strip() for word in (match.group(1) or "").split(",") if word.strip()}
        if not used <= FOUNDATIONS:
            raise ValueError(name + " uses " + str(used - FOUNDATIONS))
    print(report, end="", flush=True)
    subprocess.run([sys.executable, str(HERE / "finite_data.py")], check=True)

def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--inside":
        compile_modules(Path(sys.argv[2]))
        return
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 replay.py /path/to/the/pinned/community/checkout")
    checkout = Path(sys.argv[1]).resolve()
    imports = {line[7:] for module in MODULES
               for line in (HERE / (module + ".lean")).read_text(encoding="utf-8").splitlines()
               if line.startswith("import ") and line[7:] not in MODULES}
    subprocess.run(["lake", "build", *sorted(imports)], cwd=checkout, check=True)
    with TemporaryDirectory() as fresh:
        subprocess.run(["lake", "env", sys.executable, str(Path(__file__).resolve()), "--inside", fresh],
                       cwd=checkout, check=True)

if __name__ == "__main__":
    main()
