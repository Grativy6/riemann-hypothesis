"""Replay the first-layer examples against the community checkout containing PR #10056."""

from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODULES = """
FiniteInertia PowerPlateau ResidueLayer FirstVariation CoefficientBasis ExactDepth LocalReading
CrossReadings FrobeniusRows HonestPolynomial RootTable ReadoutFrame RibetBoundary TwoPrimeDetector ScalarDefect UniversalPoint
""".split()
PREFIX = "New.Selmer.LengthAudit."
THEOREMS = [
    "New.Selmer.length_torsionBy_ribetCocyclesVanishingOn",
    "New.Selmer.length_ribetCocyclesVanishingOn_divisibleQuot_eq_of_lt",
    "New.Selmer.exists_length_le_loss_add_crystallineSelmerLength",
] + [PREFIX + name for name in (
    "all_killed_of_one_step", "length_eq_of_next_quotient", "length_eq_at_frobenius_depth",
    "tame_first_order_of_odd", "residue_determinant", "coefficientEquiv", "length_at_descended_basis",
    "length_eq_rank_mul_depth", "CrossReadings.atFirst.logarithms", "CrossReadings.atSecond.logarithms",
    "CrossReadings.full_unit_equations", "FrobeniusRows.norms", "FrobeniusRows.first.lift_data",
    "FrobeniusRows.second.lift_data", "FrobeniusRows.first.logs", "FrobeniusRows.second.logs",
    "FrobeniusRows.no_square_six", "FrobeniusRows.detector", "FrobeniusRows.square_six_in_extension",
    "FrobeniusRows.both_primes_detect", "next_root", "next_character", "off_origin_zero", "boundsSelmer_from_common_depth",
    "readout_at_primitive", "readout_all_roots", "withQuadratic", "RibetBoundary.finite_at_threshold_larger_above",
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
    audit.write_text("import New.Congruences.FirstOrder.RibetElement\nimport UniversalPoint\nimport ReadoutFrame\nimport RibetBoundary\n"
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
    for name in ("mixed_depth.py", "frobenius_rows.py"):
        subprocess.run([sys.executable, "-B", str(HERE / name)], check=True)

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
