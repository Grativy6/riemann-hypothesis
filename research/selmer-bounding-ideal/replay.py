"""Replay the two-prime calculation from fresh Lean objects and exact arithmetic."""

import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SIBLING = HERE.parent / "selmer-length-at-seventeen"
MODULES = """
At103 CriticalMinors FourReadings CardinalityLayer PointLayer PolynomialBench
ThreePointBound CubicProbe ConcreteTester OriginCoefficients TestsAtPrecision SelmerCutoff
SplittingCharacter LocalSplitting AtFive CubicConjugation SexticArithmetic UniformizerReading
""".split()
PUBLIC_THEOREMS = """
At103.full_order At103.selected_order At103.two_readings At103.tame_law At103.genuinely_nonscalar
recover_cubes no_next_layer signs_and_norms one_prime_misses distinct_missing_lines common_direction
four_readings_zero exact_translation powers_at_norm norm_term increment_relations honest_next read_norm_term
inverse_frobenius_term read_uniformizer_term stop_from_four_readings equiv_at_stop finite_length_from_stop three_iff_ideal bounds_iff_three
bounds_iff_square two_source_points_miss three_iff_linear_coefficients excess_at_integer_point
source_residue_card cubic_reduction concrete_one_point bound_at_cubic_point Seven.rational_order
Seven.quadratic_order Seven.takes_xi Seven.kernel_iff_fixes_roots Seven.locally_constant
Seven.unramified_away_five Seven.trivial_at_seventeen Seven.unique_five Seven.base_class_number
Seven.ramified_at_five Seven.conjugate_inverse Seven.eta_denominator Seven.eta_sextic Seven.eta_integral
""".split()


def dependency_order():
    ordered = {}
    external = set()

    def visit(name):
        if name in ordered:
            return
        base = HERE if name in MODULES else SIBLING
        source = base / (name + ".lean")
        for line in source.read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                module = line[7:].strip()
                if "." in module:
                    external.add(module)
                else:
                    visit(module)
        ordered[name] = source

    for name in MODULES:
        visit(name)
    return ordered, external


def compile_modules(output):
    ordered, _ = dependency_order()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(output), env.get("LEAN_PATH")]))
    for name, source in ordered.items():
        subprocess.run(["lean", "-DwarningAsError=true", "-R", str(source.parent),
                        "-o", str(output / (name + ".olean")), str(source)],
                       env=env, cwd=source.parent, check=True)
        print("built", name, flush=True)
    names = ["New.Selmer.CriticalDepth." + t for t in PUBLIC_THEOREMS]
    audit = output / "Assumptions.lean"
    audit.write_text("".join("import " + n + "\n" for n in MODULES)
                     + "".join("#print axioms " + n + "\n" for n in names), encoding="utf-8")
    report = subprocess.check_output(["lean", str(audit)], cwd=output, env=env, text=True)
    for name in names:
        hit = re.search(re.escape("'" + name + "'") +
                        r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
        if hit is None:
            raise ValueError("Missing assumption report for " + name + "\n" + report)
        assumptions = {word.strip() for word in (hit.group(1) or "").split(",") if word.strip()}
        if not assumptions <= {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(name + " uses " + str(assumptions))
    print(report, end="")
    for script in ["critical_primes.py", "field_basis.py"]:
        subprocess.run([sys.executable, "-B", str(HERE / script)], check=True)
    print(f"Built {len(MODULES)} new modules and {len(ordered)-len(MODULES)} earlier modules. "
          f"Read the assumptions of {len(names)} declarations.")


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--inside":
        compile_modules(Path(sys.argv[2]))
        return
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 replay.py /path/to/community/checkout")
    checkout = Path(sys.argv[1]).resolve()
    _, external = dependency_order()
    subprocess.run(["lake", "build", *sorted(external)], cwd=checkout, check=True)
    with TemporaryDirectory() as fresh:
        subprocess.run(["lake", "env", sys.executable, str(Path(__file__).resolve()), "--inside", fresh],
                       cwd=checkout, check=True)


if __name__ == "__main__":
    main()
