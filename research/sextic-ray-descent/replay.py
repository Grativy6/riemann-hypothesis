"""Build the named sextic and ray-character argument from fresh Lean objects."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import Request, urlopen
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARENTS = [HERE.parent / name for name in ("local-artin-readings", "selmer-bounding-ideal")]
MODULES = """
SexticField IdealOrbit SexticNorms SeventeenDescent CubeExtension
NamedRayCriterion PairRay NormalizedDetection TwoGlobalUnits FiveTests
UnitMatrix137 UnitLifting RootsAt137 Evaluation137
PadicReading137 NamedReadings137 UnitQuotient FiveExplicitTests
""".split()
THEOREMS = """
New.Selmer.ClassTransfer.Sextic.degree_over_quadratic
New.Selmer.ClassTransfer.Sextic.degree_over_rational
New.Selmer.ClassTransfer.Sextic.rational_splits
New.Selmer.ClassTransfer.Sextic.restrict_injective
New.Selmer.ClassTransfer.Sextic.perm_bijective
New.Selmer.ClassTransfer.Sextic.fixed_root
New.Selmer.ClassTransfer.conjugateIdeal_mul
New.Selmer.ClassTransfer.conjugate_class_product
New.Selmer.ClassTransfer.product_two
New.Selmer.ClassTransfer.product_three
New.Selmer.ClassTransfer.Sextic.kernel_fixing
New.Selmer.ClassTransfer.Sextic.fixed_kernel
New.Selmer.ClassTransfer.Sextic.cubicEmbedding_root
New.Selmer.ClassTransfer.Sextic.pair_norm
New.Selmer.ClassTransfer.Sextic.class_cube
New.Selmer.ClassTransfer.Sextic.class_number_power_three
New.Selmer.ClassTransfer.Sextic.prime_to_seventeen
New.Selmer.ClassTransfer.Sextic.unramified_character_zero
New.Selmer.ClassTransfer.Sextic.inertia_detects
New.Selmer.ClassTransfer.cubing_bijective
New.Selmer.ClassTransfer.extend_across_cubes
New.Selmer.ClassTransfer.Sextic.idele_cube
New.Selmer.ClassTransfer.Sextic.ray_character_iff
New.Selmer.ClassTransfer.Sextic.underlying_injective
New.Selmer.ClassTransfer.Sextic.underlying_off_seventeen
New.Selmer.ClassTransfer.Sextic.at_one_place
New.Selmer.ClassTransfer.Sextic.away_from_pair
New.Selmer.ClassTransfer.Sextic.pair_ray_iff
New.Selmer.ClassTransfer.Sextic.cocycle_zero_of_restriction
New.Selmer.ClassTransfer.Sextic.selmer_inertia_detects
New.Selmer.ClassTransfer.Sextic.root_equation
New.Selmer.ClassTransfer.Sextic.shift_products
New.Selmer.ClassTransfer.Sextic.first_at_all_places
New.Selmer.ClassTransfer.Sextic.second_at_seventeen
New.Selmer.ClassTransfer.Sextic.required_unit_rows
New.Selmer.ClassTransfer.Sextic.unique_seventeen
New.Selmer.ClassTransfer.Sextic.below_place_iff
New.Selmer.ClassTransfer.Sextic.three_places
New.Selmer.ClassTransfer.Sextic.five_generators
New.Selmer.ClassTransfer.Sextic.torsion_unit_order
New.Selmer.ClassTransfer.Sextic.test_five
New.Selmer.ClassTransfer.Sextic.pair_ray_iff_five
New.Selmer.ClassTransfer.Sextic.UnitTest.residue_roots
New.Selmer.ClassTransfer.Sextic.UnitTest.order_test
New.Selmer.ClassTransfer.Sextic.UnitTest.readings_at_roots
New.Selmer.ClassTransfer.Sextic.UnitTest.left_inverse
New.Selmer.ClassTransfer.Sextic.UnitTest.independent
New.Selmer.ClassTransfer.Sextic.UnitTest.test_at_all_levels
New.Selmer.ClassTransfer.Sextic.UnitTest.lifted_root
New.Selmer.ClassTransfer.Sextic.UnitTest.reduction_lift
New.Selmer.ClassTransfer.Sextic.UnitTest.lift_injective
New.Selmer.ClassTransfer.Sextic.UnitTest.root_of_lift
New.Selmer.ClassTransfer.Sextic.UnitTest.padic_splits
New.Selmer.ClassTransfer.Sextic.UnitTest.realise
New.Selmer.ClassTransfer.Sextic.UnitTest.read_unit
New.Selmer.ClassTransfer.Sextic.UnitTest.powerReading_of_unit
New.Selmer.ClassTransfer.Sextic.UnitTest.measurements
New.Selmer.ClassTransfer.Sextic.UnitTest.omission_value
New.Selmer.ClassTransfer.Sextic.UnitTest.quotient_exponent
New.Selmer.ClassTransfer.Sextic.UnitTest.quotient_covered
New.Selmer.ClassTransfer.Sextic.UnitTest.test_independent_units
New.Selmer.ClassTransfer.Sextic.UnitTest.explicit_independent
New.Selmer.ClassTransfer.Sextic.UnitTest.explicit_five_span
New.Selmer.ClassTransfer.Sextic.UnitTest.pair_ray_iff_explicit
New.Selmer.ClassTransfer.Sextic.UnitTest.pair_ray_iff_two_of_rotation
""".split()


def previous_sources(temp, requested):
    pin = json.loads((PARENTS[0] / "cubic-dependencies.json").read_bytes())
    prepared = temp / "older-cubic"
    prepared.mkdir()
    if requested is None and (HERE.parent / "cubic-selmer-residue").is_dir():
        requested = HERE.parent / "cubic-selmer-residue"
    for file, digest in pin["files"].items():
        if requested is not None:
            data = (requested / file).read_bytes()
        else:
            url = ("https://raw.githubusercontent.com/" + pin["repository"] + "/" + pin["commit"]
                   + "/" + pin["directory"] + "/" + file)
            with urlopen(Request(url, headers={"User-Agent":"sextic-ray-replay"}), timeout=30) as response:
                data = response.read()
        if sha256(data).hexdigest() != digest:
            raise ValueError("Unexpected source at " + file)
        (prepared / file).write_bytes(data)
    return prepared


def dependency_order(older):
    ordered = {}
    external = set()

    def visit(name):
        if name in ordered:
            return
        file = name + ".lean"
        sources = [p / file for p in [HERE, *PARENTS, older] if (p / file).is_file()]
        if len(sources) != 1:
            raise ValueError("Expected exactly one source for " + file + ", found " + str(sources))
        source = sources[0]
        for line in source.read_text(encoding="utf8").splitlines():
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


def compile_inside(output, older):
    ordered, _ = dependency_order(older)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(output), env.get("LEAN_PATH"))))
    for name, path in ordered.items():
        subprocess.run(["lean", "-DwarningAsError=true", "-R", str(path.parent),
                        "-o", str(output / (name + ".olean")), str(path)],
                       cwd=path.parent, env=env, check=True)
        print("built", name, flush=True)
    audit = output / "Assumptions.lean"
    audit.write_text("".join("import "+n+"\n" for n in MODULES)
                     + "".join("#print axioms "+n+"\n" for n in THEOREMS), encoding="utf8")
    report = subprocess.check_output(["lean", str(audit)], cwd=output, env=env, text=True)
    for name in THEOREMS:
        matcher = re.escape("'" + name + "'") + r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        result = re.search(matcher, report)
        if not result:
            raise ValueError("No assumption report for " + name + "\n" + report)
        actual = {v.strip() for v in (result.group(1) or "").split(",") if v.strip()}
        if not actual <= {"propext","Classical.choice","Quot.sound"}:
            raise ValueError(name + " uses " + str(actual))
    print(report, end="", flush=True)
    subprocess.run([sys.executable, "-B", str(HERE / "reading_counts.py")], check=True)
    subprocess.run([sys.executable, "-B", str(HERE / "unit_matrix.py")], check=True)
    print(f"Built {len(MODULES)} new modules and {len(ordered)-len(MODULES)} earlier modules. "
          f"Read the assumptions of {len(THEOREMS)} declarations.")


def main():
    if len(sys.argv) == 4 and sys.argv[1] == "--inside":
        compile_inside(Path(sys.argv[2]), Path(sys.argv[3]))
        return
    if len(sys.argv) not in (2, 3):
        sys.exit("Usage: python3 replay.py COMMUNITY_CHECKOUT [OLDER_CUBIC_DIRECTORY]")
    checkout = Path(sys.argv[1]).resolve()
    older = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else None
    with TemporaryDirectory() as workspace:
        temp = Path(workspace)
        earlier = previous_sources(temp, older)
        output = temp / "oleans"
        output.mkdir()
        _, external = dependency_order(earlier)
        subprocess.run(["lake","build",*sorted(external)],cwd=checkout,check=True)
        subprocess.run(["lake","env",sys.executable,str(Path(__file__).resolve()),"--inside",
                        str(output),str(earlier)],cwd=checkout,check=True)


if __name__ == "__main__":
    main()
