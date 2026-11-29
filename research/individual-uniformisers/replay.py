"""Rebuild the individual uniformiser readings and arithmetic sign."""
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
PARENTS = [HERE.parent / name for name in ['local-artin-readings', 'sextic-ray-descent', 'selmer-bounding-ideal', 'selmer-length-at-seventeen', 'two-prime-ray-characters', 'principal-uniformisers']]
MODULES = """
PairSumBoundary
GlobalReading
IndividualAlgebra
QuadraticGenerator
MarkedBlocks
RotatedGenerators
QuadraticUnits
QuadraticSums
AlgebraicAgreement
IndividualReadings
NumericIndividual
""".split()
THEOREMS = """
New.Selmer.ClassTransfer.Sextic.Ray.Principal.constant_of_pair_sums
New.Selmer.ClassTransfer.Sextic.Ray.Principal.all_markers
New.Selmer.ClassTransfer.Sextic.Ray.Principal.equal_of_markers_and_sum
New.Selmer.ClassTransfer.Sextic.Ray.Principal.read_at
New.Selmer.ClassTransfer.Sextic.Ray.Principal.read_principal
New.Selmer.ClassTransfer.Sextic.Ray.Principal.read_allowed
New.Selmer.ClassTransfer.Sextic.Ray.Principal.marked_sum
New.Selmer.ClassTransfer.Sextic.Ray.Principal.individual_rotations
New.Selmer.ClassTransfer.Sextic.Ray.Principal.omega_relation
New.Selmer.ClassTransfer.Sextic.Ray.Principal.omega_options
New.Selmer.ClassTransfer.Sextic.Ray.Principal.quadratic_norm
New.Selmer.ClassTransfer.Sextic.Ray.Principal.delta_constant
New.Selmer.ClassTransfer.Sextic.Ray.Principal.embedded_omega_constant
New.Selmer.ClassTransfer.Sextic.Ray.Principal.plus_marker
New.Selmer.ClassTransfer.Sextic.Ray.Principal.divisor_ne_zero
New.Selmer.ClassTransfer.Sextic.Ray.Principal.block_value
New.Selmer.ClassTransfer.Sextic.Ray.Principal.block_away
New.Selmer.ClassTransfer.Sextic.Ray.Principal.block_input
New.Selmer.ClassTransfer.Sextic.Ray.Principal.cleared_input
New.Selmer.ClassTransfer.Sextic.Ray.Principal.cleared_block_everywhere
New.Selmer.ClassTransfer.Sextic.Ray.Principal.unit_away_of_product
New.Selmer.ClassTransfer.Sextic.Ray.Principal.block_equation
New.Selmer.ClassTransfer.Sextic.Ray.Principal.rotated_value
New.Selmer.ClassTransfer.Sextic.Ray.Principal.rotated_embedding
New.Selmer.ClassTransfer.Sextic.Ray.Principal.rotated_away
New.Selmer.ClassTransfer.Sextic.Ray.Principal.mem_two
New.Selmer.ClassTransfer.Sextic.Ray.Principal.root_factor
New.Selmer.ClassTransfer.Sextic.Ray.Principal.normalized_units
New.Selmer.ClassTransfer.Sextic.Ray.Principal.local_rotated
New.Selmer.ClassTransfer.Sextic.Ray.Principal.rotated_pair_sums
New.Selmer.ClassTransfer.Sextic.Ray.Principal.base_value
New.Selmer.ClassTransfer.Sextic.Ray.Principal.base_away
New.Selmer.ClassTransfer.Sextic.Ray.Principal.omega_at
New.Selmer.ClassTransfer.Sextic.Ray.Principal.omega_residue
New.Selmer.ClassTransfer.Sextic.Ray.Principal.base_embedding
New.Selmer.ClassTransfer.Sextic.Ray.Principal.positive_factor
New.Selmer.ClassTransfer.Sextic.Ray.Principal.base_units
New.Selmer.ClassTransfer.Sextic.Ray.Principal.quadratic_cleared_units
New.Selmer.ClassTransfer.Sextic.Ray.Principal.quadratic_entry_constant
New.Selmer.ClassTransfer.Sextic.Ray.Principal.positive_orbit_sum
New.Selmer.ClassTransfer.Sextic.Ray.Principal.agreement_kills_closure
New.Selmer.ClassTransfer.Sextic.Ray.Principal.agreement_unique
New.Selmer.ClassTransfer.Sextic.Ray.Principal.continuous_of_agreement
New.Selmer.ClassTransfer.Sextic.Ray.Principal.row_sum_zero
New.Selmer.ClassTransfer.Sextic.Ray.Principal.actual_rotations
New.Selmer.ClassTransfer.Sextic.Ray.Principal.individual_uniformizer
New.Selmer.ClassTransfer.Sextic.Ray.Principal.individual_artin
New.Selmer.ClassTransfer.Sextic.Ray.Principal.fits_of_matches
New.Selmer.ClassTransfer.Sextic.Ray.Principal.individual_of_matches
New.Selmer.ClassTransfer.Sextic.Ray.Principal.individual_arithmetic
New.Selmer.ClassTransfer.Sextic.Ray.Principal.numeric_individual
New.Selmer.ClassTransfer.Sextic.Ray.Principal.three_torsion_control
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
            with urlopen(Request(url, headers={"User-Agent":"individual-place-replay"}), timeout=30) as response:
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
    subprocess.run([sys.executable, "-B", str(HERE / "orbit_offsets.py")], check=True)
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
