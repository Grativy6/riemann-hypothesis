"""Rebuild the tame selector and paired Frobenius equations."""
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
PARENTS = [HERE.parent / name for name in ['local-artin-readings', 'sextic-ray-descent', 'selmer-bounding-ideal', 'selmer-length-at-seventeen', 'two-prime-ray-characters', 'principal-uniformisers', 'individual-uniformisers', 'normalized-character-return', 'two-probe-selmer']]
MODULES = """
BaseAtAuxiliary
LocalCoefficient
TameRatio
TiedStability
CanonicalUnit
ComplexReflection
ReflectedCharacter
PairedEquations
PairSpectrum
FirstTie
SlopeScope
AtTwistedPoints
PrecisionBoundary
""".split()
THEOREMS = """
New.Selmer.ClassTransfer.Sextic.Ray.Selection.coefficients
New.Selmer.ClassTransfer.Sextic.Ray.Selection.rational_residue
New.Selmer.ClassTransfer.Sextic.Ray.Selection.base_group_fixes
New.Selmer.ClassTransfer.Sextic.Ray.Selection.base_norm
New.Selmer.ClassTransfer.Sextic.Ray.Selection.base_above
New.Selmer.ClassTransfer.Sextic.Ray.Selection.lies
New.Selmer.ClassTransfer.Sextic.Ray.Selection.liftF_isFrob
New.Selmer.ClassTransfer.Sextic.Ray.Selection.single_value
New.Selmer.ClassTransfer.Sextic.Ray.Selection.digit_reads
New.Selmer.ClassTransfer.Sextic.Ray.Selection.base_tame_reading
New.Selmer.ClassTransfer.Sextic.Ray.Selection.power_from_selector
New.Selmer.ClassTransfer.Sextic.Ray.Selection.cocycle_from_selector
New.Selmer.ClassTransfer.Sextic.Ray.Selection.same_frobenius_value
New.Selmer.ClassTransfer.Sextic.Ray.Selection.same_pair_value
New.Selmer.ClassTransfer.Sextic.Ray.Selection.tied_module_stable
New.Selmer.ClassTransfer.Sextic.Ray.Selection.unit_probe_digit
New.Selmer.ClassTransfer.Sextic.Ray.Selection.probe_inertia
New.Selmer.ClassTransfer.Sextic.Ray.Selection.exponent_unit
New.Selmer.ClassTransfer.Sextic.Ray.Selection.request_at
New.Selmer.ClassTransfer.Sextic.Ray.Selection.tame_digit_unit
New.Selmer.ClassTransfer.Sextic.Ray.Selection.twice
New.Selmer.ClassTransfer.Sextic.Ray.Selection.mirror_ne_one
New.Selmer.ClassTransfer.Sextic.Ray.Selection.reflection
New.Selmer.ClassTransfer.Sextic.Ray.Selection.mirror_artin
New.Selmer.ClassTransfer.Sextic.Ray.Selection.flip_labels
New.Selmer.ClassTransfer.Sextic.Ray.Selection.entry_reflect
New.Selmer.ClassTransfer.Sextic.Ray.Selection.square_root
New.Selmer.ClassTransfer.Sextic.Ray.Selection.square_weight
New.Selmer.ClassTransfer.Sextic.Ray.Selection.reflection_weight_unit
New.Selmer.ClassTransfer.Sextic.Ray.Selection.reflect_site
New.Selmer.ClassTransfer.Sextic.Ray.Selection.reflect_product
New.Selmer.ClassTransfer.Sextic.Ray.Selection.reflected_matches
New.Selmer.ClassTransfer.Sextic.Ray.Selection.matched_spec
New.Selmer.ClassTransfer.Sextic.Ray.Selection.four_readings
New.Selmer.ClassTransfer.Sextic.Ray.Selection.pair_iff
New.Selmer.ClassTransfer.Sextic.Ray.Selection.trace_det
New.Selmer.ClassTransfer.Sextic.Ray.Selection.eigen_gap_unit
New.Selmer.ClassTransfer.Sextic.Ray.Selection.modes_bijective
New.Selmer.ClassTransfer.Sextic.Ray.Selection.diagonal_iff
New.Selmer.ClassTransfer.Sextic.Ray.Selection.prime_determinant
New.Selmer.ClassTransfer.Sextic.Ray.Selection.offset_units
New.Selmer.ClassTransfer.Sextic.Ray.Selection.zero_of_site
New.Selmer.ClassTransfer.Sextic.Ray.Selection.first_tie_kills
New.Selmer.ClassTransfer.Sextic.Ray.Selection.erase_first_tie_off_support
New.Selmer.ClassTransfer.Sextic.Ray.Selection.row_determinant
New.Selmer.ClassTransfer.Sextic.Ray.Selection.integral_pair_iff
New.Selmer.ClassTransfer.Sextic.Ray.Selection.integral_ties_kill_family
New.Selmer.ClassTransfer.Sextic.Ray.Selection.packaged_integral_ties
New.Selmer.ClassTransfer.Sextic.Ray.Selection.named_surviving_pair
New.Selmer.ClassTransfer.Sextic.Ray.Selection.equal_images
New.Selmer.ClassTransfer.Sextic.Ray.Selection.precision_from_geom
New.Selmer.ClassTransfer.Sextic.Ray.Selection.stable_at_point
New.Selmer.TamePrecisionControl.cocycle
New.Selmer.TamePrecisionControl.linear_reduces
New.Selmer.TamePrecisionControl.p_power
New.Selmer.TamePrecisionControl.moving
New.Selmer.TamePrecisionControl.boundary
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
    subprocess.run([sys.executable, "-B", str(HERE / "selector_checks.py")], check=True)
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
