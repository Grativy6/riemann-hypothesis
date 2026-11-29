"""Rebuild the local reciprocity and named cubic calculations from fresh Lean objects."""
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
SIBLING = HERE.parent / "selmer-bounding-ideal"
MODULES = """
FiniteCharacters CyclicNorm LocalInjectivity LocalChoice OddDescent FiveUnits CubicSource NamedDatum
GlobalBoundary FiniteDials CubicClassBase CubicClassGroup NormTransfers RelativeNormClass
""".split()
THEOREMS = """
New.QZ.eq_one_of_finite_characters New.IsLocalArtin.exists_norm_of_map_eq_one
New.IsLocalArtin.injective New.IsPlaceOver.localArtin_injective New.IsPlaceOver.unique_of_frobenius
New.IsPlaceOver.distinct_frobenius_classes New.Patching.TaylorWilesPlaces.LocalChoice.choice_eq
New.Patching.TaylorWilesPlaces.LocalChoice.all_choices_agree New.isFromU1_of_local_character
New.Selmer.CriticalDepth.Seven.cube_at_five New.Selmer.CriticalDepth.Seven.character_from_U1
New.Selmer.CriticalDepth.Seven.normalized_source New.Selmer.CriticalDepth.Seven.normalizing_units
New.Selmer.CriticalDepth.Seven.coefficientMap_xi New.Selmer.CriticalDepth.Seven.coefficientMap_kernel
New.Selmer.CriticalDepth.Seven.named_datum New.Selmer.CriticalDepth.Seven.named_level_two
New.Selmer.CriticalDepth.Seven.global_symbol_loses_two New.Selmer.ArtinReadings.product_digit
New.Selmer.ArtinReadings.finite_controls New.Selmer.ArtinReadings.next_digit
New.Selmer.ArtinReadings.odd_even_boundary New.Selmer.ArtinReadings.no_even_descent
New.Selmer.ClassTransfer.degree_three New.Selmer.ClassTransfer.root_integral New.Selmer.ClassTransfer.discr_bound
New.Selmer.ClassTransfer.norm_ideal_three New.Selmer.ClassTransfer.minkowski_lt_four New.Selmer.ClassTransfer.no_norm_two
New.Selmer.ClassTransfer.norm_three_principal New.Selmer.ClassTransfer.class_number_cubic
New.Selmer.ClassTransfer.conjugate_product_principal New.Selmer.ClassTransfer.cube_of_class_table
New.Selmer.ClassTransfer.cube_of_three_norms New.Selmer.ClassTransfer.no_seventeen_class
""".split()


def previous_sources(temp, requested):
    pin = json.loads((HERE / "cubic-dependencies.json").read_bytes())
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
            with urlopen(Request(url, headers={"User-Agent":"local-artin-replay"}), timeout=30) as response:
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
        source = HERE / file if name in MODULES else SIBLING / file
        if not source.is_file() and name not in MODULES:
            source = older / file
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
    subprocess.run([sys.executable, "-B", str(HERE / "unit_dials.py")], check=True)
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
