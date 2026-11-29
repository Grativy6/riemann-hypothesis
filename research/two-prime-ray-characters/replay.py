"""Rebuild the two-prime local character calculation from fresh research objects."""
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
PARENTS = [HERE.parent / name for name in ("local-artin-readings", "sextic-ray-descent",
                                         "selmer-bounding-ideal", "selmer-length-at-seventeen")]
MODULES = """
AuxiliaryFrames
TwoPrimeEmbeddings
LocalLogs289
PlaceBlocks
WeightedOrbits
PairCharacters
CompatiblePair
SplitPlaces
PrimeProbes
TwoFreeReadings
UniformizerBoundary
QuadraticOrientation
""".split()
THEOREMS = """
New.Selmer.ClassTransfer.Sextic.Ray.Site.cofactor_spec
New.Selmer.ClassTransfer.Sextic.Ray.Site.roots_simple
New.Selmer.ClassTransfer.Sextic.Ray.Site.roots_injective
New.Selmer.ClassTransfer.Sextic.Ray.Site.orientation
New.Selmer.ClassTransfer.Sextic.Ray.Site.root_power
New.Selmer.ClassTransfer.Sextic.Ray.Site.residue_of_generator
New.Selmer.ClassTransfer.Sextic.Ray.Site.first_powers
New.Selmer.ClassTransfer.Sextic.Ray.Site.second_powers
New.Selmer.ClassTransfer.Sextic.Ray.Site.lifted_root
New.Selmer.ClassTransfer.Sextic.Ray.Site.reduction_lift
New.Selmer.ClassTransfer.Sextic.Ray.Site.lift_injective
New.Selmer.ClassTransfer.Sextic.Ray.Site.padic_splits
New.Selmer.ClassTransfer.Sextic.Ray.Site.apply_root
New.Selmer.ClassTransfer.Sextic.Ray.Site.embedding_spec
New.Selmer.ClassTransfer.Sextic.Ray.Site.primitive
New.Selmer.ClassTransfer.Sextic.Ray.Site.residue_log_eq
New.Selmer.ClassTransfer.Sextic.Ray.Site.local_log_unit
New.Selmer.ClassTransfer.Sextic.Ray.Site.above_divides
New.Selmer.ClassTransfer.Sextic.Ray.Site.linear_diagonal
New.Selmer.ClassTransfer.Sextic.Ray.Site.block_diagonal
New.Selmer.ClassTransfer.Sextic.Ray.Site.input_principal
New.Selmer.ClassTransfer.Sextic.Ray.Site.input_congr
New.Selmer.ClassTransfer.Sextic.Ray.kept_at
New.Selmer.ClassTransfer.Sextic.Ray.Site.input_kept
New.Selmer.ClassTransfer.Sextic.Ray.orbit_zero
New.Selmer.ClassTransfer.Sextic.Ray.orbit_rotation
New.Selmer.ClassTransfer.Sextic.Ray.Site.entry_keep
New.Selmer.ClassTransfer.Sextic.Ray.Site.unit_entry
New.Selmer.ClassTransfer.Sextic.Ray.Site.prime_entry
New.Selmer.ClassTransfer.Sextic.Ray.site_value
New.Selmer.ClassTransfer.Sextic.Ray.product_local
New.Selmer.ClassTransfer.Sextic.Ray.unit_product
New.Selmer.ClassTransfer.Sextic.Ray.prime_product
New.Selmer.ClassTransfer.Sextic.Ray.rotate_readings
New.Selmer.ClassTransfer.Sextic.Ray.unit_equation
New.Selmer.ClassTransfer.Sextic.Ray.prime_equation
New.Selmer.ClassTransfer.Sextic.Ray.ray_iff_transfer
New.Selmer.ClassTransfer.Sextic.Ray.coordinates_bijective
New.Selmer.ClassTransfer.Sextic.Ray.Site.linear_at
New.Selmer.ClassTransfer.Sextic.Ray.Site.scalar_back
New.Selmer.ClassTransfer.Sextic.Ray.Site.local_diagonal
New.Selmer.ClassTransfer.Sextic.Ray.Site.slot_injective
New.Selmer.ClassTransfer.Sextic.Ray.Site.component_injective
New.Selmer.ClassTransfer.Sextic.Ray.Site.component_bijective
New.Selmer.ClassTransfer.Sextic.Ray.Site.same_input_at
New.Selmer.ClassTransfer.Sextic.Ray.named_divides
New.Selmer.ClassTransfer.Sextic.Ray.named_injective
New.Selmer.ClassTransfer.Sextic.Ray.Site.gen_pos
New.Selmer.ClassTransfer.Sextic.Ray.probe_allowed
New.Selmer.ClassTransfer.Sextic.Ray.Site.entry_probe
New.Selmer.ClassTransfer.Sextic.Ray.probe_value
New.Selmer.ClassTransfer.Sextic.Ray.recovered_parameters
New.Selmer.ClassTransfer.Sextic.Ray.two_free
New.Selmer.ClassTransfer.Sextic.Ray.separates_first
New.Selmer.ClassTransfer.Sextic.Ray.invisible_on_allowed_ideles
New.Selmer.ClassTransfer.Sextic.Ray.visible_on_uniformizer
New.Selmer.ClassTransfer.Sextic.Ray.only_trivial_fits
New.Selmer.ClassTransfer.Sextic.Ray.delta_square
New.Selmer.ClassTransfer.Sextic.Ray.one_global_sign
New.Selmer.ClassTransfer.Sextic.Ray.delta_under_embedding
New.Selmer.ClassTransfer.Sextic.Ray.orientation_of_each_place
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
            with urlopen(Request(url, headers={"User-Agent":"two-prime-ray-replay"}), timeout=30) as response:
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
    subprocess.run([sys.executable, "-B", str(HERE / "orbit_checks.py")], check=True)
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
