"""Rebuild the paired precision and full two-prime Selmer calculation."""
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
PARENTS = [HERE.parent / name for name in ['local-artin-readings', 'sextic-ray-descent', 'selmer-bounding-ideal', 'selmer-length-at-seventeen', 'two-prime-ray-characters', 'principal-uniformisers', 'individual-uniformisers', 'normalized-character-return', 'two-probe-selmer', 'tame-selector', 'changing-a-slope']]
MODULES = """
DepthWitness
ImageBalance
BothPrimes
Fifty
KernelLocal
BadPlaces
MatchingInertia
AdelicGluing
FullRay
FullReadout
ActualExceptions
ActualTwoPrime
LegacyRoomCheck
FrobeniusReadings
AnyMark
""".split()
THEOREMS = """
Hearthline.PairedTilting.Witness.from_orders
Hearthline.PairedTilting.Witness.unique_at_odd
Hearthline.PairedTilting.Witness.two_at_even
Hearthline.PairedTilting.Witness.squared_modulus_peaks
Hearthline.TiltingImage.old_balance
Hearthline.TiltingImage.bad_iff
Hearthline.TiltingImage.image_with_section
Hearthline.TiltingImage.bad_with_section_iff
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.match_at
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.scaled_sum_equations
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.sum_equations
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.projective_commutator
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.transfer_injective
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.second_in_first_frame
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.shifted_commutator
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.commutator_determinant
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.projective_site_coordinates
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.both_site_coordinates
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.projective_ties_kill_family
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both.both_prime_ties_kill_family
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.quadratic_pair
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.scalar_law
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.at_normalizer
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.normalized_restriction
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.continuous_restriction
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.zero_via_conjugation
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.strict_at_chosen
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.strict_kernel
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.inertia_at_normalizing_place
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.kernel_at_five
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.tame_sides
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.outside_support_prime
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.prescribed_pair
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.match_one_site
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.global_cont
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.product_cont
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.component_symbol
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.unit_symbol
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.glue_components
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.every_class_realizes
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.complete_two_prime_cut
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.as_line
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.no_invisible
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.tame_bijective
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.readoutEquiv
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.full_length
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.tame_kernel
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.sharp_first
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.distinct_sites
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.actual_allowance
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.at_record
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.actual_two_ties_zero
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.no_exception_after_second
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.named_complete
Hearthline.PairedTilting.earlier_room
Hearthline.SelmerReadings.attainable_pair
Hearthline.SelmerReadings.at_later_prime
Hearthline.SelmerReadings.twoRecords
Hearthline.SelmerReadings.exists_tied_pair_iff
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.markedRead
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.zero_on_support_of_pair
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.marked_bijective
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.sideRead
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.otherSideEquiv
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.zero_tie_on_module
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.distinguished_zero
New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete.norm_depth_iff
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
            with urlopen(Request(url, headers={"User-Agent":"selmer-paired-precision-replay"}), timeout=30) as response:
                data = response.read()
        if sha256(data).hexdigest() != digest:
            raise ValueError("Unexpected source at " + file)
        (prepared / file).write_bytes(data)
    return prepared


def adapt_earlier_room(checkout, older):
    line = (checkout / "src/New/Congruences/Selmer/Line.lean").read_text(encoding="utf8")
    if "toNat ⌈/⌉ 2" not in line:
        print("Using the original coefficient-field condition and original predecessor files.", flush=True)
        return
    patches = json.loads((HERE / "legacy-room-inputs.json").read_bytes())
    target = older.parent / "room-adaptations"
    target.mkdir()
    for name, spec in patches.items():
        folder = older if spec["folder"] == "older-cubic" else HERE.parent / spec["folder"]
        raw = (folder / (name + ".lean")).read_bytes()
        if sha256(raw).hexdigest() != spec["original_sha256"]:
            raise ValueError("Unexpected historical source for " + name)
        source = raw.decode("utf8")
        if source.count(spec["old_line"]) != 1:
            raise ValueError("Historical room proof not identified in " + name)
        changed = "import LegacyRoomCheck\n" + source.replace(spec["old_line"], spec["new_line"])
        (target / (name + ".lean")).write_text(changed, encoding="utf8")
    print("Reused the original large-field choices through earlier_room in CubicExistence and NamedDatum.", flush=True)


def dependency_order(older):
    ordered = {}
    external = set()

    def visit(name):
        if name in ordered:
            return
        file = name + ".lean"
        sources = [p / file for p in [HERE, *PARENTS, older] if (p / file).is_file()]
        override = older.parent / "room-adaptations" / file
        if override.is_file():
            sources = [override]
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
    subprocess.run([sys.executable, "-B", str(HERE / "paired_checks.py")], check=True)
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
        adapt_earlier_room(checkout, earlier)
        output = temp / "oleans"
        output.mkdir()
        _, external = dependency_order(earlier)
        subprocess.run(["lake","build",*sorted(external)],cwd=checkout,check=True)
        subprocess.run(["lake","env",sys.executable,str(Path(__file__).resolve()),"--inside",
                        str(output),str(earlier)],cwd=checkout,check=True)


if __name__ == "__main__":
    main()
