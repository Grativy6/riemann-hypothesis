"""Rebuild the principal-idele and arithmetic Frobenius calculations."""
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
                                         "selmer-bounding-ideal", "selmer-length-at-seventeen", "two-prime-ray-characters")]
MODULES = """
UnitTransport
PrincipalData
PrincipalElements
SecondDigit
ClearedIdeles
UniformizerRows
FrobeniusSign
""".split()
THEOREMS = """
New.Selmer.ClassTransfer.Sextic.Ray.Site.integerMap_coe
New.Selmer.ClassTransfer.Sextic.Ray.Site.transported_unit
New.Selmer.ClassTransfer.Sextic.Ray.Principal.signed_norm
New.Selmer.ClassTransfer.Sextic.Ray.Principal.lift_reduces
New.Selmer.ClassTransfer.Sextic.Ray.Principal.lift_mod_square
New.Selmer.ClassTransfer.Sextic.Ray.Principal.marking
New.Selmer.ClassTransfer.Sextic.Ray.Principal.local_nonzero
New.Selmer.ClassTransfer.Sextic.Ray.Principal.digit_power
New.Selmer.ClassTransfer.Sextic.Ray.Principal.first_digit_control
New.Selmer.ClassTransfer.Sextic.Ray.Principal.norm_identity
New.Selmer.ClassTransfer.Sextic.Ray.Principal.integral_product
New.Selmer.ClassTransfer.Sextic.Ray.Principal.alpha_value
New.Selmer.ClassTransfer.Sextic.Ray.Principal.integral_unit_off
New.Selmer.ClassTransfer.Sextic.Ray.Principal.alpha_at
New.Selmer.ClassTransfer.Sextic.Ray.Principal.actual_second_digit
New.Selmer.ClassTransfer.Sextic.Ray.Principal.factor_nonzero
New.Selmer.ClassTransfer.Sextic.Ray.Principal.local_factor
New.Selmer.ClassTransfer.Sextic.Ray.Principal.local_reading
New.Selmer.ClassTransfer.Sextic.Ray.Principal.position_of_divides
New.Selmer.ClassTransfer.Sextic.Ray.Principal.single_value
New.Selmer.ClassTransfer.Sextic.Ray.Principal.marked_value
New.Selmer.ClassTransfer.Sextic.Ray.Principal.marked_away
New.Selmer.ClassTransfer.Sextic.Ray.Principal.cleared_everywhere
New.Selmer.ClassTransfer.Sextic.Ray.Principal.input_marked
New.Selmer.ClassTransfer.Sextic.Ray.Principal.entry_cleared
New.Selmer.ClassTransfer.Sextic.Ray.Principal.cleared_reading
New.Selmer.ClassTransfer.Sextic.Ray.Principal.fit_forces_graph
New.Selmer.ClassTransfer.Sextic.Ray.Principal.global_uniformizer
New.Selmer.ClassTransfer.Sextic.Ray.Principal.named_residue_size
New.Selmer.ClassTransfer.Sextic.Ray.Principal.rational_is_uniformizer
New.Selmer.ClassTransfer.Sextic.Ray.Principal.chosen_frobenius
New.Selmer.ClassTransfer.Sextic.Ray.Principal.arithmetic_frobenius_pair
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
            with urlopen(Request(url, headers={"User-Agent":"principal-uniformiser-replay"}), timeout=30) as response:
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
    subprocess.run([sys.executable, "-B", str(HERE / "principal_checks.py")], check=True)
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
