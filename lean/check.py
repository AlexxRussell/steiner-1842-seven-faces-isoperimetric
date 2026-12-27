"""Compile the seven-face theorem with stock Lean, then replay the proof objects."""

from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic


ROOT = Path(__file__).resolve().parent
EXPECTED = {
    "steiner_full", "Seven.seven_faces", "Seven.planar_seven_faces",
    "Seven.steiner_seven_facets", "Seven.fixed_surface_area",
    "Seven.steiner_pentagonal_prism", "Seven.surface_eq_facetArea", "Seven.local_certified",
}
STATEMENT_SHA256 = "0f55e9ce4e35f643a42d476e2098f41b465f6d142b586ce08c49976a905b55a7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def paths():
    return [*ROOT.glob("*.lean"), *(ROOT / "Seven").rglob("*.lean"),
            *(ROOT / "Isoperimetric").rglob("*.lean")]


def hashes():
    return {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest() for p in paths()}


def source(mod):
    return ROOT / (mod.replace(".", "/") + ".lean")


def module_order():
    order = []
    active = set()

    def visit(mod):
        if mod in order or mod.split(".")[0] in {"Mathlib", "Init", "Std"}:
            return
        if mod in active or not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", mod):
            raise SystemExit("Invalid module or import cycle at " + mod)
        active.add(mod)
        for child in re.findall(r"^(?:public )?import ([A-Za-z_0-9.]+)",
                                source(mod).read_text(encoding="utf-8"), re.M):
            visit(child)
        order.append(mod)
        active.remove(mod)

    visit("Verify")
    return order


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                    help="prebuilt packages matching lake-manifest.json")
    ap.add_argument("--quick", action="store_true",
                    help="compile with the kernel and check axioms, omitting leanchecker")
    args = ap.parse_args()
    start = monotonic()
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    tools = Path(prefix) / "bin"
    version = subprocess.check_output([tools / "lean", "--version"], cwd=ROOT, text=True).strip()
    print(version, flush=True)
    if not version.startswith("Lean (version 4.33.1,"):
        raise SystemExit("Expected Lean 4.33.1")
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    libs = []
    for pkg in packages:
        p = args.packages.resolve() / pkg["name"]
        if (p / ".git").exists():
            rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=p, text=True).strip()
            if rev != pkg["rev"]:
                raise SystemExit("Revision mismatch for " + pkg["name"])
        lib = p / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    if not any((p / "Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.olean").is_file()
               for p in libs):
        raise SystemExit("Missing Mathlib build. Use lake exe cache get or specify --packages.")
    sources = hashes()
    if sources != json.loads((ROOT / "sources.json").read_text()):
        raise SystemExit("Source list or content differs from sources.json")
    statement = (ROOT / "statement.txt").read_bytes()
    if sha256(statement).hexdigest() != STATEMENT_SHA256:
        raise SystemExit("The separately frozen theorem type has changed")
    order = module_order()
    if set(sources) != {source(mod).relative_to(ROOT).as_posix() for mod in order}:
        raise SystemExit("The imported source set differs from the files on disk")
    with TemporaryDirectory(prefix="seven-lean-") as tmp:
        build = Path(tmp)
        env = os.environ.copy()
        env["PATH"] = str(tools) + os.pathsep + env["PATH"]
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [build, *libs])
        env["LEAN_NUM_THREADS"] = "2"

        def run(*argv):
            proc = subprocess.run(argv, cwd=build, env=env, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, timeout=3600)
            if proc.stdout:
                print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            return proc.stdout

        for n, mod in enumerate(order, 1):
            print(f"Compiling {n}/{len(order)}  {mod}", flush=True)
            olean = build / (mod.replace(".", "/") + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            message = run(tools / "lean", "-DwarningAsError=true", "-t0", "-j2",
                          "-R", ROOT, "-o", olean, source(mod))
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", message)
        if {name for name, _ in reports} != EXPECTED or len(reports) != len(EXPECTED):
            raise SystemExit("Missing or unexpected axiom reports in Verify.lean")
        for name, items in reports:
            deps = {s.strip() for s in items.split(",") if s.strip()}
            if not deps.issubset(ALLOWED):
                raise SystemExit(f"Unexpected axioms for {name}  {sorted(deps - ALLOWED)}")
        name = "RefereeIndependentCheck"
        referee = build / (name + ".lean")
        referee.write_text(
            "import Verify\n\nnamespace RefereeIndependentCheck\n\n"
            "theorem frozen_target_binding : " + statement.decode().strip() + " :=\n"
            "  steiner_full\n\nend RefereeIndependentCheck\n\n"
            "#print axioms RefereeIndependentCheck.frozen_target_binding\n", encoding="utf-8")
        output = run(tools / "lean", "-DwarningAsError=true", "-t0", "-j2", "-R", build,
                     "-o", build / (name + ".olean"), referee)
        dep = re.findall(r"'RefereeIndependentCheck\.frozen_target_binding' depends on axioms:\s*"
                         r"\[([^\]]*)\]", output)
        if len(dep) != 1 or not {s.strip() for s in dep[0].split(",") if s.strip()} <= ALLOWED:
            raise SystemExit("Unexpected dependencies in the independent check")
        if not args.quick:
            for n, mod in enumerate(order, 1):
                print(f"Replaying {n}/{len(order)}  {mod}", flush=True)
                run(tools / "leanchecker", mod)
            for mod in ["Verify", "RefereeIndependentCheck"]:
                print("Fresh replay", mod, flush=True)
                run(tools / "leanchecker", "--fresh", mod)
    if sources != hashes():
        raise SystemExit("Sources changed during verification")
    print("Compilation and axiom checks passed." if args.quick else
          "Compilation, axiom checks and kernel replay passed.")
    print(f"{len(order)} modules in {monotonic()-start:.1f} seconds.")


if __name__ == "__main__":
    main()
