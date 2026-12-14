"""Build BB208 from source with one Lean worker and check the theorem audit."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
VERSION = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
TARGET = "BB208"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORTS = {
    "BBZ.Binary.code_checked", "BBZ.Printer.emitted_bits", "BBZ.root_good",
    "BBZ.Printer.blank_halts", "BBZ.machine", "BBZ.bb208", "BBZ.large_input",
    "BBZ.comparison", "BBZ.dominance", "BBZ.Fast.not_provable",
    "BBZ.Paths.hierarchy", "BBZ.Paths.bounded_embedding",
}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def check_machine():
    """Compare both actions of every state and the packed constant to machine.tm."""
    rows = (HERE.parent / "machine.tm").read_text(encoding="ascii").splitlines()
    src = (HERE / "Machine.lean").read_text(encoding="utf-8")
    row = r"^  \((left|right) ([01]) (halt|\d+), (left|right) ([01]) (halt|\d+)\)[,\]] -- (\d+)$"
    pairs = re.findall(row, src, re.MULTILINE)
    require(len(rows) == len(pairs) == 208, "expected 208 states")
    packed = 0
    for i, (line, pair) in enumerate(zip(rows, pairs)):
        state, *ops = line.split()
        require(state == pair[-1] == str(i) and len(ops) == 2, f"bad row {i}")
        for b, op in enumerate(ops):
            move, write, target = pair[3*b:3*b+3]
            q = 208 if target == "halt" else int(target)
            require(q <= 208, f"invalid destination in row {i}")
            action = write + move[0].upper() + ("H" if target == "halt" else target)
            require(op == action, f"different transition in row {i} on {b}")
            packed |= (4*q + 2*(move == "right") + int(write)) << (10*(2*i+b))
    numeral = re.search(r"def code : Nat :=\s*(0x[0-9a-f]+)", src)
    require(numeral and packed == int(numeral.group(1), 16), "incorrect packed program")
    print("machine.tm matches all 416 transitions and the packed program", flush=True)


def modules():
    order = []
    active = set()

    def visit(name):
        if name == "Std" or name in order:
            return
        require(name not in active, f"cyclic import at {name}")
        active.add(name)
        source = (HERE / (name + ".lean")).read_text(encoding="utf-8")
        for dep in re.findall(r"^import (\w+)$", source, re.MULTILINE):
            visit(dep)
        active.remove(name)
        order.append(name)

    visit(TARGET)
    require(set(order) == {p.stem for p in HERE.glob("*.lean")}, "unexpected source files")
    return order


def check(lean, directory, replay):
    env = dict(os.environ, LEAN_PATH=str(directory), LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1")
    opts = dict(env=env, cwd=HERE, text=True, encoding="utf-8")
    version = subprocess.check_output([lean, "--version"], timeout=45, **opts)
    require(f"version {VERSION}," in version, f"expected Lean {VERSION}, got {version.strip()}")
    print(version.strip(), flush=True)
    plan = modules()
    checked = set()
    for index, name in enumerate(plan, 1):
        print(f"[{index}/{len(plan)}] {name}", flush=True)
        result = subprocess.run(
            [lean, "-j1", "-s65536", "-M3072", "-DwarningAsError=true",
             "-o", directory / (name + ".olean"), name + ".lean"],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300, **opts)
        if result.stdout:
            print(result.stdout.rstrip(), flush=True)
        require(result.returncode == 0, f"compilation failed for {name}")
        for theorem, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout):
            require(set(deps.split(", ")) <= ALLOWED, f"unexpected axiom in {theorem}")
            checked.add(theorem)
        checked.update(re.findall(r"'([^']+)' does not depend on any axioms", result.stdout))
    require(REPORTS <= checked, f"missing axiom reports: {sorted(REPORTS - checked)}")
    if replay:
        # Run the toolchain's checker through lean so the job limit and stack
        # setting also apply to replay. Never scan the whole search path as a target.
        source = lean.parent.parent / "src" / "lean" / "LeanChecker.lean"
        require(source.is_file(), "replay requires the Lean distribution with sources")
        subprocess.run([lean, "-j1", "-s65536", "-M4096", "--run", source, "-v", "--fresh", TARGET],
                       timeout=1800, check=True, **opts)
    print(f"Verified {len(plan)} modules and {len(REPORTS)} theorem reports.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="toolchain bin directory, if not using Elan")
    parser.add_argument("--replay", action="store_true", help="also replay BB208 in a fresh kernel environment")
    args = parser.parse_args()
    check_machine()
    if args.lean_bin:
        bindir = args.lean_bin.resolve()
    else:
        require(shutil.which("lean"), "install Elan or specify --lean-bin")
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, text=True)
        bindir = Path(prefix.strip()) / "bin"
    lean = bindir / ("lean.exe" if os.name == "nt" else "lean")
    with tempfile.TemporaryDirectory(prefix="bb208-") as directory:
        check(lean, Path(directory), args.replay)


if __name__ == "__main__":
    main()
