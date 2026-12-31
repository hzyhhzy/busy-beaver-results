"""Check the three finite artifacts with Python 3.10+, one process at a time."""
from pathlib import Path
from hashlib import sha256
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
# Hash the LF form of the numbered table so checkout settings do not matter.
ARTIFACTS = [
    ("kscan107", 107, 88, 190, (475, 1374, 7305),
     "63b375e718ffc0006a7f0bea3479569c8d4fa12ecfed743263d532f1f0717a25"),
    ("spool108", 108, 93, 193, (475, 1378, 7175),
     "35145d2add80bd84338e84409fe9243720b007ef6095e59c4d812a20761f6903"),
    ("sentinel112", 112, 106, 207, (475, 1378, 7405),
     "d695ac926df4233cb0622e94ef1eb3bdaefac4120d688cefc4389e5e31bba0cb"),
]


def run(script):
    child = subprocess.run([sys.executable, "-I", "-B", script.name],
                           cwd=script.parent, capture_output=True, timeout=180)
    if child.returncode:
        sys.stdout.buffer.write(child.stdout)
        sys.stderr.buffer.write(child.stderr)
        raise SystemExit(f"{script.name} failed in {script.parent.name}")
    return child.stdout.decode("ascii").strip()


def table(folder, size, stop, digest):
    raw = (folder / "machine.tm").read_text("ascii")
    assert sha256(raw.encode("ascii")).hexdigest() == digest, folder.name
    rows = raw.splitlines()
    assert len(rows) == size
    halts = []
    for i, row in enumerate(rows):
        q, zero, one = row.split()
        assert q == str(i)
        for b, action in enumerate((zero, one)):
            assert re.fullmatch(r"[01][LR](?:[0-9]+|H)", action)
            if action[2:] == "H":
                halts.append((i, b, action))
            else:
                assert int(action[2:]) < size
    assert halts == [(stop, 0, "1RH")]


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for name, size, stop, partial, times, digest in ARTIFACTS:
        path = ROOT / name
        table(path, size, stop, digest)
        report = run(path / "verify.py")
        checks = dict(zip((8, 12, 16), times))
        assert f"checked {partial} partial states -> {size} working states" in report
        assert f"blank binary trial entrances {checks}" in report
        print(f"{name}: {2*size} actions, {partial} partial states, checkpoints {times}",
              flush=True)
        if name != "kscan107":
            print(run(path / "check_shuttle.py"), flush=True)
    print(run(ROOT / "scans.py"), flush=True)
    print(run(ROOT / "sentinel112" / "reference.py"), flush=True)
    print("Finite checks passed. No search for a halting time was run.")


if __name__ == "__main__":
    main()
