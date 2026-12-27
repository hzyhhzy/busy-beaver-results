"""Check tables and source manifests. Pass --coq to rebuild in fresh directories."""
import argparse
import csv
import hashlib
import re
import subprocess
import sys
import tempfile
import zipfile
from contextlib import ExitStack
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GROUPS = {
    10: ("wikiten", "X-0RD"),
    11: ("champions", "Ember-G", "Ember-J"),
    12: ("thread", "Thread12"),
    13: ("cord", "Cord13"),
    14: ("valve", "Chime14", "Bell14"),
}


def check(n, coq, work):
    key, *names = GROUPS[n]
    folder = ROOT / "checks" / key
    report = (folder / "checked.txt").read_text(encoding="utf-8")
    with (ROOT / "champions.tsv").open(encoding="utf-8") as f:
        tables = {r["local_name"]: r["table"] for r in csv.DictReader(f, delimiter="\t")
                  if int(r["states"]) == n and r["group"] == "candidate"}
    for name in names:
        table = (ROOT / "machines" / (name + ".txt")).read_text().strip()
        if tables[name] != table or table not in report or table.count("Z") != 1:
            raise ValueError(name)
        if len(table.split("_")) != n or not re.fullmatch(
                rf"(?:[01][LR][A-{chr(64+n)}Z]){{2}}(?:_(?:[01][LR][A-{chr(64+n)}Z]){{2}})*", table):
            raise ValueError(table)
    manifest = (folder / "patched.sha256").read_bytes()
    if hashlib.sha256(manifest).hexdigest() not in report:
        raise ValueError(key)
    with ExitStack() as stack:
        if n == 10:
            archive = stack.enter_context(zipfile.ZipFile(folder / "sources.zip"))
        if coq:
            dest = (work / key / "src").resolve() if work else Path(stack.enter_context(tempfile.TemporaryDirectory()))
            if work:
                dest.mkdir(parents=True, exist_ok=False)
            (dest / "patched.sha256").write_bytes(manifest)
        for line in manifest.decode("ascii").splitlines():
            digest, rel = line.split()
            if not re.fullmatch(r"\w+/\w+\.v", rel):
                raise ValueError(rel)
            if n == 10:
                data = archive.read(rel)
                if rel == "Clock/WikiTen.v" and data != (folder / "WikiTen.v").read_bytes():
                    raise ValueError(rel)
            elif n == 11 and rel == "Higher/Firm.v":
                data = (folder / "Firm.v").read_bytes()
            else:
                data = (ROOT / "coq" / rel).read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(rel)
            if coq:
                path = dest / rel
                path.parent.mkdir(exist_ok=True)
                path.write_bytes(data)
        print(n, *names, len(manifest.splitlines()), "sources verified", flush=True)
        if not coq:
            return
        cmd = [sys.executable, "-B", str(folder / "replay_review.py"), "--source", str(dest)]
        if work:
            cmd.extend(["--output", str(dest.parent / "build")])
        subprocess.run(cmd, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coq", action="store_true")
    parser.add_argument("--work", type=Path, help="Keep sources and Coq logs under this directory")
    parser.add_argument("--states", nargs="+", type=int, choices=GROUPS, default=list(GROUPS))
    args = parser.parse_args()
    for count in args.states:
        check(count, args.coq, args.work)
