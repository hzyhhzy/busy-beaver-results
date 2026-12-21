"""Check the catalogue and run the published finite checks, with optional C++ replay."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from catalog import ROOT, render


def python(path, *args):
    return [sys.executable, '-B', str(ROOT / path), *args]


def check_script(path, verbose):
    print('Checking', path, flush=True)
    result = subprocess.run(python(path), cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if verbose or result.returncode:
        print(result.stdout, end='', flush=True)
    result.check_returncode()
    return result.stdout


def expected_replays():
    lines = subprocess.check_output(python('ordered/verify.py', '--direct-input'),
                                    cwd=ROOT, text=True)
    expected = []
    names = set()
    for line in lines.splitlines():
        name, code, state, count, *goals = line.split()
        path = ROOT / 'ordered' / name
        assert name not in names and code == (path / 'machine.txt').read_text().strip()
        names.add(name)
        spec = json.loads((path / 'certificate.json').read_text())
        trials = spec['blank_trials']
        # The width-6 staging point is checked in Python. For the solo machine
        # the following trials have a different target state.
        if name == 'solo-5x5':
            trials = trials[1:]
        assert int(count) == len(trials) == len(goals)
        for stage, (goal, trial) in enumerate(zip(goals, trials), 1):
            width, steps, left, *prefix = trial
            # history-7x4 records the current word origin, following old data.
            if prefix:
                assert name == 'history-7x4' and goal.startswith(prefix[0] + '@')
                left -= len(prefix[0])
            expected.append(f"{name} stage {stage} {goal.replace('@', '')} {steps} {left}")
    assert names == {p.parent.name for p in (ROOT / 'ordered').glob('*/certificate.json')}
    return lines, expected


def compare(actual, expected):
    rows = actual.splitlines()
    assert len(rows) == len(expected), (len(rows), len(expected))
    for got, wanted in zip(rows, expected):
        assert got == wanted, (got, wanted)
    print('Complete tape, state, step and position matches:', len(expected))


def main():
    if not __debug__:
        raise SystemExit('Run without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path, help='Path to the compiled ordered/direct.cpp program')
    parser.add_argument('--verbose', action='store_true', help='Print the output of all subchecks')
    args = parser.parse_args()

    index = render()
    assert (ROOT / 'machines.tsv').read_text(encoding='ascii') == index, 'Run catalog.py'
    print('Unique indexed machines:', len(index.splitlines()) - 1)
    for kind in ('ordered', 'multicolor'):
        output = check_script(f'{kind}/verify.py', args.verbose)
        names = {x.split()[0] for x in output.splitlines() if x}
        listed = {f.parent.name for f in (ROOT / kind).glob('*/certificate.json')}
        assert listed <= names, sorted(listed - names)
    for script in sorted((ROOT / 'alternatives').glob('*.py')):
        check_script(script.relative_to(ROOT), args.verbose)
    for script in ['ordered/q16_q17.py', 'binary/row6.py', 'binary/windows.py']:
        check_script(script, args.verbose)

    lines, expected = expected_replays()
    if args.replay:
        print('Replaying the ordered programs from blank tape', flush=True)
        actual = subprocess.check_output([str(args.replay.resolve())], input=lines, text=True)
        compare(actual, expected)
    else:
        print('C++ replay skipped. Use --replay with a compiled copy of ordered/direct.cpp.')
    print('Finite checks passed.')


if __name__ == '__main__':
    main()
