"""Run all standard-library verification programs from any working directory."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TESTS = [
    'catalog.py', 'verify.py', 'ordinals.py', 'bounds.py', 'forest_input.py',
    'family.py', 'lengths.py', 'four_five.py', 'three_six.py', 'five_four.py', 'eight.py', 'seven.py',
    'nine.py', 'two_eight.py', 'two_state.py', 'search/tail.py',
    'search/gate.py', 'search/carry.py', 'search/rebuild.py --check',
]


def main():
    if sys.version_info < (3, 10):
        raise SystemExit('Use Python 3.10 or newer.')
    for i, command in enumerate(TESTS, 1):
        print(f'[{i}/{len(TESTS)}] {command}', flush=True)
        subprocess.run([sys.executable, '-B', *command.split()], cwd=HERE, check=True)
    print(f'All {len(TESTS)} finite checks passed.')


if __name__ == '__main__':
    main()
