"""Rebuild the plain TSV index. Derivations and assumptions are in the linked proofs."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROOFS = {'q5': 'proof', 'row5': 'proof', 'wide': 'mixed', 'sixfold': 'bridge'}
Q5 = 'q(5)'
Q53 = 'q(5,3)'
Q55 = 'q(5,5)'
Q563 = 'q(5,q(6,3))'
Q663 = 'q(6,q(6,3))'
ENDPOINTS = {
    **dict.fromkeys('q5 square repeat octet eight pair'.split(), Q5),
    **dict.fromkeys('row5 cursor four front shift history compact sentinel'.split(), Q53),
    'seven': 'q(6,3)',
    'triple': '[q(5,3)+1,q(5)]',
    'solo': '[q(6,3)-1,q(5,3)]',
    'turn': Q663, 'tail': Q663, 'wide': Q563, 'sixfold': Q563,
    'lower': 'min n: (((5 * 6) * 5) * 3) * 4 != 0',
    'bridge-3x10': Q55, 'bridge-4x7': Q563,
    'cascade-4x8': 'min n: ((5 * 6) * 5) * 8 != 0',
    'cascade-4x9': 'q(5,q(5,3))',
    'cascade-4x10': 'q^7(5)',
    'compose-4x9': '(q^3(5),q^4(5))',
    'compose-4x10': '(q^62(5),q^63(5))',
}
CANDIDATES = {
    'cursor-9x3', 'turn-7x4', 'triple-7x4', 'solo-5x5', 'sixfold-5x6',
    'bridge-4x7', 'cascade-4x8', 'tail-3x9', 'lower-3x10',
}


def entries():
    for kind in ('ordered', 'multicolor'):
        for path in sorted((ROOT / kind).glob('*/certificate.json')):
            machine = path.parent
            name = machine.name
            family, size = name.split('-')
            spec = json.loads(path.read_text(encoding='utf-8'))
            states, symbols = spec['states'], spec['symbols']
            assert size == f'{states}x{symbols}'
            if family == 'mixed':
                endpoint = {2: Q55, 6: Q563}[spec['sixes']]
            else:
                endpoint = ENDPOINTS.get(name) or ENDPOINTS[family]
            proof = PROOFS.get(family, family)
            if family == 'triple':
                proof = 'triple-criterion'
            proof = f'{kind}/{proof}.zh-CN.md'
            assert (ROOT / proof).is_file()
            assert (machine / 'transitions.txt').is_file()
            text = (machine / 'machine.txt').read_text(encoding='ascii').strip()
            status = 'additional'
            if name in CANDIDATES:
                status = 'unranked pair' if symbols == 4 else 'selected'
            yield (symbols, states, name, status, endpoint, proof, f'{kind}/{name}', text)


def render():
    rows = sorted(entries())
    assert len(rows) == 61 and len({r[7] for r in rows}) == len(rows)
    for k in range(3, 11):
        sizes = [n for s, n, *_ in rows if s == k]
        assert {n for s, n, name, *_ in rows if s == k and name in CANDIDATES} == {min(sizes)}
    assert {r[2] for r in rows if r[3] != 'additional'} == CANDIDATES
    columns = 'symbols states name selection endpoint proof directory machine'.split()
    return ''.join('\t'.join(map(str, row)) + '\n' for row in [columns] + rows)


if __name__ == '__main__':
    (ROOT / 'machines.tsv').write_text(render(), encoding='ascii', newline='\n')
