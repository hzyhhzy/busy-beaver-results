"""Audit the comparison sheet and output a five-column Wiki draft on request.

No network access. The snapshot in records.tsv is keyed to Champions 13111.
The finite checks support the proofs, they do not simulate the full runs.
"""
from collections import Counter
import argparse
import csv
import re

from verify import HERE, load

SOURCE = 'https://github.com/hzyhhzy/busy-beaver-results/blob/codex/multicolor-e0/multicolor-e0/'
WIKI = 'https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13111'
ADDITIONS = {'Tri12x3', 'Column11x3', 'Long3x10'}
VARIANTS = {
    'Return9x3': ('Wiki9x3', ('H', 0), (1, -1, 'A'), (0, 1, 'D')),
    'Delay4x5': ('Wiki4x5', ('A', 4), (2, -1, 'C'), (4, -1, 'C')),
}
ORIGINALS = {'Wiki7x3', 'Wiki8x3', 'Wiki5x4', 'Wiki3x6', 'Wiki2x8', 'Wiki2x9', 'Wiki2x10'}


def read(name):
    return (HERE / name).read_text(encoding='utf-8').strip()


def read_rows():
    with (HERE / 'records.tsv').open(encoding='utf-8', newline='') as source:
        return list(csv.DictReader(source, delimiter='\t'))


def check_tables(rows):
    assert Counter(r['category'] for r in rows) == dict(replace=13, add=3, variant=2, proof=7)
    assert len({(r['states'], r['colors']) for r in rows}) == len(rows)
    assert read('Tri12x3.txt') == read('../multicolor/tri/tri12.txt')
    assert read('Quad7x4.txt') == read('../multicolor/quad/quad7.txt')
    for row in rows:
        name = row['name']
        cat = row['category']
        n, m = int(row['states']), int(row['colors'])
        assert name.endswith(f'{n}x{m}') and 3 <= m <= 10
        assert load(name) and read(name+'.txt') == row['machine']
        assert read(row['proof']).startswith('# ')
        assert row['bound_tex'].startswith('f_')
        assert not re.search(r'\\theta|g\^|[A-Z]', row['bound_tex'])
        assert (cat == 'add') == (name in ADDITIONS)
        assert (cat == 'proof') == (name in ORIGINALS)
        assert (cat == 'variant') == (name in VARIANTS)
        for key in ('wiki_bound_tex', 'wiki_machine', 'wiki_credit'):
            assert (row[key] == '-') == (cat == 'add')
        if cat == 'add':
            continue
        prev = row['wiki_machine']
        assert len(prev.split('_')) == n and all(len(s) == 3*m for s in prev.split('_'))
        assert (row['machine'] == prev) == (cat == 'proof')
        credit = 'ctpoyo and GPT 6.3 Astra'
        if name in ('Wiki2x8', 'Wiki2x9'):
            credit = 'ctpoyo and GPT Astra'
        if name == 'Carry8x4':
            credit = 'roromachine14'
        assert row['wiki_credit'] == credit
        if cat == 'variant':
            origin, key, before, after = VARIANTS[name]
            assert read(origin+'.txt') == prev
            old = load(origin)
            new = load(name)
            assert old.keys() == new.keys()
            assert [edge for edge in old if old[edge] != new[edge]] == [key]
            assert old[key] == before and new[key] == after


def wiki_draft(rows):
    yield '<!-- Draft only. Compare with ' + WIKI + ' before editing. -->'
    yield '<!-- Retain the original discovery links for unchanged machines. -->'
    yield '{| class="wikitable"'
    yield '! Domain !! Runtime !! Champions !! Discovered by !! Verification'
    for row in rows:
        cat, name, credit = row['category'], row['name'], row['wiki_credit']
        if cat == 'variant':
            q, sym = VARIANTS[name][1]
            credit += f" (original), [{SOURCE}{row['proof']} {q}{sym} variant]"
        elif cat == 'add' and name == 'Tri12x3':
            credit = '[https://github.com/hzyhhzy/busy-beaver-results/tree/204f9722537af795bcc00ba078397cf4a4d5b2ee/multicolor/tri hzyhhzy, Tri12]'
        elif cat in ('replace', 'add'):
            credit = '[' + SOURCE + name + '.txt hzyhhzy repository]'
        proof = '[' + SOURCE + row['proof'] + ' ' + ('Stronger bound' if cat == 'proof' else 'Proof') + ']'
        yield '|-'
        yield f"| BB({row['states']},{row['colors']})"
        yield '| <math>>' + row['bound_tex'] + '</math>'
        yield '| <code>' + row['machine'] + '</code>'
        yield '| ' + credit
        yield '| ' + proof + '. Not independently verified.'
    yield '|}'


def check_markdown(rows):
    for filename in ('README.md', 'records.zh-CN.md'):
        doc = read(filename)
        for row in rows:
            link = '(' + row['name'] + '.txt)'
            found = [s for s in doc.splitlines() if s.startswith('|') and link in s]
            assert len(found) == 1, (filename, row['name'])
            line = found[0]
            assert row['bound_tex'] in line and '(' + row['proof'] + ')' in line, line
            if filename == 'records.zh-CN.md' and row['category'] != 'add':
                assert row['wiki_bound_tex'] in line and row['wiki_credit'] in line, line
    for filename in ('../README.md', '../README.zh-CN.md'):
        doc = read(filename)
        for row in rows:
            machine = '(multicolor-e0/' + row['name'] + '.txt)'
            lines = [s for s in doc.splitlines() if s.startswith('|') and machine in s]
            bound = f"$BB({row['states']},{row['colors']})>{row['bound_tex']}$"
            assert len(lines) == 1 and bound in lines[0], (filename, machine)
            assert '(multicolor-e0/' + row['proof'] + ')' in lines[0]
    for path in HERE.rglob('*.md'):
        doc = path.read_text(encoding='utf-8')
        for target in re.findall(r'\]\(([^()\s]+)\)', doc):
            if target.startswith(('https://', 'http://', '#')):
                continue
            rel = target.split('#')[0]
            assert (path.parent / rel).exists(), (path.name, target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--wiki', action='store_true', help='print a MediaWiki draft to standard output')
    args = parser.parse_args()
    rows = read_rows()
    check_tables(rows)
    if args.wiki:
        print('\n'.join(wiki_draft(rows)))
    else:
        check_markdown(rows)
        assert '\n'.join(wiki_draft(rows)) == read('records.mediawiki')
        print(f'Checked {len(rows)} rows, both historical tables, proof links and Wiki draft.')


if __name__ == '__main__':
    main()
