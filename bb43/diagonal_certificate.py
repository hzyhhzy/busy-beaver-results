"""Check ordinary two-row BM4 ancestor covers using small, explicit [0]/[1] paths.

No search or evaluation of the enormous diagonal lengths is needed.
"""

from collections.abc import Sequence
from functools import cache

Column = tuple[int, int]

# Preorder positions of the twelve cores, numbered from zero.
D14_CORE_POSITIONS = (
    0, 12731080, 17943530, 19620100, 20065472, 20166414,
    20186361, 20189871, 20190424, 20190508, 20190520, 20190526,
)


def fundamental(matrix: Sequence[Column], index: int) -> list[Column]:
    result = list(matrix[:-1])
    a, b = matrix[-1]
    if not a or not index:
        return result
    lowest = a
    for cut in range(len(matrix) - 2, -1, -1):
        d, s = matrix[cut]
        if d < lowest:
            if b == 0 or s < b:
                shift = a - d if b else 0
                for copy in range(1, index + 1):
                    result.extend((x + copy * shift, y) for x, y in matrix[cut:-1])
                return result
            lowest = d
    raise ValueError("missing control parent")


def build_witness(cores: int, guards: int, seed: int, private_chain: bool):
    # The source has cores 0,...,cores. Guards either have second labels all
    # zero (siblings) or form a private diagonal chain at each core.
    assert cores >= 1 and guards >= 1 and seed >= 2 * cores + guards
    source = []
    for i in range(cores + 1):
        source.append((i, i))
        for j in range(guards):
            source.append((i + j + 1, j) if private_chain else (i + 1, 0))
    host = [(i, i) for i in range(seed + 1)]
    moves = []
    image = [0]
    height = seed

    def take(index: int) -> None:
        nonlocal host
        host = fundamental(host, index)
        moves.append(index)
        assert len(host) <= 4096 and len(moves) <= 20000

    for i in range(cores):
        # Duplicate the maximal node, then push the split down the chain.
        take(1)
        for j in range(height - 1, i + 1, -1):
            for _ in range(height - 1 - j):
                take(0)
            assert host[-1][1] == j
            take(1)
        chain = list(range(i + 1, height))
        width = len(chain)
        assert [b for _, b in host[-2 * width:]] == chain + chain
        first = len(host) - 2 * width
        image.extend(range(first, first + guards))
        image.append(first + width)
        height -= 1
    image.extend(range(image[-1] + 1, image[-1] + guards + 1))
    while len(host) > image[-1] + 1:
        take(0)
    return source, host, image, moves


def parents(matrix: Sequence[Column]):
    path = []
    result = []
    for i, (depth, label) in enumerate(matrix):
        del path[depth:]
        parent0 = path[-1] if path else -1
        parent1 = next((v for v in reversed(path) if matrix[v][1] < label), -1)
        result.append((parent0, parent1))
        path.append(i)
    return result


def check_cover(source, host, image):
    assert len(image) == len(source) and image[-1] == len(host) - 1
    assert all(a < b for a, b in zip(image, image[1:]))
    src, dst = parents(source), parents(host)
    for v, pair in enumerate(src):
        for row, p in enumerate(pair):
            if p == -1:
                continue
            ancestor = dst[image[v]][row]
            while ancestor > image[p]:
                ancestor = dst[ancestor][row]
            assert ancestor == image[p]


@cache
def tree_size(tree):
    return 1 + sum(tree_size(child) for child in tree)


def plain_cut(forest):
    """Ordinary one-row [1], preserving immutable copies as shared tuples."""
    last = forest[-1]
    if not last:
        return forest[:-1]
    if not last[-1]:
        return forest[:-1] + (last[:-1], last[:-1])
    return forest[:-1] + (plain_cut(last),)


def lifted_witness(cores, reuse_bottom=False):
    # Four terminal vertices supply up to 16 root deletions. Retaining the
    # first two residual forests allows the last core to sit one level deeper.
    assert 3 <= cores <= (16 if reuse_bottom else 9)
    sizes = {}

    def width(tree):
        # A tuple can occur in exponentially many places. Its identity is a
        # bounded-size cache key, and the stored reference keeps it alive.
        key = id(tree)
        if key not in sizes:
            sizes[key] = (tree, 1 + sum(width(child) for child in tree))
        return sizes[key][1]

    tail = ()
    for _ in range(3):
        tail = (tail,)
    private = (tail,)
    saved = []
    positives = drops = 0
    births = cores if reuse_bottom else cores + 5
    while len(saved) < births:
        assert private and positives < 200
        root_deletion = not private[-1]
        private = plain_cut(private)
        positives += 1
        if root_deletion:
            saved.append(private)
    roots = tuple(saved) + (private,)
    branch_sizes = [2] * (cores - 2) + [3]
    if not reuse_bottom:
        branch_sizes.insert(0, 6)
    for branching in branch_sizes:
        saved = []
        assert len(roots) >= branching
        while len(roots) > branching:
            drops += width(roots[-1]) - 1
            roots = roots[:-1]
            saved.append(roots)
            positives += 1
        roots = tuple(saved) + (roots,)
    assert len(roots) == 1 and len(roots[0]) >= 3

    # Query preorder ranks and ancestors directly on the shared finite tree.
    # The entire unrolled forest can be much larger than its certificate.
    def subtree(address):
        tree = roots[0]
        rank = 0
        for j in address[1:]:
            rank += 1 + sum(width(t) for t in tree[:j])
            tree = tree[j]
        return rank, tree

    def address_at(rank):
        def find(tree, i, address):
            if i == 0:
                return address
            rest = i - 1
            for j, child in enumerate(tree):
                size = width(child)
                if rest < size:
                    return find(child, rest, address + (j,))
                rest -= size
            raise ValueError('rank outside tree')
        return find(roots[0], rank, (0,))

    if reuse_bottom:
        point = (0,)
        core_ranks = [0]
        for _ in range(cores - 1):
            _, tree = subtree(point)
            assert len(tree) >= 2 and width(tree[0]) >= 5
            point += (1,)
            core_ranks.append(subtree(point)[0])
        rank, tree = subtree(point)
        assert width(tree) >= 7
        core_ranks.append(rank + 6)
        spare_rank, spare_tree = subtree((0, 2))
        assert core_ranks[-1] < spare_rank and width(spare_tree) >= 5
        image = [rank + j for rank in core_ranks for j in range(6)]
    else:
        point = (0,)
        image = [subtree(point)[0]]
        for depth in range(cores):
            if depth == cores-1:
                image.extend(subtree(point+(j,))[0] for j in range(5))
                point += (5,)
            else:
                l, left = subtree(point+(0,))
                assert width(left) >= 5
                image.extend(range(l, l + 5))
                point += (1,)
            image.append(subtree(point)[0])
        l, reserved = subtree((0,2))
        assert width(reserved) >= 5
        image.extend(range(l, l + 5))
    drops += width(roots[0]) - 1 - image[-1]
    source = [item for i in range(cores+1)
              for item in [(i, i)] + [(i+j+1, 0) for j in range(5)]]
    assert len(image) == len(source) and all(x<y for x,y in zip(image,image[1:]))
    addresses = [address_at(p) for p in image]
    for v, (p, q) in enumerate(parents(source)):
        assert p == -1 or image[p] < image[v]  # Full primary chain.
        if q >= 0:
            assert addresses[q] != addresses[v]
            assert addresses[v][:len(addresses[q])] == addresses[q]
    if reuse_bottom and cores == 11:
        # The twelve positions printed in the F_BO(8) proof.
        assert tuple(image[::6]) == D14_CORE_POSITIONS
        assert width(roots[0]) == 31877012
    return positives, drops, image[-1]+1


def replay_d14_depths():
    """Independently replay the certificate on the actual second-row bytes.

    On this path the first row is always the column number. Each positive
    cut copies the suffix beginning at the nearest smaller second-row entry.
    """
    depths = bytearray(range(15))
    positives = drops = 0

    def cut():
        nonlocal positives
        level = depths.pop()
        assert level > 0 and positives < 83
        parent = depths.rfind(bytes([level - 1]))
        assert parent >= 0 and 2 * len(depths) - parent <= 31877012
        depths.extend(depths[parent:])
        positives += 1

    births = 0
    while births < 11:
        assert depths[-1] >= 11
        if depths[-1] == 11:
            births += 1
        cut()

    siblings = 12
    for level in range(10, 0, -1):
        retain = 3 if level == 1 else 2
        for _ in range(siblings - retain):
            last_root = depths.rfind(bytes([level]))
            assert last_root >= 0
            if last_root + 1 < len(depths):
                assert min(depths[last_root + 1:]) > level
            drops += len(depths) - last_root - 1
            del depths[last_root + 1:]
            cut()
        siblings -= retain - 1

    assert siblings == 1 and len(depths) == 31877012
    for parent, child in zip(D14_CORE_POSITIONS, D14_CORE_POSITIONS[1:]):
        assert child > parent + 5
        # In a preorder forest, every position through the descendant must
        # still be strictly below the proposed ancestor.
        assert min(depths[parent + 1:child + 1]) > depths[parent]
    terminal_width = D14_CORE_POSITIONS[-1] + 6
    drops += len(depths) - terminal_width
    del depths[terminal_width:]
    return positives, drops, len(depths)


if __name__ == "__main__":
    for n in range(1, 14):
        src, host, image, moves = build_witness(n, n, 3 * n, False)
        check_cover(src, host, image)
    src, host, image, moves = build_witness(9, 3, 21, True)
    check_cover(src, host, image)
    print(f"D21 witness: {len(moves)} moves, {sum(moves)} positive moves, "
          f"{len(host)} columns, covers {len(src)} columns.")
    print("D(3n) -> padded D(n) witnesses checked for 1 <= n <= 13.")
    for c in (8,9):
        positives, drops, width = lifted_witness(c)
        print(f"D{c+4} compressed witness: {positives} positive cuts, {drops} truncations, "
              f"{width} terminal columns, covers {6*(c+1)} columns.")
    examples = {8: (48, 70723, 64085), 11: (83, 22303964, 20190532)}
    for c, expected in examples.items():
        result = lifted_witness(c, reuse_bottom=True)
        assert result == expected
        positives, drops, width = result
        print(f"D{c+3} compressed witness: {positives} positive cuts, "
              f"{drops} truncations, {width} terminal columns, "
              f"covers all {6*(c+1)} columns of padded D{c}.")
    assert replay_d14_depths() == examples[11]
    print("D14 independently verified on the explicit second row (31877012 bytes before trimming).")
