"""Small ordinary/enlarged dimensions and finite combinatorial identities."""
from itertools import combinations, permutations, product

from colors import matching
from gf2 import Echelon
from groups import Algebra, norm


def pairings_in_comb(leaves):
    """Enumerate matchings determined by the chain with its ordered leaves."""
    # Vertex i has pendant leaves leaves[i], and neighboring chain edges.
    for edge_mask in range(1 << (len(leaves) - 1)):
        choices = []
        for i, ends in enumerate(leaves):
            degree = ((edge_mask << 1) >> i & 1) + (edge_mask >> i & 1)
            choices.append(tuple(combinations(ends, 2 - degree)))
        for choice in product(*choices):
            sequence = tuple(x for part in choice for x in part)
            yield tuple(zip(sequence[::2], sequence[1::2]))


def comb(w):
    return (w[:2],) + tuple((x,) for x in w[2:-2]) + (w[-2:],) if len(w) > 3 else (w,)


def connected(p, q):
    pool = set(x for edge in p for x in edge)
    seen = {next(iter(pool))}
    while True:
        old = len(seen)
        for a, b in p + q:
            if a in seen or b in seen:
                seen.update((a, b))
        if len(seen) == old:
            return seen == pool


def tests(leaves):
    for induced in pairings_in_comb(leaves):
        ends = tuple(sorted(x for pair in induced for x in pair))
        for p in matching(ends):
            if connected(p, induced):
                yield p


def key(edges):
    return tuple(sorted(tuple(sorted(pair)) for pair in edges))


def B(w):
    return int(w[0] > w[-1])


def L(w):
    return sum(max(w[0], a) > max(b, w[-1]) for a, b in zip(w[1:-2], w[2:-1])) % 2


def replace(w, x, u):
    i = w.index(x)
    return w[:i] + u + w[i + 1:]


def swap(w, a, b):
    return tuple(b if x == a else a if x == b else x for x in w)


def scalar_checks():
    for m in range(3, 10):
        letters = bytes(range(m))
        cu = norm(letters, 3)
        assert sum(B(w) for w in cu) % 2 == m % 2
        assert sum(L(w) for w in cu) % 2 == int(m % 4 in (0, 1))
        if m <= 8:
            for w in permutations(range(1, m + 1)):
                j = replace(w, 1, (0, 1))
                assert B(j) == B(w) and L(j) == (B(w) ^ L(w))
    for n in range(4, 8):
        ends = tuple(range(n + 1))
        a, b, x, y = 1, 2, 3, 4
        others = tuple(i for i in ends if i not in (a, b))
        for p in permutations(ends[1:-1]):
            w = (ends[0],) + p + (ends[-1],)
            present = set(tests(comb(w)))
            def M(a, b, c, d):
                return key(((a, b), (c, d))) in present

            for a1, b1 in combinations(ends, 2):
                rest = tuple(i for i in ends if i not in (a1, b1))
                assert sum(M(a1, b1, i, j) for i, j in combinations(rest, 2)) % 2 == (
                    (n - 2) * (((a1, b1),) in present)) % 2
            # x,y are adjacent in the ordered set of remaining labels.
            test = 0
            for i, j in combinations(others, 2):
                ii, jj = swap((i, j), x, y)
                test ^= M(a, i, b, j) ^ M(a, ii, b, jj)
            assert test == M(a, b, x, y)
            ordered = sorted(p)
            for aa, bb in zip(ordered, ordered[1:]):
                new = swap(p, aa, bb)
                assert (B(p) ^ B(new)) == (((aa, bb),) in present)
                assert (L(p) ^ L(new)) == sum(M(aa, bb, i, j)
                                             for i, j in combinations(range(1, aa), 2)) % 2
    print('(23), (24), (25), and adjacent changes of B,L: finite checks OK')


def small_dimensions(max_n=9):
    ordinary = Algebra()
    for n in range(2, max_n + 1):
        plus = ordinary.extend(3, enlarged=True)
        ordinary = ordinary.extend(3)
        rank = Echelon()
        table = {}
        for i, w in enumerate(ordinary.basis):
            for test in tests(comb((n - 1,) + tuple(w) + (n,))):
                s = key(test)
                table[s] = table.get(s, 0) ^ (1 << i)
        for row in table.values():
            rank.insert(row)
        b = len(rank.rows)
        c = int(plus.whole != 0)
        t = ordinary.dimension
        p = plus.dimension - b
        print(n, b, t, plus.dimension, p, c, flush=True)
        assert plus.dimension == t + c
        assert (b, t, p, c) == [
            (1, 1, 0, 0), (2, 2, 0, 0), (5, 5, 1, 1), (14, 14, 1, 1),
            (34, 35, 2, 1), (84, 85, 1, 0), (203, 204, 2, 1), (492, 492, 1, 1),
        ][n - 2]


if __name__ == '__main__':
    scalar_checks()
    small_dimensions()
