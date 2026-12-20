"""Exact finite checks for (6),(7), the derivative relations, and shortening."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

import numpy as np

from gf2 import support
from groups import norm

C = (1, 2, 3)
EPS = np.zeros((4, 4, 4), dtype=np.uint8)
BRACKET = np.zeros((4, 4), dtype=np.uint8)
for i, j, k in permutations(C):
    EPS[i, j, k] = 1
    BRACKET[i, j] = k

M = np.array([[(np.arange(1, 4) == BRACKET[i, j]).astype(int)
               for i in C] for j in C], dtype=np.uint8)
I = np.eye(3, dtype=np.uint8)


def eq(a, b):
    assert np.array_equal(np.asarray(a) % 2, np.asarray(b) % 2)


@lru_cache(None)
def matching(labels):
    if not labels:
        return ((),)
    return tuple(((labels[0], x),) + rest
                 for i, x in enumerate(labels[1:], 1)
                 for rest in matching(labels[1:i] + labels[i + 1:]))


def tensors():
    for d, a, i, j, k in product(C, repeat=5):
        eq((d == a) * EPS[i, j, k],
           (i == a) * EPS[d, j, k] + (j == a) * EPS[i, d, k] + (k == a) * EPS[i, j, d])
    for a, b, x, y, z in product(C, repeat=5):
        values = np.zeros(4, dtype=np.uint8)
        for i, j, k in permutations((x, y, z)):
            values[BRACKET[BRACKET[BRACKET[a, i], j], BRACKET[b, k]]] ^= 1
        eq(values[1:], EPS[x, y, z] * (np.arange(1, 4) == BRACKET[a, b]))
    for i, j in permutations(C, 2):
        contraction = np.zeros((4, 4), dtype=np.uint8)
        for t in C:
            contraction[BRACKET[j, t], BRACKET[i, t]] ^= 1
        expected = np.zeros((4, 4), dtype=np.uint8)
        expected[i, j] = 1
        eq(contraction[1:, 1:], expected[1:, 1:])

    eq(np.einsum('ij,ik,kj->', EPS[1], EPS[2], EPS[:, 3]), 1)
    matrices = list(M) + [M[0] @ M[0], M[1] @ M[1]]
    linear = {tuple((sum((matrices[i] for i in support(mask)),
                         np.zeros_like(I)) % 2).flat): mask for mask in range(32)}
    assert len(linear) == 32
    square = [linear[tuple((u @ u % 2).flat)] for u in matrices]
    comm = [[linear[tuple(((u @ v + v @ u) % 2).flat)] for v in matrices] for u in matrices]
    for i, j, k in product(range(3), repeat=3):
        a, b, c = M[[i, j, k]]
        u, v = (np.eye(3, dtype=np.uint8)[p] for p in (j, i))
        eq(a @ b, int(i == j) * I + np.outer(u, v))
        t = BRACKET[i + 1, k + 1]
        eq(a @ b @ c, int(i == j) * c + (M[t - 1] @ b if t else 0) + EPS[i + 1, k + 1, j + 1] * I)
    for z in M:
        eq(sum(a @ z @ a for a in M), z)
    eq(sum(a @ a for a in M), np.zeros_like(I))
    v = np.ones(3, dtype=int)
    Cplane = [np.array(x) for x in product(range(2), repeat=3) if sum(x) % 2 == 0]
    mv = sum(M)
    eq(mv, I + np.outer(v, v))
    for p, q in product(Cplane, repeat=2):
        eq(p @ sum(x * m for x, m in zip(q, M)), (p @ q) * v)
    for u, v in product(C, repeat=2):
        for w, x, y, z in product(C, repeat=4):
            eq(EPS[u, v, w] * EPS[x, y, z],
               sum(int(u == a and v == b and w == c) for a, b, c in permutations((x, y, z))))
    print("local tensors, matrix products, and contractions OK")
    return square, comm


def shortening(square, comm):
    @lru_cache(None)
    def append(mask, x):
        # PBW order deliberately puts the two diagonal generators first.
        # The order of the off-diagonal generators is also reversed.
        lower = mask & ((1 << (x + 1)) - 1)
        if not lower:
            return 1 << (mask | (1 << x))
        y = (lower & -lower).bit_length() - 1
        prefix = mask ^ (1 << y)
        if y == x:
            result = 0
            for z in support(square[x]):
                result ^= append(prefix, z)
            return result
        result = 0
        for term in support(append(prefix, x)):
            result ^= append(term, y)
        for z in support(comm[y][x]):
            result ^= append(prefix, z)
        return result

    @lru_cache(None)
    def pbw(letters):
        if not letters:
            return 1
        result = 0
        for term in support(pbw(letters[:-1])):
            result ^= append(term, letters[-1])
        return result

    file = Path(__file__).resolve().parents[2] / 'data' / 'br4' / 'eight.txt'
    data = []
    for line in file.read_text().split():
        a, b = line.split('|')
        assert sorted(a + b) == list('01234567') and len(a) % 2 == 0
        data.append((tuple(zip(map(int, a[::2]), map(int, a[1::2]))), tuple(map(int, b))))
    assert Counter(len(pairs) for pairs, _ in data) == {0: 81, 1: 72, 2: 47, 3: 30}
    for colors in product(range(3), repeat=8):
        row = 0
        for pairs, order in data:
            if all(colors[i] == colors[j] for i, j in pairs):
                row ^= pbw(tuple(colors[j] for j in order))
        assert not row
    print('eight-position certificate: 6561 assignments OK')


def contraction():
    counts = Counter()
    for n in (3, 5, 7, 9):
        for middle in range(max(3, n - 3), min(8, n) + 1):
            coloring = np.array(list(product(C, repeat=n)), dtype=np.uint8)
            result = np.zeros(len(coloring), dtype=np.uint8)
            for w in norm(bytes(range(middle)), 3):
                state = np.ones(len(coloring), dtype=np.uint8)
                for x in tuple(w) + tuple(range(middle, n)):
                    state = BRACKET[state, coloring[:, x]]
                result ^= (state == 3)
            for fixed in range(n):
                for pairs in matching(tuple(x for x in range(n) if x != fixed)):
                    eligible = coloring[:, fixed] == 2
                    for i, j in pairs:
                        eligible &= coloring[:, i] == coloring[:, j]
                    assert np.count_nonzero(result[eligible]) % 2 == 0
                    counts[n] += 1
    assert counts == {3: 3, 5: 45, 7: 420, 9: 2835}
    print('finite paired contractions', dict(counts), 'OK')


if __name__ == '__main__':
    shortening(*tensors())
    contraction()
