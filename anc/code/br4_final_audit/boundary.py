"""True-group short laws and independent marked boundary witnesses."""
from itertools import combinations, permutations, product
from math import comb as binomial
from pathlib import Path
import sys

from scalar import strips
from mixed import statistic
from weight8 import bracket, comb_read

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'br4_audit'))
from gf2 import Echelon, support
from marked_space import Marked
from paths import comb, key, tests
from short_laws import Collection

TENSOR = ((1, 1), (2, 3), (3, 2))


def true_laws():
    c = Collection(4)
    for degree in range(2, 8):
        c.refine(degree)
    a, b, z, d = range(4)

    def t(a, b, z, *tail):
        return [(b, a, a, z, *tail), (b, a, z, a, *tail), (b, z, a, a, *tail)]

    def zero(words, n):
        heads = [c.commutator(w[:1], w[1:]) for w in words]
        result, _ = c.collect(sum(heads, ()))
        assert all(c.weights[j] > n for j in result), (words, heads, result)

    zero(t(a, b, z) + t(a, z, b), 4)
    zero(t(a, b, b), 4)
    zero(t(a, b, z) + t(b, a, z) + t(z, a, b), 4)
    zero(t(a, b, z, d) + t(d, b, z, a), 5)
    zero(t(a, b, z, b) + t(b, z, b, a), 5)
    zero(t(a, b, z, a, d), 6)
    zero(t(a, a, z, z, b), 6)
    zero(t(a, a, z, a, b), 6)
    zero(t(a, a, z, b, d) + t(a, a, b, z, d), 6)
    assert c.commutator((1,), (0, 2, 3, 3, 3)) == ()
    print('local t identities and [a,b,c,x,x,x] in gamma_8 verified in groups')
    r3 = Collection(3)
    for degree in range(2, 8):
        r3.refine(degree)
    assert len(r3.weights) == 69
    assert r3.commutator((0,), (1, 2, 1, 1, 2, 2))


def contractions():
    # Test all color entries, not just nonzero expected entries.
    for u, z in product(range(4), repeat=2):
        value = 0
        for a, b in TENSOR:
            value ^= bracket(bracket(bracket(u, a), z), b)
        assert value == bracket(u, z)

    for c, d in product((2, 3), repeat=2):
        mat = [[int(comb_read((x, y, c, d, y2, x2))) for y, y2 in TENSOR]
               for x, x2 in TENSOR]
        if (c, d) == (2, 3):
            assert mat == [[0, 0, 0], [0, 0, 1], [1, 1, 0]]
        assert sum(map(sum, mat)) % 2 == (c != d)

    # The other operators are M_v, which is idempotent. No run of
    # undistinguished inputs requires retaining more than one occurrence.
    for w in permutations((0, 1, 2)):
        for mask in range(16):
            slots = []
            for i, a in enumerate((*w, 4)):
                if mask >> i & 1:
                    slots.append(3)
                if a < 4:
                    slots.append(a)
            for planel in ((2, 3), (2, 2)):
                for triple in (False, True):
                    value = 0
                    for a, b in TENSOR if triple else TENSOR[1:]:
                        let = {0: (a,), 1: (b,), 2: planel, 3: (1,)}
                        value ^= comb_read((1,) + sum((let[i] for i in slots), ()))
                    assert value == (set((slots[0], slots[-1])) == {0, 1}
                                     and planel[0] != planel[1])

    for s in range(2, 12):
        total = 0
        for cycle in product((False, True), repeat=s - 1):
            colors = (False,) + cycle
            total += all(colors[i] == colors[(i + 1) % s] for i in range(s))
        assert total == 1
    print('local matrices, all compressed boundary patterns, and cycles passed')


def recipe(columns):
    pivots = {}
    for i, row in enumerate(columns):
        take = 1 << i
        while row > 1:
            index = row.bit_length()
            if index not in pivots:
                pivots[index] = row, take
                break
            r, w = pivots[index]
            row ^= r
            take ^= w
        if row == 1:
            return tuple(support(take))
    raise ArithmeticError('boundary vector absent')


def endpoint(w):
    return {w[0], w[-1]} == {0, 1}


class Witness:
    def __init__(self, m, with_triple, algebra):
        # Use reverse basis order from the independent square-free quotient.
        words = list(map(tuple, reversed(algebra.basis)))
        if with_triple:
            indices = {}

            def read(w):
                vec = int(endpoint(w))
                for pairing in tests(comb((m + 1,) + w + (m + 2,))):
                    pair = key(pairing)
                    if pair and pair[0] == (0, 1):
                        pair = pair[1:]
                    elif any(a < 2 for a, _ in pair):
                        continue
                    if pair:
                        vec ^= 1 << indices.setdefault(pair, len(indices) + 1)
                return vec
        else:
            def read(w):
                swap = bytes(w).translate(bytes.maketrans(bytes((0, 1)), bytes((1, 0))))
                return int(endpoint(w)) | (algebra.reduce(bytes(w)) ^ algebra.reduce(swap)) << 1
        self.words = [words[i] for i in recipe(map(read, words))]
        self.m = m
        self.with_triple = with_triple
        assert sum(endpoint(w) for w in self.words) % 2 == 1

    def check(self, s, k):
        result = 0
        for w in self.words:
            for a, b in TENSOR if self.with_triple else TENSOR[1:]:
                let = {0: (a,), 1: (b,), 2: (2, 3)}
                result ^= comb_read((1,) + sum((let.get(i, (1,)) for i in w), ()))
        assert result == 1
        print('boundary support/triples/ordinary/weight/words',
              s, k, self.m, 2 * s + k - 1, len(self.words))


def incidence():
    for m in range(1, 12, 2):
        for d in range(m + 1):
            ds = {v: i for i, v in enumerate(combinations(range(m), d))}
            faces, transversals = Echelon(), Echelon()
            for face in combinations(range(m), d + 1):
                faces.insert(sum(1 << ds[t] for t in combinations(face, d)))
            for selected in ds:
                if 2 * d >= m or any(b < 2 * i + 1 for i, b in enumerate(selected)):
                    continue
                rest = [a for a in range(m) if a not in selected]
                transversals.insert(sum(1 << ds[tuple(sorted(v))]
                                        for v in product(*zip(rest, selected))))
            assert len(faces.rows) == sum(1 for t in ds if 0 not in t)
            if 2 * d < m:
                expected = len(ds) - (binomial(m, d - 1) if d else 0)
                assert len(transversals.rows) == expected


def historical_scalars():
    for n in range(4, 8):
        for w in permutations(range(2, n + 2)):
            for i in range(1, len(w) - 1):
                x = w[i]
                insertions = ((0, x, 1), (0, 1, x), (x, 0, 1))
                assert sum(statistic(w[:i] + part + w[i + 1:]) for part in insertions) % 2 == statistic(w)
    wrong_scalar = sum(sum(w[i] > w[j] for i, j in combinations(range(5), 2)
                           if j - i <= 2) for w in ((2,) + v for v in strips((1, 3, 4, 5))))
    assert wrong_scalar % 2 == 1
    print('older L insertion identity and failed inverse-count candidate checked')


def main():
    if sys.argv[1:] != ['--marked-only']:
        true_laws()
    contractions()
    incidence()
    historical_scalars()
    alg = Marked()
    for n in range(1, 9):
        alg = alg.extend()
        if n in (4, 6, 8):
            m = n - 1
            witness = Witness(m, True, alg)
            for s in (7, 8):
                if s > m:
                    witness.check(s, s - m)
        if n == 7:
            Witness(7, False, alg).check(7, 0)
    alternating = strips((0, 1, 2, 3))
    for a in (0, 1):
        assert sum(tuple(i % 2 for i in w) == (a, 1 - a, a, 1 - a)
                   for w in alternating) % 2 == 1
    print('marked boundary and incidence ranks passed')


if __name__ == '__main__':
    main()
