"""Seven-generator group-law certificate for the missing weight-eight line.

Bit rows in the six-actor multilinear component are used only to find a
relation between *deleted group norms*. The lifted checks use the right
action on the elementary abelian quotient of the initial normal closure.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

from scalar import add_word, mul, strips

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'br4_audit'))
from marked_space import Marked


ACTORS = tuple(range(1, 7))
ROOT = Path(__file__).resolve().parents[2]


def read_old():
    rows = []
    for line in (ROOT / 'data/br4_exact/odd6.txt').read_text().splitlines():
        parts = tuple(tuple(map(int, segment)) for segment in line.split('|'))
        assert tuple(sorted(sum(parts, ()))) == ACTORS and len(parts[1]) >= 3
        rows.append(parts)
    assert len(rows) == 290 and sum(not(u or t) for u, _, t in rows) == 5
    return rows


def find():
    numbering = {w: i + 1 for i, w in enumerate(permutations(ACTORS))}
    pivots = {}
    rows = []
    for w in numbering:
        for j in range(3, 7):
            for i in range(7 - j):
                parts = w[:i], w[i:i + j], w[i + j:]
                u, v, t = parts
                row = int(j == 6) | sum(1 << numbering[u + z + t] for z in strips(v))
                recipe = 1 << len(rows)
                rows.append(parts)
                while row > 1:
                    p = row.bit_length()
                    if p not in pivots:
                        pivots[p] = row, recipe
                        break
                    x, y = pivots[p]
                    row ^= x
                    recipe ^= y
                if row == 1:
                    return [r for i, r in enumerate(rows) if recipe >> i & 1]
    raise ArithmeticError('dependency not found')


def deleted_cube(v, top):
    """Exact action: sum over actor deletions of (rho(g)-1)^3."""
    out = set()
    for choice in product((False, True), repeat=len(v)):
        unit = {()}
        for z, use in zip(v, choice):
            if use:
                unit = mul(unit, {(), (z,)}, top)
        unit.remove(())
        out ^= mul(mul(unit, unit, top), unit, top)
    assert all(set(w) == set(v) for w in out)
    return out


def lift(rows):
    norm = set()
    for u, v, t in rows:
        norm ^= {u + w + t for w in deleted_cube(v, 7 - len(u) - len(t))}
    assert {len(w) for w in norm} == {7}
    by_double = {a: set() for a in ACTORS}
    for w in norm:
        assert set(w) == set(ACTORS)
        repeated, = [x for x, c in Counter(w).items() if c == 2]
        by_double[repeated].add(w)
    algebra = Marked()
    for _ in range(7):
        algebra = algebra.extend()
    assert algebra.dimension == 204
    for a, terms in by_double.items():
        residual = ends = 0
        for w in terms:
            x = w.index(a)
            u = w[:x] + (7,) + w[x + 1:]
            x = w.index(a, x + 1)
            v = w[:x] + (7,) + w[x + 1:]
            for z in (u, v):
                residual ^= algebra.reduce(bytes(i - 1 for i in z))
            ends ^= w[0] == w[-1] == a
        assert residual == 0 and ends == 1
    return {a: [(0,) + z for z in sorted(terms)] for a, terms in by_double.items()}


def bracket(a, b):
    """line=1, alternating plane basis=2,3."""
    if not a or not b or a == b:
        return 0
    return a ^ b if min(a, b) > 1 else max(a, b)


def comb_read(word):
    state = word[0]
    for a in word[1:]:
        state = bracket(state, a)
    return state == 1


def pair_read(word, pair):
    """The ordered double-mark substitution for the singleton, even at the root.

    Fix one matching edge to p,q. The unique alternating coloring on the
    four-endpoint cycle gives p,q in order on each mark block (by choice of
    which ends to pair). The six other endpoints, including output, are v.
    """
    count = Counter(word)
    double, = [i for i, n in count.items() if n == 2]
    if double not in pair:
        return 0
    singleton, = set(pair) - {double}
    result = 0
    for colors in ((2, 3), (3, 2)):
        actors = iter(colors)
        slots = [(next(actors),) if i == double else (2, 3) if i == singleton else (1,)
                 for i in word]
        if len(slots[0]) == 2:
            # [ab,c]=[a,c]^b[b,c], using both a,b only in [[a,c],b].
            expanded = slots[0][:1] + slots[1] + slots[0][1:] + sum(slots[2:], ())
        else:
            expanded = sum(slots, ())
        result ^= comb_read(expanded)
    return result


def check_tests(words):
    a = ACTORS[0]
    # Explicit representative for the seventh line, using another root.
    words[0] = [tuple(a if x == 0 else 0 if x == a else x for x in w) for w in words[a]]
    for pair in combinations(range(7), 2):
        for i, ws in words.items():
            assert sum(pair_read(w, pair) for w in ws) % 2 == (i in pair), (i, pair)
        for b, c in combinations(range(7), 2):
            x = next(i for i in range(7) if i not in (b, c))
            tail = tuple(i for i in range(7) if i not in (x, b, c))
            assert sum(pair_read((b,) + xyz + tail, pair)
                       for xyz in ((x, x, c), (x, c, x), (c, x, x))) % 2 == 0


if __name__ == '__main__':
    for name, rows in [('supplied', read_old()), ('independently generated', find())]:
        words = lift(rows)
        check_tests(words)
        print(name, len(rows), 'norms, actor words', *(len(words[i]) for i in ACTORS),
              'and all 21 group polarization tests passed', flush=True)
