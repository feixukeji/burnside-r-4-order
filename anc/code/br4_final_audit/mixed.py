"""Independent finite certificates for the mixed norm and the marked lambda."""
from itertools import combinations, permutations, product
from pathlib import Path
import sys

from scalar import mul

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'br4_audit'))
from gf2 import Echelon, apply, support
from marked_space import Marked

PATTERNS = [''.join(w) for w in permutations('vNa')] + [
    'vaNa', 'avNa', 'avaN', 'Navaa', 'avNaa']


def words(letters, n):
    for size in range(n + 1):
        yield from map(''.join, product(letters, repeat=size))


def space_relations(seeds, operations):
    space = Echelon()
    for r in seeds:
        space.insert(r)
    for r in space.queue:
        for operation in operations:
            space.insert(operation(r))
    return space


def mixed_norm():
    allwords = list(words('ax', 8))
    idx = {w: i for i, w in enumerate(allwords)}

    def pack(terms):
        return sum(1 << idx[t] for t in terms)

    def table(terms):
        return [pack([t]) if t in idx else 0 for t in terms]

    units = tuple(words('ax', 4))
    cubes = []
    for g in units:
        unit = {()}
        for x in g:
            unit = mul(unit, {(), (x,)}, 8)
        unit.remove(())
        cubes.append(pack(''.join(w) for w in mul(unit, mul(unit, unit, 8), 8)))
    ops = [table(x + w for w in allwords) for x in 'ax']
    ops += [table(w + x for w in allwords) for x in 'ax']
    space = space_relations(cubes, [lambda r, tab=tab: apply(r, tab) for tab in ops])
    keep, image = space.quotient(len(idx))
    dim = len(keep)
    assert dim == 19 and all(not image[idx[w]] for w in allwords if len(w) == 8)

    def times(p, q):
        ans = 0
        for i in support(p):
            for j in support(q):
                w = allwords[keep[i]] + allwords[keep[j]]
                if w in idx:
                    ans ^= image[idx[w]]
        return ans

    def tensor(p, q):
        return sum(q << (dim * i) for i in support(p))

    def unit_word(word):
        result = 1
        for x in word:
            result ^= times(result, image[idx[x]])
        return result

    def power(g, n):
        result = 1
        for _ in range(n):
            result = times(result, g)
        return result

    def tensor_ops(function):
        columns = [function(1 << i, 1 << j) for i in range(dim) for j in range(dim)]
        return lambda r: apply(r, columns)

    moves = []
    for letter in 'ax':
        x = image[idx[letter]]
        u = x ^ 1
        inv = power(u, 3)
        moves.append(tensor_ops(lambda l, r: tensor(times(x, l), r)))
        moves.append(tensor_ops(lambda l, r: tensor(l, times(r, x))))
        moves.append(tensor_ops(lambda l, r: tensor(times(l, inv), times(u, r))))
    rows = []
    for w in units:
        g = unit_word(w)
        h = 1 ^ g
        sq = times(h, h)
        rows.append(tensor(sq, g) ^ tensor(h, times(g, h)) ^ tensor(1, times(g, sq)))
    space = space_relations(rows, moves)
    keep, projection = space.quotient(dim * dim)
    assert len(keep) == 45
    residual = 0
    for w in PATTERNS:
        p, q = (image[idx[v.replace('N', 'xx')]] for v in w.split('v'))
        residual ^= tensor(p, q)
    assert not apply(residual, projection)
    print('mixed norm, two quotients 19 and 45, zero residual')


def statistic(w):
    return sum(max(w[0], w[i]) > max(w[i + 1], w[-1])
               for i in range(1, len(w) - 2)) % 2


def polynomial(word, cutoff):
    """L-series by tracking only the endpoints and the two sides of a cut.

    Each gap gives one independent parity for inserting its increasing Zs.
    State coefficients are ordinary counts mod 2, with no sampling in arity.
    """
    slots = tuple(i for i, x in enumerate(word) if x == 'a')
    prefix = [(word.index(c), 0) for c in 'Nv']
    result = 0
    for fixed in range(3):
        chosen = 4 - fixed
        for mandatory in combinations(range(2), fixed):
            for marked in product(slots, repeat=chosen):
                point = prefix + [(slot, 2 * j + 1) for j, slot in enumerate(marked)]
                a, b, c, d = sorted((*mandatory, *range(2, 2 + chosen)), key=point.__getitem__)
                if max(a, b) < max(c, d):
                    continue

                def acceptable(place):
                    return point[a] <= place <= point[b] or point[c] <= place <= point[d]

                if not all(map(acceptable, prefix)):
                    continue
                unused = set(slots) - set(marked)
                for size in range(len(unused) + 1):
                    for exclude in combinations(unused, size):
                        use = set(slots) - set(exclude)
                        coeff = 1 << chosen
                        for gap in range(chosen + 1):
                            if sum(acceptable((slot, 2 * gap)) for slot in use) % 2:
                                # Divide by 1+z modulo z^(cutoff+1).
                                for j in range(1, cutoff + 1):
                                    coeff ^= ((coeff >> (j - 1)) & 1) << j
                        result ^= coeff
    return result


def series():
    # Numerator after 1+z^8 has degree <= 4+8, since <= 5 gaps.
    cutoff = 12
    mask = (1 << (cutoff + 1)) - 1
    ans = 0
    for w in PATTERNS:
        ans ^= polynomial(w, cutoff)
    assert (ans ^ (ans << 8)) & mask == sum(1 << i for i in range(2, 10))

    old = Marked()
    for _ in range(7):
        old = old.extend()
    ordinary = old.extend()
    enlarged = old.extend(enlarged=True)
    delta = odd = value = 0
    end = [0] * 6
    for w in PATTERNS:
        h = w.count('a')
        assert h <= 3
        for dest in product(range(h), repeat=6):
            if len(set(dest)) != h:
                continue
            groups = iter(tuple(j + 2 for j, y in enumerate(dest) if y == i) for i in range(h))
            out = bytes(x for var in w for x in (next(groups) if var == 'a' else (int(var == 'v'),)))
            delta ^= statistic(out)
            value ^= ordinary.reduce(out)
            odd ^= enlarged.reduce(out)
        if w[0] == w[-1] == 'a':
            for j in range(6):
                for dest in product(range(h), repeat=5):
                    boxes = [list() for _ in range(h)]
                    for label, k in zip((i for i in range(6) if i != j), dest):
                        boxes[k].append(label)
                    boxes[0].append(j)
                    boxes[-1].append(j)
                    if all(boxes) and min(boxes[0]) == j and max(boxes[-1]) == j:
                        end[j] ^= 1
    assert (ordinary.dimension, enlarged.dimension) == (492, 493)
    assert delta == 1 and value == 0 and odd == enlarged.whole != 0 and not any(end)
    print('mixed comparison series z^2/(1+z), arity nine 492/493, six even endpoint counts')


def lambda_law():
    """First-letter splitting and right contexts, opposite to A.6."""
    actors = [[0] for _ in range(3)]
    relators = [tuple(map(int, w)) for w in words('012', 5) if w]
    dims = [1]
    for degree in range(1, 11):
        d = len(actors[0])
        relations = Echelon()
        for letter_word in relators:
            rev = letter_word[::-1]
            for j in range(d):
                old = 1 << j
                extra = 0
                rel = 0
                for _ in range(3):
                    for a in rev:
                        extra ^= old << (1 + d * a)
                        old ^= apply(old, actors[a])
                    rel ^= extra
                relations.insert(rel)
        free, projection = relations.quotient(1 + 3 * d)
        assert free[0] == 0
        old_projection = [1] + sum(actors, [])
        actors = [[apply(old_projection[i] << (1 + d * a), projection) for i in free]
                  for a in range(3)]
        dims.append(len(free))
    assert dims == [1, 4, 13, 33, 64, 97, 121, 130, 133, 133, 133]

    def inverse(w):
        return tuple(-a for a in w[::-1])

    def nest(*args):
        out = args[0]
        for z in args[1:]:
            out = inverse(out) + inverse(z) + out + z
        return out

    x, y, z = (1,), (2,), (3,)
    word = (nest(y, x, x, x, z) + nest(y, x, x, y, z, x) +
            nest(y, x, x, z, x, z, z) + nest(z + z, x, y + y, x, x))
    suffix, result = 1, 0
    for a in reversed(word):
        if a == 3:
            result ^= suffix
        for _ in range(1 if a > 0 else 3):
            suffix ^= apply(suffix, actors[abs(a) - 1])
        if a == -3:
            result ^= suffix
    assert result == 0
    print('marked lambda z derivative zero, dimensions', *dims)


if __name__ == '__main__':
    mixed_norm()
    series()
    lambda_law()
