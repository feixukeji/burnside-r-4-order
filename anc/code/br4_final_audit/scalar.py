"""Independent parity and affine checks for Final sections 2 and 3."""
from functools import cache
from itertools import combinations, permutations, product


def add_word(out, word):
    out.symmetric_difference_update((word,))


@cache
def strips(word):
    """Three nonempty strips, extracted by positions, with parity."""
    full = (1 << len(word)) - 1
    sub = [tuple(x for j, x in enumerate(word) if mask >> j & 1)
           for mask in range(full + 1)]
    out = set()
    for a in range(1, full):
        left = full ^ a
        b = (left - 1) & left
        while b:
            add_word(out, sub[a] + sub[b] + sub[left ^ b])
            b = (b - 1) & left
    return out


def inversions(word, adjacent):
    return sum(word[i] > word[j] for i, j in combinations(range(len(word)), 2)
               if (j == i + 1) == adjacent) % 2


def four(word):
    return sum(max(word[i + 1], word[j]) > max(word[i], word[j + 1])
               for i, j in combinations(range(len(word) - 1), 2)
               if i + 1 < j) % 2


def scalar(word):
    return inversions(word, False) ^ four(word)


def gaps(k):
    for a in range(k + 1):
        for b in range(a, k + 1):
            for mask in range(1 << (k + 3)):
                parts, gap = [], 0
                for lo, hi in ((0, a), (a, b), (b, k)):
                    word = []
                    for i in range(lo, hi + 1):
                        if mask >> gap & 1:
                            word.append(-1)
                        gap += 1
                        if i != hi:
                            word.append(i)
                    parts.append(tuple(word))
                yield parts


def positions(word, k):
    return [i for i, x in enumerate(word) if 0 <= x < k]


def compressed():
    for k in (2, 4):
        count = 0
        for u, v, t in gaps(k):
            count += 1
            seen = [0] * (1 if k == 2 else 6)
            for z in strips(v):
                w = u + z + t
                inds = positions(w, k)
                if k == 2:
                    seen[0] ^= (inds[1] - inds[0] != 1)
                elif inds[1] == inds[0] + 1 and inds[3] == inds[2] + 1:
                    inner = {w[inds[1]], w[inds[2]]}
                    for j, ab in enumerate(combinations(range(4), 2)):
                        seen[j] ^= (len(inner.intersection(ab)) == 1)
            assert not any(seen)
        assert count == {2: 192, 4: 1920}[k]
        print(f'context patterns with {k} selected labels: {count}')


def recurrence():
    counts = [6, 12, 92, 302, 1312, 4294, 15110]
    for n in range(3, 10):
        parity = [0, 0, 0]
        terms = strips(tuple(range(n)))
        assert len(terms) == counts[n - 3]
        for w in terms:
            parity[0] ^= inversions(w, False)
            parity[1] ^= inversions(w, True)
            parity[2] ^= four(w)
        assert parity == [n * (n - 1) // 2 % 2, 0,
                          ((n - 1) * (n - 2) // 2 - 1) % 2]
        if n == 9:
            continue
        for w in permutations(range(n)):
            p = w.index(0)
            w_prime = tuple(a + 1 for a in w[:p]) + (0, 1) + tuple(a + 1 for a in w[p + 1:])
            assert four(w_prime) ^ four(w) == (p + inversions(w, True)) % 2
    for n in range(3, 8):
        for w in permutations(range(n)):
            for i in range(n - 2):
                for j in range(i + 3, n + 1):
                    if n == 7 and w[0] > 1:
                        continue
                    assert sum(scalar(w[:i] + z + w[j:]) for z in strips(w[i:j])) % 2 == (j - i) % 2
    print('split recurrence and uncompressed samples passed')


def mul(left, right, cutoff):
    out = set()
    for u in left:
        for v in right:
            if len(u) + len(v) <= cutoff:
                add_word(out, u + v)
    return out


def affine():
    # Includes g with repeated actors, and contexts with overlaps.
    for h, max_unit in ((3, 6), (4, 5)):
        def phi(w):
            if len(set(w)) != h:
                return 0
            return len(w) == h + 1 or len(w) == h and scalar(w)
        for size in range(max_unit + 1):
            for g in product(range(h), repeat=size):
                unit = {()}
                for x in g:
                    unit = mul(unit, {(), (x,)}, h + 1)
                unit.remove(())
                cube = mul(mul(unit, unit, h + 1), unit, h + 1)
                for total in range(h - 1):  # cube has degree >= 3
                    for context in product(range(h), repeat=total):
                        for i in range(total + 1):
                            u, v = context[:i], context[i:]
                            assert sum(phi(u + w + v) for w in cube
                                       if len(w) + total <= h + 1) % 2 == 0
    # Homogeneous augmented leading term of a group commutator is AB+BA.
    # The extra affine letter -1 denotes an initial translation coordinate.
    for s in range(3, 10):
        def leading(inputs, i, pure):
            vec = {(inputs[0],)}
            for x in inputs[1:]:
                vec = mul(vec, {(x,)}, len(inputs)) ^ mul({(x,)}, vec, len(inputs))
            actor_words = set()
            for w in vec:
                if w[0] == i and (not pure or i not in w[1:]):
                    a = w[1:]
                    if len(set(a)) == s - pure:
                        add_word(actor_words, tuple(sorted(a)))
            return len(actor_words) % 2
        for i in range(s):
            others = [a for a in range(s) if a != i]
            for j in others:
                w = (j, i, i, i, *(a for a in others if a != j))
                assert [leading(w, k, False) for k in range(s)] == [int(i == k) for k in range(s)]
        for b, c in combinations(range(s), 2):
            a = next(i for i in range(s) if i not in (b, c))
            tail = tuple(i for i in range(s) if i not in (a, b, c))
            terms = [(b, *abc, *tail) for abc in ((a, a, c), (a, c, a), (c, a, a))]
            assert [sum(leading(w, i, True) for w in terms) % 2 for i in range(s)] == [
                int(i in (b, c)) for i in range(s)]
    print('affine cube samples, edge readings, and lambda leading terms passed')


if __name__ == '__main__':
    compressed()
    recurrence()
    affine()
