"""Uniform C_h certificate. Run with python -B -S from any directory.

The gap check is for *all* lengths, by parity of onto maps from each gap.
The direct cubic enumeration at the end is only a cross-check.
"""
from itertools import combinations, permutations, product

assert __debug__


def scalar(w):
    """Nonadjacent inversions and two disjoint adjacent pairs."""
    n = len(w)
    v = sum(x > y for i, x in enumerate(w) for y in w[i+2:])
    v += sum(max(w[i+1], w[j]) > max(w[i], w[j+1])
             for i in range(n-3) for j in range(i+2, n-1))
    return v % 2


def tests(w, k):
    """The selected labels are 0,...,k-1. All others are irrelevant."""
    if k == 2:
        return int(abs(w.index(0)-w.index(1)) != 1)
    # Bit t-1 corresponds to the matching in which 0 is paired with t.
    (i, a), (j, b), (l, c), (m, d) = (
        (i, v) for i, v in enumerate(w) if 0 <= v < 4)
    if j != i+1 or m != l+1:
        return 0
    return sum(1 << (t-1) for t in range(1, 4)
               if (b in (0, t)) != (c in (0, t)))


def check_local_changes():
    # Exchange two consecutive values. Only a change at the maximum
    # of a quadruple can matter. Check all relative orders there.
    for w in permutations(range(4)):
        def middle(u):
            return int(max(u[1:3]) > max(u[0], u[3]))
        for x in range(3):
            u = tuple(a ^ x ^ (x+1) if a in (x, x+1) else a for a in w)
            expected = (tests(w, 4) & 1) if x == 2 else 0
            assert middle(w) ^ middle(u) == expected
    # Splitting the minimum 0 into 0,1 leaves every old comparison
    # unchanged. New pairs across the two minima have these truth tables.
    for x, y in ((2, 3), (3, 2)):
        assert (max(y, 0) > max(x, 1)) == (x < y)
        assert (max(1, x) > max(0, y)) == (x > y)
        assert not max(0, 1) > max(x, y)


def parts(labels):
    """Compress each nonempty gap to one filler (-1)."""
    for bits in product((0, 1), repeat=len(labels)+1):
        yield sum(((-1,)*b + (a,) for b, a in zip(bits, labels)), ()) + (-1,)*bits[-1]


def allocations(n):
    for f in product(range(3), repeat=n):
        if len(set(f)) == 3:
            yield tuple(sorted(range(n), key=f.__getitem__))


def check_gaps():
    # The block can contain at most 4 selected labels and 5 gaps.
    orders = [list(allocations(n)) for n in range(10)]
    for k in (2, 4):
        count = 0
        for a in range(k+1):
            for b in range(a, k+1):
                # Number selected labels in original input order.
                for left, mid, right in product(parts(range(a)), parts(range(a, b)),
                                                parts(range(b, k))):
                    result = 0
                    for perm in orders[len(mid)]:
                        w = left + tuple(mid[i] for i in perm) + right
                        result ^= tests(w, k)
                    assert not result, (k, left, mid, right, result)
                    count += 1
        print("all lengths: selected", k, "gap patterns", count, "zero")


def check_recursion():
    # Nonempty columns 0,1,2. For a fixed pair, require the first
    # occurrence to be assigned to a later column than the second.
    # Track the occupied subset as further letters are assigned.
    state = {3, 5, 6}
    seen = []
    while state not in seen:
        seen.append(state)
        nxt = set()
        for mask in state:
            for bit in (1, 2, 4):
                nxt.symmetric_difference_update({mask | bit})
        state = nxt
    assert seen == [{3, 5, 6}, {7}] and state == {7}
    # J_n = (n-1 choose 2) - 1; parity has period four.
    from math import comb
    for n in range(3, 7):
        j = comb(n-1, 2)-1
        assert (j+comb(n, 2)) % 2 == n % 2
        assert j+n-1 == comb(n, 2)-1
    print("all lengths: inversion count and minimum split OK")


def check_direct():
    for n in range(3, 10):
        rows = set()
        for w in allocations(n):
            rows.symmetric_difference_update({w})
        value = 0
        for w in rows:
            value ^= scalar(w)
        assert value == n % 2
        print("direct length", n, "odd coefficients", len(rows), "value", value)
    for n in range(3, 8):
        for w in permutations(range(n)):
            p = w.index(0)
            u = tuple(x+1 for x in w[:p]) + (0, 1) + tuple(x+1 for x in w[p+1:])
            def inv(x):
                return sum(a > b for a, b in combinations(x, 2))
            # Extract J by cancelling the nonadjacent inversion part.
            def dom(x):
                return scalar(x) ^ ((inv(x)+sum(a>b for a, b in zip(x, x[1:]))) % 2)
            assert dom(u) ^ dom(w) == (p+sum(a>b for a, b in zip(w, w[1:]))) % 2
    print("direct checks OK")


if __name__ == "__main__":
    check_local_changes()
    check_gaps()
    check_recursion()
    check_direct()
