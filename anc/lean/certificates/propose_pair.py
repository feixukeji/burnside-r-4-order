"""Reproduce the exterior-identity cuts checked by BlockRun.lean.

The search uses binary elimination after imposing the two exterior
conditions and x,y symmetry. It then cancels the rows of smaller
support by deletion. The Boolean checker in Lean recomputes all rows
and checks both the certificate and its reversal independently.
"""
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

LETTERS = "xyz"


def words(letters):
    for order in permutations(letters):
        for sizes in product(range(3), repeat=len(order) + 1):
            yield "".join("a" * i + t for t, i in zip(order + ("",), sizes))


def multiply(u, v):
    terms = set()
    for left in u:
        for right in v:
            w = left + right
            if "aaa" not in w and all(w.count(c) <= 1 for c in LETTERS):
                terms.symmetric_difference_update([w])
    return terms


@lru_cache(None)
def norm(word):
    value = {""}
    for letter in word:
        value = multiply(value, {"", letter})
    value.remove("")
    return multiply(multiply(value, value), value)


def full_class(w):
    if any(w.count(c) != 1 for c in LETTERS) or "aaa" in w:
        return None
    v = w.replace("y", "x")
    if "xx" in v or "xzx" in v:
        return None
    return v


def orbit(w):
    if any(w.count(c) > 1 for c in LETTERS):
        return None
    if any(t in w for t in ("aaa", "xy", "yx", "xzy", "yzx")):
        return None
    return min(w, w.translate(str.maketrans("xy", "yx")))


def cuts():
    for width in range(1, 6):
        for length in range(1, 5):
            for w in words(LETTERS):
                if len(w) != 3 + width:
                    continue
                for i in range(len(w) - length + 1):
                    middle = w[i:i+length]
                    if "a" in middle:
                        yield w[:i], middle, w[i+length:]


def classes(key, expanded):
    s, middle, t = expanded
    result = set()
    for u in norm(middle):
        name = key(s + u + t)
        if name is not None:
            result.symmetric_difference_update([name])
    return result


def solve():
    def pivot(w):
        return len(w), w

    table = {}
    rows = []

    def reduce_row(value, indices):
        while value:
            lead = max(value, key=pivot)
            if lead not in table:
                break
            row, coeffs = table[lead]
            value ^= row
            indices ^= coeffs
        return value, indices

    for cut in cuts():
        row, coefficients = reduce_row(classes(full_class, cut), {len(rows)})
        if not row:
            continue
        table[max(row, key=pivot)] = row, coefficients
        rows.append(cut)
        residual, chosen = reduce_row({"xaxz"}, set())
        if not residual:
            return [rows[i] for i in sorted(chosen)]
    raise ValueError("The candidate rows did not span the requested identity")


def recipe():
    selected = solve()
    correction = set()
    for s, middle, t in selected:
        for n in range(1, 4):
            for deleted in combinations(sorted(set(middle) - {"a"}), n):
                shorter = "".join(c for c in middle if c not in deleted)
                cut = s, shorter, t
                if shorter and classes(orbit, cut):
                    correction.symmetric_difference_update([cut])
    return selected + sorted(correction)


if __name__ == "__main__":
    rows = recipe()
    actual = "".join("|".join(cut) + "\n" for cut in rows).encode()
    if actual != Path(__file__).with_name("pair.txt").read_bytes():
        raise SystemExit("pair.txt does not agree with the search")
    print(f"Reproduced all {len(rows)} cuts of pair.txt byte for byte")
