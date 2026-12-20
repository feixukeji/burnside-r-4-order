"""Integer replay of br4_final.md. Read existing logs without changing them."""
import argparse
import re
from functools import lru_cache
from math import comb
from pathlib import Path

assert __debug__
ROOT = Path(__file__).resolve().parents[2]
SCRATCH = Path("work/b74")


@lru_cache(None)
def pell(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, 2*b+a
    return a


def exponent(s):
    return pell(2*s)//2 + 2*s-1 - int(2 <= s <= 4)


def total(r):
    # The two bases have sum 8 and product 8.
    a, b = 0, 1
    for _ in range(r):
        a, b = b, 8*(b-a)
    return a + (r-1)*2**r + 1 - sum(comb(r, j) for j in range(2, 5))


@lru_cache(None)
def layers(s):
    """Ordinary lower central factors on one fixed full support."""
    if s <= 3:
        return ((), (0, 2), (0, 0, 1, 2, 3, 2), (0, 0, 0, 2, 8, 15, 8, 6))[s]
    f = [0]*(3*s+1)
    f[s+1], f[s+2] = s-1, s
    for k in range(s+1):
        m = s-k
        b = (0, 0, 1)[m] if m < 3 else (pell(m)+1)//2-1
        for d in range(m+1):
            if k+d == 0:
                extra = int(m >= 6 and m % 4 != 1)
            elif m in (0, 2):
                extra = 0
            elif m % 2 == 0 or (k == 0 and d == 1 and m % 4 == 1):
                extra = comb(m, d)
            else:
                extra = comb(m-1, d)
            f[3*k+m+d] += comb(s, k)*(comb(m, d)*b+extra)
    assert f[-2:] == [0, 0] and f[-3] == comb(s+1, 2)
    return tuple(f[:-2])


def by_support(r, a, b):
    return [comb(r, s)*sum(layers(s)[a:b+1]) for s in range(1, r+1)]


def ordinary(r):
    return [sum(by_support(r, n, n)) for n in range(1, len(layers(r)))]


def upper(path, r):
    prefix = "factor bounds (including final zero) "
    line, = (x for x in path.read_text().splitlines() if x.startswith(prefix))
    ranks = list(map(int, line[len(prefix):].split()))
    assert ranks[:2] == [r, comb(r+1, 2)] and ranks.pop() == 0
    return [2*r, comb(r, 2)]+ranks[2:]


def compare_lower(path, end):
    lines = path.read_text().splitlines()
    pattern = re.compile(r"weights (\d+) to (\d+) rank (\d+) support totals((?: \d+){7})")
    last = 1
    summed = 14
    high = 0
    bad = []
    for line in lines:
        if not line.startswith("weights "):
            continue
        match = pattern.fullmatch(line)
        assert match, line
        a, b, rank = map(int, match.groups()[:3])
        values = list(map(int, match[4].split()))
        assert last+1 == a <= b <= end and sum(values) == rank
        last = b
        summed += rank
        if a >= 11:
            high += rank
        expected = by_support(7, a, b)
        print(path.name, a, b, "observed", rank, "theorem", sum(expected))
        if values != expected:
            bad.append((a, b, values, expected))
    prefix = "lower bound for log2 of |B(7,4)| "
    totals = [int(x[len(prefix):]) for x in lines if x.startswith(prefix)]
    if not totals:
        print(path.name, "NO FINAL LOWER BOUND,",
              f"last complete interval ends at {last}" if last > 1 else "no interval ranks yet")
        if bad:
            print("intervals with differences", bad)
        return False
    assert last == end and totals == [summed]
    assert f"sum from weight 11 through {end} {high}" in lines
    checks = ["basis and filtration checked", "left and right maps commute",
              "cube and sandwich identity checked", "cycle checked", "swap checked",
              "inversion checked", "transvection checked", "star and trace checked"]
    assert all(tag in lines for tag in checks)
    print(path.name, "lower total", summed, "theorem", sum(ordinary(7)[:end]))
    if bad:
        raise ArithmeticError(("support differences (lo, hi, observed, expected)", bad))
    assert summed == sum(ordinary(7)[:end])
    print(path.name, "all reported intervals and support totals agree")
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--offline", action="store_true", help="skip scratch logs")
    inputs.add_argument("--require-lower", action="store_true",
                        help="exit 2 until lower-overlap.log has a complete result")
    parser.add_argument("--directory", type=Path, default=SCRATCH)
    args = parser.parse_args()
    for r in range(1, 33):
        assert sum(layers(r)) == exponent(r)
        assert sum(comb(r, s)*exponent(s) for s in range(1, r+1)) == total(r)
        assert sum(ordinary(r)) == total(r)
        if r <= 10:
            print("rank", r, "e", exponent(r), "log2", total(r))
        if 2 <= r <= 6:
            assert ordinary(r) == upper(ROOT / f"runs/b74/types-r{r}.log", r)
    print("layer and binomial sums through 32, ordinary factors through 6 OK")
    target = ordinary(7)
    assert (exponent(7), sum(target)) == (40404, 123046)
    print("ordinary 7:", *target)
    print("full support 7:", *layers(7)[7:])
    assert compare_lower(ROOT / "runs/b74/lower-r7-prefix.log", 7)
    if not args.offline:
        bounds = upper(args.directory / "upper-37729437.log", 7)
        assert len(bounds) == len(target) and sum(bounds) == 123047
        assert [u-v for u, v in zip(bounds, target)] == [int(i == 8) for i in range(1, 20)]
        print("upper 37729437 minus theorem: only weight 8,", bounds[7], "-", target[7], "= 1")
        complete = compare_lower(args.directory / "lower-overlap.log", 19)
        if not complete and args.require_lower:
            raise SystemExit(2)


if __name__ == "__main__":
    main()
