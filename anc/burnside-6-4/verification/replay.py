#!/usr/bin/env python3
"""Repeat the two main certificates and compare their independent counts.

By default both programs are executed. --logs-only checks accounting on the
recorded transcripts and is never a substitute for running the certificates.
"""
from argparse import ArgumentParser
from math import comb
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def check(value, why):
    if not value:
        raise ValueError(why)


def execute(label, cmd, work):
    print("Running", label, flush=True)
    result = subprocess.run(cmd, cwd=work, check=True, text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    return result.stdout


def coefficients(weights, cutoff):
    """Product of (1+t^i) for the named generators, truncated to cutoff."""
    row = [1] + [0] * cutoff
    for i, count in weights.items():
        nxt = [0] * (cutoff + 1)
        for j in range(min(cutoff//i, count) + 1):
            m = comb(count, j)
            for k in range(cutoff - j*i + 1):
                nxt[k+j*i] += m * row[k]
        row = nxt
    return row


def upper_bounds(output):
    lines = iter(output.splitlines())
    check(next(lines).startswith("c columns "), "missing initial header")
    sizes = [6]
    for c in range(2, 7):
        k, cols, overlaps, first, powers, rank, new, total = map(int, next(lines).split())
        old = sum(sizes)
        check(k == c and 0 <= first <= min(cols, overlaps), "overlap rank")
        check(first <= rank <= min(cols, first+powers), "low rank")
        # Squares plus unordered pairs minus the old nonoriginal definitions.
        pairs = sum(comb(m, 2) for i, m in enumerate(sizes, 1) if 2*i <= c)
        pairs += sum(m*v for i, m in enumerate(sizes, 1)
                     for j, v in enumerate(sizes, 1) if i < j and i+j <= c)
        check(old + pairs - (old-6) == cols, "low column count")
        poly = coefficients(dict(enumerate(sizes, 1)), c)
        check(powers == sum(poly[1:]), "low fourth-power count")
        check(new == cols-rank and total == old+new, "low cumulative count")
        sizes.append(new)
    check(next(lines).startswith("n columns "), "missing section header")
    width = sizes[-1]+sizes[-2]
    while sizes[-1]:
        k, cols, first, rank, other, deep, total = map(int, next(lines).split())
        check(k == len(sizes) and cols == 6*width, "section column count")
        check(0 <= first <= rank <= cols, "section ranks")
        check(other >= 0 and 0 <= deep <= sizes[-1]*6, "deep count range")
        width = other + deep
        check(width == cols-rank, "section nullity")
        sizes.append(deep)
        check(total == sum(sizes), "high cumulative count")
    check(next(lines) == "factor bounds (including final zero) " +
          " ".join(map(str, sizes)), "reported upper factors")
    check(next(lines) == "upper bound on log2 of order " + str(sum(sizes)), "upper total")
    check(not list(lines), "unexpected lines after upper total")
    # Convert the first two bounds from P to the ordinary lower central series.
    sizes[1] -= sizes[0]
    sizes[0] *= 2
    return sizes


def compare(upper, lower):
    groups = upper_bounds(upper)
    lines = lower.splitlines()
    cuts = [(int(i), int(a)) for i, a in
            re.findall(r"^candidate degree (\d+) dimension (\d+)$", lower, re.M)]
    check([i for i,_ in cuts] == list(range(1, 18)), "candidate cutoffs")
    dims = [1] + [a for _,a in cuts]
    check(all(a < b for a,b in zip(dims,dims[1:])), "candidate dimensions")
    check(lines[len(cuts):len(cuts)+8] == [
        "basis and filtration checked", "left and right maps commute",
        "cube and sandwich identity checked", "cycle checked", "swap checked",
        "inversion checked", "transvection checked", "star and trace checked"
    ], "missing algebra test")
    triples = [tuple(map(int, line)) for line in
               re.findall(r"^weights (\d+) to (\d+) rank (\d+)$", lower, re.M)]
    total = 2*6
    check(total == groups[0], "abelianization")
    high = 0
    start = 2
    for a,b,r in triples:
        check(start == a and a <= b <= 2*a-1 and b < len(groups), "interval coverage")
        # Labels of lengths a-1 through b-1 represent J^(a-1) modulo J^b.
        check(0 <= r <= 6*(dims[b-1]-dims[a-2]), "translation width")
        check(r == sum(groups[a-1:b]), "upper/lower mismatch on [%d,%d]" % (a,b))
        print("weights %2d..%2d    upper = lower = %4d" % (a,b,r))
        total += r
        start = b+1
        if a >= 11:
            high += r
    check(len(groups) == start and groups[-1] == 0, "zero layer")
    check(lines[-2] == "sum from weight 11 through 16 " + str(high), "terminal sum")
    check(lines[-1] == "lower bound for log2 of |B(6,4)| " + str(total), "lower total")
    check(total == sum(groups), "total mismatch")
    print("Algebra dimensions by degree", [dims[0]]+[b-a for a,b in zip(dims,dims[1:])])
    print("Logarithms of ordinary lower central factors", groups)
    print("Including the abelianization, both sums are",total)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--logs-only", action="store_true")
    options = parser.parse_args()
    saved = [(HERE/"logs"/(stem+".txt")).read_text() for stem in ("upper", "lower")]
    if options.logs_only:
        print("Accounting only. Neither verification program was run.")
        compare(*saved)
        return
    with tempfile.TemporaryDirectory(prefix="b64-replay-") as work:
        binary = Path(work)/"lower"
        subprocess.run(["g++","-std=c++17","-O3","-D_GLIBCXX_ASSERTIONS",
                        str(HERE/"lower.cpp"),"-o",str(binary)], cwd=work, check=True)
        upper = execute("the upper bound", [sys.executable,"-I",str(HERE/"upper.py")], work)
        lower = execute("the lower bound", [str(binary)], work)
        compare(upper, lower)
        check([upper,lower] == saved, "results differ from supplied transcripts")
    print("Both replays match the recorded transcripts.")


if __name__ == "__main__":
    main()
