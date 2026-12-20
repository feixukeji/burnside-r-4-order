"""Two local checks and optional extraction of all small supports at rank six."""
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path
import sys

from final import layers

assert __debug__
UPPER = Path(__file__).resolve().parents[2] / "burnside-6-4/verification/upper.py"


def engine(rank):
    g = run_path(str(UPPER))["run"].__globals__
    g.update(D=rank, X=range(rank))
    return g


def triple():
    """Only group equalities through weight seven are needed."""
    low = engine(4)["Low"]()
    for c in range(2, 8):
        low.extend(c)
    j = 1
    for i, expected in zip((0, 2, 3, 3, 3), ((8,), (16,), (44,), (122,), ())):
        assert j > i
        term = low.head.get((j, i), ())
        assert term == expected
        if term:
            j, = term
    print("[a,b,c,x,x,x] in gamma_8")


def act(u, x):
    # 0, v, p, q are encoded by 0, 1, 2, 3.
    if u == x or not u or not x:
        return 0
    return x if u == 1 else u if x == 1 else 1


def top():
    tensor = ((1, 1), (2, 3), (3, 2))
    for u, t in product(range(1, 4), repeat=2):
        v = 0
        for a, b in tensor:
            v ^= 1 << act(act(act(u, a), t), b)
        # Keep coordinates v,p,q only. Zero vector has no coordinates.
        assert v & ~1 == (1 << act(u, t)) & ~1
    for c, d in product((2, 3), repeat=2):
        M = []
        for u, x in tensor:
            row = []
            for y, z in tensor:
                r = u
                for letter in (y, c, d, z, x):
                    r = act(r, letter)
                row.append(int(r == 1))
            M.append(row)
        assert sum(map(sum, M)) % 2 == int(c != d)
        if (c, d) == (2, 3):
            assert M == [[0, 0, 0], [0, 0, 1], [1, 1, 0]]
            print("top test on [x^2,y,c,y^2,x]", M)


def six():
    """Count supports of actual upper-bound names. Use Sun--Hu for the lower."""
    g = engine(6)
    low = g["Low"]()
    for c in range(2, 7):
        low.extend(c)
        if c == 5:
            init = {op: low.initial(op) for op in g["SUBS"]+g["BETAS"]}
    support = [1 << i for i in range(6)]
    for i, j in low.definition[6:]:
        support.append(support[i] | support[j])
    assert len(support) == len(low.w)
    counts = [Counter()]
    for n in range(1, 7):
        deep = [u for u, w in zip(support, low.w) if w == n]
        counts.append(Counter(deep))
    prev, cur = g["seed"](low, init)
    while cur.deep:
        assert len(deep) == cur.deep
        delta = cur.difference_maps(prev)
        nxt, _ = cur.extend(delta)
        deep = [deep[j//6] | (1 << (j%6)) for j in nxt.lift[:nxt.deep]]
        counts.append(Counter(deep))
        print("weight", len(counts)-1, "upper", len(deep), flush=True)
        cur.connect(nxt, delta)
        prev, cur = cur, nxt
    assert sum(sum(c.values()) for c in counts) == 18191
    for mask in range(1, 64):
        s = mask.bit_count()
        vals = [c[mask] for c in counts]
        if s == 1:
            vals[1] += 1
            vals[2] -= 1
        target = list(layers(s))
        assert vals == target + [0]*(len(vals)-len(target)), (mask, vals)
        if mask == (1 << s)-1:
            print("support", s, "e", sum(vals), "ordinary weights from s:", *target[s:])
    print("all 63 supports OK (lower bound input: Sun--Hu)")


if __name__ == "__main__":
    if sys.argv[1:] == ["--six"]:
        six()
    else:
        assert len(sys.argv) == 1
        top()
        triple()
