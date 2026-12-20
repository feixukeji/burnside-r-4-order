"""Concrete group word for the (2^6,1) boundary line in weight thirteen."""
from itertools import product
from pathlib import Path
import sys

from type_ranks import insert

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "br4_final_audit"))
from weight8 import bracket, lift, read_old


def cycle_colors(size):
    # Edge i goes from the second mark of block i to the first mark of i+1.
    for tail in product(((2, 3), (3, 2)), repeat=size-1):
        edges = ((2, 3),) + tail
        yield tuple((edges[(i-1) % size][1], edges[i][0]) for i in range(size))


def test():
    doubled, singleton = 1, 2
    square_slots = set(range(7)) - {doubled, singleton}
    words = lift(read_old())[doubled]
    value = 0
    assert sum(all(x != y for x, y in colors) for colors in cycle_colors(7)) == 1

    for colors in cycle_colors(7):
        square = {i: bracket(*colors[i]) for i in square_slots}
        if not all(square.values()):
            continue
        coefficient = 0
        for w in words:
            assert w[0] == 0 and w.count(doubled) == 2
            assert set(w) == set(range(7))
            assert sum(2 if i in square_slots else 1 for i in w) == 13
            for orientation in (colors[doubled], colors[doubled][::-1]):
                double = iter(orientation)
                current = square[w[0]]
                for i in w[1:]:
                    actors = ((next(double),) if i == doubled else
                              colors[i] if i == singleton else (square[i],))
                    for actor in actors:
                        current = bracket(current, actor)
                coefficient ^= current == 1
        if all(x != y for x, y in colors):
            assert coefficient == 1
        else:
            assert coefficient == 0
        value ^= coefficient
    assert value == 1

    # The path functional kills the blockwise full symmetrizers from
    # weight fourteen. A same-color block gives a fixed-point-free
    # cancellation. Otherwise the simultaneous flip of all blocks does.
    for colors in cycle_colors(7):
        flips = tuple(int(x == y) for x, y in colors)
        flips = ((1,)*7 if not any(flips) else
                 tuple(int(i == flips.index(1)) for i in range(7)))
        for bits in product((0, 1), repeat=7):
            partner = tuple(a ^ b for a, b in zip(bits, flips))
            before = tuple(pair[::-1] if swap else pair for pair, swap in zip(colors, bits))
            after = tuple(pair[::-1] if swap else pair
                          for pair, swap in zip(colors, partner))
            assert partner != bits
            assert after == before or after == tuple(tuple(5-x for x in pair) for pair in before)

    edge_rows = {}
    for j in range(2, 7):
        insert(edge_rows,(1 << 0) | (1 << j))
    assert len(edge_rows) == 5

    print("weight 13 word terms", len(words), "ordered mark read", value)
    print("weight 8 one doubled name: 84 polarized + 5 edges + 1 ordered mark = 90")


if __name__ == "__main__":
    test()
