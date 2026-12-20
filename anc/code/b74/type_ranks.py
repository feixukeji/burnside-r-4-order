"""Ranks of the spans of fixed-content commutators in each upper section."""
from collections import Counter
from math import comb


def insert(rows, value):
    while value:
        pivot = value.bit_length() - 1
        if pivot not in rows:
            rows[pivot] = value
            return
        value ^= rows[pivot]


class Types:
    def __init__(self, rank, image):
        self.rank = rank
        self.image = image
        self.rows = {
            tuple(int(i == j) for j in range(rank)): {i: 1 << i}
            for i in range(rank)
        }

    def advance(self, weight, bracket_maps, dimension):
        new = {}
        for alpha, rows in self.rows.items():
            for letter, table in enumerate(bracket_maps):
                beta = list(alpha)
                beta[letter] += 1
                target = new.setdefault(tuple(beta), {})
                for value in rows.values():
                    insert(target, self.image(value, table))
        self.rows = {alpha: rows for alpha, rows in new.items() if rows}
        self.report(weight, dimension)

    def report(self, weight, dimension):
        groups = {}
        for alpha, rows in self.rows.items():
            kind = tuple(sorted((i for i in alpha if i), reverse=True))
            groups.setdefault(kind, Counter())[len(rows)] += 1
        for kind, counts in sorted(groups.items()):
            rank, multiplicity = next(iter(counts.items()))
            if len(counts) != 1:
                raise ArithmeticError(f"permutation ranks differ: {weight} {kind} {counts}")
            expected = 1
            slots = self.rank
            for amount in Counter(kind).values():
                expected *= comb(slots, amount)
                slots -= amount
            if multiplicity != expected:
                raise ArithmeticError(f"missing permuted type: {weight} {kind} {counts}")
            print("TYPE", self.rank, weight, ",".join(map(str, kind)), rank, multiplicity)
        total = sum(map(len, self.rows.values()))
        pivots = {}
        for rows in self.rows.values():
            for value in rows.values():
                insert(pivots, value)
        if len(pivots) != dimension:
            raise ArithmeticError(f"weight {weight}: commutators do not span {dimension}")
        print("TYPE_SUM", self.rank, weight, dimension, total, total-dimension, flush=True)


def replay(upper, record=None):
    low = upper["Low"]()
    rank = upper["D"]
    types = Types(rank, upper["image"])
    types.report(1, rank)
    print("c columns overlaps overlap-rank powers rank new cumulative")
    for weight in range(2, 7):
        low.extend(weight)
        if weight == 5:
            operations = upper["SUBS"] + upper["BETAS"]
            initial = {op: low.initial(op) for op in operations}
    names = {weight: [i for i, w in enumerate(low.w) if w == weight]
             for weight in range(1, 7)}
    names[2] = [i for i in names[2] if low.definition[i][0] != low.definition[i][1]]
    for weight in range(2, 7):
        index = {name: i for i, name in enumerate(names[weight])}
        maps = []
        for x in range(rank):
            table = []
            for j in names[weight-1]:
                if j == x:
                    table.append(0)
                    continue
                key = (max(j, x), min(j, x))
                table.append(upper["vec"](index[k] for k in low.head.get(key, ()) if k in index))
            maps.append(table)
        types.advance(weight, maps, len(index))
        if record:
            record(weight,maps,types.rows)

    prev, cur = upper["seed"](low, initial)
    bounds = [low.w.count(i) for i in range(1, 7)]
    print("n columns difference-rank closed-rank other deep cumulative")
    while cur.deep:
        delta = cur.difference_maps(prev)
        nxt, stats = cur.extend(delta)
        bounds.append(nxt.deep)
        print(len(bounds)-1, *stats, sum(bounds), flush=True)
        maps = [nxt.M[x:rank*cur.deep:rank] for x in range(rank)]
        types.advance(len(bounds), maps, nxt.deep)
        if record:
            record(len(bounds),maps,types.rows)
        cur.connect(nxt, delta)
        prev, cur = cur, nxt
    print("factor bounds (including final zero)", *bounds)
    print("upper bound on log2 of order", sum(bounds))
