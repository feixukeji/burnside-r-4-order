"""Class-six exponent-four upper collection using genuine group equalities.

Rewrite the leftmost adjacent inversion or square. Compare the two branches
of every relevant length-three overlap and collect fourth powers. The
collection output is used only to certify equality to the identity.
"""
from gf2 import Echelon, support


class Collection:
    def __init__(self, rank):
        self.rank = rank
        self.weights = [1] * rank
        self.heads = {}
        self.defined = set()
        self.tails = {}

    def rewrite(self, j, i):
        return (() if i == j else (i, j)) + self.heads.get((j, i), ())

    def collect(self, word, tail=0):
        word = list(word)
        i = 0
        while i + 1 < len(word):
            a, b = word[i:i + 2]
            if a < b:
                i += 1
                continue
            tail ^= self.tails.get((a, b), 0)
            word[i:i + 2] = self.rewrite(a, b)
            i = max(0, i - 1)
        return tuple(word), tail

    def refine(self, degree):
        w = self.weights
        size = len(w)
        possible = [(j, i) for j in range(size) for i in range(j + 1)
                    if w[j] + (1 if i == j else w[i]) <= degree]
        preferred = {p for p in possible if p not in self.defined and not self.heads.get(p)
                     and ((degree == 2) or (p[0] != p[1] and w[p[0]] == degree - 1
                          and p[1] < self.rank and p[0] >= 2 * self.rank))}
        columns = sorted((p for p in possible if p not in self.defined),
                         key=lambda p: (p not in preferred, p[0] != p[1], p))
        self.tails = {p: 1 << i for i, p in enumerate(columns)}
        relations = Echelon()
        for i in range(size):
            for j in range(i, size):
                if w[i] + w[j] + 1 > degree:
                    break
                for k in range(j, size):
                    if j != k and w[i] + w[j] + w[k] > degree:
                        break
                    left, u = self.collect(self.rewrite(k, j) + (i,), self.tails.get((k, j), 0))
                    right, v = self.collect((k,) + self.rewrite(j, i), self.tails.get((j, i), 0))
                    assert left == right
                    relations.insert(u ^ v)

        def fourth_powers(prefix, start, budget):
            for j in range(start, size):
                if w[j] > budget:
                    break
                new = prefix + (j,)
                head, tail = self.collect(new * 4)
                assert not head
                relations.insert(tail)
                fourth_powers(new, j + 1, budget - w[j])

        fourth_powers((), 0, degree)
        free, images = relations.quotient(len(columns))
        assert all(columns[c] in preferred for c in free)
        self.defined.update(columns[c] for c in free)
        for p, image in zip(columns, images):
            if image:
                self.heads[p] = self.heads.get(p, ()) + tuple(size + j for j in support(image))
        self.weights.extend([degree] * len(free))
        self.tails = {}
        print(f"rank {self.rank}, layer {degree}: {len(columns)} columns, "
              f"{len(relations.rows)} relations, {len(free)} names", flush=True)

    def commutator(self, prefix, suffix, trace=None):
        head, _ = self.collect(prefix)
        for letter in suffix:
            # Each nonzero coordinate denotes a named group word of exponent
            # at most four. Inversion is reversal followed by cubing letters.
            inverse = tuple(x for x in reversed(head) for _ in range(3))
            head, _ = self.collect(inverse + (letter,) * 3 + head + (letter,))
            if trace is not None:
                trace.append(head)
        return head


def main():
    for rank, prefix, suffix in [(3, (0, 0), (1, 1, 1, 2)),
                                  (4, (1,), (0, 2, 3, 3, 3))]:
        collection = Collection(rank)
        for degree in range(2, 7):
            collection.refine(degree)
        trace = []
        word = collection.commutator(prefix, suffix, trace)
        assert not word, word
        if rank == 3:
            trace.insert(0, collection.collect(prefix)[0])
        leading = [tuple(j for j in head if collection.weights[j] == i)
                   for i, head in enumerate(trace, 2)]
        print(f"weight six law, rank {rank}: zero; leading coordinate trace {leading}", flush=True)
    collection = Collection(2)
    for degree in range(2, 7):
        collection.refine(degree)
    assert sum(collection.weights.count(i) for i in range(1, 7)) == 12
    a = collection.commutator((1,), (0, 0, 0, 0))
    b = collection.commutator((1,), (0, 0, 1, 1))
    assert a == b and a
    print('rank two, weight five: equal nonzero words of types (4,1) and (3,2)')


if __name__ == "__main__":
    main()
