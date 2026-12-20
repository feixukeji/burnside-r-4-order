"""Square-free marked list quotient by splitting at the RIGHT endpoint.

Only generic XOR elimination is shared with the previous audit. This
constructs the list quotient with the opposite context eliminated first.
"""
from functools import cache
from pathlib import Path
import sys

from scalar import strips

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'br4_audit'))
from gf2 import apply, orbit


class Marked:
    def __init__(self):
        self.n = 0
        self.basis = [b'']
        self.raw_words = [b'']
        self.rows = []
        self.dimension = 1
        self.whole = 0

    @staticmethod
    def reduce(w):
        assert not w
        return 1

    def extend(self, *, enlarged=False):
        n = self.n + 1
        labels = bytes(range(n))
        olds = labels[:-1]
        size = self.dimension
        masks = [labels.replace(bytes([letter]), b'') for letter in labels]
        to_old = [bytes.maketrans(mask, olds) for mask in masks]
        to_new = [bytes.maketrans(olds, mask) for mask in masks]
        nxt = Marked()
        nxt.n = n
        nxt.raw_words = [w.translate(to_new[a]) + bytes([a]) for a in labels for w in self.basis]

        @cache
        def raw(w):
            a = w[-1]
            return self.reduce(w[:-1].translate(to_old[a])) << (size*a)

        @cache
        def whole(mark_order):
            row = 0
            for w in strips(tuple(mark_order)):
                row ^= raw(bytes(w))
            return row

        # Relations with final context are built into raw(). Seed the
        # remaining nonempty contexts by adding the first new letter.
        prepend = [raw(labels[-1:] + w) for w in self.raw_words]
        rows = [apply(s, prepend) for s in self.rows]
        permutations = []
        if n > 1:
            permutations = [bytes.maketrans(labels, p)
                            for p in (labels[1:] + labels[:1], labels[1::-1] + labels[2:])]
        full = whole(labels)
        if enlarged:
            rows.extend(full ^ whole(labels.translate(p)) for p in permutations)
        else:
            rows.append(full)
        columns = [[raw(w.translate(p)) for w in nxt.raw_words] for p in permutations]
        relations = orbit(rows, columns)
        free, proj = relations.quotient(len(nxt.raw_words))
        nxt.rows = relations.queue
        nxt.basis = [nxt.raw_words[i] for i in free]
        nxt.dimension = len(free)
        nxt.whole = apply(full, proj)

        @cache
        def reduce(w):
            return apply(raw(w), proj)

        nxt.reduce = reduce
        return nxt
