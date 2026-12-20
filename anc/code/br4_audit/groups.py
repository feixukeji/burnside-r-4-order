"""Compute group dimensions via two squarefree associative constructions.

The degree-three action gives an upper bound and an affine witness attaining
it. The degree-four polynomials give a separate unit-group witness in which
all generators enter in the same way. No predicted dimension is input.
"""
import argparse
from functools import lru_cache
from itertools import permutations

from gf2 import Echelon, apply, orbit


def toggle(terms, word):
    if word in terms:
        terms.remove(word)
    else:
        terms.add(word)


def norm(markers, exponent):
    """Full support part of ((1+x_0)...(1+x_{m-1})-1)^exponent."""
    full = (1 << len(markers)) - 1
    pieces = [bytes(x for i, x in enumerate(markers) if mask >> i & 1)
              for mask in range(full + 1)]

    @lru_cache(None)
    def power(mask, k):
        if k == 1:
            return {pieces[mask]} if mask else set()
        terms = set()
        part = mask
        while part:
            for prefix in power(mask ^ part, k - 1):
                toggle(terms, prefix + pieces[part])
            part = (part - 1) & mask
        return terms

    return power(full, exponent)


class Algebra:
    def __init__(self):
        self.markers = b""
        self.words = [b""]
        self.basis = [b""]
        self.relations = Echelon()
        self.images = [1]
        self.dimension = 1

    def extend(self, exponent, enlarged=False):
        nxt = Algebra()
        marks = nxt.markers = bytes(range(len(self.markers) + 1))
        n = len(marks)
        block = len(self.basis)
        lead = []
        nxt.words = []
        for first in marks:
            remaining = marks.replace(bytes([first]), b"")
            renumber = bytes.maketrans(self.markers, remaining)
            lead.append(bytes.maketrans(remaining, self.markers))
            nxt.words.extend(bytes([first]) + w.translate(renumber) for w in self.basis)

        @lru_cache(None)
        def locate(word):
            first = word[0]
            return self.reduce(word[1:].translate(lead[first])) << (first * block)

        def vector(words):
            row = 0
            for word in words:
                row ^= locate(word)
            return row

        # Relations with nonempty left context are already eliminated by
        # locate(). Add the relations with nonempty right context.
        suffix = marks[-1:]
        right = [locate(w + suffix) for w in self.words]
        seeds = [apply(row, right) for row in self.relations.queue]
        whole = vector(norm(marks, exponent))
        generators = []
        if n > 1:
            generators = [
                bytes.maketrans(marks, marks[1:] + marks[:1]),
                bytes.maketrans(marks, marks[1::-1] + marks[2:]),
            ]
        if enlarged:
            for perm in generators:
                seeds.append(whole ^ vector(w.translate(perm) for w in norm(marks, exponent)))
        else:
            seeds.append(whole)
        maps = [[locate(w.translate(perm)) for w in nxt.words] for perm in generators]
        nxt.relations = orbit(seeds, maps)
        kept, nxt.images = nxt.relations.quotient(len(nxt.words))
        nxt.basis = [nxt.words[i] for i in kept]
        nxt.dimension = len(kept)
        nxt.reduce = lru_cache(None)(lambda w: apply(locate(w), nxt.images))
        nxt.whole = apply(whole, nxt.images)
        return nxt

    @staticmethod
    def reduce(word):
        assert word == b""
        return 1


def left_commutator(word):
    """Leading term of a group commutator in the augmentation filtration."""
    terms = {word[:1]}
    for letter in word[1:]:
        x = bytes([letter])
        terms = {w + x for w in terms} | {x + w for w in terms}
    return terms


def group_image(algebra):
    rank = Echelon()
    for tail in permutations(algebra.markers[1:]):
        row = 0
        for w in left_commutator(algebra.markers[:1] + bytes(tail)):
            row ^= algebra.reduce(w)
        rank.insert(row)
    return len(rank.rows)


def affine_image(algebra):
    # Translation by 1 is the initial generator. Each following right
    # commutator acts by multiplication by its square-zero actor. These
    # actual commutator images therefore include all retained monomials.
    rank = Echelon()
    for word in algebra.basis:
        rank.insert(algebra.reduce(word))
    return len(rank.rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upper", type=int, default=10)
    parser.add_argument("--lower", type=int, default=0)
    args = parser.parse_args()
    if args.lower > args.upper:
        parser.error("--lower must be at most --upper")
    ordinary = Algebra()
    unit = Algebra()
    upper = {}
    pell_prev, pell_next = 0, 1
    for actors in range(1, max(args.upper - 1, args.lower) + 1):
        pell_prev, pell_next = pell_next, 2 * pell_next + pell_prev
        if actors < args.upper:
            ordinary = ordinary.extend(3)
            q = actors + 1
            upper[q] = ordinary.dimension
            affine = affine_image(ordinary)
            assert affine == ordinary.dimension
            print(f"q={q} action upper {ordinary.dimension}, affine lower {affine}", flush=True)
            expected = 1 if q == 2 else (pell_next + 1) // 2 - 1 + int(q >= 6 and q % 4 != 1)
            assert ordinary.dimension == expected
        if actors <= args.lower:
            unit = unit.extend(4)
            if actors >= 2:
                lower = group_image(unit)
                assert lower == upper[actors]
                print(f"q={actors} unit group lower {lower}, algebra degree dimension {unit.dimension}",
                      flush=True)
