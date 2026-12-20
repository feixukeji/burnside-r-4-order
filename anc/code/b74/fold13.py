"""Verify the odd two-triple block at weight thirteen in the rank-six group."""
from contextlib import redirect_stdout
from functools import cache
from io import StringIO
from itertools import combinations
from pathlib import Path
import sys

from type_ranks import insert, replay
from upper import engine

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "br4_final_audit"))
from boundary import Marked, Witness


class TripleProjection:
    def __init__(self, spaces, *, full_only=False):
        blocks = {}
        for alpha, rows in spaces.items():
            if full_only and not all(alpha):
                continue
            triple_set = tuple(i for i, n in enumerate(alpha) if n == 3) if all(alpha) else ()
            block = blocks.setdefault(triple_set,{})
            for row in rows.values():
                insert(block,row)

        self.pivots = {}
        self.masks = {}
        for key, block in sorted(blocks.items()):
            mask = 0
            for row in block.values():
                coordinate = 1 << len(self.pivots)
                mask |= coordinate
                while row and row.bit_length()-1 in self.pivots:
                    other,tag = self.pivots[row.bit_length()-1]
                    row ^= other
                    coordinate ^= tag
                assert row, "different triple sets meet"
                self.pivots[row.bit_length()-1] = row,coordinate
            self.masks[key] = mask

    def read(self, row, triple_set):
        value = 0
        while row:
            other,tag = self.pivots[row.bit_length()-1]
            row ^= other
            value ^= tag
        return value & self.masks[triple_set]


def rank_six():
    upper = engine(6)
    maps,projections = {},{}

    def record(weight, tables, spaces):
        if weight<=14:
            maps[weight] = tables
        if weight in (13,14):
            # The ambient factor includes all proper supports. The images
            # of the two folds need a basis only on the six-letter support.
            whole = TripleProjection(spaces)
            proper = {a: rows for a, rows in spaces.items() if not all(a)}
            full = TripleProjection(spaces, full_only=True)
            expected = {13: (604, 90, 694), 14: (245, 0, 245)}
            assert (len(full.pivots), len(TripleProjection(proper).pivots),
                    len(whole.pivots)) == expected[weight]
            projections[weight] = full

    log = StringIO()
    with redirect_stdout(log):
        replay(upper,record)
    assert log.getvalue().endswith("upper bound on log2 of order 18191\n")

    @cache
    def evaluate(word):
        if len(word) == 1:
            return 1 << word[0]
        return upper["image"](evaluate(word[:-1]),maps[len(word)][word[-1]])

    def test(words,fold,square,triple_set):
        result = 0
        for word in words:
            letters = tuple(fold[i] for i in word for _ in range(1+(i==square)))
            if word[0]==square:
                letters = (letters[2],*letters[:2],*letters[3:])
            result ^= evaluate(letters)
        return projections[13+int(square is not None)].read(result,triple_set)

    return test


def source_words(doubles,recipe):
    root = min(set(range(5)) - doubles)
    names = [i for i in range(5) if i != root]
    slots = [(5,),(5,5)] + [(i,)*(1+(i in doubles)) for i in names]
    slots[2] = (6,) + slots[2] + (6,6)
    return [(root,) + sum((slots[i] for i in w),()) for w in recipe]


def main():
    marked = Marked()
    for _ in range(6):
        marked = marked.extend()
    recipe = Witness(5,True,marked)
    D = list(map(set,combinations(range(5),2)))
    candidates = [source_words(doubles,recipe.words) for doubles in D]
    assert all(len(w)==13 for words in candidates for w in words)

    test = rank_six()
    rows = {}
    for a,b in combinations(range(5),2):
        keep = [i for i in range(7) if i!=a]
        fold = [keep.index(b if i==a else i) for i in range(7)]
        K = tuple(sorted(fold[i] for i in (a,5,6)))
        for square in (None,a):
            values = []
            for doubles,words in zip(D,candidates):
                result = 0 if square in doubles else test(words,fold,square,K)
                if int(a in doubles)+int(b in doubles)+int(square is not None)!=1:
                    assert result == 0
                values.append(result)
            for j in range(max(map(int.bit_length,values))):
                insert(rows,sum(((v >> j) & 1) << k for k,v in enumerate(values)))
    assert len(rows) == 6
    print("weight 13 folded rank-six tests",len(recipe.words),"terms, rank",len(rows),
          "per two-triple set")


if __name__ == "__main__":
    main()
