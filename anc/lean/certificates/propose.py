"""Reconstruct the three sets of candidate words, using Python 3.10+.

Default mode checks for byte equality. --write regenerates the text files.
All the resulting lower bounds are separately checked by Lean. Neither
completeness of these searches nor the heuristic filters enter that proof.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
import argparse

HERE = Path(__file__).resolve().parent
TABLE = HERE.parents[1] / 'burnside-6-4' / 'lean' / 'Data' / 'actions.txt'
CAP = [43255, 43254, 43248, 43212, 43037, 42387, 40692, 37451, 32276,
       25306, 17736, 10906, 5676, 2457, 882, 237, 42, 6, 0]


def width(k):
    return CAP[k] - CAP[k+1]


@lru_cache(None)
def basis(k, i, j):
    """Read just the component one step down in the filtration."""
    pos, result = -1, 0
    for char in table[CAP[0]*j + i + CAP[k+1]]:
        pos += ord(char) - 32
        if pos >= CAP[k+2]:
            result ^= 1 << (pos - CAP[k+2])
    return result


def act(k, vector, j):
    result = 0
    while vector:
        i = vector.bit_length()-1
        result ^= basis(k, i, j)
        vector ^= 1 << i
    return result


def offer(pivots, vector):
    while vector:
        i = vector.bit_length()-1
        if i not in pivots:
            pivots[i] = vector
            return True
        vector ^= pivots[i]
    return False


def actors(k, previous):
    result, pivots = {}, {}
    for support, pairs in previous.items():
        for j in range(6):
            mask = support | (1 << j)
            if 6-mask.bit_count() > 16-k:
                continue
            for vector, word in pairs:
                value = act(k, vector, j)
                if k:
                    value ^= act(k, vector, j+6)
                if offer(pivots.setdefault(mask, {}), value):
                    result.setdefault(mask, []).append((value, word + str(j)))
    return result


def extend(k, vector, j):
    result = 0
    for i in range(7):
        if j != i:
            v = (vector >> (i*width(k))) & ((1 << width(k))-1)
            result |= act(k, v, j-(j>i)) << (width(k+1)*i)
    return result


def probe(word, trans, other=None):
    """Send trans to a translation, with optional actor other."""
    u, m = 1, 0
    for k, j in enumerate(map(int, word)):
        if j == trans and other is None:
            u, m = 0, u
            continue
        z = other if j == trans else j
        z -= z > trans
        if k:
            m = act(k-1, m, z)
        if j == trans:
            m ^= u
        prev = u
        u = act(k, prev, z)
        if k:
            u ^= act(k, prev, z+6)
    return m


def pure(word):
    return sum(probe(word, i) << (i*width(len(word)-1)) for i in range(7))


def search():
    lie = {0: [(1, '')]}
    by_weight = {}
    for k in range(1, 18):
        lie = actors(k-1, lie)
        if k < 6:
            continue
        pivots, result = {}, []
        if k == 6:
            for suffix in permutations('012345'):
                word = '6' + ''.join(suffix)
                vector = pure(word)
                if offer(pivots, vector):
                    result.append((vector, word))
        else:
            for vector, word in previous:
                for j in range(7):
                    value = extend(k-1, vector, j)
                    if offer(pivots, value):
                        result.append((value, word+str(j)))
            for i in range(7):
                for _, w in lie.get(63, []):
                    word = ''.join(str(j+(j>=i)) for j in map(int, w)) + str(i)
                    value = pure(word)
                    if offer(pivots, value):
                        result.append((value, word))
        previous = result
        by_weight[k+1] = [word for _, word in result]
        print('pure', k+1, len(result), flush=True)
    return by_weight


def mixed(words, n):
    candidates = set()
    for word in words:
        unique = [x for x, count in Counter(word).items() if count == 1]
        if len(unique) == 1:
            candidates.add(word + unique[0])
    pivots = {}
    for word in sorted(candidates):
        value = 0
        for i, j in combinations(range(7), 2):
            if i >= n-13:
                break
            value <<= width(n-1)
            if word.count(str(i)) <= 2 and word.count(str(j)) <= 2:
                value ^= probe(word, i, j)
        if offer(pivots, value):
            yield word


def folded():
    pivots = {}
    for perm in permutations(range(7)):
        vector = 0
        for i in range(1, 7):
            value = 1
            for k, j in enumerate(perm):
                value = act(k, value, j if j<i else (0 if j==i else j-1))
            vector = (vector << width(7)) ^ value
        if offer(pivots, vector):
            yield '7' + ''.join(map(str, perm))
        if len(pivots) == 203:
            break


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--actions', type=Path, default=TABLE)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    table = args.actions.read_text(encoding='utf-8').split(' ')

    def output(name, words):
        path = HERE / name
        data = ''.join(w+'\n' for w in words).encode('ascii')
        if args.write:
            path.write_bytes(data)
        elif path.read_bytes() != data:
            raise ValueError(f'Candidate mismatch in {name}')
        print(name, len(data), 'bytes', flush=True)

    ws = search()
    output('probes7.txt', (w for n in range(8, 19) for w in ws[n]))
    output('mixed7.txt', (w for n in range(14, 19) for w in mixed(ws[n-1], n)))
    output('fold8.txt', folded())
