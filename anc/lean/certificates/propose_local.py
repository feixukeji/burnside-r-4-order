"""Optional deterministic proposals for PatchRun and TriplesRun.

Compare five locally generated certificates byte for byte. The Lean checks
reduce the proposed linear combinations separately from this search.
"""
from itertools import permutations, combinations, product
from functools import lru_cache, reduce
from pathlib import Path

def compare(stem, rows):
    expected = Path(__file__).with_name(stem + '.txt')
    data = ''.join(('|'.join(q) + '\n' for q in rows)).encode()
    if data != expected.read_bytes():
        raise ValueError('Difference for ' + stem)
    print(expected.name, len(rows), 'rows matched', flush=True)

def ok(w):
    return 'aaa' not in w and len(set(w) - {'a'}) == len(w) - w.count('a')

def mul(u, v):
    r = set()
    for a in u:
        for b in v:
            if ok(a + b):
                r ^= {a + b}
    return r

@lru_cache(None)
def delta(w):
    u = {''}
    for c in w:
        u = mul(u, {'', c})
    return u - {''}

@lru_cache(None)
def norm(w):
    d = delta(w)
    return mul(mul(d, d), d)

def marked_words(n, letters):
    if not len(letters) <= n <= 3 * len(letters) + 2:
        return
    if not letters:
        yield ('a' * n)
        return
    for a in sorted(letters):
        for i in range(min(3, n - len(letters) + 1)):
            for s in marked_words(n - i - 1, letters - {a}):
                yield ('a' * i + a + s)

def sigma(a, b, c):
    return {''.join(t) for t in permutations((a, b, c))}

def swap(w):
    return w.translate(str.maketrans('xy', 'yx'))

class Checker:
    """Elimination with all marks present, modulo the pair relations."""

    def __init__(self, letters, mode):
        self.letters = set(letters)
        self.mode = mode
        self.r = len(self.letters)
        self.words = [w for n in range(self.r, 3 * self.r + 3) for w in marked_words(n, self.letters) if self.f(w) == w]
        self.index = {w: 1 << i for i, w in enumerate(self.words)}
        self.T = {}
        self.rows = []

    @lru_cache(None)
    def f(self, w):
        if not ok(w) or set(w) - {'a'} != self.letters:
            return None
        if self.mode == 'J' and ('xy' in w or 'yx' in w):
            return None
        return min(w, swap(w))

    def mask(self, u):
        v = 0
        for w in u:
            v ^= self.index.get(self.f(w), 0)
        return v

    def reduce(self, v, c=0):
        while v:
            k = v.bit_length()
            if k not in self.T:
                break
            a, b = self.T[k]
            v ^= a
            c ^= b
        return (v, c)

    def insert(self, q):
        s, w, t = q
        v = 0
        for z in norm(w):
            v ^= self.index.get(self.f(s + z + t), 0)
        if not v:
            return
        v, c = self.reduce(v, 1 << len(self.rows))
        if v:
            self.T[v.bit_length()] = (v, c)
            self.rows.append(q)

    def show(self, v):
        return {self.words[i] for i in range(len(self.words)) if v >> i & 1}

    def solve(self, u):
        v, c = self.reduce(self.mask(u))
        return (self.show(v), [w for i, w in enumerate(self.rows) if c >> i & 1])

    def addsize(self, n, d):
        for v in marked_words(n, self.letters):
            for i in range(n - d + 1):
                self.insert((v[:i], v[i:i + d], v[i + d:]))

    def mimic(self, goals, maxd=5):
        for delta in range(10):
            n = self.r + delta
            for d in range(1, min(n, maxd) + 1):
                self.addsize(n, d)
                m = [self.solve(u) for u in goals]
                if all((not r for r, c in m)):
                    return m
        return m
P = 'xzy'
U = {'xzy', 'xyz', 'zxy'}
A = {'xazy', 'xzay', 'axzy', 'xzya', 'axzya'}
B = sigma('a', 't', P) ^ sigma('a', 'at', P)
H = {'xyzat', 'xyazt', 'ztaxy', 'zatxy', 'txyaz', 'taxyz', 'xytaza', 'zxytaa', 'azatxy', 'aatxyz'}
C = H.copy()
for z in U:
    C ^= sigma('a', 't', z) ^ sigma('a', 'at', z)

def patch(name, marks, mode, goal):
    """Apply inclusion and exclusion to upgrade full-support rows."""
    o = Checker(marks, mode).mimic([goal])[0]
    if o[0]:
        raise RuntimeError('Insufficient span for ' + name)
    o = o[1]

    def keep(r):
        s, m, b = r
        v = set()
        for z in norm(m):
            w = s + z + b
            if not ok(w) or (mode == 'J' and ('xy' in w or 'yx' in w)):
                continue
            v ^= {min(w, swap(w))}
        return v
    c = set()
    for s, m, b in o:
        for k in range(len(marks) + 1):
            for subs in combinations(sorted(set(m) & set(marks)), k):
                row = (s, ''.join((i for i in m if i not in subs)), b)
                if keep(row):
                    c ^= {row}
    compare(name, sorted(c))

@lru_cache(None)
def words(x, y, a):
    if min(x, y, a) < 0 or a > 2 * (x + y + 1):
        return ()
    if x + y == 0:
        return ('a' * a,)
    return tuple(('a' * i + z + w for i in range(min(3, a + 1)) for z in 'xy' for w in words(x - (z == 'x'), y - (z == 'y'), a - i)))

@lru_cache(None)
def bins(w):
    """Distribute each marked letter once across the three factors."""
    r = set()
    opts = [(1, 2, 4) if c != 'a' else range(8) for c in w]
    for p in product(*opts):
        if reduce(int.__or__, p, 0) != 7:
            continue
        v = ''.join((c for k in (1, 2, 4) for c, b in zip(w, p) if b & k))
        if 'aaa' not in v:
            r.symmetric_difference_update([v])
    return tuple(sorted(r))

def cuts(a, size, mode):
    for w in words(3, 3, a):
        for i in range(len(w) - size + 1):
            l, m, r = (w[:i], w[i:i + size], w[i + size:])
            if l.strip('a') or r.strip('a'):
                if mode == 1 and 'a' in m:
                    continue
                if mode == 2 and 'a' not in m:
                    continue
                yield (l, m, r)

def goal(a):
    w = 'a' * a
    return ['xx' + w + 'yyyx', 'x' + w + 'yyyxx', 'yy' + w + 'xxxy', 'y' + w + 'xxxyy']

class Reducer:
    """Elimination on orbits under two groups of three permutations."""

    def __init__(self, asc=0):
        self.W = [x for a in range(15) for x in words(3, 3, a)]
        if asc:
            self.W.reverse()
        self.idx = {x: i + 1 for i, x in enumerate(self.W)}
        self.T = {}
        self.R = []

    def mask(self, l):
        r = 0
        for w in l:
            if 'aaa' not in w:
                r ^= 1 << self.idx[w]
        return r

    def reduce(self, v, r):
        while v:
            k = v.bit_length()
            if k not in self.T:
                break
            q, t = self.T[k]
            v ^= q
            r ^= t
        return (v, r)

    def step(self, cut):
        p, w, q = cut
        v = self.mask((p + r + q for r in bins(w)))
        if not v:
            return
        v, c = self.reduce(v, 1 << len(self.R))
        if v:
            self.T[v.bit_length()] = (v, c)
            self.R.append(cut)

    def solve(self, z):
        v, r = self.reduce(self.mask(goal(z)), 0)
        return (v, [w for i, w in enumerate(self.R) if r >> i & 1])

def expand(row):
    indices = {'x': iter('123'), 'y': iter('456')}
    return tuple((''.join(('0' if c == 'a' else next(indices[c]) for c in part)) for part in row))

def triples():
    t = Reducer()
    done = set()
    for a in range(15):
        z = min(a, 1)
        for size in range(2, 6):
            for p in cuts(a, size, 0):
                t.step(p)
            v, c = t.solve(z)
            if not v:
                compare('triple' + str(z), [expand(w) for w in c])
                done.add(z)
                break
        if len(done) == 2:
            return
    raise RuntimeError('Insufficient span for triples')
if __name__ == '__main__':
    patch('cyclic', 'xyz', 'J', A)
    patch('separated', 'xyzt', 'J', B)
    patch('modified', 'xyzt', 'S', C)
    triples()
