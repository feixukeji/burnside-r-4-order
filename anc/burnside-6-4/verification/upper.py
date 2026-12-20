#!/usr/bin/env python3
"""Upper bound for the exponent-four group on six generators.

All rows are integers encoding binary vectors, bit zero first.  No third-party
modules, input tables, class assumption, or proposed ranks are used.
"""
from bisect import bisect_left, bisect_right
from operator import xor
from functools import reduce

D = 6
X = range(D)
def require(ok):
    if not ok:
        raise ArithmeticError("failed internal check")

def ones(v):
    """Set bit indices, highest first."""
    while v:
        i = v.bit_length() - 1
        yield i
        v ^= 1 << i

def vec(indices):
    return reduce(xor, (1 << i for i in indices), 0)

def image(v, table):
    out = 0
    for j in ones(v):
        out ^= table[j]
    return out

class Rows:
    def __init__(self, width):
        self.pivot = [0] * width
        self.queue = []

    def add(self, v):
        while v:
            j = v.bit_length() - 1
            if self.pivot[j]:
                v ^= self.pivot[j]
            else:
                self.pivot[j] = v
                self.queue.append(v)
                return

    def finish(self):
        """Return nonpivots and expressions of all columns in the nonpivots."""
        free, table = [], []
        for i, v in enumerate(self.pivot):
            if v:
                table.append(image(v ^ (1 << i), table))
            else:
                table.append(1 << len(free))
                free.append(i)
        return free, table


class Low:
    """Work in the true group, adding symbolic central errors one weight at a time.

    (i,i) denotes a square and (j,i), j>i, a commutator.  Each head is a
    sorted tuple of names.  Only a verified equation is needed, not uniqueness
    of collected words.
    """
    def __init__(self):
        self.w = [1] * D
        self.definition = [None] * D
        self.head = {}
        self.tail = {}

    def collect(self, word, err=0):
        # Insert one letter on the right of an increasing tuple.
        normal = []
        todo = list(reversed(word))
        while todo:
            i = todo.pop()
            if not normal or normal[-1] < i:
                normal.append(i)
                continue
            # Letters of weight > c-w[i] commute with i and with
            # everything produced as we move i to the left.
            p = bisect_left(normal, i)
            double = normal[p] == i
            q = max(p + double, bisect_right(normal, self.last[i]))
            for j in reversed(normal[p+double:q]):
                err ^= self.tail.get((j, i), 0)
                todo.extend(reversed(self.head.get((j, i), ())))
                todo.append(j)
            if double:
                del normal[p:q]
                err ^= self.tail.get((i, i), 0)
                todo.extend(reversed(self.head.get((i, i), ())))
            else:
                normal[p:q] = [i]
        return tuple(normal), err

    def branch(self, prefix, j, i, suffix):
        mid = (() if j == i else (i, j)) + self.head.get((j, i), ())
        return self.collect(prefix + mid + suffix, self.tail.get((j, i), 0))

    def extend(self, c):
        w = self.w
        m = len(w)
        self.last = [bisect_right(w, c - a) - 1 for a in w]
        defined = set(self.definition[D:])
        # Put preferred columns first so the other columns have priority as pivots.
        if c == 2:
            top = [(i, i) for i in X] + [(j, i) for j in X for i in range(j)]
        else:
            # The first 2D names are the letters and their squares.
            top = [(j, i) for j in range(2*D, m) if w[j] == c-1 for i in X]
        pairs = list(top)
        fixed = defined.union(top)
        for j in range(m):
            for i in range(j+1):
                weight = w[j] + (1 if i == j else w[i])
                if weight <= c and (j, i) not in fixed:
                    pairs.append((j, i))
        require(len(set(pairs)) == len(pairs))
        self.tail = {p: 1 << i for i, p in enumerate(pairs)}
        rows = Rows(len(pairs))

        # Only necessary equations are used here. A failed match would be an
        # error, never an invitation to identify two distinct head words.
        overlaps = 0
        for i in range(m):
            for j in range(i,m):
                if w[i]+w[j]+1 > c:
                    break
                for k in range(j,m):
                    if k != j and w[k]+w[j]+w[i] > c:
                        break
                    a, u = self.branch((), k, j, (i,))
                    b, v = self.branch((k,), j, i, ())
                    require(a == b)
                    rows.add(u ^ v)
                    overlaps += 1
        first = len(rows.queue)

        # All nonempty increasing words of nominal weight <= c. Exhaustiveness
        # among group elements is not needed for this direction.
        def powers(prefix, start, budget):
            count = 0
            for j in range(start, m):
                if w[j] > budget:
                    break
                z = prefix + (j,)
                a, u = self.collect(z * 4)
                require(not a)
                rows.add(u)
                count += 1 + powers(z, j+1, budget-w[j])
            return count
        count = powers((), 0, c)
        free, table = rows.finish()
        require(all(i < len(top) for i in free))
        for j in free:
            require(not self.head.get(pairs[j], ()))
            self.definition.append(pairs[j])
            w.append(c)
        for pair, v in zip(pairs, table):
            if v:
                self.head[pair] = self.head.get(pair, ()) + tuple(m+i for i in reversed(list(ones(v))))
        self.tail.clear()
        self.last = [bisect_right(w, c - a) - 1 for a in w]
        for j in range(D, len(w)):
            require(self.head[self.definition[j]] == (j,))
        for (j, i), h in self.head.items():
            minwt = w[j] + (1 if i == j else w[i])
            require(tuple(sorted(set(h))) == h and all(w[t] >= minwt for t in h))
        print(c, len(pairs), overlaps, first, count, len(rows.queue), len(free), len(w), flush=True)

    def initial(self, op):
        """Images of commutator names of weights 3 and 4, through weight 5."""
        def product(w):
            return self.collect(w)[0]

        values = [(j,) for j in X]
        if op == "cycle":
            values = values[1:] + values[:1]
        elif op == "delete":
            values[0] = ()
        elif op == "shear":
            values[0] = (0, 1)
        else:
            values[0] = (0, op, op)
        for j in range(D, len(self.w)):
            if self.w[j] > 4:
                break
            a, b = self.definition[j]
            u, v = values[a], values[b]
            values.append(product(u*2 if a == b else u*3 + v*3 + u + v))
        if op in BETAS:
            return [product((j,)*3 + a) if self.w[j] >= 3 else () for j, a in enumerate(values)]
        return values


# Names for endomorphisms. Beta_y replaces x_0 by x_0 x_y^2.
SUBS = ("cycle", "delete", "shear")
BETAS = (0, 1)

def column(i, x):
    return i*D + x

def bracket(v, x):
    """Formal bracket with x before imposing any relations."""
    return vec(column(i, x) for i in ones(v))


class Layer:
    """A formal spanning list for A_n = gamma_n / gamma_(n+2).

    The FIRST 'deep' slots represent elements of gamma_(n+1) and span
    its image. Other slots need not be independent even modulo that image.
    M reduces the columns of the preceding list bracketed with all letters.
    lift takes a retained name back to its column number.
    """
    def __init__(self, deep, size, M, lift):
        self.deep = deep
        self.size = size
        self.M = M
        self.lift = lift
        self.T, self.delta = {}, {}
        self.inside = []
        if M is not None:
            require(len(lift) == size)
            require(all(M[j] == 1 << i for i, j in enumerate(lift)))

    def inner(self, v, x):
        """Bracket with x, staying in the same section (lower precision)."""
        return image(v, self.inside[x])

    def substituted(self, op, j):
        """Column substitution for the next section, in raw coordinates."""
        i, x = divmod(j, D)
        u = self.T[op][i]
        if op == "cycle":
            return bracket(u, (x+1) % D)
        if op == "delete" and x == 0:
            return 0
        b = bracket(u, x)
        if op == "shear" and x == 0:
            b ^= bracket(u ^ self.inner(u, 0), 1)
        return b

    def difference(self, prev, y, j):
        """Apply beta_y - 1 to a column for the current section.
        Return a raw vector for the next section.
        """
        i, x = divmod(j, D)
        v = prev.delta[y][i]
        b = bracket(v, x)
        if x == 0:
            uy = self.M[column(i, y)]
            ux = self.M[column(i, x)]
            b ^= bracket(uy ^ self.inner(uy ^ v ^ ux, y), y)
        return b

    def difference_maps(self, prev):
        return {y: [self.difference(prev, y, j) for j in range(len(self.M))]
                for y in BETAS}

    def extend(self, delta):
        """Create the next section by deriving and closing valid relations."""
        rows = Rows(D * self.size)
        for y in BETAS:
            images = delta[y]
            retained = [images[j] for j in self.lift]
            # Column j plus its known expression on retained columns is zero.
            for j, v in enumerate(self.M):
                rows.add(images[j] ^ image(v, retained))
        initial = len(rows.queue)
        maps = [[self.substituted(op, j) for j in range(D*self.size)] for op in SUBS]
        # The list iterator also visits rows appended in the loop.
        for row in rows.queue:
            for table in maps:
                rows.add(image(row, table))
        free, M = rows.finish()
        cut = D*self.deep
        deep = bisect_left(free, cut)
        require(all(v >> deep == 0 for v in M[:cut]))
        nxt = Layer(deep, len(free), M, free)
        return nxt, (D*self.size, initial, len(rows.queue), len(free)-deep, deep)

    def connect(self, nxt, delta):
        """Transport the operation tables along selected representatives."""
        for y in BETAS:
            self.delta[y] = [image(delta[y][j], nxt.M) for j in self.lift]
        for op in SUBS:
            nxt.T[op] = [image(self.substituted(op, j), nxt.M) for j in nxt.lift]
        # Include the chosen representatives one section up, then bracket.
        inc = [self.inside[j % D][j // D] for j in nxt.lift]
        nxt.inside = [[image(bracket(v, x), nxt.M) for v in inc] for x in X]


def seed(low, initial):
    # The sections A_3, A_4, A_5 and bracket maps from the class-six table.
    W = {k: [j for j, w in enumerate(low.w) if w == k] for k in range(3,7)}
    names = {k: W[k+1]+W[k] for k in range(3,6)}
    index = {k: {j: i for i, j in enumerate(names[k])} for k in names}

    def project(k, word):
        return vec(index[k][j] for j in word if low.w[j] <= k+1)

    def act(k, j, x):
        return project(k, low.head.get((j, x), ()))

    a = Layer(len(W[4]), len(names[3]), None, None)
    a.inside = [[act(3, j, x) for j in names[3]] for x in X]
    for op in SUBS:
        a.T[op] = [project(3, initial[op][j]) for j in names[3]]
    for y in BETAS:
        a.delta[y] = [project(4, initial[y][j]) for j in names[3]]

    for k in (4, 5):
        M = [act(k, j, x) for j in names[k-1] for x in X]
        lift = [column(index[k-1][i], x) for i, x in
                (low.definition[j] for j in names[k])]
        b = Layer(len(W[k+1]), len(names[k]), M, lift)
        if k == 4:
            # At A_3 the maps were evaluated on group words directly.
            for op in SUBS:
                b.T[op] = [image(a.substituted(op, j), M) for j in lift]
            b.inside = [[act(4, j, x) for j in names[4]] for x in X]
        else:
            a.connect(b, a.difference_maps(previous))
        previous, a = a, b
    return previous, a


def run():
    low = Low()
    print("c columns overlaps overlap-rank powers rank new cumulative")
    for c in range(2, 7):
        low.extend(c)
        if c == 5:
            init = {op: low.initial(op) for op in SUBS + BETAS}
    prev, cur = seed(low, init)
    bounds = [low.w.count(i) for i in range(1, 7)]
    print("n columns difference-rank closed-rank other deep cumulative")
    while cur.deep:
        delta = cur.difference_maps(prev)
        nxt, stats = cur.extend(delta)
        bounds.append(nxt.deep)
        print(len(bounds)-1, *stats, sum(bounds), flush=True)
        cur.connect(nxt, delta)
        prev, cur = cur, nxt
    print("factor bounds (including final zero)", *bounds)
    print("upper bound on log2 of order", sum(bounds))

if __name__ == "__main__":
    run()
