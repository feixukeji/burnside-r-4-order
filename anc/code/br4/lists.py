"""Contextual list identities, over F2. Full columns, no prefix quotient.
A stands for h-1. X,Y,Z,T are independent squarefree marks outside h.
See Section 3 of the paper and Zhou--Gao v1, Sections 2, 4 and 6.
"""
from itertools import permutations, product
from math import comb
from functools import reduce
from operator import xor

assert __debug__
def bits(row):
    while row:
        j = row.bit_length()-1
        row ^= 1 << j
        yield j

def act(row, images):
    return reduce(xor, (images[j] for j in bits(row)), 0)

def rem(row, pivots):
    while row:
        j = row.bit_length()-1
        if j not in pivots:
            break
        row ^= pivots[j]
    return row

def span(seeds, maps=()):
    pivots = {}
    for v in seeds:
        todo = [v]
        while todo:
            w = rem(todo.pop(), pivots)
            if w:
                pivots[w.bit_length()-1] = w
                todo.extend(act(w, op) for op in maps)
    return pivots

def words(marks):
    for perm in permutations(marks):
        for p in product(range(3), repeat=len(marks)+1):
            yield ''.join('A'*i+c for i,c in zip(p, (*perm,'')))

def stage(marks, previous):
    ws = list(words(marks))
    index = {w:i for i,w in enumerate(ws)}
    def bit(w):
        return 0 if 'AAA' in w else 1 << index[w]
    def expression(terms):
        return reduce(xor, map(bit, terms), 0)

    def norms():
        # Full-mark component of 1+g+g^2+g^3
        # g=(1+X)...(1+last)(1+A)^e.
        for e in range(4):
            powers = ['A'*i for i in range(3) if comb(e,i)%2]
            row = 0
            for k in (1,2,3):
                for place in product(range(k), repeat=len(marks)):
                    ss = [''.join(c for j,c in zip(place,marks) if j==l) for l in range(k)]
                    for blocks in product(powers, repeat=k):
                        row ^= bit(''.join(s+t for s,t in zip(ss,blocks)))
            yield row
    def seeds():
        if previous:
            ww, pp = previous
            for side in (0,1):
                table = [bit(marks[-1]+w if side else w+marks[-1]) for w in ww]
                for rel in pp.values():
                    yield act(rel, table)
        yield from norms()

    def conjugate(w):
        # (1+A)^(-1) X (1+A), minus X
        return expression(w.replace('X','A'*i+'X'+'A'*j)
                          for i,j in product(range(3),range(2)) if i+j)
    ops = [[bit(w+'A') for w in ws], [bit('A'+w) for w in ws], [conjugate(w) for w in ws]]
    if len(marks)>1:
        for s in ('YX'+marks[2:], marks[1:]+marks[0]):
            sub = str.maketrans(marks,s)
            ops.append([bit(w.translate(sub)) for w in ws])
    p = span(seeds(),ops)
    dim = len(ws)-len(p)
    assert dim == (0,6,16,40,99)[len(marks)]
    print('marks', marks, 'columns',len(ws),'norm closure rank', len(p),'retained',dim)

    if len(marks)>=3:
        flip = str.maketrans('XY','YX')
        def quotient(name):
            def rows():
                yield from p.values()
                for w in ws:
                    if name != 'B' or 'XY' in w:
                        yield bit(w)^bit(w.translate(flip))
                    if name != 'B' and ('XY' in w or 'YX' in w):
                        yield bit(w)
                    if name == 'K' and ('XZY' in w or 'YZX' in w):
                        yield bit(w)
            return span(rows())
        def check(label, terms, sub):
            assert not rem(expression(terms),sub), label
            print(label,'OK')
        if len(marks)==3:
            b,k = quotient('B'),quotient('K')
            check('symmetry outside ends', ['XAYZ','YAXZ'],b)
            check('reduction outside ends', ['XAYZ'],k)
            check('one gap symmetry', ['XZY','YZX'],b)
        j = quotient('J')
        print('J rank',len(j)-len(p))
        if len(marks)==4:
            check('slide (4.1)',['XZYT','ZXTY'],j)
            check('swap (4.2)',['XZTY','XTZY','XZYT','XTYZ'],j)
            check('insertion (6.2)', (''.join(w) for b in ('T','AT')
                                      for w in permutations(('A',b,'XZY'))),j)
        else:
            check('cyclic (6.1)', 'XAZY XZAY AXZY XZYA AXZYA'.split(),j)
    return ws,p

if __name__=='__main__':
    for n in range(1,5):
        previous = stage('XYZT'[:n], previous if n>1 else None)
