"""Verify the pairing tests used for B(r,4). No code is executed from the paper.
Input data: the 230 tokens of Zhou--Gao v1, Appendix A.2.
"""
from collections import Counter
from functools import lru_cache, reduce
from itertools import permutations, product
from operator import xor
from pathlib import Path

assert __debug__
C = (1,2,3)
root = Path(__file__).resolve().parents[2]
def eps(i,j,k):
    return int(i!=j and j!=k and k!=i)

def bracket(i,j):
    return (i^j) if i and j else 0

def bit(i):
    return (1 << (i-1)) if i else 0

def local():
    for a,b,x,y,z in product(C,repeat=5):
        v = 0
        for i,j,k in permutations((x,y,z)):
            v ^= bit(bracket(bracket(bracket(a,i),j),bracket(b,k)))
        assert v == eps(x,y,z)*bit(bracket(a,b))
        assert ((x==y)*eps(a,b,z) ^
                (a==y)*eps(x,b,z) ^ (b==y)*eps(a,x,z) ^ (z==y)*eps(a,b,x))==0
    for i,j in permutations(C,2):
        assert [(bracket(j,t),bracket(i,t)) for t in C if t not in (i,j)] == [(i,j)]
    assert sum(eps(1,i,j)*eps(2,i,k)*eps(k,3,j) for i,j,k in product(C,repeat=3))==1
    print('local tensors OK')

@lru_cache(None)
def ordered(w):
    # 1..3 denote D_i and 4,5 denote E_1,E_2. Sort a word by valid identities.
    for i in range(len(w)-1):
        x,y = w[i:i+2]
        if x<y:
            continue
        def at(*args):
            return ordered(w[:i]+args+w[i+2:])
        if x==y:
            if x==3:
                return at(4)^at(5)
            return at(x+3 if x<3 else x)
        r = at(y,x)
        if x<=3:
            r ^= at(x^y)
        elif y<=3 and x!=y+3:
            r ^= at(y)
        return r
    return 1 << sum(1 << (i-1) for i in w)

def shortening():
    data = (root/"data"/"br4"/"eight.txt").read_text()
    rows = []
    for token in data.split():
        a,b = token.split('|')
        assert sorted(a+b)==list('01234567') and len(a)%2==0
        pairs = list(zip(map(int,a[::2]),map(int,a[1::2])))
        rows.append((pairs,tuple(map(int,b))))
    assert Counter(len(p) for p,w in rows)=={0:81,1:72,2:47,3:30}
    for c in product(C,repeat=8):
        total = 0
        for pairs,w in rows:
            if all(c[i]==c[j] for i,j in pairs):
                total ^= ordered(tuple(c[i] for i in w))
        assert total==0
    print('eight positions: 230 terms, 6561 colorings OK')

# 3 x 3 matrices as successive 3-bit rows, starting at the low end.
I = 1 | (2<<3) | (4<<6)
def mat(i):
    return sum(bit(bracket(t,i)) << (3*(t-1)) for t in C)

@lru_cache(None)
def mul(a,b):
    v = 0
    while a:
        i = a.bit_length()-1
        a ^= 1<<i
        v ^= ((b >> (3*(i%3))) & 7) << (3*(i//3))
    return v

def mm(*mats):
    return reduce(mul,mats,I)

@lru_cache(None)
def cubic(w,k):
    # Sum over k nonempty ordered subsequences with disjoint union w.
    if len(w)<k:
        return 0
    if k==1:
        return mm(*map(mat,w))
    x = 0
    for mask in range(1,(1<<len(w))-1):
        if len(w)-mask.bit_count()<k-1:
            continue
        u = tuple(c for i,c in enumerate(w) if mask>>i & 1)
        v = tuple(c for i,c in enumerate(w) if not (mask>>i & 1))
        x ^= mul(cubic(u,1),cubic(v,k-1))
    return x

def matchings(s):
    if not s:
        yield ()
    else:
        for i in range(1,len(s)):
            for rest in matchings(s[1:i]+s[i+1:]):
                yield ((s[0],s[i]),)+rest

def contraction():
    for i,j,k in product(C,repeat=3):
        v = (mat(k) if i==j else 0) ^ (I if eps(i,k,j) else 0)
        for t in C:
            if eps(i,k,t):
                v ^= mul(mat(t),mat(j))
        assert v==mm(mat(i),mat(j),mat(k))
    checked = Counter()
    for n in range(3,10,2):
        for b in range(max(3,n-3),min(8,n)+1):
            values = {}
            for w in product(C,repeat=n):
                values[w] = (mm(cubic(w[:b],3),*map(mat,w[b:])) >> 2)&1
            for fixed in range(n):
                for pairs in matchings(tuple(i for i in range(n) if i!=fixed)):
                    w = [2]*n
                    result = 0
                    for colors in product(C,repeat=len(pairs)):
                        for (i,j),c in zip(pairs,colors):
                            w[i] = w[j] = c
                        result ^= values[tuple(w)]
                    assert result==0, (n,b,fixed,pairs)
                    checked[n]+=1
    print('right-context contractions',dict(checked),'OK')

if __name__=='__main__':
    local()
    shortening()
    contraction()
