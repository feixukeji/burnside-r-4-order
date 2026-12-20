"""Finite checks for the proof in Section 10. Only F2 arithmetic.
'A' represents h-1, digits are squarefree actors. The input identities
are indicated by their location in the note. See also Zhou--Gao v1, A.7.
"""
from itertools import permutations, combinations, product
from functools import reduce, lru_cache
from math import comb
from operator import xor
from lists import span, rem, act

assert __debug__
def total(rows):
    return reduce(xor, rows, 0)

def tag(w, alphabet):
    return w.translate(str.maketrans('012345'[:len(alphabet)],alphabet))

def normalize(w, alphabet):
    return w.translate(str.maketrans(alphabet,'012345'[:len(alphabet)]))

class Columns:
    """Candidates are retained prefix, last letter, trailing A-power."""
    def __init__(self,prev=None):
        self.prev=prev
        if prev is None:
            self.marks=''
            self.kept=['','A','AA']
            self.rules={}
            return
        r=len(prev.marks)+1
        self.marks='012345'[:r]
        self.raw=[]
        self.base={}
        for i in self.marks:
            others=self.marks.replace(i,'')
            for e in range(3):
                self.base[i,e]=(len(self.raw),others)
                self.raw.extend(tag(w,others)+i+'A'*e for w in prev.kept)

    def column(self,w):
        u=w.rstrip('A')
        e=len(w)-len(u)
        if e>2:
            return 0
        shift,others=self.base[u[-1],e]
        return self.prev.read(normalize(u[:-1],others)) << shift

    @lru_cache(None)
    def read(self,w):
        if not self.prev:
            assert not w.strip('A')
            return 1<<len(w) if len(w)<=2 else 0
        return act(self.column(w),self.out)

    def norm(self,e):
        # 1+g+g^2+g^3, keep just monomials using every mark once.
        a=['A'*i for i in range(3) if comb(e,i)%2]
        ans=0
        for copies in range(1,4):
            for choice in product(range(copies),repeat=len(self.marks)):
                part=[''.join(x for x,k in zip(self.marks,choice) if k==j)
                      for j in range(copies)]
                for v in product(a,repeat=copies):
                    ans ^= self.column(''.join(x+y for x,y in zip(part,v)))
        return ans

    def left(self,first,others):
        if self.prev.rules:
            images=[self.column(first+tag(w,others)) for w in self.prev.raw]
            for rel in self.prev.rules.values():
                yield act(rel,images)

    def reduce(self,plus=False):
        r=len(self.marks)
        images=[]
        if r>=2:
            for p in ('10'+self.marks[2:],self.marks[1:]+'0'):
                images.append([self.column(tag(w,p)) for w in self.raw])
        perms=len(images)
        images += [[self.column('A'+w) for w in self.raw],
                   [self.column(w+'A') for w in self.raw],
                   [total(self.column(w.replace('0','A'*i+'0'+'A'*j))
                          for i,j in product(range(3),range(2)) if i+j) for w in self.raw]]
        seeds=list(self.left(self.marks[-1],self.marks[:-1]))
        n0,n1,n2,n3=map(self.norm,range(4))
        if plus:
            seeds += [n0,n2,n3^n1]
            for i,img in enumerate(images):
                seeds.append(act(n1,img) ^ (n1 if i<perms else 0))
        else:
            seeds += [n0,n1,n2,n3]
        self.rules=span(seeds,images)
        self.kept=[]
        self.out=[]
        for i,w in enumerate(self.raw):
            if i in self.rules:
                self.out.append(act(self.rules[i]^(1<<i),self.out))
            else:
                self.out.append(1<<len(self.kept))
                self.kept.append(w)
        self.c=act(n1,self.out)
        print('marks',r,'plus' if plus else 'ordinary',len(self.raw),'retained',len(self.kept))
        return self

def plus3(p):
    # Symmetrization modulo the split. Include every adjacent 01 or 10.
    def relations():
        for s in ('012','201'):
            for a,b,c in product(range(3),repeat=3):
                w='A'*a+s[0]+('A'*b if s[0]=='2' else '')+s[1]+('A'*b if s[0]=='0' else '')+s[2]+'A'*c
                yield p.read(w)^p.read(tag(w,'102'))
    piv=span(relations())
    assert not rem(p.read('0A12')^p.read('1A02'),piv)
    print('outside ends in enlarged space OK')

def plus4(p):
    # 0=X, 1=Y, 2=Z, 3=T. Actor N is replaced by XY.
    def e(w):
        return p.read(w.replace('N','01'))
    sym=span((1<<j)^p.read(tag(w,'1023')) for j,w in enumerate(p.kept))
    assert not rem(total(e(w) for w in ['0213','2031','N23','23N']),sym)
    rhs='N2A3 NA23 23AN 2A3N 3NA2 3AN2 N3A2A 2N3AA A2A3N AA3N2'.split()
    lhs=[''.join(v) for t in ('3','A3') for u in ('021','N2','2N')
         for v in permutations(('A',t,u))]
    assert not rem(total(map(e,lhs+rhs))^p.c,sym)
    print('modified slide and insertion identity OK, symmetry rank',len(sym))
    assert (len(p.kept),len(sym))==(100,41)

def triples(p):
    # No full six-mark relation is imposed. Every preceding row misses a mark.
    def rows():
        for a in (0,1,3,4):
            tr=str.maketrans(str(a)+str(a+1),str(a+1)+str(a))
            for j,w in enumerate(p.raw):
                yield (1<<j)^p.column(w.translate(tr))
        for first in '03':
            x='012'.replace(first,'')
            y='345'.replace(first,'')
            for ix in combinations(range(5),len(x)):
                u,v=iter(x),iter(y)
                yield from p.left(first,''.join(next(u) if i in ix else next(v) for i in range(5)))
    sub=span(rows())
    print('six marks, columns',len(p.raw),'relations',len(sub))
    assert (len(p.raw),len(sub))==(4302,4250)
    for w in ('','A'):
        words=['01'+w+'3452','0'+w+'34512']
        val=total(p.column(t)^p.column(tag(t,'345012')) for t in words)
        assert not rem(val,sub)
    print('two triples OK')

def run():
    prev=Columns()
    for r in range(1,6):
        if r==3:
            plus3(Columns(prev).reduce(plus=True))
        if r==4:
            plus4(Columns(prev).reduce(plus=True))
        prev=Columns(prev).reduce()
        assert len(prev.kept)==(0,6,16,40,99,239)[r]
    triples(Columns(prev))
    Columns.read.cache_clear()

if __name__=='__main__':
    run()
