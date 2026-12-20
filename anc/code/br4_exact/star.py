"""Checks for the mixed cubic identity and its all-arity comparison statistic.
Formulas from Zhou--Gao v1, sections 20, 25. See br4_exact.md.
"""
from itertools import product, combinations, permutations
from functools import lru_cache
from math import comb
from operator import xor
from functools import reduce
import defect
from gf2 import orbit,apply,support
assert __debug__
patterns=[''.join(t) for t in permutations('uNa')]+['uaNa','auNa','auaN','Nauaa','auNaa']
def add(entries):return reduce(xor,entries,0)

def finite():
    words=[''.join(t) for l in range(9) for t in product('ax',repeat=l)]
    idx={w:1<<i for i,w in enumerate(words)}
    def raw(p,q):
        return add(idx.get(words[i]+words[j],0) for i in support(p) for j in support(q))
    units=[reduce(raw,(1^idx[a] for a in w),1) for w in words if len(w)<=4]
    shifts=[[idx.get(z+w if left else w+z,0) for w in words] for z in 'ax' for left in (0,1)]
    rel=orbit([raw(raw(g^1,g^1),g^1) for g in units],shifts)
    basis,proj=rel.quotient(len(words))
    size=len(basis)
    assert size==19 and all(not proj[i] for i,w in enumerate(words) if len(w)==8)
    @lru_cache(None)
    def mul(p,q):
        return add(proj[idx.get(words[basis[i]]+words[basis[j]],0).bit_length()-1]
                   for i in support(p) for j in support(q)
                   if len(words[basis[i]])+len(words[basis[j]])<=8)
    def tensor(l,r):return add(r<<(i*size) for i in support(l))
    def table(func):
        return [func(1<<l,1<<r) for l in range(size) for r in range(size)]
    assert proj[0]==1
    a,x=(apply(idx[t],proj) for t in 'ax')
    action=[]
    for c in (a,x):
        z=1^c
        inv=mul(mul(z,z),z)
        action.extend([table(lambda l,r:tensor(mul(c,l),r)),table(lambda l,r:tensor(l,mul(r,c))),
                       table(lambda l,r:tensor(mul(l,inv),mul(z,r)))])
    rows=[]
    for p in units:
        z=apply(p,proj)
        h=z^1
        d=mul(h,h)
        rows.append(tensor(d,z)^tensor(h,mul(z,h))^tensor(1,mul(z,d)))
    free,proj2=orbit(rows,action).quotient(size**2)
    assert len(free)==45
    def read(w):return reduce(mul,({'a':a,'N':mul(x,x)}[c] for c in w),1)
    R=add(tensor(*(read(t) for t in w.split('u'))) for w in patterns)
    assert apply(R,proj2)==0
    print('mixed cubic dimensions',size,len(free),'residual zero')

def series(w):
    slots=[i for i,q in enumerate(w) if q=='a']
    result=0
    # Choose which of N,u occur in the comparison and where its other
    # entries (moving labels in increasing order) are placed.
    for nf in range(3):
        s=4-nf
        for fixed in combinations((0,1),nf):
            for assignment in product(slots,repeat=s):
                pos=[(w.index(c),0) for c in 'Nu']+[(b,2*j+2) for j,b in enumerate(assignment)]
                f,i,j,l=sorted((*fixed,*range(2,s+2)),key=pos.__getitem__)
                if max(f,i)<=max(j,l):continue
                def ok(x):return pos[f]<=x<=pos[l] and not pos[i]<x<pos[j]
                if not all(map(ok,pos)):continue
                missing=set(slots)-set(assignment)
                for mask in product((0,1),repeat=len(missing)):
                    use=set(assignment)|{b for b,t in zip(sorted(missing),mask) if t}
                    odd=sum(sum(ok((b,2*r+1)) for b in use)%2 for r in range(s+1))
                    result^=add((comb(8-odd,e)%2)<<(s+e) for e in range(9-odd))
    return result
if __name__=='__main__':
    finite()
    masks=[series(w) for w in patterns]
    print('numerator masks',*map(hex,masks),'sum',hex(add(masks)))
    assert add(masks)==0x3fc

def nine():
    """Independent check of the first required star, with six ordinary actors."""
    from groups import Algebra
    a=Algebra()
    for _ in range(7):
        a=a.extend(3)
    plus=a.extend(3,True)
    a=a.extend(3)
    def L(w):
        return sum(max(w[0],x)>max(y,w[-1]) for x,y in zip(w[1:-2],w[2:-1]))%2
    r=6
    ordinary=larger=scalar=0
    ends=[0]*r
    for w in patterns:
        h=w.count('a')
        def read(buckets):
            it=iter(buckets)
            return b''.join(next(it) if c=='a' else bytes([int(c=='u')]) for c in w)
        for dest in product(range(h),repeat=r):
            if len(set(dest))!=h:continue
            t=read([bytes(j+2 for j,v in enumerate(dest) if v==i) for i in range(h)])
            scalar^=L(t)
            ordinary^=a.reduce(t)
            larger^=plus.reduce(t)
        if w[0]==w[-1]=='a':
            # One letter in each outer block; all others occur exactly once.
            for i in range(r):
                for dest in product(range(h),repeat=r-1):
                    if 0 in dest[:i] or h-1 in dest[i:]:continue
                    if not all(j in dest for j in range(1,h-1)):continue
                    ends[i]^=1
    assert scalar==1 and ordinary==0 and larger==plus.whole!=0 and not any(ends)
    print('arity 9 T, T+, L, extra ends',a.dimension,plus.dimension,scalar,*ends)

if __name__=='__main__':nine()
