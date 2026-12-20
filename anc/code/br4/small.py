"""Compute T, enlarged T and W on 2..8 inputs. No Pell formula in the algorithm."""
from functools import lru_cache
from itertools import combinations, permutations, product
from colors import matchings
from lists import span, rem, act

assert __debug__
def paths(w):
    # Endpoint order along the comb, fixed input 0 and output n.
    word=(0,)+w+(len(w)+1,)
    if len(word)==3:
        yield from combinations(word,2)
        return
    for edges in product((0,1),repeat=len(word)-3):
        if any(a==b==0 for a,b in zip(edges,edges[1:])):
            continue
        inner=tuple(t for t,a,b in zip(word[2:-2],edges,edges[1:]) if a!=b)
        for left in combinations(word[:2],2-edges[0]):
            for right in combinations(word[-2:],2-edges[-1]):
                yield left+inner+right

def cycle(a,b):
    # The union of two matchings is one alternating cycle iff it is connected.
    seen=set(a[0])
    for _ in range(len(a)):
        for i,j in a+b:
            if i in seen or j in seen:
                seen.update((i,j))
    return len(seen)==2*len(a)

@lru_cache(None)
def positive(ordered):
    s=tuple(sorted(ordered))
    b=tuple(zip(ordered[::2],ordered[1::2]))
    return tuple(a for a in matchings(s) if cycle(a,b))

def color_rows(basis):
    table={}
    for i,w in enumerate(basis):
        for ordered in paths(w):
            for a in positive(ordered):
                table[a]=table.get(a,0)^(1<<i)
    return list(table.values())

def relations(m,idx,prev):
    if prev is None:
        return
    words,piv=prev
    # All terminal splits of a shorter relation. The initial and output
    # splits add an actor on one side. Actor splits add both orders.
    for i in range(1,m+1):
        for first in (True,False):
            def flank(w):
                v=tuple(x+(x>=i) for x in w)
                return (i,)+v if first else v+(i,)
            table=[1<<idx[flank(w)] for w in words]
            for row in piv.values():
                yield act(row,table)
    for i,j in combinations(range(1,m+1),2):
        table=[]
        for w in words:
            v=tuple(x+(x>=j) for x in w)
            k=v.index(i)
            table.append((1<<idx[v[:k]+(i,j)+v[k+1:]])^(1<<idx[v[:k]+(j,i)+v[k+1:]]))
        for row in piv.values():
            yield act(row,table)

def last_stage(n,prev):
    # Reduce every prefix of length m-1 first. The remaining relations
    # are left extensions and differences of full cubics, up to relabeling.
    words,piv=prev
    m=n-1
    reduced={}
    coords=[]
    basis=[]
    for i,w in enumerate(words):
        if i in piv:
            reduced[w]=act(piv[i]^(1<<i),coords)
        else:
            reduced[w]=1<<len(basis)
            basis.append(w)
        coords.append(reduced[w])
    def col(w):
        end=w[-1]
        return reduced[tuple(i-(i>end) for i in w[:-1])] << ((end-1)*len(basis))
    raw=[tuple(i+(i>=j) for i in w)+(j,) for j in range(1,n) for w in basis]
    grow=[col((m,)+w) for w in words]
    maps=[[col(tuple(perm[i-1] for i in w)) for w in raw]
          for perm in ((2,1)+tuple(range(3,n)),tuple(range(2,n))+(1,))]
    c=0
    for f in product(range(3),repeat=m):
        if len(set(f))==3:
            c ^= col(tuple(sorted(range(1,n),key=lambda i:f[i-1])))
    rows=span([c^act(c,p) for p in maps]+[act(v,grow) for v in piv.values()],maps)
    enlarged=len(raw)-len(rows)
    v=rem(c,rows)
    if v:
        rows[v.bit_length()-1]=v
    kept=[w for i,w in enumerate(raw) if i not in rows]
    b=len(span(color_rows(kept)))
    positive.cache_clear()
    return b,len(kept),enlarged,enlarged-b,int(bool(v))

def run(limit=9):
    prev=None
    results={}
    for n in range(2,limit+1):
        if n==limit and n>=4:
            results[n]=last_stage(n,prev)
            print('arity',n,'W, T, T+, Q+, c',*results[n],flush=True)
            break
        m=n-1
        words=list(permutations(range(1,n)))
        idx={w:i for i,w in enumerate(words)}
        piv=span(relations(m,idx,prev))
        enlarged=len(words)-len(piv)
        cubic=0
        for f in product(range(3),repeat=m):
            if len(set(f))==3:
                cubic ^= 1<<idx[tuple(sorted(range(1,n),key=lambda i:f[i-1]))]
        v=rem(cubic,piv)
        if v:
            piv[v.bit_length()-1]=v
        basis=[w for i,w in enumerate(words) if i not in piv]
        b=len(span(color_rows(basis)))
        prev=words,piv
        result=b,len(basis),enlarged,enlarged-b,int(bool(v))
        print('arity',n,'W, T, T+, Q+, c',*result,flush=True)
        results[n]=result
        positive.cache_clear()
    return results

if __name__=='__main__':
    run()
