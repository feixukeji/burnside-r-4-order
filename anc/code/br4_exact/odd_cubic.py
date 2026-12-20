"""Generate and independently verify an odd-full-cubic dependency at arity 7."""
from pathlib import Path
from itertools import permutations, product
from functools import lru_cache
import sys
assert __debug__
root=Path(__file__).resolve().parents[2]
file=root/'data/br4_exact/odd6.txt'

@lru_cache(None)
def cubic(w):
    # Build three ordered nonempty subsequences by choices of cuts into subsets.
    out=set()
    for c in product(range(3),repeat=len(w)):
        if len(set(c))==3:
            t=''.join(w[i] for a in range(3) for i in range(len(w)) if c[i]==a)
            out.symmetric_difference_update([t])
    return out

letters='123456'
def generate():
    cols={''.join(p):i+1 for i,p in enumerate(permutations(letters))}
    rows={}
    code=[]
    for j in range(3,7):
        for l in range(7-j):
            for w in cols:
                a,b,c=w[:l],w[l:l+j],w[l+j:]
                v=int(j==6)+sum(1<<cols[a+t+c] for t in cubic(b))
                mask=1<<len(code)
                code.append('|'.join((a,b,c)))
                while v>1:
                    h=v.bit_length()
                    if h not in rows:
                        rows[h]=(v,mask)
                        break
                    x,y=rows[h]
                    v^=x
                    mask^=y
                if v==1:
                    file.write_text(''.join(t+'\n' for i,t in enumerate(code) if (mask>>i)&1))
                    return
    raise AssertionError
@lru_cache(None)
def shuffles(w):
    # Independent extraction by expanding products of three nonempty subwords.
    sub=[''.join(x for i,x in enumerate(w) if mask>>i&1) for mask in range(1,1<<len(w))]
    values=set()
    for a in sub:
        for b in sub:
            n=len(w)-len(a)-len(b)
            if n<=0 or len(set(a+b))<len(a+b):continue
            c=''.join(x for x in w if x not in a+b)
            assert len(c)==n
            values.symmetric_difference_update([a+b+c])
    return values

def verify():
    parity=set()
    end={a:0 for a in letters}
    rows=file.read_text().splitlines()
    full=0
    for row in rows:
        u,w,v=row.split('|')
        assert ''.join(sorted(u+w+v))==letters and len(w)>=3
        for t in shuffles(w):parity.symmetric_difference_update([u+t+v])
        if u or v:continue
        full+=1
        for i,x in enumerate(w):
            # In the first and third subsequences x is both the opening
            # and closing letter. No other index may be used twice.
            for c in product(range(3),repeat=5):
                a,b=c[:i],c[i:]
                if 0 not in a and 2 not in b and 1 in c:
                    end[x]^=1
    assert not parity and full%2 and all(end.values())
    print('arity 7 rows',len(rows),'whole',full,'residual',len(parity),'opposite ends',*end.values())

def check_norms():
    # Compute all six degree-seven actor coefficients directly from
    # (g-1)^3, using the T_8 basis only in the final norm check.
    import defect
    from groups import Algebra
    alg=Algebra()
    for _ in range(7):alg=alg.extend(3)
    assert alg.dimension==204
    @lru_cache(None)
    def doubled(length,pos):
        # The two occurrences are tagged in order of their subsequences.
        assignments=[]
        for first,last in ((0,1),(0,2),(1,2)):
            for rest in product(range(3),repeat=length-1):
                parts=[[] for _ in range(3)]
                for i in range(length):
                    if i==pos:
                        parts[first].append(i)
                        parts[last].append(-1)
                    else:
                        parts[rest[i-int(i>pos)]].append(i)
                if all(parts):assignments.append(tuple(sum(parts,[])))
        return assignments
    for x in letters:
        terms=set()
        for row in file.read_text().splitlines():
            l,w,r=row.split('|')
            if x not in w:continue
            block=w+'7'
            for idx in doubled(len(w),w.index(x)):
                t=l+''.join(block[i] for i in idx)+r
                terms.symmetric_difference_update([t])
        perm=str.maketrans(x+'7','7'+x)
        parity=diff=0
        for t in terms:
            parity^=int({t[0],t[-1]}=={x,'7'})
            for v in (t,t.translate(perm)):
                diff^=alg.reduce(bytes(int(i)-1 for i in v))
        assert parity==1 and diff==0
        print('actor',x,'terms',len(terms),'end',parity,'T8 norm',diff)

if __name__=='__main__':
    if '--generate' in sys.argv:generate()
    verify()
    check_norms()
