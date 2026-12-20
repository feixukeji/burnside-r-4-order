"""Full replay. All comparisons use integers, including signs in Q(sqrt(2)).
For the displayed values only, round to nearest .000001.
"""
from decimal import Decimal, getcontext
from itertools import product, combinations, permutations
from math import comb
from functools import lru_cache
import groups, lists, colors
import local_plus, small

assert __debug__
getcontext().prec = 40
def display(x):
    return format((Decimal(x[0])+Decimal(2).sqrt()*x[1])/8,'.6f')

def nonnegative(x):
    a,b = x
    if a>=0:
        return b>=0 or a*a>=2*b*b
    return b>0 and 2*b*b>=a*a

def norm8(x):
    return x if nonnegative(x) else (-x[0],-x[1])

def add(*pairs):
    return tuple(map(sum,zip(*pairs)))

@lru_cache(None)
def power(j):
    # (1+sqrt(2))^j
    if j==0:
        return 1,0
    a,b=power(j-1)
    return a+2*b,a+b

def b(m):
    return (0,0,1)[m] if m<3 else (power(m)[1]+1)//2-1

def defect(m):
    return int(m>=6 and m%4!=1)

def t(m):
    return b(m)+defect(m)

def dimensions():
    local_plus.run()
    table=small.run()
    for n,(w,total,enlarged,kernel,c) in table.items():
        assert (w,total)==(b(n),t(n))
        assert c==int(n>=4 and n%4!=3)
        assert enlarged==total+c and kernel==c+defect(n)
        if n>=5:
            assert w==2*table[n-1][0]+table[n-2][0]+1+n%2

def multilinear(n,rows):
    # Fixed initial 0. Contextual cubic rows and ordinary pairing tests.
    words=list(permutations(range(1,n)))
    index={w:i for i,w in enumerate(words)}
    def relations():
        for length in range(3,n):
            orders=set()
            for f in product(range(3),repeat=length):
                if len(set(f))==3:
                    orders ^= {tuple(sorted(range(length),key=f.__getitem__))}
            for w in words:
                for i in range(n-length):
                    v=0
                    for perm in orders:
                        term=w[:i]+tuple(w[i+j] for j in perm)+w[i+length:]
                        v ^= 1 << index[term]
                    yield v
    def tests():
        r=n+n%2
        for x,y in combinations(range(r),2):
            others=tuple(i for i in range(r) if i not in (x,y))
            for pairs in colors.matchings(others):
                row=0
                c=[0]*r
                c[x],c[y]=1,2
                for assignment in product(colors.C,repeat=len(pairs)):
                    for (i,j),z in zip(pairs,assignment):
                        c[i]=c[j]=z
                    for j,w in enumerate(words):
                        v=c[0]
                        for i in w+tuple(range(n,r)):
                            v=colors.bracket(v,c[i])
                        if v==3:
                            row ^= 1 << j
                yield row
    rel=lists.span(relations())
    test=lists.span(tests())
    assert all((a&d).bit_count()%2==0 for a in rel.values() for d in test.values())
    full=sum((-1)**(n-i)*comb(n,i)*rows[i][n] for i in range(n+1) if n<len(rows[i]))
    dims=(len(words)-len(rel),len(test),full)
    print('arity',n,'T, sample pairing rank, full support',*dims)
    assert dims==(t(n),b(n),t(n))

def paired(m,k):
    if k==0:
        return defect(m)
    if m<2:
        return b(m+2)+paired(m+2,k-1)
    return defect(m)+1+int(k==1)

def cost(q):
    return 0 if q<=3 else 1+(q-3)*(q-4)

def excess(n,m,k,doubles):
    if n<2:
        return 0
    x = paired(m,k)
    if k<=3:
        x += k + sum(cost(n-k-j) for j in range(doubles))
    return min(t(n)-b(m),x)

def check(r,raw):
    N = 3*r+1
    f = raw+[0]*(N-len(raw))
    g,e,h = [0]*N,[0]*N,[(0,0)]*N
    for alpha in product(range(4),repeat=r):
        n = sum(alpha)
        m = alpha.count(1)+alpha.count(2)
        k = alpha.count(3)
        assert paired(m,k)<=4
        g[n]+=b(m)
        e[n]+=excess(n,m,k,alpha.count(2))
        u,v = power(m)
        h[n] = add(h[n],(2*v,u))
    M=comb(r+1,2)
    e[1]+=2*r
    if r>=2:
        for j in range(r+1):
            e[4+j]+=r*M*comb(r,j)
        e[5]+=M*M
    else:
        e.extend([r*M,r*M+M*M])
    assert sum(g)==2**r*sum(comb(r,j)*b(j) for j in range(r+1))
    H = add(*h)
    a,bb = 1,0
    for _ in range(r):
        a,bb = 4*a+4*bb,2*a+4*bb
    assert H==(2*bb,a)
    assert add(H,(-8*sum(g),0))==(-2*bb+6*4**r-8*2**r*(1+comb(r,2)),a)
    df=[a-bb for a,bb in zip(f,g)]
    D=[(8*ff-x,-y) for ff,(x,y) in zip(f,h)]
    assert all(0<=d<=bound for d,bound in zip(df,e))
    assert all(nonnegative((x-8*gg,y)) for gg,(x,y) in zip(g,h))
    for (x,y),(u,v),gg,err in zip(D,h,g,e):
        a0,b0=norm8((x,y))
        assert nonnegative((u+8*(err-gg)-a0,v-b0))
    l1=add(*map(norm8,D))
    err1=add(H,(8*(sum(e)-sum(g)),0))
    S=sum(comb(r,j)*3**(r-j) for j in range(min(3,r)+1))
    rough=4*4**r+2*r+r*M*2**r+M*M+r*(1+9*r*r)*S
    assert sum(e)<=rough
    assert nonnegative((8*rough+6*4**r-err1[0],-err1[1]))
    print('r',r,'F',sum(f),'G',sum(g),'H',display(H),'F-H',display(add(*D)),
          'L1',display(l1),'8L1',l1,'E',sum(e),'bound',display(err1))
    for key,vals in [('F',f),('G',g),('F-G',df),('E',e),('F-H',map(display,D))]:
        print(' ',key,*list(vals)[1:])

if __name__=='__main__':
    colors.local()
    colors.shortening()
    colors.contraction()
    previous = None
    for n in range(1,5):
        previous=lists.stage('XYZT'[:n],previous)
    dimensions()
    groups.small_laws()
    rows=groups.factors()
    for n in range(2,7):
        multilinear(n,rows)
    for rank,row in enumerate(rows[1:],1):
        check(rank,row)
    print('all checks passed')
