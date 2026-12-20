"""Reconstruct graded brackets at rank r using Sun–Hu upper.py.
Compute both separate profile ranks and ranks after summing images.
"""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from functools import lru_cache
from itertools import product
from explore import F,b,fs,gap,terms
import sys
assert __debug__
root=Path(__file__).resolve().parents[2]
def tables(r):
 g=run_path(str(root/'burnside-6-4/verification/upper.py'))['run'].__globals__
 g.update(D=r,X=range(r))
 lo=g['Low']()
 A={}
 vec=g['vec']
 with redirect_stdout(StringIO()):
  for c in range(2,7):
   lo.extend(c)
   if c==5:init={op:lo.initial(op) for op in g['SUBS']+g['BETAS']}
 for n in range(1,6):
  off=sum(w<=n for w in lo.w)
  def act(i,x):
   if i==x:return 0
   return vec(j-off for j in lo.head.get((max(i,x),min(i,x)),()) if lo.w[j]==n+1)
  A[n]=[[act(i,x) for i,w in enumerate(lo.w) if w==n] for x in range(r)]
 prev,cur=g['seed'](lo,init)
 dims=[0,2*r,lo.w.count(2)-r]+[lo.w.count(t) for t in range(3,7)]
 while cur.deep:
  delta=cur.difference_maps(prev)
  nxt,_=cur.extend(delta)
  A[len(dims)-1]=[[nxt.M[i*r+x] for i in range(cur.deep)] for x in range(r)]
  assert all(v.bit_length()<=nxt.deep for mat in A[len(dims)-1] for v in mat)
  dims.append(nxt.deep)
  cur.connect(nxt,delta)
  prev,cur=cur,nxt
 assert dims==F[r]+[0],dims
 return A,g['image']

def basis(rows):
 piv={}
 for v in rows:
  while v:
   j=v.bit_length()
   if j not in piv:
    piv[j]=v
    break
   v^=piv[j]
 return tuple(piv.values())

def ranks(r):
 A,image=tables(r)
 @lru_cache(None)
 def profile(p):
  n=sum(p)
  if n==1:return (1<<p.index(1),)
  return basis(image(u,A[n-1][i]) for i,x in enumerate(p) if x for u in profile(p[:i]+(x-1,)+p[i+1:]))
 for n in range(r,len(F[r])):
  allrows=()
  out=[]
  for m,d,k,a in terms(r,n):
   p=(1,)*(m-d)+(2,)*d+(3,)*k
   old=len(allrows)
   extra=len(profile(p))-b[m]
   projected={}
   def rows():
    for q in product((1,2,3),repeat=r):
     if q.count(3)==k and q.count(2)==d:
      row=profile(q)
      assert len(row)==b[m]+extra
      key=tuple(i for i,x in enumerate(q) if x==3)
      projected.setdefault(key,[]).extend(row)
      yield from row
   allrows=basis((*allrows,*rows()))
   subtotal=sum(len(basis(values)) for values in projected.values())
   if r==6 and n>=9:assert subtotal==len(allrows)-old
   out.append(f'{m}{d}{k}x{a}:{extra}/{len(allrows)-old-a*b[m]}')
  print(r,n,gap(r,n),' '.join(out),'res',fs(r,n)-len(allrows),flush=True)
if __name__=='__main__':
 for r in map(int,sys.argv[1:]):ranks(r)
