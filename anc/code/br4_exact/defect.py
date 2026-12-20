"""Find the inhomogeneous squarefree functional by binary elimination."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'br4_audit'))
from groups import norm
from gf2 import orbit,apply
from functools import lru_cache
assert __debug__
def check(h):
 old=b''
 basis=[b'']
 def initial(w):
  assert not w
  return 2
 reduce=initial
 words=()
 rows=()
 for m in range(1,h+1):
  marks=bytes(range(m))
  width=len(basis)
  ren=[bytes.maketrans(marks.replace(bytes([x]),b''),old) for x in marks]
  W=[bytes([x])+w.translate(bytes.maketrans(old,marks.replace(bytes([x]),b''))) for x in marks for w in basis]
  @lru_cache(None)
  def raw(w,prev=reduce,ren=ren,width=width):
   x=w[0]
   v=prev(w[1:].translate(ren[x]))
   return (v&1)^((v&~1)<<(width*x))
  # A central error bit is transported unchanged through both contexts.
  seed=[]
  right=[1]+[raw(w+marks[-1:]) for w in words]
  seed.extend(apply(row,right) for row in rows)
  whole=m%2 if m>=3 else 0
  for w in norm(marks,3):whole^=raw(w)
  seed.append(whole)
  maps=[]
  if m>1:
   for perm in (marks[1:]+marks[:1],marks[1::-1]+marks[2:]):
    key=bytes.maketrans(marks,perm)
    maps.append([1]+[raw(w.translate(key)) for w in W])
  rel=orbit(seed,maps)
  print('actors',m,'error survives',0 not in rel.rows,'ordinary dimension',len(W)-len(rel.rows),flush=True)
  assert 0 not in rel.rows
  free,images=rel.quotient(1+len(W))
  assert free[0]==0
  basis=[W[i-1] for i in free[1:]]
  reduce=lru_cache(None)(lambda w,raw=raw,images=images:apply(raw(w),images))
  old,words,rows=marks,W,rel.queue
if __name__=='__main__':check(int(sys.argv[1]))
