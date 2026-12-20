"""Weight <=6 group equations used in br4_exact. The coordinates need only
be spanning coordinates. A reduction to zero is an upper certificate.
"""
from profiles import tables
assert __debug__

def check():
 r=4
 A,im=tables(r)
 def w(*indices):
  v=1<<indices[0]
  for j,x in enumerate(indices[1:],1): v=im(v,A[j][x])
  return v
 def t(a,b,c,*tail):return w(b,a,a,c,*tail)^w(b,a,c,a,*tail)^w(b,c,a,a,*tail)
 a,b,c,d=0,1,2,3
 assert t(a,b,c)==t(a,c,b) and not t(a,b,b)
 assert t(a,b,c)^t(b,a,c)^t(c,a,b)==0
 assert t(a,b,c,d)==t(d,b,c,a)
 assert t(a,b,c,b)==t(b,c,b,a)
 assert not t(a,b,c,a,d) and not t(a,a,c,c,b) and not t(a,a,c,a,b)
 assert t(a,a,c,b,d)==t(a,a,b,c,d)
 print('t identities and repeated tails OK')
if __name__=='__main__':check()
