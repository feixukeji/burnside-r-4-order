from math import comb
F = [[],[0,2],[0,4,1,2,3,2],[0,6,3,8,17,21,8,6],[0,8,6,20,55,99,84,80,40,20,10],[0,10,10,40,135,319,419,521,464,381,264,110,40,15],[0,12,15,70,280,819,1449,2261,2805,3130,2925,2094,1301,694,245,70,21]]
b=[0,0,1,2,5,14,34,84,203,492]
def fs(s,n):return sum((-1)**(s-r)*comb(s,r)*f[n] for r,f in enumerate(F[:s+1]) if n<len(f))
def terms(s,n):
 for k in range(s+1):
  m=s-k;d=n-3*k-m
  if 0<=d<=m:yield (m,d,k,comb(s,k)*comb(m,d))
def gap(s,n):return fs(s,n)-sum(b[m]*a for m,d,k,a in terms(s,n))
if __name__=='__main__':
 for s in range(2,7):
  for n in range(s,3*s+1):
   print(s,n,fs(s,n),gap(s,n), ' '.join(f'{m}{d}{k}x{a}' for m,d,k,a in terms(s,n)))
