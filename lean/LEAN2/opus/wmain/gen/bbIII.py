import numpy as np, sys
from pq import PQ
exec(open('check_inf.py').read().split('def F(')[0])  # gam, c, p0,p,ts (fractions)
P=PQ([float(v) for v in gam],1/80)
B=1.15
p0f,tsf=float(p0),float(ts)
cs=float(c(ts)); cp0=float(c(p0)); delta=1e-3
w=np.array([1-tsf,tsf-p0f,p0f])
a=np.array([-(cs-delta*tsf),(cs-delta*tsf)-(cp0-delta*p0f),cp0-delta*p0f])
L=60.; cmin=min(cp0-delta*p0f,cs-delta*tsf); d0=2*cmin/L  # spread threshold: F+dW <= L/2 spr^2 - cmin spr
print('d0',d0)
def bound(lo,hi):
    Mlo=w@lo; Mhi=w@hi
    def bk(k):
        return sum(P.maxlin(w[i],w[i]*k+a[i],lo[i],hi[i]) for i in range(3))-P.minlin(k,Mlo,Mhi)
    # golden section on k in [-6,6]
    l,r=-6.,6.
    for _ in range(40):
        m1=l+(r-l)*0.382; m2=l+(r-l)*0.618
        if bk(m1)<bk(m2): r=m2
        else: l=m1
    return bk((l+r)/2)
stats={'P':0,'A':0,'D':0}
def rec(lo,hi,depth):
    # ordering feasibility
    if lo[0]>hi[1] or lo[1]>hi[2]: stats['D']+=1; return
    if hi[2]-lo[0]<=d0: stats['A']+=1; return
    if depth>40: print('deep',lo,hi); stats['fail']=stats.get('fail',0)+1; return
    b=bound(lo,hi)
    if b<=0: stats['P']+=1; return
    j=np.argmax(hi-lo); mid=(lo[j]+hi[j])/2
    h1=hi.copy(); h1[j]=mid; l2=lo.copy(); l2[j]=mid
    rec(lo,h1,depth+1); rec(l2,hi,depth+1)
import time; t0=time.time()
n=int(sys.argv[1]) if len(sys.argv)>1 else 4
cuts=np.linspace(0,B,n+1)
for i in range(n):
  for j in range(i,n):
    for k in range(j,n):
      rec(np.array([cuts[i],cuts[j],cuts[k]]),np.array([cuts[i+1],cuts[j+1],cuts[k+1]]),0)
print(stats,time.time()-t0)
