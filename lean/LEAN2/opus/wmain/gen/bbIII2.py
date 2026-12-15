import numpy as np, sys, time
from scipy.optimize import minimize
from pq import PQ
exec(open('check_inf.py').read().split('def F(')[0])
P=PQ([float(v) for v in gam],1/80)
B=1.15
p0f,tsf=float(p0),float(ts)
cs=float(c(ts)); cp0=float(c(p0)); delta=1e-3
w=np.array([1-tsf,tsf-p0f,p0f])
a=np.array([-(cs-delta*tsf),(cs-delta*tsf)-(cp0-delta*p0f),cp0-delta*p0f])
L=60.; cmin=min(cp0-delta*p0f,cs-delta*tsf); d0=2*cmin/L
def bk(z,lo,hi):
    k,n1,n2=z; n1=abs(n1); n2=abs(n2)
    # G + n1(x1-x0)+n2(x2-x1): linear coeffs -a + (-n1, n1-n2, n2)
    lin=-a+np.array([-n1,n1-n2,n2])
    Mlo=w@lo; Mhi=w@hi
    return sum(P.maxlin(w[i],w[i]*k-lin[i],lo[i],hi[i]) for i in range(3))-P.minlin(k,Mlo,Mhi)
def bound(lo,hi,z0):
    best=(bk(z0,lo,hi),z0)
    if best[0]<=0: return best
    mu=w@((lo+hi)/2); z1=np.array([P.gp(mu),0.,0.])
    for z in [z1,np.array([P.gp(mu),cs,0]),np.array([P.gp(mu),0,cp0]),np.array([P.gp(mu),cs,cp0])]:
        v=bk(z,lo,hi)
        if v<best[0]: best=(v,z)
        if v<=0: return best
    r=minimize(lambda z: bk(z,lo,hi),best[1],method='Powell',options={'xtol':1e-6,'ftol':1e-10,'maxfev':400})
    if r.fun<best[0]: best=(r.fun,r.x)
    return best
stats={'P':0,'A':0,'D':0,'fail':0}
def rec(lo,hi,depth,z0):
    if lo[0]>hi[1] or lo[1]>hi[2]: stats['D']+=1; return
    if hi[2]-lo[0]<=d0: stats['A']+=1; return
    if depth>30: stats['fail']+=1; return
    b,z=bound(lo,hi,z0)
    if b<=0: stats['P']+=1; return
    j=np.argmax(hi-lo); mid=(lo[j]+hi[j])/2
    h1=hi.copy(); h1[j]=mid; l2=lo.copy(); l2[j]=mid
    rec(lo,h1,depth+1,z); rec(l2,hi,depth+1,z)
t0=time.time()
n=int(sys.argv[1])
cuts=np.linspace(0,B,n+1)
for i in range(n):
  for j in range(i,n):
    for k in range(j,n):
      rec(np.array([cuts[i],cuts[j],cuts[k]]),np.array([cuts[i+1],cuts[j+1],cuts[k+1]]),0,np.array([0.,0,0]))
  print(i,stats,time.time()-t0,flush=True)
print(stats,time.time()-t0)
