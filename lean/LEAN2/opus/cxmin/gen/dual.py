import itertools, numpy as np, sys
from fractions import Fraction as Fr
from scipy.optimize import linprog
A=[int(x) for x in sys.argv[1].split(',')]; t1,t2=[int(x) for x in sys.argv[2].split(',')]
u1,u2=[Fr(x) for x in sys.argv[3].split(',')]
k=len(A)
ms=list(itertools.combinations_with_replacement(range(k),3))
best=None
for num in range(0,61):
    l1=Fr(num,60); l2=1-l1
    # max (3/k) sum phi  s.t. phi_a+phi_b+phi_c <= g(s)
    Aub=np.zeros((len(ms),k)); b=np.zeros(len(ms))
    for r,(a,bb,c) in enumerate(ms):
        for i in (a,bb,c): Aub[r,i]+=1
        s=A[a]+A[bb]+A[c]; b[r]=float(l1*max(s-t1,0)+l2*max(s-t2,0))
    res=linprog(-np.full(k,3.0/k),A_ub=Aub,b_ub=b,bounds=[(None,None)]*k,method='highs-ds')
    val=-res.fun-float(l1*u1+l2*u2)
    if best is None or val>best[0]+1e-12: best=(val,l1,res.x)
val,l1,x=best; l2=1-l1
print("float gap",val,"lambda",l1,l2)
phi=[Fr(v).limit_denominator(240) for v in x]
ok=all(phi[a]+phi[bb]+phi[c] <= l1*max(A[a]+A[bb]+A[c]-t1,0)+l2*max(A[a]+A[bb]+A[c]-t2,0) for (a,bb,c) in itertools.product(range(k),repeat=3))
print("phi",phi,"feasible",ok,"exact gap",Fr(3,k)*sum(phi)-l1*u1-l2*u2)
