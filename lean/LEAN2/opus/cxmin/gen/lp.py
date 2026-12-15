import itertools, numpy as np, sys
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def coup_lp(A, obj):
    k=len(A); trip=list(itertools.product(range(k),repeat=3)); N=len(trip)
    Aeq=lil_matrix((3*k,N)); beq=np.full(3*k,1.0/k)
    for v,(a,b,c) in enumerate(trip):
        Aeq[a,v]+=1; Aeq[k+b,v]+=1; Aeq[2*k+c,v]+=1
    cvec=np.array([obj(A[a]+A[b]+A[c]) for (a,b,c) in trip])
    r=linprog(cvec,A_eq=Aeq.tocsr(),b_eq=beq,method='highs')
    return r, trip

def m(A,t):
    r,trip=coup_lp(A,lambda s:max(s-t,0)); return r.fun

A=[int(x) for x in sys.argv[1].split(',')]
k=len(A); mu=3*sum(A)/k
lo=3*A[0]; hi=3*A[-1]
ms={t:m(A,t) for t in range(lo,hi+1)}
for t in range(lo,hi+1):
    print(t, round(ms[t],6), round(max(mu-t,0),6))
# combined gap over pairs
best=None
T=list(range(lo,hi+1))
for i,t1 in enumerate(T):
  for t2 in T[i+1:]:
    # min_p max(c1-m1, c2-m2): LP with z
    trip=list(itertools.product(range(k),repeat=3)); N=len(trip)
    Aeq=lil_matrix((3*k,N+1)); beq=np.full(3*k,1.0/k)
    for v,(a,b,c) in enumerate(trip):
        Aeq[a,v]+=1; Aeq[k+b,v]+=1; Aeq[2*k+c,v]+=1
    Aub=np.zeros((2,N+1)); bub=np.zeros(2)
    for j,t in enumerate((t1,t2)):
        for v,(a,b,c) in enumerate(trip): Aub[j,v]=max(A[a]+A[b]+A[c]-t,0)
        Aub[j,N]=-1; bub[j]=ms[t]
    cvec=np.zeros(N+1); cvec[N]=1
    r=linprog(cvec,A_ub=Aub,b_ub=bub,A_eq=Aeq.tocsr(),b_eq=beq,bounds=[(0,None)]*N+[(None,None)],method='highs')
    if best is None or r.fun>best[0]: best=(r.fun,t1,t2)
print("best pair",best)
