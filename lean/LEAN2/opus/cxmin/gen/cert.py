import itertools, numpy as np, sys
from fractions import Fraction as Fr
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
A=[int(x) for x in sys.argv[1].split(',')]; t1,t2=[int(x) for x in sys.argv[2].split(',')]
k=len(A); trip=list(itertools.product(range(k),repeat=3)); N=len(trip)
def Aeqm(extra=0):
    M=lil_matrix((3*k,N+extra))
    for v,(a,b,c) in enumerate(trip):
        M[a,v]+=1; M[k+b,v]+=1; M[2*k+c,v]+=1
    return M.tocsr()
beq=np.full(3*k,1.0/k)
def hinge(s,t): return max(s-t,0)
for t in (t1,t2):
    c=np.array([hinge(A[a]+A[b]+A[c_]-t,0) if False else max(A[a]+A[b]+A[c_]-t,0) for (a,b,c_) in trip],float)
    r=linprog(c,A_eq=Aeqm(),b_eq=beq,method='highs-ds')
    sup=[(trip[v],Fr(r.x[v]).limit_denominator(1000)) for v in range(N) if r.x[v]>1e-9]
    print("t",t,"m",Fr(r.fun).limit_denominator(1000),"support",len(sup))
    for s in sup: print("  ",[A[i] for i in s[0]],s[1])
