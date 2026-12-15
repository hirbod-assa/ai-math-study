import itertools, sys, json
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0,'.')
from peel import tmin, tmax
def is_ac(X,Y):
    n=len(X); return not any(X[s]>X[t] and Y[s]>Y[t] for s in range(n) for t in range(n))
def Umask(Z,w):
    n=len(Z); m=0
    for v in range(n):
        if Z[w]<Z[v] or (Z[v]==Z[w] and v<=w): m|=1<<v
    return m
def coef(Z):
    n=len(Z); c=[0]*(1<<n)
    for w in range(n):
        a=Umask(Z,w); c[a]+=Z[w]; c[a^(1<<w)]-=Z[w]
    return c
def tvec(Z):
    n=len(Z); c=[0]*(1<<n)
    for w in range(n):
        a=Umask(Z,w); c[a]+=1; c[a^(1<<w)]-=1
    return c
def choq_script(W,X):
    nS=len(X); order=sorted(range(nS),key=lambda s:-X[s]); xs=[X[s] for s in order]
    tot=Fr(min(X)); acc=0
    for k in range(nS-1):
        acc|=1<<order[k]; tot+=(Fr(xs[k])-Fr(xs[k+1]))*W[acc]
    return tot
def constraints(n):
    full=(1<<n)-1; cons={'mono':[], 'DS':[], 'DDS':[]}
    for A in range(1<<n):
        for i in range(n):
            if not A>>i&1:
                g=[0]*(1<<n); g[A|1<<i]+=1; g[A]-=1; cons['mono'].append(g)
    for A in range(1,1<<n):
        for B in range(A+1,1<<n):
            if A&B==0:
                g=[0]*(1<<n); g[A|B]+=1; g[A]-=1; g[B]-=1; cons['DS'].append(g)
    for E in range(1<<n):
        for F in range(E,1<<n):
            if E|F==full:
                g=[0]*(1<<n); g[full]+=1; g[E&F]+=1; g[E]-=1; g[F]-=1
                if any(g): cons['DDS'].append(g)
    return cons
def tests(n, actvals, alphas6, cls):
    acts=list(itertools.product(actvals,repeat=n))
    out=[]
    for X in acts:
        for Y in acts:
            if cls(X,Y):
                for p in alphas6:
                    q=6-p
                    Z=tuple(p*x+q*y for x,y in zip(X,Y))
                    cz,cx,cy=coef(Z),coef(X),coef(Y)
                    l=[a-p*b-q*c for a,b,c in zip(cz,cx,cy)]
                    out.append((X,Y,p,tuple(l),tuple(tvec(Z))))
    return out
def farkas(l, G, n):
    full=(1<<n)-1; d=1<<n
    # variables: lambda_j>=0, mu (free) for e_empty, kappa>=0 for e_full
    A=np.array(G,dtype=float).T
    e0=np.zeros(d); e0[0]=1; ef=np.zeros(d); ef[full]=1
    Aeq=np.hstack([A, e0[:,None], -e0[:,None], ef[:,None]])
    nv=Aeq.shape[1]
    res=linprog(np.ones(nv),A_eq=Aeq,b_eq=np.array(l,dtype=float),bounds=[(0,None)]*nv,method='highs')
    if res.status!=0: return None
    x=[Fr(v).limit_denominator(60) for v in res.x]
    # exact verify
    s=[Fr(0)]*d
    for j,g in enumerate(G):
        for k in range(d): s[k]+=x[j]*g[k]
    s[0]+=x[len(G)]-x[len(G)+1]; s[full]+=x[len(G)+2]
    if [Fr(v) for v in l]!=s: return 'inexact'
    return x
if __name__=='__main__':
    n=int(sys.argv[1]); alphas6=[int(a) for a in sys.argv[2].split(',')]
    cons=constraints(n)
    full=(1<<n)-1
    classes={'Tmin':(tmin,cons['DS']),'Tmax':(tmax,cons['DDS']),'union':(lambda X,Y:tmin(X,Y) or tmax(X,Y),cons['DS']+cons['DDS']),'AC':(is_ac,cons['DS']+cons['DDS'])}
    for name,(cls,cc) in classes.items():
        T=tests(n,[0,1,2],alphas6,cls)
        badt=[t for t in T if list(t[4])!=[(-1 if k==0 else 1 if k==full else 0) for k in range(1<<n)]]
        forms=sorted(set(t[3] for t in T))
        G=cons['mono']+cc
        nf=0; maxden=1; fails=0
        for l in forms:
            x=farkas(l,G,n)
            if x is None or x=='inexact': fails+=1; print('FAIL',x,l)
            else: maxden=max([maxden]+[v.denominator for v in x])
        print(name,'pairs*alphas',len(T),'distinct forms',len(forms),'tvec bad',len(badt),'farkas fails',fails,'maxden',maxden,flush=True)
