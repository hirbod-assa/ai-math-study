import numpy as np, sys, itertools
from scipy.optimize import linprog
from lpT import Model, numfun, Fvec, B
# low isolated level ts < p0
def fams(m,n=16):
    xs=np.linspace(0,B,n); out=[]; band=np.linspace(m.p0,m.p,6)
    for a,b in itertools.combinations(xs,2): out.append(([a,b],[m.ts]))
    for a in xs[:-1]:
        for lev in list(band)+[m.ts]: out.append(([a,B],[lev]))
    xs2=np.linspace(0,B,12)
    for a,b,c in itertools.combinations(xs2,3): out.append(([a,b,c],[m.p0,m.ts]))
    return out
def solve(m,stars,cons,Lip=60,gmax=5,bmin=1e-3,eta=1e-3):
    rows=[];rhs=[]
    for xs,Ss in cons:
        R,W=m.Frow(xs,Ss)
        if W<1e-9: continue
        R=R/W; R[-1]=1; rows.append(R); rhs.append(0)
    for st in stars:
        R,W=m.Frow(*st); R=-R/W; R[-1]=1; rows.append(R); rhs.append(0)
    N=m.N
    for i in range(N):
        r=np.zeros(m.nv); r[i+1]=1; r[i]=-1; rows.append(r); rhs.append(Lip*m.h); rows.append(-r); rhs.append(Lip*m.h)
    # c = a1 s + a2 s^2 ; a2 >= bmin
    r=np.zeros(m.nv); r[N+2]=-1; rows.append(r); rhs.append(-bmin)
    # cs/ts <= a1 + a2 p0 - eta
    r=np.zeros(m.nv); r[N+3]=1/m.ts; r[N+1]=-1; r[N+2]=-m.p0; rows.append(r); rhs.append(-eta)
    # (c(p0)-cs)/(p0-ts) <= a1+2a2p0 - eta
    r=np.zeros(m.nv); d=m.p0-m.ts; r[N+1]=m.p0/d-1; r[N+2]=m.p0**2/d-2*m.p0; r[N+3]=-1/d; rows.append(r); rhs.append(-eta)
    c=np.zeros(m.nv); c[-1]=-1
    bounds=[(-gmax,gmax)]*(N+1)+[(None,None)]*(m.cdeg)+[(None,None),(None,1)]
    r=linprog(c,A_ub=np.array(rows),b_ub=np.array(rhs),bounds=bounds,method='highs')
    return r.x
def separate(m,x,thr,n2=300,n3=70,nb=16):
    g,c,cs=numfun(m,x); t=x[-1]; found=[]; worst={}
    xs=np.linspace(0,B,n2); A,Bm=np.meshgrid(xs,xs,indexing='ij'); msk=Bm>A+1e-9
    f,W=Fvec(g,c,cs,m,[A,Bm],[m.ts]); v=np.where(msk,f/np.where(msk,W,1)+t,-1e9)
    i=np.unravel_index(np.argmax(v),v.shape); worst['It']=v[i]
    if v[i]>thr: found.append(([A[i],Bm[i]],[m.ts]))
    band=np.linspace(m.p0,m.p,nb)
    A,L=np.meshgrid(xs[:-1],band,indexing='ij')
    f,W=Fvec(g,c,cs,m,[A,np.full_like(A,B)],[L]); v=f/W+t
    i=np.unravel_index(np.argmax(v),v.shape); worst['IIb']=v[i]
    if v[i]>thr: found.append(([A[i],B],[L[i]]))
    f,W=Fvec(g,c,cs,m,[xs[:-1],np.full(n2-1,B)],[m.ts]); v=f/W+t; i=np.argmax(v); worst['IIt']=v[i]
    if v[i]>thr: found.append(([xs[i],B],[m.ts]))
    xs3=np.linspace(0,B,n3)
    A,Bm,C=np.meshgrid(xs3,xs3,xs3,indexing='ij'); msk=(Bm>=A)&(C>=Bm)&(C>A+1e-9)
    f,W=Fvec(g,c,cs,m,[A,Bm,C],[m.p0,m.ts]); v=np.where(msk,f/np.where(msk,W,1)+t,-1e9)
    i=np.unravel_index(np.argmax(v),v.shape); worst['III']=v[i]
    if v[i]>thr: found.append(([A[i],Bm[i],C[i]],[m.p0,m.ts]))
    return found,worst
def run(m,stars,iters=80,verbose=True,**kw):
    cons=fams(m)
    for it in range(iters):
        x=solve(m,stars,cons,**kw)
        found,worst=separate(m,x,1e-7)
        if verbose: print(it,'t=%.6g'%x[-1],{k:'%.2e'%v for k,v in worst.items()},flush=True)
        if not found: break
        cons+=found
    return x
if __name__=='__main__':
    p0,p,ts=float(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4])
    m=Model(int(sys.argv[1]),p0,p,ts,cdeg=2)
    rng=np.random.default_rng(0)
    best=-1
    for trial in range(int(sys.argv[5])):
        n=rng.integers(3,6)
        xs=list(np.sort(rng.uniform(0,B,n))); 
        Ss=list(np.sort(rng.uniform(p0,p,n-2))[::-1])+[ts]
        x=run(m,[(xs,Ss)],iters=25,verbose=False)
        print('TRIAL',np.round(xs,3),np.round(Ss,4),'t',x[-1],flush=True)
