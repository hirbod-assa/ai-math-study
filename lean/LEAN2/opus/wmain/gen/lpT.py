import numpy as np, sys, itertools
from scipy.optimize import linprog
B=1.15
class Model:
    def __init__(s,N,p0,p,ts,cdeg=2):
        s.N=N; s.nodes=np.linspace(0,B,N+1); s.h=B/N; s.p0=p0; s.p=p; s.ts=ts; s.cdeg=cdeg
        # variables: v[0..N] (g' node values), c coefficients a_1..a_cdeg (c(s)=sum a_j s^j), cstar, t
        s.nv=N+1+cdeg+2
    def bint(s,t):
        r=np.zeros(s.nv); N=s.N; h=s.h
        k=min(int(t/h),N-1); dt=t-s.nodes[k]
        r[:k]+=h/2; r[1:k+1]+=h/2
        r[k]+=dt-dt*dt/(2*h); r[k+1]+=dt*dt/(2*h)
        return r
    def crow(s,lev):
        r=np.zeros(s.nv)
        if abs(lev-s.ts)<1e-12: r[s.N+1+s.cdeg]=1
        else:
            for j in range(1,s.cdeg+1): r[s.N+j]=lev**j
        return r
    def Frow(s,xs,Ss):
        # returns row R s.t. F = R.vars, and W
        R=s.bint(xs[0]).copy(); mu=xs[0]; 
        for i in range(1,len(xs)):
            R+=Ss[i-1]*(s.bint(xs[i])-s.bint(xs[i-1])); mu+=Ss[i-1]*(xs[i]-xs[i-1])
            R-=s.crow(Ss[i-1])*(xs[i]-xs[i-1])
        R-=s.bint(mu)
        return R, mu-xs[0]
    def evalF(s,x,xs,Ss):
        R,W=s.Frow(xs,Ss); return R@x, W
def fam_samples(m,n=24):
    xs=np.linspace(0,B,n); out=[]
    band=np.linspace(m.p0,m.p,6)
    for a,b in itertools.combinations(xs,2):
        out.append(([a,b],[m.p0])); out.append(([a,b],[m.ts]))
    for a in xs[:-1]:
        for lev in list(band)+[m.ts]: out.append(([a,B],[lev]))
    xs2=np.linspace(0,B,12)
    for a,b,c in itertools.combinations(xs2,3): out.append(([a,b,c],[m.ts,m.p0]))
    for a,b in itertools.combinations(xs2[:-1],2):
        for q in band: out.append(([a,b,B],[m.ts,q]))
    return out
def solve(m,star,cons,Lip=60,gmax=5,bmin=1e-3):
    rows=[];rhs=[]
    for xs,Ss in cons:
        R,W=m.Frow(xs,Ss)
        if W<1e-9: continue
        R=R/W; R=R.copy(); R[-1]=1  # F/W + t <= 0
        rows.append(R); rhs.append(0)
    R,W=m.Frow(*star); R=-R/W; R[-1]=1; rows.append(R); rhs.append(0)  # -F/W + t <= 0
    N=m.N
    for i in range(N):
        r=np.zeros(m.nv); r[i+1]=1; r[i]=-1; rows.append(r); rhs.append(Lip*m.h); rows.append(-r); rhs.append(Lip*m.h)
    # c convexity: c''(s)>=bmin on band ; for cdeg=2: 2 a2 >= bmin ; c(s)/s increasing: derivative of a1+a2 s+... >= 0 (cdeg2: a2>=0)
    for sv in np.linspace(m.p0,m.p,5):
        r=np.zeros(m.nv)
        for j in range(2,m.cdeg+1): r[N+j]=-j*(j-1)*sv**(j-2)
        rows.append(r); rhs.append(-bmin)
        r=np.zeros(m.nv)
        for j in range(2,m.cdeg+1): r[N+j]=-(j-1)*sv**(j-2)
        rows.append(r); rhs.append(-bmin*0.1)
    c=np.zeros(m.nv); c[-1]=-1
    bounds=[(-gmax,gmax)]*(N+1)+[(None,None)]*(m.cdeg)+[(None,None),(None,1)]
    r=linprog(c,A_ub=np.array(rows),b_ub=np.array(rhs),bounds=bounds,method='highs')
    return r.x
def separate(m,x,thr):
    t=x[-1]; found=[]
    def chk(xs,Ss):
        f,W=m.evalF(x,xs,Ss)
        if W>1e-9 and f/W+t>thr: found.append((list(xs),list(Ss)))
    xs=np.linspace(0,B,120); band=np.linspace(m.p0,m.p,12)
    worst={}
    for lev in [m.p0,m.ts]:
        best=(-1e9,None)
        for a,b in itertools.combinations(xs,2):
            f,W=m.evalF(x,[a,b],[lev]); v=f/W+t
            if v>best[0]: best=(v,([a,b],[lev]))
        worst['I%.3f'%lev]=best[0]
        if best[0]>thr: found.append(best[1])
    best=(-1e9,None)
    for a in xs[:-1]:
        for lev in list(band)+[m.ts]:
            f,W=m.evalF(x,[a,B],[lev]); v=f/W+t
            if v>best[0]: best=(v,([a,B],[lev]))
    worst['II']=best[0]
    if best[0]>thr: found.append(best[1])
    xs3=np.linspace(0,B,46)
    best=(-1e9,None)
    for a,b,c in itertools.combinations(xs3,3):
        f,W=m.evalF(x,[a,b,c],[m.ts,m.p0]); v=f/W+t
        if v>best[0]: best=(v,([a,b,c],[m.ts,m.p0]))
    worst['III']=best[0]
    if best[0]>thr: found.append(best[1])
    best=(-1e9,None)
    for a,b in itertools.combinations(xs3[:-1],2):
        for q in band:
            f,W=m.evalF(x,[a,b,B],[m.ts,q]); v=f/W+t
            if v>best[0]: best=(v,([a,b,B],[m.ts,q]))
    worst['IV']=best[0]
    if best[0]>thr: found.append(best[1])
    return found,worst

def numfun(m,x):
    N=m.N; v=x[:N+1]; h=m.h; nodes=m.nodes
    G=np.concatenate([[0],np.cumsum((v[1:]+v[:-1])/2*h)])
    def g(t):
        t=np.asarray(t,float); i=np.clip((t/h).astype(int),0,N-1); dt=t-nodes[i]
        return G[i]+v[i]*dt+0.5*(v[i+1]-v[i])/h*dt*dt
    a=x[N+1:N+1+m.cdeg]; cs=x[N+1+m.cdeg]
    def c(s):
        s=np.asarray(s,float); return sum(a[j-1]*s**j for j in range(1,m.cdeg+1))
    return g,c,cs
def Fvec(g,c,cs,m,xs,Ss):
    # xs list of arrays, Ss list of arrays/scalars (levels); cost uses c or cs
    Eg=g(xs[0]); mu=xs[0]*1.0; cost=0
    for i in range(1,len(xs)):
        S=Ss[i-1]; dx=xs[i]-xs[i-1]
        Eg=Eg+S*(g(xs[i])-g(xs[i-1])); mu=mu+S*dx
        cc=cs if np.isscalar(S) and abs(S-m.ts)<1e-12 else c(S)
        cost=cost+cc*dx
    return Eg-g(mu)-cost, mu-xs[0]
def separate2(m,x,thr,n2=300,n3=70,nb=16):
    g,c,cs=numfun(m,x); t=x[-1]; found=[]; worst={}
    xs=np.linspace(0,B,n2); A,Bm=np.meshgrid(xs,xs,indexing='ij'); msk=Bm>A+1e-9
    for lev in [m.p0,m.ts]:
        f,W=Fvec(g,c,cs,m,[A,Bm],[lev]); v=np.where(msk,f/np.where(msk,W,1)+t,-1e9)
        i=np.unravel_index(np.argmax(v),v.shape); worst['I%.3f'%lev]=v[i]
        if v[i]>thr: found.append(([A[i],Bm[i]],[lev]))
    band=np.linspace(m.p0,m.p,nb)
    A,L=np.meshgrid(xs[:-1],band,indexing='ij')
    f,W=Fvec(g,c,cs,m,[A,np.full_like(A,B)],[L]); v=f/W+t
    i=np.unravel_index(np.argmax(v),v.shape); worst['IIb']=v[i]
    if v[i]>thr: found.append(([A[i],B],[L[i]]))
    f,W=Fvec(g,c,cs,m,[xs[:-1],np.full(n2-1,B)],[m.ts]); v=f/W+t; i=np.argmax(v); worst['IIt']=v[i]
    if v[i]>thr: found.append(([xs[i],B],[m.ts]))
    xs3=np.linspace(0,B,n3)
    A,Bm,C=np.meshgrid(xs3,xs3,xs3,indexing='ij'); msk=(Bm>=A)&(C>=Bm)&(C>A+1e-9)
    f,W=Fvec(g,c,cs,m,[A,Bm,C],[m.ts,m.p0]); v=np.where(msk,f/np.where(msk,W,1)+t,-1e9)
    i=np.unravel_index(np.argmax(v),v.shape); worst['III']=v[i]
    if v[i]>thr: found.append(([A[i],Bm[i],C[i]],[m.ts,m.p0]))
    A,Bm,Q=np.meshgrid(xs3,xs3,band,indexing='ij'); msk=(Bm>=A)&(A<B-1e-9)
    f,W=Fvec(g,c,cs,m,[A,Bm,np.full_like(A,B)],[m.ts,Q]); v=np.where(msk,f/np.where(msk,W,1)+t,-1e9)
    i=np.unravel_index(np.argmax(v),v.shape); worst['IV']=v[i]
    if v[i]>thr: found.append(([A[i],Bm[i],B],[m.ts,Q[i]]))
    return found,worst
def run(m,star,iters=60,verbose=True,**kw):
    cons=fam_samples(m,n=16)
    for it in range(iters):
        x=solve(m,star,cons,**kw)
        found,worst=separate2(m,x,1e-7)
        if verbose: print(it,'t=%.6g'%x[-1],{k:'%.2e'%v for k,v in worst.items()},flush=True)
        if not found: break
        cons+=found
    return x
if __name__=='__main__':
    p0,p,ts=0.0109,0.06,0.2909
    m=Model(int(sys.argv[1]),p0,p,ts,cdeg=int(sys.argv[2]))
    star=([0,0.734,0.889,1.0],[ts,0.0481,p0])
    x=run(m,star)
    np.save('x_lpT.npy',x); print(np.round(x,4))
