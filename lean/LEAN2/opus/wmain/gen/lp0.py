# Design: T=[0,p] U {ts}; c convex PL on [0,p] with c(0)=0 (nodes j*p/Nc); c* free.
# blocked families: II (x0,B; s in (0,p] or ts), IV (x0,x1,B; ts,q in [q1,p]), I(ts) if q1==0
import numpy as np, sys, itertools
from scipy.optimize import linprog
B=1.15
class M:
    def __init__(s,N,Nc,p,ts,q1):
        s.N=N; s.Nc=Nc; s.p=p; s.ts=ts; s.q1=q1; s.h=B/N; s.nodes=np.linspace(0,B,N+1)
        s.iv=0; s.ic=N+1; s.ics=N+1+Nc; s.it=N+2+Nc; s.nv=N+3+Nc  # v[0..N], c[1..Nc] (c0=0), cs, t
    def bint(s,t):
        r=np.zeros(s.nv); N=s.N; h=s.h
        k=min(int(t/h),N-1); dt=t-s.nodes[k]
        r[:k]+=h/2; r[1:k+1]+=h/2
        r[k]+=dt-dt*dt/(2*h); r[k+1]+=dt*dt/(2*h)
        return r
    def crow(s,lev):
        r=np.zeros(s.nv)
        if abs(lev-s.ts)<1e-12: r[s.ics]=1; return r
        u=lev/s.p*s.Nc; j=min(int(u),s.Nc-1); f=u-j
        if j>=1: r[s.ic+j-1]+=1-f
        r[s.ic+j]+=f
        return r
    def Frow(s,xs,Ss):
        R=s.bint(xs[0]).copy(); mu=xs[0]
        for i in range(1,len(xs)):
            R+=Ss[i-1]*(s.bint(xs[i])-s.bint(xs[i-1])); mu+=Ss[i-1]*(xs[i]-xs[i-1])
            R-=s.crow(Ss[i-1])*(xs[i]-xs[i-1])
        R-=s.bint(mu)
        return R, mu-xs[0]
    def fun(s,x):
        N=s.N; v=x[:N+1]; h=s.h; nodes=s.nodes
        G=np.concatenate([[0],np.cumsum((v[1:]+v[:-1])/2*h)])
        def g(t):
            t=np.asarray(t,float); i=np.clip((t/h).astype(int),0,N-1); dt=t-nodes[i]
            return G[i]+v[i]*dt+0.5*(v[i+1]-v[i])/h*dt*dt
        cn=np.concatenate([[0],x[s.ic:s.ic+s.Nc]]); cs=x[s.ics]
        def c(l):
            l=np.asarray(l,float); u=l/s.p*s.Nc; j=np.clip(u.astype(int),0,s.Nc-1); f=u-j
            return cn[j]*(1-f)+cn[j+1]*f
        return g,c,cs
def Fv(g,c,cs,m,xs,Ss):
    Eg=g(xs[0]); mu=xs[0]*1.0; cost=0
    for i in range(1,len(xs)):
        S=Ss[i-1]; dx=xs[i]-xs[i-1]
        Eg=Eg+S*(g(xs[i])-g(xs[i-1])); mu=mu+S*dx
        cc=cs if (np.isscalar(S) and abs(S-m.ts)<1e-12) else c(S)
        cost=cost+cc*dx
    return Eg-g(mu)-cost, mu-xs[0]
def init_cons(m,n=16):
    xs=np.linspace(0,B,n); out=[]; band=np.linspace(m.p/6,m.p,6)
    for a in xs[:-1]:
        for lev in list(band)+[m.ts]: out.append(([a,B],[lev]))
    for a,b in itertools.combinations(xs[:-1],2):
        for q in np.linspace(max(m.q1,m.p/6),m.p,4): out.append(([a,b,B],[m.ts,q]))
    if m.q1==0:
        for a,b in itertools.combinations(xs,2): out.append(([a,b],[m.ts]))
    return out
def solve(m,stars,cons,Lip,gmax=5,cconv=1e-3,g0min=1e-2,eta=1e-3,extra=()):
    rows=[];rhs=[]
    for R in extra:
        R=R.copy(); R[m.it]=1; rows.append(R); rhs.append(0)
    for xs,Ss in cons:
        R,W=m.Frow(xs,Ss)
        if W<1e-9: continue
        R=R/W; R[m.it]=1; rows.append(R); rhs.append(0)
    for st in stars:
        R,W=m.Frow(*st); R=-R/W; R[m.it]=1; rows.append(R); rhs.append(0)
    N=m.N
    for i in range(N):
        r=np.zeros(m.nv); r[i+1]=1; r[i]=-1; rows.append(r); rhs.append(Lip*m.h); rows.append(-r); rhs.append(Lip*m.h)
    dc=m.p/m.Nc
    cn=lambda j: (m.ic+j-1) if j>=1 else None
    # convexity: c_{j+1}-2c_j+c_{j-1} >= cconv*dc^2
    for j in range(1,m.Nc):
        r=np.zeros(m.nv); r[cn(j+1)]-=1; r[cn(j)]+=2
        if j-1>=1: r[cn(j-1)]-=1
        rows.append(r); rhs.append(-cconv*dc*dc)
    # first slope >= g0min
    r=np.zeros(m.nv); r[cn(1)]=-1/dc; rows.append(r); rhs.append(-g0min)
    if m.q1>0:
        # cs >= c(q1) + slope_after(q1)*(ts-q1) + eta  (q1 a node)
        j=int(round(m.q1/dc)); r=np.zeros(m.nv)
        sl_lo=(lambda: None)
        # c(q1)=c_j ; slope after = (c_{j+1}-c_j)/dc
        if j>=1: r[cn(j)]+=1
        r[cn(j+1)]+=(m.ts-m.q1)/dc
        if j>=1: r[cn(j)]-=(m.ts-m.q1)/dc
        r[m.ics]=-1; rows.append(r); rhs.append(-eta)
    c=np.zeros(m.nv); c[m.it]=-1
    bounds=[(-gmax,gmax)]*(N+1)+[(None,None)]*(m.Nc)+[(None,None),(None,1)]
    r=linprog(c,A_ub=np.array(rows),b_ub=np.array(rhs),bounds=bounds,method='highs')
    if r.status!=0: return None
    return r.x
def separate(m,x,thr,n2=300,n3=80,nb=24):
    g,c,cs=m.fun(x); t=x[m.it]; found=[]; worst={}
    xs=np.linspace(0,B,n2)
    band=np.linspace(m.p/nb,m.p,nb)
    A,Lv=np.meshgrid(xs[:-1],band,indexing='ij')
    f,W=Fv(g,c,cs,m,[A,np.full_like(A,B)],[Lv]); v=f/W+t
    i=np.unravel_index(np.argmax(v),v.shape); worst['IIb']=v[i]
    if v[i]>thr: found.append(([A[i],B],[Lv[i]]))
    f,W=Fv(g,c,cs,m,[xs[:-1],np.full(n2-1,B)],[m.ts]); v=f/W+t; i=np.argmax(v); worst['IIt']=v[i]
    if v[i]>thr: found.append(([xs[i],B],[m.ts]))
    if m.q1==0:
        A,Bm=np.meshgrid(xs,xs,indexing='ij'); msk=Bm>A+1e-9
        f,W=Fv(g,c,cs,m,[A,Bm],[m.ts]); v=np.where(msk,f/np.where(msk,W,1)+t,-1e9)
        i=np.unravel_index(np.argmax(v),v.shape); worst['It']=v[i]
        if v[i]>thr: found.append(([A[i],Bm[i]],[m.ts]))
    xs3=np.linspace(0,B,n3); qs=np.linspace(max(m.q1,m.p/nb),m.p,nb//2)
    A,Bm,Q=np.meshgrid(xs3,xs3,qs,indexing='ij'); msk=(Bm>=A)&(A<B-1e-9)
    f,W=Fv(g,c,cs,m,[A,Bm,np.full_like(A,B)],[m.ts,Q]); v=np.where(msk,f/np.where(msk,W,1)+t,-1e9)
    i=np.unravel_index(np.argmax(v),v.shape); worst['IV']=v[i]
    if v[i]>thr: found.append(([A[i],Bm[i],B],[m.ts,Q[i]]))
    return found,worst
def run(m,stars,iters=60,verbose=False,Lip=60,**kw):
    cons=init_cons(m)
    x=None
    for it in range(iters):
        x=solve(m,stars,cons,Lip,**kw)
        if x is None: return None
        found,worst=separate(m,x,1e-7)
        if verbose: print(it,'t=%.6g'%x[m.it],{k:'%.2e'%v for k,v in worst.items()},flush=True)
        if not found: break
        cons+=found
    return x
if __name__=='__main__':
    N,Nc=int(sys.argv[1]),int(sys.argv[2]); p,ts,q1=map(float,sys.argv[3:6]); trials=int(sys.argv[6])
    m=M(N,Nc,p,ts,q1)
    rng=np.random.default_rng(int(sys.argv[7]) if len(sys.argv)>7 else 0)
    for tr in range(trials):
        n=rng.integers(3,6)
        xs=list(np.sort(rng.uniform(0,B*0.97,n))); xs[0]=0.0
        Ss=[ts]+list(np.sort(rng.uniform(0.002,p,n-2))[::-1])
        x=run(m,[(xs,Ss)],iters=25)
        print('TRIAL',np.round(xs,3),np.round(Ss,4),'t',None if x is None else x[m.it],flush=True)
