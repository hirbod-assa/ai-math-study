# Final design LP. T=[0,p] U {ts}; c(s)=gam*s+eta*s^2; g' PL on N+1 nodes over [0,B].
import numpy as np, sys, itertools
from scipy.optimize import linprog
B=1.15
class M:
    def __init__(s,N,p,ts,eta):
        s.N=N; s.p=p; s.ts=ts; s.eta=eta; s.h=B/N; s.nodes=np.linspace(0,B,N+1)
        s.ig=N+1; s.ics=N+2; s.it=N+3; s.nv=N+4
    def bint(s,t):
        r=np.zeros(s.nv); N=s.N; h=s.h
        k=min(int(t/h),N-1); dt=t-s.nodes[k]
        r[:k]+=h/2; r[1:k+1]+=h/2
        r[k]+=dt-dt*dt/(2*h); r[k+1]+=dt*dt/(2*h)
        return r
    def gprow(s,t):
        r=np.zeros(s.nv); k=min(int(t/s.h),s.N-1); f=(t-s.nodes[k])/s.h; r[k]=1-f; r[k+1]=f; return r
    def Frow(s,xs,Ss):
        # F = R.x + const (const from eta part)
        R=s.bint(xs[0]).copy(); mu=xs[0]; const=0
        for i in range(1,len(xs)):
            S=Ss[i-1]; dx=xs[i]-xs[i-1]
            R+=S*(s.bint(xs[i])-s.bint(xs[i-1])); mu+=S*dx
            if abs(S-s.ts)<1e-12: R[s.ics]-=dx
            else: R[s.ig]-=S*dx; const-=s.eta*S*S*dx
        R-=s.bint(mu)
        return R,const,mu-xs[0]
    def fun(s,x):
        N=s.N; v=x[:N+1]; h=s.h; nodes=s.nodes
        G=np.concatenate([[0],np.cumsum((v[1:]+v[:-1])/2*h)])
        def g(t):
            t=np.asarray(t,float); i=np.clip((t/h).astype(int),0,N-1); dt=t-nodes[i]
            return G[i]+v[i]*dt+0.5*(v[i+1]-v[i])/h*dt*dt
        gp=lambda t: np.interp(t,nodes,v)
        gam=x[s.ig]; cs=x[s.ics]
        c=lambda l: gam*l+s.eta*l*l
        return g,gp,c,cs
def Fv(g,c,cs,m,xs,Ss):
    Eg=g(xs[0]); mu=xs[0]*1.0; cost=0
    for i in range(1,len(xs)):
        S=Ss[i-1]; dx=xs[i]-xs[i-1]
        Eg=Eg+S*(g(xs[i])-g(xs[i-1])); mu=mu+S*dx
        cc=cs if (np.isscalar(S) and abs(S-m.ts)<1e-12) else c(S)
        cost=cost+cc*dx
    return Eg-g(mu)-cost, mu-xs[0]
def init(m,n=16):
    xs=np.linspace(0,B,n); out=[]; band=np.linspace(m.p/6,m.p,6)
    for a in xs[:-1]:
        for lev in list(band)+[m.ts]: out.append(('F',[a,B],[lev]))
    for a,b in itertools.combinations(xs[:-1],2):
        for q in np.linspace(m.p/6,m.p,4): out.append(('F',[a,b,B],[m.ts,q]))
    for a,b in itertools.combinations(xs,2): out.append(('F',[a,b],[m.ts])); out.append(('I0',a,b))
    return out
def solve(m,star,cons,Lip,tau,gmax=5):
    rows=[];rhs=[]
    for cc in cons:
        if cc[0]=='I0':
            a,b=cc[1],cc[2]
            R=(m.bint(b)-m.bint(a))/(b-a)-m.gprow(a)
            R1=R.copy(); R1[m.ig]-=1; R1[m.it]=1; rows.append(R1); rhs.append(0)
        else:
            R,const,W=m.Frow(cc[1],cc[2])
            if W<1e-9: continue
            R=R/W; R[m.it]=1; rows.append(R); rhs.append(-const/W)
    R,const,W=m.Frow(*star); rows.append(-R/W); rhs.append(-tau+const/W)
    N=m.N
    for i in range(N):
        r=np.zeros(m.nv); r[i+1]=1; r[i]=-1; rows.append(r); rhs.append(Lip*m.h); rows.append(-r); rhs.append(Lip*m.h)
    c=np.zeros(m.nv); c[m.it]=-1
    bounds=[(-gmax,gmax)]*(N+1)+[(0.01,None),(0,None),(None,1)]
    r=linprog(c,A_ub=np.array(rows),b_ub=np.array(rhs),bounds=bounds,method='highs')
    if r.status!=0: return None
    return r.x
def separate(m,x,thr,n2=300,n3=80,nb=24):
    g,gp,c,cs=m.fun(x); t=x[m.it]; found=[]; worst={}
    xs=np.linspace(0,B,n2)
    band=np.linspace(m.p/nb,m.p,nb)
    A,Lv=np.meshgrid(xs[:-1],band,indexing='ij')
    f,W=Fv(g,c,cs,m,[A,np.full_like(A,B)],[Lv]); v=f/W+t
    i=np.unravel_index(np.argmax(v),v.shape); worst['IIb']=v[i]
    if v[i]>thr: found.append(('F',[A[i],B],[Lv[i]]))
    f,W=Fv(g,c,cs,m,[xs[:-1],np.full(n2-1,B)],[m.ts]); v=f/W+t; i=np.argmax(v); worst['IIt']=v[i]
    if v[i]>thr: found.append(('F',[xs[i],B],[m.ts]))
    A,Bm=np.meshgrid(xs,xs,indexing='ij'); msk=Bm>A+1e-9
    f,W=Fv(g,c,cs,m,[A,Bm],[m.ts]); v=np.where(msk,f/np.where(msk,W,1)+t,-1e9)
    i=np.unravel_index(np.argmax(v),v.shape); worst['It']=v[i]
    if v[i]>thr: found.append(('F',[A[i],Bm[i]],[m.ts]))
    with np.errstate(all='ignore'):
        val=(g(Bm)-g(A))/(Bm-A)-gp(A)-x[m.ig]+t
    val=np.where(msk,val,-1e9); i=np.unravel_index(np.argmax(val),val.shape); worst['I0']=val[i]
    if val[i]>thr: found.append(('I0',A[i],Bm[i]))
    xs3=np.linspace(0,B,n3); qs=np.linspace(m.p/nb,m.p,nb//2)
    A,Bm,Q=np.meshgrid(xs3,xs3,qs,indexing='ij'); msk=(Bm>=A)&(A<B-1e-9)
    f,W=Fv(g,c,cs,m,[A,Bm,np.full_like(A,B)],[m.ts,Q]); v=np.where(msk,f/np.where(msk,W,1)+t,-1e9)
    i=np.unravel_index(np.argmax(v),v.shape); worst['IV']=v[i]
    if v[i]>thr: found.append(('F',[A[i],Bm[i],B],[m.ts,Q[i]]))
    return found,worst
def run(m,star,tau,Lip,iters=100,verbose=False):
    cons=init(m)
    for it in range(iters):
        x=solve(m,star,cons,Lip,tau)
        if x is None: return None
        found,worst=separate(m,x,1e-7)
        if verbose: print(it,x[m.it],worst,flush=True)
        if not found: break
        cons+=found
    return x
if __name__=='__main__':
    N=int(sys.argv[1]); Lip=float(sys.argv[2]); p,ts,eta,tau=map(float,sys.argv[3:7])
    m=M(N,p,ts,eta)
    rng=np.random.default_rng(int(sys.argv[7]))
    best=-1
    for tr in range(int(sys.argv[8])):
        n=rng.integers(3,6); xs=list(np.sort(rng.uniform(0,B*0.97,n))); xs[0]=0.0
        st=(xs,[ts]+list(np.sort(rng.uniform(0.002,p,n-2))[::-1]))
        if tr==0: st=([0.,0.541,0.837,1.073,1.094],[ts,0.073*p/0.1,0.055*p/0.1,0.0291*p/0.1])
        x=run(m,st,tau,Lip)
        tt=None if x is None else x[m.it]
        print('TRIAL',N,Lip,p,ts,np.round(st[0],3),np.round(st[1],4),'t',tt,flush=True)
        if tt is not None and tt>best: best=tt; np.save('xF_%d_%g_%g_%g.npy'%(N,Lip,p,ts),x); open('xF_%d_%g_%g_%g.star'%(N,Lip,p,ts),'w').write(repr(st))
