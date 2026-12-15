from lp0 import *
import lp0
def gprow(m,t):
    r=np.zeros(m.nv); k=min(int(t/m.h),m.N-1); f=(t-m.nodes[k])/m.h; r[k]=1-f; r[k+1]=f; return r
def I0row(m,x,y):
    R=(m.bint(y)-m.bint(x))/(y-x)-gprow(m,x); R[m.ic]-=1/(m.p/m.Nc); return R
def solve2(m,stars,cons,Lip,**kw):
    I0=[c for c in cons if c[1]=='I0']; rest=[c for c in cons if c[1]!='I0']
    return lp0.solve(m,stars,rest,Lip,extra=[I0row(m,a,b) for (a,b),_ in I0],**kw)
def sepI0(m,x,n=300):
    g,c,cs=m.fun(x); t=x[m.it]; xs=np.linspace(0,B,n)
    v=x[:m.N+1]; gp=lambda tt: np.interp(tt,m.nodes,v)
    A,Bm=np.meshgrid(xs,xs,indexing='ij'); msk=Bm>A+1e-9
    with np.errstate(all='ignore'):
        val=(g(Bm)-g(A))/(Bm-A)-gp(A)-x[m.ic]/(m.p/m.Nc)+t
    val=np.where(msk,val,-1e9); i=np.unravel_index(np.argmax(val),val.shape)
    return val[i], (A[i],Bm[i])
def run2(m,stars,iters=60,verbose=False,Lip=60):
    cons=init_cons(m)+[((a,b),'I0') for a in np.linspace(0,B,12) for b in np.linspace(0,B,12) if b>a]
    x=None
    for it in range(iters):
        x=solve2(m,stars,cons,Lip)
        if x is None: return None
        found,worst=separate(m,x,1e-7)
        vI0,pt=sepI0(m,x); worst['I0']=vI0
        if vI0>1e-7: found.append((pt,'I0'))
        if verbose: print(it,'t=%.6g'%x[m.it],{k:'%.2e'%v for k,v in worst.items()},flush=True)
        if not found: break
        cons+=found
    return x
if __name__=='__main__':
    N,Nc=int(sys.argv[1]),int(sys.argv[2]); p,ts=map(float,sys.argv[3:5]); trials=int(sys.argv[5])
    m=M(N,Nc,p,ts,0.0)
    rng=np.random.default_rng(int(sys.argv[6]))
    for tr in range(trials):
        n=rng.integers(3,6)
        xs=list(np.sort(rng.uniform(0,B*0.97,n))); xs[0]=0.0
        Ss=[ts]+list(np.sort(rng.uniform(0.002,p,n-2))[::-1])
        x=run2(m,[(xs,Ss)],iters=40)
        print('TRIAL',np.round(xs,3),np.round(Ss,4),'t',None if x is None else x[m.it],flush=True)
