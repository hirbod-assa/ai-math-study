from lp0b import *
import lp0
# star constraint F(X*) >= tau W(X*) (fixed tau), maximize family margin t
def solve3(m,star,cons,Lip,tau,cquad=None):
    I0=[c for c in cons if c[1]=='I0']; rest=[c for c in cons if c[1]!='I0']
    rows=[];rhs=[]
    for (a,b),_ in I0:
        R=I0row(m,a,b); R[m.it]=1; rows.append(R); rhs.append(0)
    for xs,Ss in rest:
        R,W=m.Frow(xs,Ss)
        if W<1e-9: continue
        R=R/W; R[m.it]=1; rows.append(R); rhs.append(0)
    R,W=m.Frow(*star); R=-R/W; rows.append(R); rhs.append(-tau)
    N=m.N
    for i in range(N):
        r=np.zeros(m.nv); r[i+1]=1; r[i]=-1; rows.append(r); rhs.append(Lip*m.h); rows.append(-r); rhs.append(Lip*m.h)
    dc=m.p/m.Nc; cn=lambda j: m.ic+j-1
    for j in range(1,m.Nc):
        r=np.zeros(m.nv); r[cn(j+1)]-=1; r[cn(j)]+=2
        if j-1>=1: r[cn(j-1)]-=1
        rows.append(r); rhs.append(-1e-3*dc*dc)
    r=np.zeros(m.nv); r[cn(1)]=-1/dc; rows.append(r); rhs.append(-1e-2)
    c=np.zeros(m.nv); c[m.it]=-1
    bounds=[(-5,5)]*(N+1)+[(None,None)]*(m.Nc)+[(None,None),(None,1)]
    r=linprog(c,A_ub=np.array(rows),b_ub=np.array(rhs),bounds=bounds,method='highs')
    if r.status!=0: return None
    return r.x
def run3(m,star,tau,Lip,iters=80):
    cons=init_cons(m)+[((a,b),'I0') for a in np.linspace(0,B,12) for b in np.linspace(0,B,12) if b>a]
    for it in range(iters):
        x=solve3(m,star,cons,Lip,tau)
        if x is None: return None
        found,worst=separate(m,x,1e-7)
        vI0,pt=sepI0(m,x); worst['I0']=vI0
        if vI0>1e-7: found.append((pt,'I0'))
        if not found: break
        cons+=found
    return x
if __name__=='__main__':
    N=int(sys.argv[1]); Lip=float(sys.argv[2]); p,ts=float(sys.argv[3]),float(sys.argv[4]); tau=float(sys.argv[5])
    m=M(N,8,p,ts,0.0)
    stars=[([0.,0.541,0.837,1.073,1.094],[ts,0.073,0.055,0.0291]),([0.,0.456,0.613,0.841],[ts,0.0547,0.0343])]
    rng=np.random.default_rng(int(sys.argv[6]))
    for tr in range(int(sys.argv[7])):
        if tr<2: st=stars[tr]; st=(st[0],[ts]+[min(v,p*0.95) for v in st[1][1:]])
        else:
            n=rng.integers(3,6); xs=list(np.sort(rng.uniform(0,B*0.97,n))); xs[0]=0.0
            st=(xs,[ts]+list(np.sort(rng.uniform(0.002,p,n-2))[::-1]))
        x=run3(m,st,tau,Lip)
        print('TRIAL',N,Lip,p,ts,np.round(st[0],3),np.round(st[1],4),'t',None if x is None else round(x[m.it],5),flush=True)
