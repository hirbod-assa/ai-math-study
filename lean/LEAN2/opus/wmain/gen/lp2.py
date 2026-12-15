import numpy as np, sys
from scipy.optimize import linprog, minimize
B=1.15
def setup(N):
    global nodes,h,NN
    NN=N; nodes=np.linspace(0,B,N+1); h=B/N
def bint(t):
    r=np.zeros(NN+1)
    k=min(int(t/h),NN-1); dt=t-nodes[k]
    r[:k]+=h/2; r[1:k+1]+=h/2
    r[k]+=dt-dt*dt/(2*h); r[k+1]+=dt*dt/(2*h)
    return r
def Krow(x,y,s):
    m=x+s*(y-x); L=y-x
    return (bint(y)-bint(m))/L - (1-s)/s*(bint(m)-bint(x))/L
def gfun(v):
    G=np.concatenate([[0],np.cumsum((v[1:]+v[:-1])/2*h)])
    def g(t):
        t=np.asarray(t,float)
        i=np.clip((t/h).astype(int),0,NN-1)
        dt=t-nodes[i]; sl=(v[i+1]-v[i])/h
        return G[i]+v[i]*dt+0.5*sl*dt*dt
    return g
def Kf(g,x,y,s):
    m=x+s*(y-x); L=y-x
    return ((g(y)-g(m)) - (1-s)/s*(g(m)-g(x)))/L
def sep(v,g0,p0,p,eps=1e-8):
    g=gfun(v); cuts=[]
    # family I': s=p0, all x<y; family II': y=B, all x, s
    xs=np.linspace(0,B,800)
    X,Y=np.meshgrid(xs,xs,indexing='ij'); msk=Y>X+1e-12
    with np.errstate(all='ignore'): k=Kf(g,X,Y,p0)
    k[~msk]=-np.inf
    flat=np.argsort(k.ravel())[::-1][:200]
    best=-1
    for f in flat[:40]:
        i,j=np.unravel_index(f,k.shape)
        if k[i,j]-g0<-1e-3: break
        fun=lambda z: -Kf(g,np.clip(z[0],0,B),np.clip(z[1],0,B),p0) if z[1]>z[0]+1e-9 else 0
        r=minimize(fun,[xs[i],xs[j]],method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-12})
        x,y=np.clip(r.x,0,B)
        if y>x and -r.fun-g0>eps: cuts.append((x,y,p0)); best=max(best,-r.fun-g0)
    ss=np.linspace(p0,p,200)
    XS,SS=np.meshgrid(xs[:-1],ss,indexing='ij')
    k=Kf(g,XS,np.full_like(XS,B),SS)
    flat=np.argsort(k.ravel())[::-1][:20]
    for f in flat:
        i,j=np.unravel_index(f,k.shape)
        if k[i,j]-g0>eps: cuts.append((xs[i],B,ss[j])); best=max(best,k[i,j]-g0)
    return cuts,best
def run(p0,p,star,Lip,N=92,iters=200,vmax=5,init=None,verbose=False):
    setup(N)
    x_s,y_s,s_s=star
    cons=[Krow(x,y,p0) for x in np.linspace(0,B,40) for y in np.linspace(0,B,40) if y>x+1e-6]
    cons+=[Krow(x,B,s) for x in np.linspace(0,B,40)[:-1] for s in np.linspace(p0,p,8)]
    nv=NN+2
    D=np.zeros((NN,nv))
    for i in range(NN): D[i,i]=-1; D[i,i+1]=1
    for it in range(iters):
        A=np.array(cons)
        Aub=np.vstack([np.hstack([A,-np.ones((len(A),1))]),D,-D]); bub=np.concatenate([np.zeros(len(A)),np.full(2*NN,Lip*h)])
        c=np.zeros(nv); c[:NN+1]=-Krow(x_s,y_s,s_s); c[NN+1]=1
        r=linprog(c,A_ub=Aub,b_ub=bub,bounds=[(-vmax,vmax)]*(NN+1)+[(None,None)],method='highs')
        v=r.x[:NN+1]; g0=r.x[NN+1]
        cuts,best=sep(v,g0,p0,p)
        if verbose: print(it,-r.fun,g0,best,len(cuts),flush=True)
        if not cuts: break
        cons+= [Krow(*cc) for cc in cuts]
    return v,g0,-r.fun
if __name__=='__main__':
    p0,p=float(sys.argv[1]),float(sys.argv[2]); Lip=float(sys.argv[3])
    star=tuple(map(float,sys.argv[4:7]))
    v,g0,obj=run(p0,p,star,Lip,N=int(sys.argv[7]) if len(sys.argv)>7 else 46,verbose=True)
    print('FINAL',obj,g0); np.save('v_%s.npy'%('_'.join(sys.argv[1:7])),v)
    print(np.round(v,3))
