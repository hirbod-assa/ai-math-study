import numpy as np
from scipy.optimize import linprog
B=1.15
N=92; nodes=np.linspace(0,B,N+1)
def basis_int(t):
    # returns row r with g(t) = r . v  (g(0)=0, g' PL with node values v)
    r=np.zeros(N+1); h=B/N
    k=min(int(t/h),N-1); dt=t-nodes[k]
    r[:k]+=h/2; r[1:k+1]+=h/2
    # partial on [nodes[k], t]: integral of v_k*(1-u)+v_{k+1}*u, u=(tau-nodes[k])/h
    r[k]+=dt-dt*dt/(2*h); r[k+1]+=dt*dt/(2*h)
    return r
def Krow(x,y,s):
    m=x+s*(y-x); L=y-x
    return (basis_int(y)-basis_int(m))/L - (1-s)/s*(basis_int(m)-basis_int(x))/L
def run(p0,p,star,Lip=60.,cut_iters=30):
    x_s,y_s,s_s=star
    cons=[]
    grid_x=np.linspace(0,B,60)
    for x in grid_x:
        for y in grid_x:
            if y>x+1e-6: cons.append(Krow(x,y,p0))
        if x<B-1e-6:
            for s in np.linspace(p0,p,6): cons.append(Krow(x,B,s))
    for it in range(cut_iters):
        A=np.array(cons); nv=N+2
        Aub=np.hstack([A,-np.ones((len(A),1))]); bub=np.zeros(len(A))
        # Lipschitz of g': |v_{i+1}-v_i|<=Lip*h
        h=B/N; D=np.zeros((N,nv))
        for i in range(N): D[i,i]=-1; D[i,i+1]=1
        Aub=np.vstack([Aub,D,-D]); bub=np.concatenate([bub,np.full(2*N,Lip*h)])
        c=np.zeros(nv); c[:N+1]=-Krow(x_s,y_s,s_s); c[N+1]=1
        bounds=[(-5,5)]*(N+1)+[(None,None)]
        r=linprog(c,A_ub=Aub,b_ub=bub,bounds=bounds,method='highs')
        v=r.x[:N+1]; g0=r.x[N+1]; obj=-r.fun
        # find violations
        worst=[]
        xs=np.linspace(0,B,400)
        from explore import make_g, K
        g=make_g(nodes,v)
        X,Y=np.meshgrid(xs,xs,indexing='ij'); msk=Y>X+1e-9
        with np.errstate(all='ignore'): k=K(g,X,Y,p0)
        k[~msk]=-np.inf
        i=np.unravel_index(np.argmax(k),k.shape); viol=k[i]-g0
        add=[]
        if viol>1e-7: add.append((xs[i[0]],xs[i[1]],p0))
        vb=-1
        for s in np.linspace(p0,p,40):
            kk=K(g,xs[:-1],np.full(len(xs)-1,B),s); j=np.argmax(kk)
            if kk[j]-g0>1e-7: add.append((xs[j],B,s)); vb=max(vb,kk[j]-g0)
        print(it,'obj',obj,'gamma0',g0,'viol',viol,vb)
        if not add: break
        for a in add: cons.append(Krow(*a))
    return r,v,g0,obj
if __name__=='__main__':
    import sys
    p0,p=0.03,0.2
    best=None
    for s_s in [0.08,0.12,0.2]:
        for xs_ in [0.1,0.3,0.5]:
            for L in [0.1,0.3,0.6]:
                ys=xs_+L
                if ys>=B: continue
                r,v,g0,obj=run(p0,p,(xs_,ys,s_s),cut_iters=8)
                print('STAR',s_s,xs_,ys,'obj',obj)
