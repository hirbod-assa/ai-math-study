import numpy as np
B=1.15
def make_g(nodes, vals):
    nodes=np.array(nodes,float); vals=np.array(vals,float)
    # cumulative integral at nodes
    G=np.concatenate([[0],np.cumsum((vals[1:]+vals[:-1])/2*np.diff(nodes))])
    def g(t):
        t=np.asarray(t,float)
        i=np.clip(np.searchsorted(nodes,t,side='right')-1,0,len(nodes)-2)
        dt=t-nodes[i]; sl=(vals[i+1]-vals[i])/(nodes[i+1]-nodes[i])
        return G[i]+vals[i]*dt+0.5*sl*dt*dt
    return g
def K(g,x,y,s):
    m=x+s*(y-x)
    sR=(g(y)-g(m))/(y-m); sL=(g(m)-g(x))/(m-x)
    return (1-s)*(sR-sL)
def study(nodes,vals,p0,p,N=600):
    g=make_g(nodes,vals)
    xs=np.linspace(0,B,N)
    X,Y=np.meshgrid(xs,xs,indexing='ij')
    mask=Y>X+1e-9
    res={}
    def supK(s,yB=False):
        if yB:
            x=xs[:-1]; return np.max(K(g,x,np.full_like(x,B),s))
        with np.errstate(all='ignore'):
            k=K(g,X,Y,s)
        k[~mask]=-np.inf
        k[:, -1]=-np.inf  # exclude y=B
        i=np.unravel_index(np.argmax(k),k.shape)
        return k[i], xs[i[0]], xs[i[1]]
    A0=supK(p0); 
    print('A0 (p0, all y<B)',A0, ' yB at p0', supK(p0,True))
    Bmax=max(supK(s,True) for s in np.linspace(p0,p,30))
    print('sup over yB', Bmax)
    for s in np.linspace(p0,p,8):
        print('s=%.4f supK=%s'%(s,supK(s)))
if __name__=='__main__':
    import sys
    # convex then concave g'
    m0=0.6
    study([0,m0,B],[-3,0,-8],0.03,0.2)
