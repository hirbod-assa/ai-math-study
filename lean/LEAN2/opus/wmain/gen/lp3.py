import numpy as np, sys
import lp2
from lp2 import *
from scipy.optimize import linprog
def Frow(xs,Ss):
    # lottery values xs[0]<..<xs[n-1], levels Ss[i] for i>=1 (S_1=1); returns (row for Eg - g(mu), W)
    xs=np.array(xs); n=len(xs)
    S=[1.0]+list(Ss)+[0.0]
    p=[S[i]-S[i+1] for i in range(n)]
    mu=sum(p[i]*xs[i] for i in range(n))
    row=sum(p[i]*lp2.bint(xs[i]) for i in range(n))-lp2.bint(mu)
    W=sum(S[i]*(xs[i]-xs[i-1]) for i in range(1,n))
    return row/W
def run3(p0,p,star_x,star_S,Lip,N=46,iters=200,vmax=5):
    setup(N); NN=lp2.NN; h=lp2.h
    cons=[Krow(x,y,p0) for x in np.linspace(0,B,40) for y in np.linspace(0,B,40) if y>x+1e-6]
    cons+=[Krow(x,B,s) for x in np.linspace(0,B,40)[:-1] for s in np.linspace(p0,p,8)]
    nv=NN+2
    D=np.zeros((NN,nv))
    for i in range(NN): D[i,i]=-1; D[i,i+1]=1
    obj_row=Frow(star_x,star_S)
    for it in range(iters):
        A=np.array(cons)
        Aub=np.vstack([np.hstack([A,-np.ones((len(A),1))]),D,-D]); bub=np.concatenate([np.zeros(len(A)),np.full(2*NN,Lip*h)])
        c=np.zeros(nv); c[:NN+1]=-obj_row; c[NN+1]=1
        r=linprog(c,A_ub=Aub,b_ub=bub,bounds=[(-vmax,vmax)]*(NN+1)+[(None,None)],method='highs')
        v=r.x[:NN+1]; g0=r.x[NN+1]
        cuts,best=sep(v,g0,p0,p)
        if not cuts: break
        cons+= [Krow(*cc) for cc in cuts]
    return v,g0,-r.fun
if __name__=='__main__':
    p0,p,Lip=0.03,0.2,20
    rng=np.random.default_rng(int(sys.argv[1]))
    for trial in range(int(sys.argv[2])):
        n=int(sys.argv[3])
        xs=np.sort(rng.uniform(0,B*0.95,n))
        Ss=np.sort(rng.uniform(p0,p,n-1))[::-1]
        v,g0,obj=run3(p0,p,xs,Ss,Lip)
        print('TRIAL',n,np.round(xs,3),np.round(Ss,3),'obj',obj,'g0',g0,flush=True)
