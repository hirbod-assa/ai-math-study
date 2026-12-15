# piecewise-quadratic g utilities (float), g' PL with node values gam at nodes k*h
import numpy as np
class PQ:
    def __init__(s,gam,h):
        s.gam=np.array(gam,float); s.h=h; s.n=len(gam)-1
        s.G=np.concatenate([[0],np.cumsum((s.gam[1:]+s.gam[:-1])/2*h)])
    def g(s,t):
        t=np.asarray(t,float); i=np.clip((t/s.h).astype(int),0,s.n-1); dt=t-i*s.h
        return s.G[i]+s.gam[i]*dt+0.5*(s.gam[i+1]-s.gam[i])/s.h*dt*dt
    def gp(s,t):
        t=np.asarray(t,float); i=np.clip((t/s.h).astype(int),0,s.n-1); dt=t-i*s.h
        return s.gam[i]+(s.gam[i+1]-s.gam[i])/s.h*dt
    def maxlin(s,w,beta,lo,hi):
        # max over [lo,hi] of w*g(y)-beta*y
        pts=[lo,hi]
        i0=int(lo/s.h); i1=min(int(hi/s.h),s.n-1)
        for i in range(i0,i1+1):
            a=i*s.h; b=(i+1)*s.h
            if lo<a<hi: pts.append(a)
            # critical: w*g'(y)=beta  -> g'(y)=beta/w ; g' linear on piece
            if w!=0:
                d=(s.gam[i+1]-s.gam[i])
                if d!=0:
                    u=(beta/w-s.gam[i])/d; y=a+u*s.h
                    if max(lo,a)<y<min(hi,b): pts.append(y)
        pts=np.array(pts); v=w*s.g(pts)-beta*pts
        return v.max()
    def minlin(s,beta,lo,hi):
        return -s.maxlin(-1.0,-beta,lo,hi)
