from fractions import Fraction as Fr
import numpy as np
gam=[-5,-4.97733,-4.95425,-4.93089,-4.90712,-4.88302,-4.85867,-4.83397,-4.80916,-4.78352,-4.75798,-4.73193,-4.70534,-4.67817,-4.65086,-4.62339,-4.57594,-4.57594,-3.82594,-3.07594]+[-2.95921]*41+[-2.63488,-2.43249,-2.43249,-2.43249,-2.43249,-2.11566,-1.36566,-1.36566,-1.36566,-1.36566,-1.65726]+[-2.40334]*8+[-2.67011,-3.42011,-4.17011,-4.92011]+[-5]*9
assert len(gam)==93, len(gam)
gam=[Fr(str(v)) for v in gam]
h=Fr(1,80)
G=[Fr(0)]
for i in range(92): G.append(G[-1]+(gam[i]+gam[i+1])/2*h)
def g(t):
    t=Fr(t); i=min(int(t/h),91); dt=t-i*h; sl=(gam[i+1]-gam[i])/h
    return G[i]+gam[i]*dt+sl*dt*dt/2
p0=Fr(109,10000); p=Fr(3,50); ts=Fr(2909,10000)
chi=[0.0197876,0.0235028,0.0272201,0.0309394,0.0346608,0.0383842,0.0421097,0.0458372,0.0495668,0.0532984,0.0570321,0.0607678,0.0645055,0.0682453,0.0719871,0.075731,0.0794769,0.0832249,0.0869749,0.090727,0.0944811,0.0982373,0.1019955,0.1057557,0.115]
chi=[Fr(str(v)) for v in chi]; ds=Fr(491,240000)
def c(s):
    s=Fr(s)
    if s==ts: return Fr(3720053,10000000)
    j=min(int((s-p0)/ds),23); u=(s-p0-j*ds)/ds
    return chi[j]*(1-u)+chi[j+1]*u+Fr(1,1000)*(s-p0)**2+Fr(3,1000)*s
def F(xs,Ss):
    # Ss: levels S_1..S_{n-1}
    Eg=g(xs[0])+sum(Ss[i-1]*(g(xs[i])-g(xs[i-1])) for i in range(1,len(xs)))
    mu=xs[0]+sum(Ss[i-1]*(xs[i]-xs[i-1]) for i in range(1,len(xs)))
    cost=sum(c(Ss[i-1])*(xs[i]-xs[i-1]) for i in range(1,len(xs)))
    return Eg-g(mu)-cost, mu-xs[0]
xs=[Fr(0),Fr(367,500),Fr(8,9),Fr(1)]
Ss=[ts,Fr(481,10000),p0]
f,w=F(xs,Ss); print(float(f),f, float(w))
