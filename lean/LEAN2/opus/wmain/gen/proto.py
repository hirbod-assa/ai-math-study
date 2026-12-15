import numpy as np, sys, time
B=1.15; h=0.05; N=23
x=np.load('xF_23_60_0.1_0.3.npy'); v=x[:24]; gam=x[24]; cs=x[25]; eta=0.01; ts=0.3; p=0.1
G=np.concatenate([[0],np.cumsum((v[1:]+v[:-1])/2*h)])
L=np.max(np.abs(np.diff(v)))/h
def g(t):
    t=np.asarray(t,float); i=np.clip((t/h).astype(int),0,N-1); dt=t-i*h
    return G[i]+v[i]*dt+0.5*(v[i+1]-v[i])/h*dt*dt
def gp(t): return np.interp(t,np.linspace(0,B,N+1),v)
def maxlin(w,beta,lo,hi):
    # max over [lo,hi] of w*g(y)-beta*y, w>0
    i0=int(lo/h); i1=min(int(hi/h),N-1)
    pts=[lo,hi]
    for i in range(i0,i1+1):
        a=i*h
        if lo<a<hi: pts.append(a)
        d=v[i+1]-v[i]
        if d!=0:
            y=a+(beta/w-v[i])/d*h
            if max(lo,a)<y<min(hi,a+h): pts.append(y)
    pts=np.array(pts); return np.max(w*g(pts)-beta*pts)
def minlin(beta,lo,hi): return -maxlin(-1.0,-beta,lo,hi)
delta=float(sys.argv[1]) if len(sys.argv)>1 else 0.01
# family It: F+dW = (1-ts)g(x0)+ts g(x1)-g(mu) -(cs-d ts)(x1-x0)
a=cs-delta*ts
dA=2*a/(L*ts*(1-ts))
print('L',L,'dA',dA)
def boundIt(lo,hi,k):
    Mlo=(1-ts)*lo[0]+ts*lo[1]; Mhi=(1-ts)*hi[0]+ts*hi[1]
    return maxlin(1-ts,(1-ts)*k-a,lo[0],hi[0])+maxlin(ts,ts*k+a,lo[1],hi[1])-minlin(k,Mlo,Mhi)
def best(lo,hi,f):
    mu=0.5*((1-ts)*(lo[0]+hi[0])+ts*(lo[1]+hi[1]))
    k0=gp(mu); b0=f(lo,hi,k0)
    if b0<=0: return b0
    l,r=k0-3,k0+3
    for _ in range(30):
        m1=l+(r-l)*0.382; m2=l+(r-l)*0.618
        if f(lo,hi,m1)<f(lo,hi,m2): r=m2
        else: l=m1
    return min(b0,f(lo,hi,(l+r)/2))
st={'P':0,'A':0,'D':0,'X':0}
def rec(lo,hi,d):
    if lo[0]>hi[1]: st['D']+=1; return
    if hi[1]-lo[0]<=dA: st['A']+=1; return
    if d>40: st['X']+=1; return
    if best(lo,hi,boundIt)<=0: st['P']+=1; return
    j=np.argmax(hi-lo); m=(lo[j]+hi[j])/2
    h1=hi.copy(); h1[j]=m; l2=lo.copy(); l2[j]=m
    rec(lo,h1,d+1); rec(l2,hi,d+1)
t0=time.time()
rec(np.array([0.,0.]),np.array([B,B]),0)
print('It',st,time.time()-t0)

# ---------- family II ----------
def maxquad1(fun_pts):
    pass
def Psi_max(lo,hi,dl):
    # max over x0 in [lo,hi] of Psi(x0)=g(B)-g(x0)-(g'(x0)+gam-dl)(B-x0); quadratic per piece -> sample endpoints, nodes, crit
    pts=[lo,hi]
    i0=int(lo/h); i1=min(int(hi/h),N-1)
    for i in range(i0,i1+1):
        a_=i*h
        if lo<a_<hi: pts.append(a_)
        # Psi'(x)= -g'(x) - g''(x)(B-x) + g'(x)+gam-dl = -g''(B-x)+gam-dl ; g''=sl const on piece
        sl=(v[i+1]-v[i])/h
        if sl!=0:
            y=B-(gam-dl)/sl
            if max(lo,a_)<y<min(hi,a_+h): pts.append(y)
    pts=np.array(pts)
    return np.max(g(B)-g(pts)-(gp(pts)+gam-dl)*(B-pts))
def boundII(lo,hi,k):
    # lo=(x0lo,slo) hi=(x0hi,shi)
    a_,b_=lo[0],hi[0]; sl_,sh_=lo[1],hi[1]
    Mlo=(1-sh_)*a_+sh_*B if True else 0
    mus=[(1-s)*xx+s*B for s in (sl_,sh_) for xx in (a_,b_)]
    al=minlin(k,min(mus),max(mus))
    C1=g(B)-k*B-(gam-delta)*B
    vals=[maxlin(1-s,(1-s)*k-(gam-delta)*s,a_,b_)+s*C1 for s in (sl_,sh_)]
    return max(vals)-al-eta*sl_**2*(B-b_)
def bestII(lo,hi):
    mu=0.5*(lo[0]+hi[0])*(1-0.5*(lo[1]+hi[1]))+0.5*(lo[1]+hi[1])*B
    k0=gp(mu); b0=boundII(lo,hi,k0)
    if b0<=0: return b0
    l,r=k0-3,k0+3
    for _ in range(30):
        m1=l+(r-l)*0.382; m2=l+(r-l)*0.618
        if boundII(lo,hi,m1)<boundII(lo,hi,m2): r=m2
        else: l=m1
    return min(b0,boundII(lo,hi,(l+r)/2))
st2={'P':0,'A':0,'X':0}
def recII(lo,hi,d):
    if hi[0]>=B-1e-12 and False: pass
    # A: small s
    if L/2*(B-lo[0])<=gam-delta: st2['A']+=1; return
    U=Psi_max(lo[0],hi[0],delta)
    if U<=0 and U/(B-lo[0])+L/2*hi[1]*(B-lo[0])<=0: st2['A']+=1; return
    if d>40: st2['X']+=1; return
    if bestII(lo,hi)<=0: st2['P']+=1; return
    # split: x0 range scaled vs s range
    j=0 if (hi[0]-lo[0])/B>(hi[1]-lo[1])/p else 1
    m=(lo[j]+hi[j])/2
    h1=hi.copy(); h1[j]=m; l2=lo.copy(); l2[j]=m
    recII(lo,h1,d+1); recII(l2,hi,d+1)
t0=time.time()
recII(np.array([0.,0.]),np.array([B,p]),0)
print('II',st2,time.time()-t0)
# II at ts: 1D in x0 with fixed level ts
st2t={'P':0,'X':0,'A':0}
def recIIt(lo,hi,d):
    if B-lo<=dA: st2t['A']+=1; return
    s=ts
    def bb(k):
        al=minlin(k,(1-s)*lo+s*B,(1-s)*hi+s*B)
        return maxlin(1-s,(1-s)*k-(cs-delta*ts),lo,hi)+s*(g(B)-k*B)-(cs-delta*ts)*B-al
    k0=gp((1-s)*(lo+hi)/2+s*B); b=min(bb(k0),bb(k0-0.5),bb(k0+0.5))
    if b<=0: st2t['P']+=1; return
    if d>40: st2t['X']+=1; return
    m=(lo+hi)/2; recIIt(lo,m,d+1); recIIt(m,hi,d+1)
recIIt(0.,B,0); print('IIt',st2t)

# ---------- family IV: (x0,x1,q), x2=B, levels (ts,q) ----------
aI=cs-delta*ts
def boundIV(lo,hi,k,nu):
    a0,b0=lo[0],hi[0]; a1,b1=lo[1],hi[1]; ql,qh=lo[2],hi[2]
    mus=[(1-ts)*x0+(ts-q)*x1+q*B for x0 in (a0,b0) for x1 in (a1,b1) for q in (ql,qh)]
    al=minlin(k,min(mus),max(mus))
    vals=[]
    for q in (ql,qh):
        t0=maxlin(1-ts,(1-ts)*k-aI+nu,a0,b0)
        t1=maxlin(ts-q,(ts-q)*k+aI-(gam-delta)*q-nu,a1,b1)
        vals.append(t0+t1+q*(g(B)-k*B-(gam-delta)*B))
    return max(vals)-al-eta*ql**2*(B-b1)
def bestIV(lo,hi):
    c_=(lo+hi)/2; mu=(1-ts)*c_[0]+(ts-c_[2])*c_[1]+c_[2]*B
    k0=gp(mu); cands=[(k0,0.0)]
    if lo[1]<hi[0]: cands+= [(k0,aI),(k0,aI/2)]
    best_=1e9
    for k,nu in cands:
        b=boundIV(lo,hi,k,nu); best_=min(best_,b)
        if b<=0: return b
    # golden on k with best nu
    for nu in ([0.0] if lo[1]>=hi[0] else [0.0,aI/2,aI]):
        l,r=k0-3,k0+3
        for _ in range(25):
            m1=l+(r-l)*0.382; m2=l+(r-l)*0.618
            if boundIV(lo,hi,m1,nu)<boundIV(lo,hi,m2,nu): r=m2
            else: l=m1
        best_=min(best_,boundIV(lo,hi,(l+r)/2,nu))
        if best_<=0: return best_
    return best_
st4={'P':0,'A':0,'D':0,'X':0}
def recIV(lo,hi,d):
    if lo[0]>hi[1]: st4['D']+=1; return
    # A: whole lottery spread small: hi(B)-lo0 -> uses x2=B: spread=B-x0
    if L*(B-lo[0])<=min(gam,aI/ts)-delta: st4['A']+=1; return
    Dh=hi[1]-lo[0]
    if Dh<=dA:
        U=Psi_max(lo[1],hi[1],delta)
        if U<=0 and (aI-L/2*ts*(1-ts)*Dh)>=0 and U/(B-lo[1])+L*(1-ts)*Dh+L/2*hi[2]*(B-lo[1])<=0:
            st4['A']+=1; return
        if L/2*(B-lo[1])<=gam-delta and (aI-L/2*ts*(1-ts)*Dh)>=0 and L*(1-ts)*Dh*(B-lo[1])/(B-lo[1]+1e-300)*0==0 and False: pass
    if d>45: st4['X']+=1; return
    if bestIV(lo,hi)<=0: st4['P']+=1; return
    sc=np.array([B,B,p]); j=np.argmax((hi-lo)/sc); m=(lo[j]+hi[j])/2
    h1=hi.copy(); h1[j]=m; l2=lo.copy(); l2[j]=m
    recIV(lo,h1,d+1); recIV(l2,hi,d+1)
t0=time.time()
n=4; cuts=np.linspace(0,B,n+1)
for i in range(n):
    for j in range(i,n):
        recIV(np.array([cuts[i],cuts[j],0.]),np.array([cuts[i+1],cuts[j+1],p]),0)
    print(i,st4,time.time()-t0,flush=True)
print('IV',st4,time.time()-t0)
