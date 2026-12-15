# Branch-and-bound tree generator; uses float mirror for kappa search, exact cert.py for checks.
import cert
from cert import Fr
import numpy as np, sys, json, time
class FM:  # float mirror
    pass
def mkfloat():
    f=FM()
    f.P=[tuple(float(t) for t in pc) for pc in cert.PIECES]
    f.B=float(cert.B); f.TS=float(cert.TS); f.GB=float(cert.GB); f.AI=float(cert.AI); f.GP=float(cert.GP); f.GP0=float(cert.GP0)
    return f
F=None
def fquadMax(a,b,c,l,r):
    q=lambda y:(a*y+b)*y+c
    if a>=0: return max(q(l),q(r))
    ys=-b/(2*a)
    if ys<=l: return q(l)
    if r<=ys: return q(r)
    return q(ys)
def fmaxPW(T,lo,hi):
    acc=-1e6
    j0=max(0,int(lo*20)-1); j1=min(22,int(hi*20)+1)
    for j in range(j0,j1+1):
        if (j+1)/20<lo or hi<j/20: continue
        a,b,c=T(*F.P[j]); acc=max(acc,fquadMax(a,b,c,max(lo,j/20),min(hi,(j+1)/20)))
    return acc
fT1=lambda w,beta:(lambda A,Bc,C:(w*A,w*Bc-beta,w*C))
def fTH(gp,ye,k): return lambda A,Bc,C:(A,gp-2*A*ye,-C-Bc*ye+k*ye-gp*ye)
def fIt(b,k):
    lo0,hi0,lo1,hi1=b; TS=F.TS
    return fmaxPW(fT1(1-TS,(1-TS)*k-F.AI),lo0,hi0)+fmaxPW(fT1(TS,TS*k+F.AI),lo1,hi1)+fmaxPW(fT1(-1,-k),(1-TS)*lo0+TS*lo1,(1-TS)*hi0+TS*hi1)
def fII(b,k):
    lo0,hi0,slo,shi=b; Bv=F.B; K=F.GB-k*Bv-F.GP*Bv
    E=max(fmaxPW(fT1(1-se,(1-se)*k-F.GP*se),lo0,hi0)+se*K for se in (slo,shi))
    return E+fmaxPW(fT1(-1,-k),(1-slo)*lo0+slo*Bv,(1-shi)*hi0+shi*Bv)
def fIV(b,k,nu):
    lo0,hi0,lo1,hi1,qlo,qhi=b; TS=F.TS; Bv=F.B
    c0=(1-TS)*k-F.AI+nu
    E=max(fmaxPW(fT1(1-TS,c0),lo0,hi0)+fmaxPW(fT1(TS-qe,(TS-qe)*k+F.AI-F.GP*qe-nu),lo1,hi1)+qe*(F.GB-k*Bv-F.GP*Bv) for qe in (qlo,qhi))
    return E+fmaxPW(fT1(-1,-k),(1-TS)*lo0+(TS-qlo)*lo1+qlo*Bv,(1-TS)*hi0+(TS-qhi)*hi1+qhi*Bv)
def fH0(b,k):
    lox,hix,loy,hiy=b
    My=fmaxPW(fT1(1,k),loy,hiy)
    return My+max(fmaxPW(fTH(F.GP0,ye,k),lox,hix) for ye in (loy,hiy))
def gp_at(t):
    j=min(int(t*20),22); A,Bc,C=F.P[j]; return 2*A*t+Bc
def golden(f,k0,w=3.0,it=40):
    l,r=k0-w,k0+w
    for _ in range(it):
        m1=l+(r-l)*0.382; m2=l+(r-l)*0.618
        if f(m1)<f(m2): r=m2
        else: l=m1
    k=(l+r)/2
    return (f(k),k) if f(k)<f(k0) else (f(k0),k0)
DEN=1000
def kround(k): return [round(k*DEN), math.floor(k*DEN), math.ceil(k*DEN)]
import math
# generic recursive builder; fam has: D(box)->bool, A(box)->bool, P_search(box)->list of exact param tuples to try, P_exact(box,params)->bool, split dims scaling
def build(fam,box,depth,toks,stats,maxdepth=50):
    if fam.D(box): toks.append(0); stats['D']+=1; return True
    if fam.A(box): toks.append(1); stats['A']+=1; return True
    if depth<maxdepth:
        for params in fam.Pcand(box):
            if fam.Pex(box,params):
                toks.append(2); toks.extend(params); stats['P']+=1; return True
    if depth>=maxdepth: stats['X']+=1; return False
    d=fam.splitdim(box)
    toks.append(-1-d)
    lo,hi=box[2*d],box[2*d+1]; m=(lo+hi)/2
    b1=list(box); b1[2*d+1]=m; b2=list(box); b2[2*d]=m
    ok1=build(fam,b1,depth+1,toks,stats,maxdepth)
    ok2=build(fam,b2,depth+1,toks,stats,maxdepth)
    return ok1 and ok2
class FamIt:
    name='It'
    def D(s,b): return b[0]>b[3]
    def A(s,b): return cert.It_A(*b)
    def Pcand(s,b):
        fb=[float(t) for t in b]
        mu=(1-F.TS)*(fb[0]+fb[1])/2+F.TS*(fb[2]+fb[3])/2
        v,k=golden(lambda k:fIt(fb,k),gp_at(mu))
        if v>0: return []
        return [[kk] for kk in dict.fromkeys(kround(k))]
    def Pex(s,b,pr): return cert.It_P(*b,Fr(pr[0],DEN))
    def splitdim(s,b): return 0 if b[1]-b[0]>=b[3]-b[2] else 1
class FamII:
    name='II'
    def D(s,b): return False
    def A(s,b): return cert.II_A(*b)
    def Pcand(s,b):
        fb=[float(t) for t in b]; sc=(fb[2]+fb[3])/2
        mu=(1-sc)*(fb[0]+fb[1])/2+sc*F.B
        v,k=golden(lambda k:fII(fb,k),gp_at(mu))
        if v>0: return []
        return [[kk] for kk in dict.fromkeys(kround(k))]
    def Pex(s,b,pr): return cert.II_P(*b,Fr(pr[0],DEN))
    def splitdim(s,b): return 0 if (b[1]-b[0])/cert.B>=(b[3]-b[2])/cert.P else 1
class FamIV:
    name='IV'
    def D(s,b): return b[0]>b[3]
    def A(s,b): return cert.IV_A(*b)
    def Pcand(s,b):
        fb=[float(t) for t in b]; c=[(fb[2*i]+fb[2*i+1])/2 for i in range(3)]
        mu=(1-F.TS)*c[0]+(F.TS-c[2])*c[1]+c[2]*F.B
        k0=gp_at(mu)
        nus=[0.0] if fb[2]>=fb[1] else [0.0,F.AI/2,F.AI]
        best=None
        for nu in nus:
            v,k=golden(lambda k:fIV(fb,k,nu),k0)
            if best is None or v<best[0]: best=(v,k,nu)
            if v<=0: break
        v,k,nu=best
        if v>0:
            # optimize nu too (coordinate descent)
            for _ in range(3):
                l,r=0.0,2*F.AI
                for __ in range(30):
                    m1=l+(r-l)*0.382; m2=l+(r-l)*0.618
                    if fIV(fb,k,m1)<fIV(fb,k,m2): r=m2
                    else: l=m1
                nu=(l+r)/2; v,k=golden(lambda kk:fIV(fb,kk,nu),k)
                if v<=0: break
        if v>0: return []
        nr=round(nu*DEN)
        return [[kk,nr] for kk in dict.fromkeys(kround(k))]
    def Pex(s,b,pr): return cert.IV_P(*b,Fr(pr[0],DEN),Fr(pr[1],DEN))
    def splitdim(s,b):
        r=[(b[1]-b[0])/cert.B,(b[3]-b[2])/cert.B,(b[5]-b[4])/cert.P]
        return int(np.argmax([float(t) for t in r]))
class FamH0:
    name='H0'
    def D(s,b): return b[0]>b[3]
    def A(s,b): return cert.H0_A(*b)
    def Pcand(s,b):
        fb=[float(t) for t in b]
        k0=gp_at((fb[2]+fb[3])/2)
        v,k=golden(lambda k:fH0(fb,k),k0)
        if v>0: return []
        return [[kk] for kk in dict.fromkeys(kround(k))]
    def Pex(s,b,pr): return cert.H0_P(*b,Fr(pr[0],DEN))
    def splitdim(s,b): return 0 if b[1]-b[0]>=b[3]-b[2] else 1
def run_family(fam,root,maxdepth=50):
    toks=[]; stats={'D':0,'A':0,'P':0,'X':0}
    t0=time.time(); ok=build(fam,root,0,toks,stats,maxdepth)
    print(fam.name,ok,stats,'tokens',len(toks),'%.1fs'%(time.time()-t0),flush=True)
    return ok,toks,stats
if __name__=='__main__':
    v,gam,cs,delta,delta0=cert.load_instance(sys.argv[1])
    cert.setup(v,gam,cs,delta,delta0); F=mkfloat()
    print('LIP',cert.LIP,'AI',float(cert.AI),'GB',float(cert.GB))
    out={}
    fams=sys.argv[2].split(',') if len(sys.argv)>2 else ['It','II','IV','H0']
    Z=Fr(0)
    roots={'It':(FamIt(),[Z,cert.B,Z,cert.B]),'II':(FamII(),[Z,cert.B,Z,cert.P]),
           'IV':(FamIV(),[Z,cert.B,Z,cert.B,Z,cert.P]),'H0':(FamH0(),[Z,cert.B,Z,cert.B])}
    for nm in fams:
        fam,root=roots[nm]
        ok,toks,st=run_family(fam,root)
        out[nm]={'ok':ok,'toks':toks,'stats':st}
    json.dump(out,open(sys.argv[1].replace('.json','_cert.json'),'w'))
