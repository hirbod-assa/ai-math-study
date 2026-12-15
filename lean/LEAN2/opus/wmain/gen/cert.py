# Exact-rational certificate generator for rdu:wmain (families It, II, IV and hypothesis H0).
# The functions quadMax / maxPW / leaf checks mirror the Lean checker in WCheck.lean exactly.
from fractions import Fraction as Fr
import numpy as np, sys, json, math

B=Fr(23,20); H=Fr(1,20); NP=23
TS=Fr(3,10); P=Fr(1,10); ETA=Fr(1,100)
def load_instance(path='instance.json'):
    d=json.load(open(path))
    return [Fr(s) for s in d['v']], Fr(d['gam']), Fr(d['cs']), Fr(d['delta']), Fr(d['delta0'])
V,GAM,CS,DELTA,DELTA0=None,None,None,None,None
PIECES=[]; GB=None; LIP=None
def setup(v,gam,cs,delta,delta0):
    global V,GAM,CS,DELTA,DELTA0,PIECES,GB,LIP,AI,GP,GP0
    V,GAM,CS,DELTA,DELTA0=v,gam,cs,delta,delta0
    PIECES=[]; G=Fr(0)
    for j in range(NP):
        nu=j*H; sig=(V[j+1]-V[j])*20
        A=sig/2; Bc=V[j]-sig*nu; C=G-V[j]*nu+sig*nu*nu/2
        PIECES.append((A,Bc,C)); G=G+(V[j]+V[j+1])/40
    GB=G
    LIP=max(abs((V[j+1]-V[j])*20) for j in range(NP))
    AI=CS-DELTA*TS; GP=GAM-DELTA; GP0=GAM-DELTA0
def nu(j): return j*H
def qval(a,b,c,y): return (a*y+b)*y+c
def quadMax(a,b,c,l,r):
    if a>=0: return max(qval(a,b,c,l),qval(a,b,c,r))
    ys=-b/(2*a)
    if ys<=l: return qval(a,b,c,l)
    if r<=ys: return qval(a,b,c,r)
    return qval(a,b,c,ys)
NEG=Fr(-1000000)
def maxPW(T,lo,hi):
    acc=NEG
    for j in range(NP):
        if nu(j+1)<lo or hi<nu(j): continue
        a,b,c=T(*PIECES[j])
        acc=max(acc,quadMax(a,b,c,max(lo,nu(j)),min(hi,nu(j+1))))
    return acc
def T1(w,beta): return lambda A,Bc,C:(w*A,w*Bc-beta,w*C)
def TPsi(gp): return lambda A,Bc,C:(A,gp-2*A*B,GB-C-Bc*B-gp*B)
def TH(gp,ye,k): return lambda A,Bc,C:(A,gp-2*A*ye,-C-Bc*ye+k*ye-gp*ye)
# ---------------- leaf checks (exact) ----------------
def Rb(lo,hi):
    R1=LIP/2*(B-lo)-GP
    if lo<B:
        U=maxPW(TPsi(GP),lo,hi)
        if U<=0: return min(R1,U/(B-lo))
    return R1
def It_A(lo0,hi0,lo1,hi1): return LIP/2*TS*(1-TS)*(hi1-lo0)<=AI
def It_P(lo0,hi0,lo1,hi1,k):
    Mlo=(1-TS)*lo0+TS*lo1; Mhi=(1-TS)*hi0+TS*hi1
    return maxPW(T1(1-TS,(1-TS)*k-AI),lo0,hi0)+maxPW(T1(TS,TS*k+AI),lo1,hi1)+maxPW(T1(Fr(-1),-k),Mlo,Mhi)<=0
def II_A(lo0,hi0,slo,shi): return Rb(lo0,hi0)+LIP/2*shi*(B-lo0)<=0
def II_P(lo0,hi0,slo,shi,k):
    K=GB-k*B-GP*B
    E=max(maxPW(T1(1-se,(1-se)*k-GP*se),lo0,hi0)+se*K for se in (slo,shi))
    Mlo=(1-slo)*lo0+slo*B; Mhi=(1-shi)*hi0+shi*B
    return E+maxPW(T1(Fr(-1),-k),Mlo,Mhi)<=0
def IV_A(lo0,hi0,lo1,hi1,qlo,qhi):
    return LIP/2*TS*(1-TS)*(hi1-lo0)<=AI and Rb(lo1,hi1)+LIP*(1-TS)*(hi1-lo0)+LIP/2*qhi*(B-lo1)<=0
def IV_P(lo0,hi0,lo1,hi1,qlo,qhi,k,nuv):
    c0=(1-TS)*k-AI+nuv
    E=max(maxPW(T1(1-TS,c0),lo0,hi0)+maxPW(T1(TS-qe,(TS-qe)*k+AI-GP*qe-nuv),lo1,hi1)+qe*(GB-k*B-GP*B) for qe in (qlo,qhi))
    Mlo=(1-TS)*lo0+(TS-qlo)*lo1+qlo*B; Mhi=(1-TS)*hi0+(TS-qhi)*hi1+qhi*B
    return E+maxPW(T1(Fr(-1),-k),Mlo,Mhi)<=0
def H0_A(lox,hix,loy,hiy): return LIP/2*(hiy-lox)<=GP0
def H0_P(lox,hix,loy,hiy,k):
    My=maxPW(T1(Fr(1),k),loy,hiy)
    E=max(maxPW(TH(GP0,ye,k),lox,hix) for ye in (loy,hiy))
    return My+E<=0
