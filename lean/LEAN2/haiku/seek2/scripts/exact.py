from fractions import Fraction as F
import itertools
A=(F(4,5),(F(13,20),F(9,5),F(13,20)))
B=(F(3,4),(F(21,20),F(11,20),F(21,20)))
C=(F(9,20),(F(2,5),F(23,20),F(11,10)))
D=(F(7,10),(F(3,4),F(5,4),F(1,2)))
e1=(F(1,2),F(1,4),F(3,4)); e2=(F(1,2),F(3,4),F(1,4))
ag1=[A,B]; ag2=[C,D]
def pv(pc,p): return pc[0]+sum(g*x for g,x in zip(pc[1],p))
IR1=max(pv(pc,e1) for pc in ag1); IR2=max(pv(pc,e2) for pc in ag2)
# constraint: (coef vector over pi (3), strict flag) meaning coef.pi >= 0 (or >0)
def clip(poly, c, eps=False):
    # poly list of points (2D: pi0,pi1 ; pi2=1-pi0-pi1); keep c(pi) >= 0
    def ev(P): return c[0]*P[0]+c[1]*P[1]+c[2]*(1-P[0]-P[1])
    out=[]
    n=len(poly)
    for i in range(n):
        P=poly[i];Q=poly[(i+1)%n]
        a=ev(P);b=ev(Q)
        if a>=0: out.append(P)
        if (a>0 and b<0) or (a<0 and b>0):
            t=a/(a-b); out.append((P[0]+t*(Q[0]-P[0]),P[1]+t*(Q[1]-P[1])))
    # dedupe
    res=[]
    for P in out:
        if not res or res[-1]!=P: res.append(P)
    if len(res)>1 and res[0]==res[-1]: res.pop()
    return res
def feasible(cons):
    poly=[(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]
    for c,s in cons:
        poly=clip(poly,c)
        if not poly: return None
    cx=sum(P[0] for P in poly)/len(poly); cy=sum(P[1] for P in poly)/len(poly)
    for c,s in cons:
        v=c[0]*cx+c[1]*cy+c[2]*(1-cx-cy)
        if s and v<=0: return None
    return poly
def leaf_cons(pat,ia,ib):
    g=ag1[ia][1]; h=ag2[ib][1]; go=ag1[1-ia]; ho=ag2[1-ib]
    cons=[]
    E=lambda k:[F(1) if m==k else F(0) for m in range(3)]
    for k in range(3): cons.append((E(k),True))
    fr=[k for k in range(3) if pat[k]=='f']
    lt1=lambda k: pat[k]!='1'; gt0=lambda k: pat[k]!='0'
    for k in range(3):
        for l in range(3):
            if k==l: continue
            if lt1(k) and gt0(l): # g_l pi_k - g_k pi_l >=0
                c=[F(0)]*3; c[k]+=g[l]; c[l]-=g[k]; cons.append((c,False))
            if gt0(k) and lt1(l):
                c=[F(0)]*3; c[k]+=h[l]; c[l]-=h[k]; cons.append((c,False))
    if len(fr)>=2: return cons,'multi'
    full=[k for k in range(3) if pat[k]=='1']
    # budget: sum_full pi_k + pi_j t = e1.pi ; u = pi_j t = e1.pi - sum_full pi
    u=[e1[m]-(1 if m in full else 0) for m in range(3)]
    if not fr:
        cons.append((u,False)); cons.append(([-x for x in u],False))
        p=[F(1) if m in full else F(0) for m in range(3)]
        q=[1-x for x in p]
        ok = pv(ag1[ia],p)>=pv(go,p) and pv(ag2[ib],q)>=pv(ho,q) and pv(ag1[ia],p)>=IR1 and pv(ag2[ib],q)>=IR2
        if not ok: cons.append(([F(-1),F(-1),F(-1)],False))
        return cons,'01'
    j=fr[0]
    # t-linear constraints: a t + b >= 0 -> a u + b pi_j >= 0
    def tl(a,b,strict):
        c=[a*x for x in u]; c[j]+=b; cons.append((c,strict))
    base=[F(1) if m in full else F(0) for m in range(3)]
    # value of piece pc at p: pv(pc,base)+pc[1][j]*t ; at q: pv(pc,1-base with q_j=1-t) 
    qb=[1-x for x in base]; qb[j]=F(1)  # q = qb - t e_j
    tl(F(1),F(0),True); tl(F(-1),F(1),True)
    # activity
    tl(ag1[ia][1][j]-go[1][j], pv(ag1[ia],base)-pv(go,base), False)
    tl(-(ag2[ib][1][j]-ho[1][j]), pv(ag2[ib],qb)-pv(ho,qb), False)
    # IR
    tl(ag1[ia][1][j], pv(ag1[ia],base)-IR1, False)
    tl(-ag2[ib][1][j], pv(ag2[ib],qb)-IR2, False)
    return cons,'f'
names1='AB';names2='CD'
surv=[]
for ia in range(2):
  for ib in range(2):
    for pat in itertools.product('0f1',repeat=3):
      cons,kind=leaf_cons(pat,ia,ib)
      r=feasible(cons)
      if r is not None:
          print(''.join(pat),names1[ia],names2[ib],kind,[(float(a),float(b)) for a,b in r])
          surv.append((pat,ia,ib))
