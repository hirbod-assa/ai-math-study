import itertools, sys
def tmin(X,Y):
    mx,my=min(X),min(Y); return all(X[s]==mx or Y[s]==my for s in range(len(X)))
def tmax(X,Y):
    mx,my=max(X),max(Y); return all(X[s]==mx or Y[s]==my for s in range(len(X)))
def mmr(f,g):
    n=len(f)
    a=all(f[s]==max(f) or g[s]==min(g) for s in range(n))
    b=all(g[s]==max(g) or f[s]==min(f) for s in range(n))
    return a or b
def peel(N, cls, free):
    m=2*N+1
    pts=list(itertools.product(range(-N,N+1),repeat=3))
    ptset=set(pts)
    pairs=[(x,y) for x in pts for y in pts if cls(x,y) and tuple(a+b for a,b in zip(x,y)) in ptset]
    known=set(free); steps=[]
    zero=(0,0,0)
    if zero not in known:
        known.add(zero); steps.append((zero,zero,zero))
    changed=True
    while changed:
        changed=False
        for x,y in pairs:
            z=tuple(a+b for a,b in zip(x,y))
            coef={}
            for p,c in ((z,1),(x,-1),(y,-1)): coef[p]=coef.get(p,0)+c
            unk=[p for p,c in coef.items() if c!=0 and p not in known]
            if len(unk)==1:
                p=unk[0]; known.add(p); steps.append((x,y,p)); changed=True
    return len(pts), len(known), steps
if __name__=='__main__':
    e=[(1,0,0),(0,1,0),(0,0,1)]
    ind=[tuple(1 if s in A else 0 for s in range(3)) for r in range(1,4) for A in itertools.combinations(range(3),r)]
    for N in [2,3,4]:
        for name,cls,free in [('tmin',tmin,e),('tmax',tmax,e),('mmr',mmr,ind)]:
            n,k,st=peel(N,cls,free); print(N,name,n,k,len(st))
