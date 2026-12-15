import random
from fractions import Fraction as F
from lp3 import build_rows, solve_cert, T_lin, NV, n, FULL, PT_lin
from rays import rays
fan = rays(n)
R = build_rows()
# independent Choquet: integrate W(upper Z t) over t>0 numerically-exact by midpoints of breakpoints
def choq_direct(Wd, Z):
    pts = sorted(set([F(0)] + [z for z in Z if z > 0]))
    tot = F(0)
    for a, b in zip(pts, pts[1:]):
        t = (a + b) / 2
        up = frozenset(s for s in range(n) if Z[s] > t)
        tot += (b - a) * Wd(up)
    return tot
random.seed(1)
bad = 0
for trial in range(30):
    pv = {m: F(random.randint(-9, 9), 7) for m in range(1, FULL)}
    qv = {m: F(random.randint(-9, 9), 5) for m in range(1, FULL)}
    lam = F(random.randint(1, 9), 4)
    def pW(S):
        m = sum(1 << s for s in S)
        return F(1) if m == FULL else (F(0) if m == 0 else pv[m])
    def qW(S):
        m = sum(1 << s for s in S)
        return lam if m == FULL else (F(0) if m == 0 else qv[m])
    x = [F(0)]*NV
    for m in range(1, FULL): x[m-1] = pv[m]; x[6+m-1] = qv[m]
    x[12] = lam
    def PTdirect(X):
        Xp = [max(v, F(0)) for v in X]; Xm = [max(-v, F(0)) for v in X]
        return choq_direct(pW, Xp) - choq_direct(qW, Xm)
    for w in fan:
        X = list(w[:n]); Y = list(w[n:])
        XY = [X[i]+Y[i] for i in range(n)]
        direct = PTdirect(XY) - PTdirect(X) - PTdirect(Y)
        L = T_lin(X, Y)
        lin = sum(a*b for a, b in zip(L[0], x)) + L[1]
        if direct != lin: bad += 1
print('T_lin vs direct Choquet mismatches:', bad)
# sanity: drop each family and count rays left uncertified
fams = ['i-a','i-b','ii-a','ii-b','iii-a','iii-b']
for f in fams:
    R2 = [r for r in R if r[0][0] != f]
    fails = sum(1 for w in fan if solve_cert(T_lin(list(w[:n]),list(w[n:]))[0], T_lin(list(w[:n]),list(w[n:]))[1], R2) is None)
    print('drop', f, '-> uncertified rays:', fails, flush=True)
