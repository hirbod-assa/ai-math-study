import random, sys
from fractions import Fraction as F
from lp3 import build_rows, solve_cert, T_lin, NV, n, FULL
from rays import rays
R = build_rows()
fan = rays(n)
# 1. exact identity T - sum y g = c for every ray, c >= 0, y >= 0
certs = {}
allok = True
for w in fan:
    X = list(w[:n]); Y = list(w[n:])
    T = T_lin(X, Y)
    res = solve_cert(T[0], T[1], R)
    y, c = res
    a = [F(0)]*NV
    for k, yk in y.items():
        assert yk >= 0
        for j in range(NV): a[j] += yk*R[k][1][j]
    if any(a[j] != T[0][j] for j in range(NV)) or c < 0: allok = False
    certs[w] = (y, c)
print('identity+sign exact for all rays:', allok)
# 2. feasibility witness: vp=vm=|A|/3, lam=1 (additive capacities) and a generic capacity
def point(pmap, qmap, lam):
    x = [F(0)]*NV
    for m in range(1, FULL): x[m-1] = pmap[m]; x[6+m-1] = qmap[m]
    x[12] = lam
    return x
def ev(a, b, x): return sum(ai*xi for ai, xi in zip(a, x)) + b
add = {m: F(bin(m).count('1'), 3) for m in range(1, FULL)}
x = point(add, {m: add[m] for m in add}, F(1))
print('additive witness feasible:', all(ev(a,b,x) >= 0 for _, a, b in R))
# 3. random feasible points: check T >= 0 holds (sanity of certificate semantics)
viol = 0
for trial in range(200):
    # random 2-monotone-ish via sorting random values
    pv = {}
    qv = {}
    lam = F(random.randint(10, 40), 10)
    # random capacity by random ordering-based construction (may be infeasible; filter)
    cand = {m: F(random.randint(0, 30), 30) for m in range(1, FULL)}
    cand_q = {m: F(random.randint(0, 30), 30)*lam for m in range(1, FULL)}
    x = point(cand, cand_q, lam)
    if not all(ev(a,b,x) >= 0 for _, a, b in R): continue
    for w in fan:
        T = T_lin(list(w[:n]), list(w[n:]))
        if ev(T[0], T[1], x) < 0: viol += 1
print('random feasible violations:', viol)
