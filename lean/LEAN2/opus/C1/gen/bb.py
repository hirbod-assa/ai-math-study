#!/usr/bin/env python3
"""Branch and bound for the pointwise lemma of eq:ups:C1 (iii).

Variables (A,B,C): A = P(X=1, Y1>s) in [0,1/5], 0 <= C <= B <= 4/5.
Arguments: x1 = A+B, x2 = 1-A-C, x3 = C, x4 = 4/5-B.
G = 811 (W(x1)+W(x3)) + 793 (W(x2)+W(x4)),  W = 1504 w  (node values below).
Claim: G >= m = 1604*1213 on the polytope, equality only at p1=(1/10,4/5,0), p2=(1/5,0,0).
A node fixes a breakpoint range [lo_i,hi_i] (tenths) for each argument; the LP relaxation
replaces W on that range by its convex minorant.
"""
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
import json, sys

V = [0, 230, 420, 600, 750, 880, 930, 951, 1012, 1213, 1504]
m = 1604 * 1213
COEF = [811, 793, 811, 793]
# argument i as affine form in (A,B,C): const + coeffs
ARG = [(0, (1, 1, 0)), (1, (-1, 0, -1)), (0, (0, 0, 1)), (Fr(4, 5), (0, -1, 0))]
P1 = (Fr(1, 10), Fr(4, 5), Fr(0))
P2 = (Fr(1, 5), Fr(0), Fr(0))
MAXR = [10, 10, 8, 8]


def minorant_lines(lo, hi):
    """lines (i,j) through nodes i<j forming the lower convex hull of nodes lo..hi"""
    pts = list(range(lo, hi + 1))
    hull = []
    for p in pts:
        while len(hull) >= 2:
            a, b = hull[-2], hull[-1]
            # remove b if it is above segment a-p
            # cross: (b-a)*(V[p]-V[a]) - (p-a)*(V[b]-V[a]) ; b above line a-p if V[b] > interp
            if (V[b] - V[a]) * (p - a) >= (V[p] - V[a]) * (b - a):
                hull.pop()
            else:
                break
        hull.append(p)
    return [(hull[k], hull[k + 1]) for k in range(len(hull) - 1)]


def line_coef(i, j):
    """W >= alpha + beta*x with x real (node k at x=k/10): line through (i/10,V[i]),(j/10,V[j])"""
    beta = Fr(V[j] - V[i]) / Fr(j - i, 10)
    alpha = Fr(V[i]) - beta * Fr(i, 10)
    return alpha, beta


def solve(rng, obj_extra=None):
    """LP over (A,B,C,t1..t4). minimise sum c_i t_i (or obj_extra over A,B,C with G-relax<=m)."""
    # variables: A,B,C,t1,t2,t3,t4
    Aub, bub = [], []
    def add(row, rhs):
        Aub.append(row); bub.append(rhs)
    # polytope
    add([-1, 0, 0, 0, 0, 0, 0], 0); add([1, 0, 0, 0, 0, 0, 0], 0.2)
    add([0, 0, -1, 0, 0, 0, 0], 0); add([0, -1, 1, 0, 0, 0, 0], 0); add([0, 1, 0, 0, 0, 0, 0], 0.8)
    for i in range(4):
        c0, cf = ARG[i]
        lo, hi = rng[i]
        # lo/10 <= c0 + cf.x <= hi/10
        add([-float(v) for v in cf] + [0] * 4, float(c0) - lo / 10)
        add([float(v) for v in cf] + [0] * 4, hi / 10 - float(c0))
        for (p, q) in minorant_lines(lo, hi):
            al, be = line_coef(p, q)
            # t_i >= al + be*(c0+cf.x)  ->  be*cf.x - t_i <= -al - be*c0
            row = [float(be * v) for v in cf] + [0] * 4
            row[3 + i] = -1
            add(row, float(-al - be * c0))
    if obj_extra is None:
        c = [0, 0, 0] + COEF
        res = linprog(c, A_ub=Aub, b_ub=bub, bounds=[(None, None)] * 7, method='highs')
        return res
    else:
        Aub2 = Aub + [[0, 0, 0] + COEF]
        bub2 = bub + [m + 1e-6]
        res = linprog(obj_extra + [0] * 4, A_ub=Aub2, b_ub=bub2, bounds=[(None, None)] * 7, method='highs')
        return res


def contains(rng, p):
    for i in range(4):
        c0, cf = ARG[i]
        x = c0 + sum(a * b for a, b in zip(cf, p))
        if not (Fr(rng[i][0], 10) <= x <= Fr(rng[i][1], 10)):
            return False
    return True


leaves = []
stats = {'infeas': 0, 'strict': 0, 'tight': 0}


def rec(rng, depth=0):
    res = solve(rng)
    if res.status == 2:
        leaves.append(('infeas', rng)); stats['infeas'] += 1; return
    val = res.fun
    if val > m + 1e-3:
        leaves.append(('strict', rng, val)); stats['strict'] += 1; return
    # tight? check the LP {relax <= m} pins A,B,C to a single point
    ok = True
    pt = []
    for k in range(3):
        e = [0, 0, 0]; e[k] = 1
        r1 = solve(rng, e); r2 = solve(rng, [-v for v in e])
        if r1.status != 0 or r2.status != 0 or abs(r1.fun + r2.fun) > 1e-9:
            ok = False; break
        pt.append(r1.fun)
    if ok:
        leaves.append(('tight', rng, tuple(pt))); stats['tight'] += 1; return
    # split widest range
    widths = [rng[i][1] - rng[i][0] for i in range(4)]
    i = max(range(4), key=lambda k: widths[k])
    if widths[i] <= 1:
        raise RuntimeError(f"cannot split {rng} val {val}")
    lo, hi = rng[i]
    mid = (lo + hi) // 2
    r1 = list(rng); r1[i] = (lo, mid)
    r2 = list(rng); r2[i] = (mid, hi)
    node = ('split', i, mid)
    rec(tuple(r1), depth + 1)
    rec(tuple(r2), depth + 1)


if __name__ == '__main__':
    root = ((0, 10), (0, 10), (0, 8), (0, 8))
    rec(root)
    print(stats, len(leaves))
