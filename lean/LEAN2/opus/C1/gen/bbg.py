#!/usr/bin/env python3
"""Generic branch and bound for the (iii)-type dent: X in {1,2}, P(X=2)=4/5, piecewise-linear w with
nodes k/N and rational values V[k].  Coordinates A in [0,1/5], 0<=C<=B<=4/5,
G = l1 (w(A+B) + w(C)) + l2 (w(1-A-C) + w(4/5-B)).  The minimum m of G must be attained only at
p1 = (1/10,4/5,0) and p2.  A node restricts each argument to a range of pieces [lo/N, hi/N]."""
from fractions import Fraction as Fr
from scipy.optimize import linprog


class Inst:
    def __init__(self, V, P2):
        self.V = [Fr(v) for v in V]
        self.N = len(V) - 1
        self.P1 = (Fr(1, 10), Fr(4, 5), Fr(0))
        self.P2 = tuple(Fr(x) for x in P2)
        self.ARG = [(Fr(0), (1, 1, 0)), (Fr(1), (-1, 0, -1)), (Fr(0), (0, 0, 1)), (Fr(4, 5), (0, -1, 0))]
        F = lambda p: (self.w(p[0] + p[1]) + self.w(p[2]),
                       self.w(1 - p[0] - p[2]) + self.w(Fr(4, 5) - p[1]))
        f1, f2 = F(self.P1), F(self.P2)
        self.F1, self.F2 = f1, f2
        # weights l1, l2 > 0 with l . f1 = l . f2
        l1 = f2[1] - f1[1]
        l2 = f1[0] - f2[0]
        assert l1 > 0 and l2 > 0, (l1, l2)
        gg = Fr(1)
        self.L = (l1, l2)
        self.COEF = [l1, l2, l1, l2]
        self.m = l1 * f1[0] + l2 * f1[1]
        assert self.m == l1 * f2[0] + l2 * f2[1]
        self.MAXR = [self.N, self.N, self.N * 4 // 5, self.N * 4 // 5]

    def w(self, x):
        x = Fr(x)
        k = min(int(x * self.N), self.N - 1)
        return self.V[k] + (self.V[k + 1] - self.V[k]) * (x * self.N - k)

    def minorant_lines(self, lo, hi):
        V = self.V
        hull = []
        for p in range(lo, hi + 1):
            while len(hull) >= 2:
                a, b = hull[-2], hull[-1]
                if (V[b] - V[a]) * (p - a) >= (V[p] - V[a]) * (b - a):
                    hull.pop()
                else:
                    break
            hull.append(p)
        return [(hull[k], hull[k + 1]) for k in range(len(hull) - 1)]

    def line_coef(self, i, j):
        beta = (self.V[j] - self.V[i]) / Fr(j - i, self.N)
        alpha = self.V[i] - beta * Fr(i, self.N)
        return alpha, beta

    def solve(self, rng, obj_extra=None):
        Aub, bub = [], []
        def add(row, rhs):
            Aub.append(row); bub.append(rhs)
        add([-1, 0, 0, 0, 0, 0, 0], 0); add([1, 0, 0, 0, 0, 0, 0], 0.2)
        add([0, 0, -1, 0, 0, 0, 0], 0); add([0, -1, 1, 0, 0, 0, 0], 0); add([0, 1, 0, 0, 0, 0, 0], 0.8)
        sc = float(self.m)
        for i in range(4):
            c0, cf = self.ARG[i]
            lo, hi = rng[i]
            add([-float(v) for v in cf] + [0] * 4, float(c0) - lo / self.N)
            add([float(v) for v in cf] + [0] * 4, hi / self.N - float(c0))
            for (p, q) in self.minorant_lines(lo, hi):
                al, be = self.line_coef(p, q)
                row = [float(be * v) for v in cf] + [0] * 4
                row[3 + i] = -1
                add(row, float(-al - be * c0))
        coef = [float(c) / sc for c in self.COEF]
        if obj_extra is None:
            return linprog([0, 0, 0] + coef, A_ub=Aub, b_ub=bub, bounds=[(None, None)] * 7,
                           method='highs')
        Aub2 = Aub + [[0, 0, 0] + coef]
        bub2 = bub + [1 + 1e-12]
        return linprog(obj_extra + [0] * 4, A_ub=Aub2, b_ub=bub2, bounds=[(None, None)] * 7,
                       method='highs')

    def tree(self, rng):
        res = self.solve(rng)
        if res.status == 2:
            return ('infeas', rng)
        if res.status != 0:
            raise RuntimeError(res)
        if res.fun > 1 + 1e-7:
            return ('strict', rng)
        pt, ok = [], True
        for k in range(3):
            e = [0, 0, 0]; e[k] = 1
            r1 = self.solve(rng, e); r2 = self.solve(rng, [-v for v in e])
            if r1.status != 0 or r2.status != 0 or abs(r1.fun + r2.fun) > 1e-4:
                ok = False; break
            pt.append(r1.fun)
        if ok:
            p = tuple(Fr(v).limit_denominator(1000) for v in pt)
            if p in (self.P1, self.P2):
                return ('tight', rng, p)
            raise RuntimeError(f"tight at unexpected point {p} in {rng}")
        widths = [rng[i][1] - rng[i][0] for i in range(4)]
        i = max(range(4), key=lambda k: widths[k])
        if widths[i] <= 1:
            raise RuntimeError(f"cannot split {rng}, relaxed value {res.fun}")
        lo, hi = rng[i]
        mid = (lo + hi) // 2
        r1 = list(rng); r1[i] = (lo, mid)
        r2 = list(rng); r2[i] = (mid, hi)
        return ('split', i, mid, self.tree(tuple(r1)), self.tree(tuple(r2)))

    def root(self):
        return ((0, self.N), (0, self.N), (0, self.N * 4 // 5), (0, self.N * 4 // 5))


def count(t):
    if t[0] == 'split':
        return count(t[3]) + count(t[4])
    return 1


if __name__ == '__main__':
    import wg_explore as wx
    for N, P2 in ((10, (Fr(1, 5), Fr(1, 5), 0)), (20, (Fr(1, 5), Fr(3, 20), 0))):
        I = Inst(wx.nodes(N), P2)
        print(N, 'L', I.L, 'F(p1)', [float(x) for x in I.F1], 'F(p2)', [float(x) for x in I.F2])
        t = I.tree(I.root())
        print(' leaves', count(t))
