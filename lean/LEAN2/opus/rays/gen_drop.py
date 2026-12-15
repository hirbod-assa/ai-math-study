#!/usr/bin/env python3
"""Instances for 'dropping any of the six families of rows makes the minimum negative'.

usage: python3 gen_drop.py n

For each family f of the six (I1, I2: (i); II1, II2: (ii); IIIa, IIIb: (iii)), minimise
F = V(X+Y)-V(X)-V(Y) over capacities v+, v- (monotone, v(0)=0, v(S)=1) with lambda = 2 satisfying the
other five families, over all listed rays (referee list); HiGHS proposes, the minimiser is
rationalised (active-set reconstruction if needed) and re-verified exactly (Fractions).
Writes FanDrop{n}.lean.
"""
import sys, json, os
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
REF = '<PROOF>/H11team/R2/rays_n%d.json'
FAM = ['I1', 'I2', 'II1', 'II2', 'IIIa', 'IIIb']
LAM = Fr(2)


def rows_lin(n, drop):
    """constraints 'form >= 0' in variables vp[m], vm[m] (index m, 2^n+m), constant; lambda = 2"""
    F = (1 << n) - 1
    N = 1 << n
    R = []

    def vp(m):
        return {m: Fr(1)}

    def vm(m):
        return {N + m: Fr(1)}

    def comb(*terms):
        d, c = {}, Fr(0)
        for coef, t in terms:
            if isinstance(t, dict):
                for k, v in t.items():
                    d[k] = d.get(k, 0) + coef * v
            else:
                c += coef * t
        return ({k: v for k, v in d.items() if v != 0}, c)
    for a in range(F + 1):
        rest = F ^ a
        b = rest
        while True:
            c = a | b
            ca, cb, cc = F ^ a, F ^ b, F ^ c
            if 'I1' != drop:
                R.append(('I1',) + comb((1, vp(c)), (-1, vp(a)), (-1, vp(b))))
            if 'I2' != drop:
                R.append(('I2',) + comb((1, vp(F)), (-1, vp(ca)), (-1, vp(c)), (1, vp(b))))
            # conj W(X) = 1 - vm(S \ X)
            # II1: W(A) <= W(A u B) - W(B):  (1-vm cc) - (1-vm cb) - (1-vm ca) >= 0
            if 'II1' != drop:
                R.append(('II1',) + comb((-1, 1), (-1, vm(cc)), (1, vm(cb)), (1, vm(ca))))
            # II2: W(A u B) - W(B) <= W(S) - W(S \ A): (1 - vm 0) - (1 - vm a) - (1-vm cc) + (1-vm cb) >= 0
            if 'II2' != drop:
                R.append(('II2',) + comb((-1, vm(0)), (1, vm(a)), (1, vm(cc)), (-1, vm(cb))))
            if b == 0:
                break
            b = (b - 1) & rest
    for a in range(F + 1):
        ca = F ^ a
        if 'IIIa' != drop:   # lam vm(a) - 1 + vp(ca) >= 0
            R.append(('IIIa',) + comb((LAM, vm(a)), (-1, 1), (1, vp(ca))))
        if 'IIIb' != drop:   # lam (1 - vm ca) - vp a >= 0
            R.append(('IIIb',) + comb((LAM, 1), (-LAM, vm(ca)), (-1, vp(a))))
    # monotonicity
    for a in range(F + 1):
        for i in range(n):
            if not a >> i & 1:
                R.append(('mono',) + comb((1, vp(a | 1 << i)), (-1, vp(a))))
                R.append(('mono',) + comb((1, vm(a | 1 << i)), (-1, vm(a))))
    return R


def Fform(n, g):
    N = 1 << n
    X, Y = g[:n], g[n:]
    Z = [a + b for a, b in zip(X, Y)]
    M = max(abs(v) for v in g + Z)
    d = {}
    for sgn, w in ((1, Z), (-1, X), (-1, Y)):
        for t in range(M):
            mp = sum(1 << i for i in range(n) if t < w[i])
            mn = sum(1 << i for i in range(n) if t < -w[i])
            d[mp] = d.get(mp, 0) + sgn
            d[N + mn] = d.get(N + mn, 0) - sgn * LAM
    return d


def evalform(d, c, x):
    return sum(v * x[k] for k, v in d.items()) + c


def solve(n, drop, rays):
    F = (1 << n) - 1
    N = 1 << n
    R = rows_lin(n, drop)
    nv = 2 * N
    A = np.zeros((len(R), nv)); b = np.zeros(len(R))
    for i, (_, d, c) in enumerate(R):
        for k, v in d.items():
            A[i, k] = -float(v)
        b[i] = float(c)
    bounds = [(0, 1)] * nv
    for m in (0, N):
        bounds[m] = (0, 0)
    bounds[F] = (1, 1); bounds[N + F] = (1, 1)
    best = None
    for g in rays:
        d = Fform(n, g)
        cost = np.zeros(nv)
        for k, v in d.items():
            cost[k] = float(v)
        res = linprog(cost, A_ub=A, b_ub=b, bounds=bounds, method='highs')
        if res.status == 0 and (best is None or res.fun < best[0] - 1e-12):
            best = (res.fun, g, res.x)
    val, g, x = best
    for den in (8, 64, 1000, 10 ** 6):
        xr = [Fr(v).limit_denominator(den) for v in x]
        xr[0] = Fr(0); xr[N] = Fr(0); xr[F] = Fr(1); xr[N + F] = Fr(1)
        ok = all(evalform(d, c, xr) >= 0 for _, d, c in R) and all(0 <= v <= 1 for v in xr)
        Fv = evalform(Fform(n, g), 0, xr)
        if ok and Fv < 0:
            return g, xr, Fv, val
    raise Exception('rationalisation failed n=%d drop=%s' % (n, drop))


def L(v):
    return '[' + ', '.join(str(x) for x in v) + ']'


def q(v):
    v = Fr(v)
    return '(%d : ℚ)' % v.numerator if v.denominator == 1 else '(%d / %d : ℚ)' % (v.numerator, v.denominator)


def main():
    n = int(sys.argv[1])
    if n <= 5:
        rays = [list(g) for g in json.load(open(REF % n))]
    else:
        rays = [list(x) + list(y) for x, y in json.load(open('<PROOF>/H11team/X1/t5_rays_m%d.json' % n))]
    N = 1 << n
    o = ['import FanDropBase', ('import FanRays%d' % n if n <= 5 else 'import FanData%d' % n), '', 'set_option linter.all false',
         'set_option maxHeartbeats 4000000', 'set_option maxRecDepth 100000', '', 'namespace FanO', '']
    summary = []
    for f in FAM:
        g, x, Fv, val = solve(n, f, rays)
        summary.append((f, g, str(Fv)))
        tp = [x[m] for m in range(N)]
        tm = [x[N + m] for m in range(N)]
        nm = 'd%d%s' % (n, f)
        o.append('/-- family %s dropped: ray %s, F = %s at lambda = 2 -/' % (f, L(g), Fv))
        o.append('def %sp : List ℚ := [%s]' % (nm, ', '.join(q(v) for v in tp)))
        o.append('def %sm : List ℚ := [%s]' % (nm, ', '.join(q(v) for v in tm)))
        # facts over Q, by decide
        o.append('theorem %s_capp : CapQ (tabQ %d %sp) := by decide +kernel' % (nm, n, nm))
        o.append('theorem %s_capm : CapQ (tabQ %d %sm) := by decide +kernel' % (nm, n, nm))
        others = []
        for h in FAM:
            if h == f:
                continue
            if h == 'I1':
                o.append('theorem %s_I1 : FamI1Q (tabQ %d %sp) := by decide +kernel' % (nm, n, nm))
            elif h == 'I2':
                o.append('theorem %s_I2 : FamI2Q (tabQ %d %sp) := by decide +kernel' % (nm, n, nm))
            elif h == 'II1':
                o.append('theorem %s_II1 : FamI1Q (conjQ (tabQ %d %sm)) := by decide +kernel' % (nm, n, nm))
            elif h == 'II2':
                o.append('theorem %s_II2 : FamI2Q (conjQ (tabQ %d %sm)) := by decide +kernel' % (nm, n, nm))
            elif h == 'IIIa':
                o.append('theorem %s_IIIa : FamIIIaQ (tabQ %d %sp) (tabQ %d %sm) 2 := by decide +kernel' % (nm, n, nm, n, nm))
            elif h == 'IIIb':
                o.append('theorem %s_IIIb : FamIIIbQ (tabQ %d %sp) (tabQ %d %sm) 2 := by decide +kernel' % (nm, n, nm, n, nm))
        # value of F
        X, Y = g[:n], g[n:]
        Z = [a + b for a, b in zip(X, Y)]
        M = max(abs(v) for v in g + Z)

        def masks(w):
            P = [sum(1 << i for i in range(n) if t < w[i]) for t in range(M)]
            Nn = [sum(1 << i for i in range(n) if t < -w[i]) for t in range(M)]
            return P, Nn
        pz, nz = masks(Z); px, nx = masks(X); py, ny = masks(Y)
        used = sorted(set(pz + px + py))
        usedm = sorted(set(nz + nx + ny))
        o.append('theorem %s_F : Fgap (castQ (tabQ %d %sp)) (castQ (tabQ %d %sm)) 2 (ofZ %d %s) < 0 := by' % (nm, n, nm, n, nm, n, L(g)))
        o.append('  rw [Fgap_masks 2 (castQ_empty _ (%s_capp).1) (castQ_empty _ (%s_capm).1) %s %d (by decide) (by decide) %s %s %s %s %s %s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]'
                 % (nm, nm, L(g), M, L(pz), L(nz), L(px), L(nx), L(py), L(ny)))
        o.append('  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]')
        for m in used:
            o.append('  rw [castQ_sb (tabQ %d %sp) %d %s (by decide +kernel)]' % (n, nm, m, q(tp[m])))
        for m in usedm:
            if m not in used or True:
                o.append('  rw [castQ_sb (tabQ %d %sm) %d %s (by decide +kernel)]' % (n, nm, m, q(tm[m])))
        o.append('  norm_num')
        # assemble
        fams = {'I1': '(famI1_cast _ %s_I1)' % nm, 'I2': '(famI2_cast _ %s_I2)' % nm,
                'II1': '(by rw [conj_castQ]; exact famI1_cast _ %s_II1)' % nm,
                'II2': '(by rw [conj_castQ]; exact famI2_cast _ %s_II2)' % nm,
                'IIIa': '(by have h := famIIIa_cast _ _ 2 %s_IIIa; simpa using h)' % nm,
                'IIIb': '(by have h := famIIIb_cast _ _ 2 %s_IIIb; simpa using h)' % nm}
        hyp = {'I1': 'FamI1 vp', 'I2': 'FamI2 vp', 'II1': 'FamI1 (LPF.conj vm)', 'II2': 'FamI2 (LPF.conj vm)',
               'IIIa': 'FamIIIa vp vm lam', 'IIIb': 'FamIIIb vp vm lam'}
        conj = ' ∧ '.join(hyp[h] for h in FAM if h != f)
        prf = ', '.join(fams[h] for h in FAM if h != f)
        o.append('/-- dropping family %s: the other five families hold, `F < 0` at an extreme ray -/' % f)
        o.append('theorem drop%d_%s : ∃ (vp vm : Finset (Fin %d) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧'
                 ' 0 < lam ∧ %s ∧ FanRay (ofZ %d g) ∧ Fgap vp vm lam (ofZ %d g) < 0 :=' % (n, f, n, conj, n, n))
        o.append('  ⟨_, _, 2, %s, capQ_cast _ %s_capp, capQ_cast _ %s_capm, by norm_num, %s, rays%d_sound _ (by decide +kernel), %s_F⟩'
                 % (L(g), nm, nm, prf, n, nm))
        o.append('')
    o.append('end FanO')
    o.append('')
    for f in FAM:
        o.append('#print axioms FanO.drop%d_%s' % (n, f))
    open(os.path.join(HERE, 'FanDrop%d.lean' % n), 'w').write('\n'.join(o) + '\n')
    for s in summary:
        print('n=%d drop %s: ray %s F=%s' % ((n,) + s))


if __name__ == '__main__':
    main()
