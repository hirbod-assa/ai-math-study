#!/usr/bin/env python3
"""Generator of the per-ray LP certificates (amb:prop:cert) as Lean theorems (opus/rays).

usage: python3 gen_cert.py n [rays_per_file]

For each ray g of the list (n = 3,4,5: referee list R2/rays_n{n}.json = listed{n} of FanData{n};
n = 6,7: X1/t5_rays_m{n}.json), find nonnegative multipliers of instances of the six families of
rows ((i) both inequalities of PseudoConvex v+, (ii) both inequalities of PseudoConvex(conj v-)
times lambda, (iii)(a), (iii)(b)) and of the normalisations v+(0)=0, v+(S)=1, lam v-(0)=0,
lam v-(S)=lam, such that  F = V(Z)-V(X)-V(Y) - sum(mult*row) is a nonnegative constant, identically
in (v+, lam v-, lam).  HiGHS proposes, the multipliers are rationalised and re-verified exactly
here (Fractions), then checked by Lean (linear_combination).
Writes FanCert{n}_{k}.lean (theorems cert{n}_{i} : CertP n g_i) and FanCertAll{n}.lean.
"""
import sys, json, os
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
REF = '<PROOF>/H11team/R2/rays_n%d.json'
X1 = '<PROOF>/H11team/X1/t5_rays_m%d.json'


def load(n):
    if n <= 5:
        return [list(g) for g in json.load(open(REF % n))]
    return [list(x) + list(y) for x, y in json.load(open(X1 % n))]


class Model:
    """atoms: vp[m] -> m, um[m] (= lam*vm[m]) -> 2^n + m, lam -> 2^(n+1); const separate"""

    def __init__(s, n):
        s.n = n
        s.F = (1 << n) - 1
        s.NA = 2 * (1 << n) + 1
        s.LAM = 2 * (1 << n)
        s.rows = []   # (kind, params, dict atom->coef, const)   meaning: form >= 0
        F = s.F
        for a in range(F + 1):
            rest = F ^ a
            b = rest
            while True:
                c = a | b
                ca, cb, cc = F ^ a, F ^ b, F ^ c
                # I1: vp c - vp a - vp b >= 0
                s.add('I1', (a, b, c), [(a, -1), (b, -1), (c, 1)], 0)
                # I2: vp F - vp ca - (vp c - vp b) >= 0
                s.add('I2', (a, b, c, ca), [(F, 1), (ca, -1), (c, -1), (b, 1)], 0)
                # II1: lam((1-vm cc)-(1-vm cb)) - lam(1-vm ca) = -lam + um ca + um cb - um cc >= 0
                s.add('II1', (a, b, c, ca, cb, cc), [(s.u(ca), 1), (s.u(cb), 1), (s.u(cc), -1), (s.LAM, -1)], 0)
                # II2: lam((1-vm 0)-(1-vm a)) - lam((1-vm cc)-(1-vm cb)) = -um0 + um a + um cc - um cb >= 0
                s.add('II2', (a, b, c, cb, cc), [(s.u(0), -1), (s.u(a), 1), (s.u(cc), 1), (s.u(cb), -1)], 0)
                if b == 0:
                    break
                b = (b - 1) & rest
        for a in range(F + 1):
            ca = F ^ a
            # IIIa at B=a: lam vm a - (1 - vp ca) = um a + vp ca - 1 >= 0
            s.add('IIIa', (a, ca), [(s.u(a), 1), (ca, 1)], -1)
            # IIIb at A=a: lam(1 - vm ca) - vp a = lam - um ca - vp a >= 0
            s.add('IIIb', (a, ca), [(s.LAM, 1), (s.u(ca), -1), (a, -1)], 0)
        # equalities (form = 0)
        s.eqs = [('E0', {0: 1}, 0), ('E1', {F: 1}, -1), ('E2', {s.u(0): 1}, 0), ('E3', {s.u(F): 1, s.LAM: -1}, 0)]
        # sparse matrix of rows (columns = rows, rows = atoms+const)
        s.nr = len(s.rows)

    def u(s, m):
        return (1 << s.n) + m

    def add(s, kind, params, d, c):
        dd = {}
        for k, v in d:
            dd[k] = dd.get(k, 0) + v
        dd = {k: v for k, v in dd.items() if v != 0}
        if not dd and c == 0:
            return
        s.rows.append((kind, params, dd, c))

    def V(s, x):
        """V(x) as atom dict + const, following FanO.posMasks/negMasks with M"""
        return s.Vm(x, s.M)

    def Vm(s, x, M):
        n = s.n
        d = {}
        for t in range(M):
            mp = sum(1 << i for i in range(n) if t < x[i])
            mn = sum(1 << i for i in range(n) if t < -x[i])
            d[mp] = d.get(mp, 0) + 1
            d[s.u(mn)] = d.get(s.u(mn), 0) - 1
        return d

    def masks(s, x, M):
        n = s.n
        P = [sum(1 << i for i in range(n) if t < x[i]) for t in range(M)]
        Nn = [sum(1 << i for i in range(n) if t < -x[i]) for t in range(M)]
        return P, Nn

    def certify(s, g):
        n = s.n
        X, Y = g[:n], g[n:]
        Z = [a + b for a, b in zip(X, Y)]
        M = max(abs(v) for v in g + Z)
        s.M = M
        D = {}
        for sign, w in ((1, Z), (-1, X), (-1, Y)):
            for k, v in s.Vm(w, M).items():
                D[k] = D.get(k, 0) + sign * v
        # LP: sum_r c_r row_r + sum_e e_j eq_j + c0 = D  (atoms and const)
        ncol = s.nr + 2 * len(s.eqs) + 1
        rr, cc_, vv = [], [], []
        for j, (_, _, d, c) in enumerate(s.rows):
            for k, v in d.items():
                rr.append(k); cc_.append(j); vv.append(v)
            if c != 0:
                rr.append(s.NA); cc_.append(j); vv.append(c)
        for e, (_, d, c) in enumerate(s.eqs):
            for sgn, col in ((1, s.nr + 2 * e), (-1, s.nr + 2 * e + 1)):
                for k, v in d.items():
                    rr.append(k); cc_.append(col); vv.append(sgn * v)
                if c != 0:
                    rr.append(s.NA); cc_.append(col); vv.append(sgn * c)
        rr.append(s.NA); cc_.append(ncol - 1); vv.append(1)
        A = csr_matrix((vv, (rr, cc_)), shape=(s.NA + 1, ncol))
        b = np.zeros(s.NA + 1)
        for k, v in D.items():
            b[k] = v
        cost = np.ones(ncol)
        cost[-1] = 0
        res = linprog(cost, A_eq=A, b_eq=b, bounds=[(0, None)] * ncol, method='highs')
        if res.status != 0:
            return None
        x = res.x
        mult = {}
        for j in range(s.nr):
            if x[j] > 1e-9:
                mult[j] = Fr(x[j]).limit_denominator(64)
        emult = [Fr(x[s.nr + 2 * e] - x[s.nr + 2 * e + 1]).limit_denominator(64) for e in range(len(s.eqs))]
        # exact verification: D - sum mult*row - sum emult*eq = nonneg const
        R = {k: Fr(v) for k, v in D.items()}
        Rc = Fr(0)
        for j, m in mult.items():
            _, _, d, c = s.rows[j]
            for k, v in d.items():
                R[k] = R.get(k, 0) - m * v
            Rc -= m * c
        for e, m in enumerate(emult):
            _, d, c = s.eqs[e]
            for k, v in d.items():
                R[k] = R.get(k, 0) - m * v
            Rc -= m * c
        if any(v != 0 for v in R.values()) or Rc < 0 or any(m < 0 for m in mult.values()):
            raise Exception('exact verification failed for %s' % (g,))
        return mult, emult, M


def frs(q):
    q = Fr(q)
    if q.denominator == 1:
        return '(%d : ℝ)' % q.numerator
    return '(%d / %d : ℝ)' % (q.numerator, q.denominator)


def L(v):
    return '[' + ', '.join(str(x) for x in v) + ']'


def lean_ray(n, idx, g, md, cert):
    mult, emult, M = cert
    F = (1 << n) - 1
    X, Y = g[:n], g[n:]
    Z = [a + b for a, b in zip(X, Y)]
    pz, nz = md.masks(Z, M)
    px, nx = md.masks(X, M)
    py, ny = md.masks(Y, M)
    o = []
    o.append('theorem cert%d_%d : CertP %d %s := by' % (n, idx, n, L(g)))
    o.append('  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA')
    o.append('  obtain ⟨hpc1, hpc2, h3⟩ := hA')
    o.append('  have hl := lam_nonneg h3 hvp0 hvm1')
    o.append('  rw [Fgap_masks lam hvp0 hvm0 %s %d (by decide) (by decide) %s %s %s %s %s %s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]'
             % (L(g), M, L(pz), L(nz), L(px), L(nx), L(py), L(ny)))
    o.append('  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]')
    terms = []
    k = 0
    for j, m in sorted(mult.items()):
        kind, p, _, _ = md.rows[j]
        nm = 'r%d' % k
        k += 1
        if kind == 'I1':
            a, b, c = p
            o.append('  have %s := rowI1 hpc1 %d %d %d (by decide) (by decide)' % (nm, a, b, c))
        elif kind == 'I2':
            a, b, c, ca = p
            o.append('  have %s := rowI2 hpc1 %d (by decide) %d %d %d %d (by decide) (by decide) (by decide) (by decide)' % (nm, F, a, b, c, ca))
        elif kind == 'II1':
            a, b, c, ca, cb, cc = p
            o.append('  have %s := rowII1 hpc2 hl %d (by decide) %d %d %d %d %d %d (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)' % (nm, F, a, b, c, ca, cb, cc))
        elif kind == 'II2':
            a, b, c, cb, cc = p
            o.append('  have %s := rowII2 hpc2 hl %d (by decide) %d %d %d %d %d (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)' % (nm, F, a, b, c, cb, cc))
        elif kind == 'IIIa':
            a, ca = p
            o.append('  have %s := rowIIIa h3 %d (by decide) %d %d (by decide) (by decide)' % (nm, F, a, ca))
        elif kind == 'IIIb':
            a, ca = p
            o.append('  have %s := rowIIIb h3 %d (by decide) %d %d (by decide) (by decide)' % (nm, F, a, ca))
        terms.append('%s * %s' % (frs(m), nm))
    eqn = ['norm_vp0 (n := %d) hvp0' % n, 'norm_vp1 %d (by decide) hvp1' % F,
           'norm_vm0 (lam := lam) hvm0', 'norm_vm1 (lam := lam) %d (by decide) hvm1' % F]
    for e, m in enumerate(emult):
        if m != 0:
            o.append('  have q%d := %s' % (e, eqn[e]))
            terms.append('%s * q%d' % (frs(-m), e))
    o.append('  linear_combination %s' % (' + '.join(terms) if terms else '0'))
    return '\n'.join(o)


def main():
    n = int(sys.argv[1])
    PER = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    rays = load(n)
    md = Model(n)
    certs = []
    stat = {}
    maxden = 1
    for g in rays:
        c = md.certify(g)
        if c is None:
            raise Exception('no certificate for %s' % (g,))
        certs.append(c)
        for j in c[0]:
            stat[md.rows[j][0]] = stat.get(md.rows[j][0], 0) + 1
        for m in list(c[0].values()) + c[1]:
            maxden = max(maxden, Fr(m).denominator)
    print('n=%d rays=%d rows=%d certified=%d  rows used by family %s  max denominator %d'
          % (n, len(rays), md.nr, len(certs), stat, maxden))
    nf = (len(rays) + PER - 1) // PER
    for f in range(nf):
        o = ['import FanCertBase', '', 'set_option linter.all false', 'set_option maxHeartbeats 1000000', '',
             'namespace FanO', '']
        for i in range(f * PER, min(len(rays), (f + 1) * PER)):
            o.append(lean_ray(n, i, rays[i], md, certs[i]))
            o.append('')
        o.append('end FanO')
        open(os.path.join(HERE, 'FanCert%d_%d.lean' % (n, f)), 'w').write('\n'.join(o) + '\n')
    # list of all rays and the combination
    CH = 16
    ch = [list(range(i, min(len(rays), i + CH))) for i in range(0, len(rays), CH)]
    o = ['import FanCert%d_%d' % (n, f) for f in range(nf)]
    o.append('import FanData%d' % n)
    o += ['', 'set_option linter.all false', 'set_option maxRecDepth 100000', '', 'namespace FanO', '']
    for k, c in enumerate(ch):
        o.append('def certL%d_c%d : List (List ℤ) := [%s]' % (n, k, ', '.join(L(rays[i]) for i in c)))
    o.append('def certL%d : List (List ℤ) := %s' % (n, ' ++ '.join('certL%d_c%d' % (n, k) for k in range(len(ch)))))
    for k, c in enumerate(ch):
        o.append('theorem certA%d_%d : AllP (CertP %d) certL%d_c%d := ⟨%s, trivial⟩' % (n, k, n, n, k, ', '.join('cert%d_%d' % (n, i) for i in c)))
    t = 'certA%d_0' % n
    for k in range(1, len(ch)):
        t = '(AllP_append %s certA%d_%d)' % (t, n, k)
    o.append('/-- an exact certificate for every ray of the list (%d rays) -/' % len(rays))
    o.append('theorem certs%d_all : ∀ g ∈ certL%d, CertP %d g := AllP_mem %s' % (n, n, n, t))
    o.append('theorem certL%d_count : certL%d.length = %d := by decide +kernel' % (n, n, len(rays)))
    o.append('theorem certL%d_eq : certL%d = listed%d := by decide +kernel' % (n, n, n))
    o.append('/-- every vector of the list generates an extreme ray of a cell and carries a certificate -/')
    o.append('theorem certs%d_rays : ∀ g ∈ listed%d, FanRay (ofZ %d g) ∧ CertP %d g :=' % (n, n, n, n))
    o.append('  fun g hg => ⟨rays%d_sound g hg, certs%d_all g (certL%d_eq ▸ hg)⟩' % (n, n, n))
    o.append('')
    o.append('end FanO')
    open(os.path.join(HERE, 'FanCertAll%d.lean' % n), 'w').write('\n'.join(o) + '\n')
    json.dump({'n': n, 'rays': len(rays), 'rows_used': stat, 'maxden': maxden, 'files': nf},
              open(os.path.join(HERE, 'gen_cert_%d.json' % n), 'w'))


if __name__ == '__main__':
    main()
