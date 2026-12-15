#!/usr/bin/env python3
# COPY of opus/rays/gen_rays.py (unmodified), used as a library by gen_tree.py (opus/cert2).
"""Generator of the Lean completeness certificates for the fan of amb:thm:suff (opus/rays).

usage: python3 gen_rays.py n [chunk_leaves] [file_leaves]

Builds, with exact rational arithmetic, a decision tree over the forms of the proof
(x_i, y_i, z_i, x_{i+1}-x_i, y_i-y_{i+1}, z_i-z_j; same order as FanO.allForms):
a node splits on 'form f vanishes / does not vanish'; leaves carry certificates checked in Lean by
FanO.check (see FanCheck.lean).  The listed rays are the referee's list
H11team/R2/rays_n{n}.json (read here, written verbatim into the Lean file).
Floating point (scipy linprog) is used only to *find* Farkas supports; every certificate written
is exact integer data and is re-verified here before writing (and then by the Lean kernel).
Writes FanData{n}.lean, FanTree{n}_{k}.lean, FanRays{n}.lean.
"""
import sys, json, os
from fractions import Fraction as Fr
from math import gcd
import numpy as np
from scipy.optimize import linprog

sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
REF = '<PROOF>/H11team/R2/rays_n%d.json'


def forms(n):
    N = 2 * n
    F, kind = [], []

    def e(k):
        v = [0] * N
        v[k] = 1
        return v
    for i in range(n):
        F.append(e(i)); kind.append('x')
    for i in range(n):
        F.append(e(n + i)); kind.append('y')
    for i in range(n):
        v = [0] * N; v[i] = 1; v[n + i] = 1; F.append(v); kind.append('z')
    for i in range(n - 1):
        v = [0] * N; v[i + 1] = 1; v[i] = -1; F.append(v); kind.append('K')
    for i in range(n - 1):
        v = [0] * N; v[n + i] = 1; v[n + i + 1] = -1; F.append(v); kind.append('K')
    for i in range(n):
        for j in range(i + 1, n):
            v = [0] * N; v[i] = 1; v[n + i] = 1; v[j] = -1; v[n + j] = -1; F.append(v); kind.append('dz')
    return F, kind


def rref(rows, N):
    rows = [[Fr(x) for x in r] for r in rows]
    piv = []
    r = 0
    for c in range(N):
        p = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                p = i; break
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    return rows[:r], piv


def kernel(rows, N):
    R, piv = rref(rows, N)
    free = [c for c in range(N) if c not in piv]
    basis = []
    for f in free:
        v = [Fr(0)] * N; v[f] = Fr(1)
        for row, c in zip(R, piv):
            v[c] = -row[f]
        basis.append(v)
    return basis


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def lcm(a, b):
    return a * b // gcd(a, b)


def to_int(v):
    d = 1
    for x in v:
        d = lcm(d, Fr(x).denominator)
    iv = [int(Fr(x) * d) for x in v]
    g = 0
    for x in iv:
        g = gcd(g, abs(x))
    if g == 0:
        return iv
    return [x // g for x in iv]


def solve_comb(R, t):
    """rational a with sum a_j R_j = t (R list of rows), or None"""
    m = len(R)
    N = len(t)
    # unknowns a_0..a_{m-1}; equations: for each coordinate c, sum_j a_j R_j[c] = t[c]
    aug = [[Fr(R[j][c]) for j in range(m)] + [Fr(t[c])] for c in range(N)]
    rows, piv = rref(aug, m + 1)
    if m in piv:
        return None
    a = [Fr(0)] * m
    for row, c in zip(rows, piv):
        a[c] = row[m]
    return a


def int_comb(R, t):
    """integers a, d != 0 with sum a_j R_j = d t"""
    a = solve_comb(R, t)
    if a is None:
        return None
    d = 1
    for x in a:
        d = lcm(d, x.denominator)
    return [int(x * d) for x in a], d


class Builder:
    def __init__(s, n, listed):
        s.n = n; s.N = 2 * n
        s.F, s.kind = forms(n)
        s.Kidx = [i for i, k in enumerate(s.kind) if k == 'K']
        s.listed = set(tuple(g) for g in listed)
        s.stats = {}
        s.korder = {'K': 0, 'x': 1, 'y': 2, 'z': 3, 'dz': 4}

    def leaf(s, t):
        s.stats[t] = s.stats.get(t, 0) + 1

    def farkas(s, ker, T1, N1):
        Kn = [j for j in s.Kidx if j in N1]
        if not Kn or not ker:
            return None
        A = [[float(dot(s.F[j], v)) for j in s.Kidx] for v in ker]
        A.append([1.0 if j in N1 else 0.0 for j in s.Kidx])
        bq = [0.0] * len(ker) + [1.0]
        res = linprog(np.zeros(len(s.Kidx)), A_eq=np.array(A), b_eq=np.array(bq),
                      bounds=[(0, None)] * len(s.Kidx), method='highs')
        if res.status != 0:
            return None
        supp = [s.Kidx[i] for i, x in enumerate(res.x) if x > 1e-9]
        # exact: nullspace of [H_k . v]_{v, k in supp}
        M = [[dot(s.F[k], v) for k in supp] for v in ker]
        nb = kernel(M, len(supp)) if M else [[Fr(1)] * len(supp)]
        cand = None
        for vec in nb:
            if all(x > 0 for x in vec) or all(x < 0 for x in vec):
                cand = vec if vec[0] > 0 else [-x for x in vec]
                break
        if cand is None:
            # rationalise the float solution and verify
            cand = [Fr(res.x[s.Kidx.index(k)]).limit_denominator(1000) for k in supp]
        if not all(x >= 0 for x in cand) or not any(x > 0 and k in N1 for x, k in zip(cand, supp)):
            return None
        tvec = [sum(Fr(b) * s.F[k][c] for b, k in zip(cand, supp)) for c in range(s.N)]
        R = [s.F[i] for i in T1]
        a = solve_comb(R, tvec)
        if a is None:
            return None
        d = 1
        for x in list(a) + list(cand):
            d = lcm(d, Fr(x).denominator)
        b = [(k, int(Fr(x) * d)) for k, x in zip(supp, cand)]
        a = [int(x * d) for x in a]
        # verify
        lhs = [sum(c * s.F[k][j] for k, c in b) for j in range(s.N)]
        rhs = [sum(a[i] * s.F[T1[i]][j] for i in range(len(T1))) for j in range(s.N)]
        assert lhs == rhs
        return ('contraK', b, a)

    def build(s, T1, N1, U):
        N = s.N
        R = [s.F[i] for i in T1]
        ker = kernel(R, N)
        assert len(ker) > 0, 'zero leaf not supported'
        U = [f for f in U if any(dot(s.F[f], v) != 0 for v in ker)]
        for f in N1:
            if all(dot(s.F[f], v) == 0 for v in ker):
                a, d = int_comb(R, s.F[f])
                s.leaf('contraL')
                return ('contraL', f, a, d)
        fk = s.farkas(ker, T1, N1)
        if fk is not None:
            s.leaf('contraK')
            return fk
        if len(ker) == 1:
            g = to_int(ker[0])
            c = next(i for i in range(N) if g[i] != 0)
            cs = []
            for k in range(N):
                t = [0] * N
                t[k] += g[c]
                t[c] -= g[k]
                a, d = int_comb(R, t)
                cs.append((a, d))
            # listing check (as in Lean)
            for sg in (g, [-x for x in g]):
                if s.inK(sg) and tuple(sg) not in s.listed:
                    raise Exception('ray not in referee list: %s' % (sg,))
            s.leaf('line')
            return ('line', g, c, cs)
        rest = [f for f in range(len(s.F)) if f not in N1]
        kM = kernel([s.F[i] for i in rest], N)
        if len(kM) >= 2:
            u = to_int(kM[0]); w = to_int(kM[1])
            ij = None
            for i in range(N):
                for j in range(N):
                    if u[i] * w[j] - u[j] * w[i] != 0:
                        ij = (i, j); break
                if ij:
                    break
            s.leaf('two')
            return ('two', u, w, ij[0], ij[1])
        f = min(U, key=lambda f: (s.korder[s.kind[f]], f))
        U2 = [u for u in U if u != f]
        z = s.build([f] + T1, N1, U2)
        nz = s.build(T1, [f] + N1, U2)
        return ('split', f, z, nz)

    def inK(s, g):
        n = s.n
        return all(g[i] <= g[i + 1] and g[n + i + 1] <= g[n + i] for i in range(n - 1))


def L(v):
    return '[' + ', '.join(str(x) for x in v) + ']'


def tree_str(t):
    k = t[0]
    if k == 'split':
        return '(.split %d %s %s)' % (t[1], tree_str(t[2]), tree_str(t[3]))
    if k == 'line':
        return '(.line %s %d [%s])' % (L(t[1]), t[2], ', '.join('(%s, %d)' % (L(a), d) for a, d in t[3]))
    if k == 'two':
        return '(.two %s %s %d %d)' % (L(t[1]), L(t[2]), t[3], t[4])
    if k == 'contraL':
        return '(.contraL %d %s %d)' % (t[1], L(t[2]), t[3])
    if k == 'contraK':
        return '(.contraK [%s] %s)' % (', '.join('(%d, %d)' % (a, b) for a, b in t[1]), L(t[2]))
    if k == 'ext':
        return '.ext'
    raise Exception(k)


def nleaves(t):
    if t[0] == 'split':
        return nleaves(t[2]) + nleaves(t[3])
    return 1


def line_cert(F, n, g):
    """certificate for FanO.lineCert"""
    N = 2 * n
    c = next(i for i in range(N) if g[i] != 0)
    van = [i for i in range(len(F)) if dot(F[i], g) == 0]
    # independent subset
    idx = []
    for i in van:
        if len(rref([F[j] for j in idx + [i]], N)[1]) > len(idx):
            idx.append(i)
    assert len(idx) == N - 1, (g, idx)
    R = [F[i] for i in idx]
    cs = []
    for k in range(N):
        t = [Fr(0)] * N
        t[k] += 1
        t[c] -= Fr(g[k], g[c])
        a = solve_comb(R, t)
        assert a is not None
        d = 1
        for x in a + [Fr(g[k], g[c])]:
            d = lcm(d, x.denominator)
        cs.append((int(Fr(g[k], g[c]) * d), [int(x * d) for x in a], d))
    return c, idx, cs


def biglist(name, typ, items, out, CH=16):
    """emit a long list literal as concatenated chunks of at most CH items"""
    ch = [items[i:i + CH] for i in range(0, len(items), CH)] or [[]]
    for k, c in enumerate(ch):
        out.append('def %s_c%d : %s := [%s]' % (name, k, typ, ', '.join(c)))
    out.append('def %s : %s := %s\n' % (name, typ, ' ++ '.join('%s_c%d' % (name, k) for k in range(len(ch)))))


def main():
    n = int(sys.argv[1])
    CH = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    FL = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
    dataonly = 'dataonly' in sys.argv
    if n == 1:
        # no referee list for n = 1: the six rays of the lines x=0, y=0, x+y=0 in R^2 (K = R^2)
        listed = [[-1, 0], [1, 0], [0, -1], [0, 1], [-1, 1], [1, -1]]
    elif n >= 6:
        X1 = '<PROOF>/H11team/X1/t5_rays_m%d.json'
        listed = [list(x) + list(y) for x, y in json.load(open(X1 % n))]
    else:
        listed = json.load(open(REF % n))
    listed = [list(g) for g in listed]
    B = Builder(n, listed)
    F = B.F
    tree = B.build([], [], list(range(len(F)))) if not dataonly else ('two', [], [], 0, 0)
    print('n=%d leaves' % n, B.stats, sum(B.stats.values()))
    # chunking
    chunks = []  # (T1, N1, subtree)

    def cut(t, T1, N1):
        if nleaves(t) <= CH or t[0] != 'split':
            chunks.append((T1, N1, t))
            return ('chunk', len(chunks) - 1, T1, N1)
        f = t[1]
        return ('node', f, T1, N1, cut(t[2], [f] + T1, N1), cut(t[3], T1, [f] + N1))
    top = cut(tree, [], [])
    print('chunks', len(chunks))
    # group chunks into files
    files = []
    cur, cnt = [], 0
    for k, (T1, N1, t) in enumerate(chunks):
        nl = nleaves(t)
        if cur and cnt + nl > FL:
            files.append(cur); cur, cnt = [], 0
        cur.append(k); cnt += nl
    if cur:
        files.append(cur)
    print('tree files', len(files))
    # ---------------- data file
    H = F
    KF = ['true' if k == 'K' else 'false' for k in B.kind]
    out = []
    out.append('import FanList\n')
    if n >= 6:
        out.append('/-! Data for n = %d (generated by gen_rays.py, dataonly).  `listed%d` is verbatim the list\n'
                   'H11team/X1/t5_rays_m%d.json (%d vectors); its completeness is NOT proved. -/\n' % (n, n, n, len(listed)))
    elif n == 1:
        out.append('/-! Data for n = 1 (generated by gen_rays.py).  No referee list exists for n = 1; `listed1`\n'
                   'is the list of the 6 rays of the lines x=0, y=0, x+y=0 of R^2 (its completeness is proved). -/\n')
    else:
        out.append('/-! Data for n = %d (generated by gen_rays.py).  `listed%d` is verbatim the referee list\n'
                   'H11team/R2/rays_n%d.json (%d vectors (x_0..x_%d, y_0..y_%d)). -/\n' % (n, n, n, len(listed), n - 1, n - 1))
    out.append('set_option linter.all false\nset_option maxRecDepth 100000\n\nnamespace FanO\n')
    biglist('H%d' % n, 'List (List ℤ)', [L(r) for r in H], out)
    biglist('KF%d' % n, 'List Bool', KF, out)
    biglist('listed%d' % n, 'List (List ℤ)', [L(g) for g in listed], out)
    out.append('theorem H%d_eq : H%d = rowsF %d := by decide +kernel\n' % (n, n, n))
    out.append('theorem KF%d_eq : KF%d = kflags %d := by decide +kernel\n' % (n, n, n))
    lc_entries = []
    for g in listed:
        c, idx, cs = line_cert(F, n, g)
        lc_entries.append('(%s, %d, %s, [%s])' % (L(g), c, L(idx), ', '.join('(%d, %s, %d)' % (a0, L(a), d) for a0, a, d in cs)))
    for k, e in enumerate(lc_entries):
        out.append('def lc%d_%d : List ℤ × ℕ × List ℕ × List (ℤ × List ℤ × ℤ) := %s' % (n, k, e))
    biglist('lcerts%d' % n, 'List (List ℤ × ℕ × List ℕ × List (ℤ × List ℤ × ℤ))', ['lc%d_%d' % (n, k) for k in range(len(lc_entries))], out)
    CHK = 16
    nch = (len(listed) + CHK - 1) // CHK
    R = '(fun g h => ¬ ∃ c : ℝ, 0 < c ∧ ofZ %d g = c • ofZ %d h)' % (n, n)
    out.append('theorem lcerts%d_fst : lcerts%d.map (fun q => q.1) = listed%d := by decide +kernel\n' % (n, n, n))
    for k in range(nch):
        out.append('theorem lok%d_%d : lcerts%d_c%d.all (fun q => lineCert %d H%d q.1 q.2.1 q.2.2.1 q.2.2.2) = true := by decide +kernel' % (n, k, n, k, n, n))
    out.append('theorem lcerts%d_ok : lcerts%d.all (fun q => lineCert %d H%d q.1 q.2.1 q.2.2.1 q.2.2.2) = true := by\n  simp only [lcerts%d, List.all_append, %s, Bool.and_self]\n'
               % (n, n, n, n, n, ', '.join('lok%d_%d' % (n, k) for k in range(nch))))
    out.append('/-- every listed vector generates an extreme ray of a cell -/\n'
               'theorem rays%d_sound : ∀ g ∈ listed%d, FanRay (ofZ %d g) :=\n'
               '  listed_fanRay H%d H%d_eq listed%d lcerts%d lcerts%d_fst lcerts%d_ok\n' % (n, n, n, n, n, n, n, n, n))
    for k in range(nch):
        out.append('theorem len%d_%d : listed%d_c%d.all (fun g => g.length == 2 * %d) = true := by decide +kernel' % (n, k, n, k, n))
    if n >= 6:
        out.append('theorem rays%d_count : listed%d.length = %d := by decide +kernel\n' % (n, n, len(listed)))
        for k in range(nch):
            out.append('theorem lz%d_%d : listed%d_c%d.all (zOK %d) = true := by decide +kernel' % (n, k, n, k, n))
        out.append('theorem listed%d_z : listed%d.all (zOK %d) = true := by\n  simp only [listed%d, List.all_append, %s, Bool.and_self]\n'
                   % (n, n, n, n, ', '.join('lz%d_%d' % (n, k) for k in range(nch))))
        out.append('\nend FanO\n')
        open(os.path.join(HERE, 'FanData%d.lean' % n), 'w').write('\n'.join(out))
        return
    for k in range(nch):
        out.append('theorem pw%d_%d : listed%d_c%d.Pairwise %s :=\n  pairsOK_sound _ len%d_%d (by decide +kernel)' % (n, k, n, k, R, n, k))
    for k in range(nch):
        for j in range(k):
            out.append('theorem cr%d_%d_%d : ∀ a ∈ listed%d_c%d, ∀ b ∈ listed%d_c%d, %s a b :=\n  crossOK_sound _ _ len%d_%d len%d_%d (by decide +kernel)' % (n, j, k, n, j, n, k, R, n, j, n, k))
    # combine
    def cross(k):
        t = 'cr%d_0_%d' % (n, k)
        for j in range(1, k):
            t = '(cross_app %s cr%d_%d_%d)' % (t, n, j, k)
        return t
    P = 'pw%d_0' % n
    for k in range(1, nch):
        P = '(pw_app %s pw%d_%d %s)' % (P, n, k, cross(k))
    out.append('/-- no two listed vectors generate the same ray -/\n'
               'theorem rays%d_distinct : listed%d.Pairwise %s :=\n  %s\n' % (n, n, R, P))
    out.append('theorem rays%d_count : listed%d.length = %d := by decide +kernel\n' % (n, n, len(listed)))
    for k in range(nch):
        out.append('theorem lz%d_%d : listed%d_c%d.all (zOK %d) = true := by decide +kernel' % (n, k, n, k, n))
    out.append('theorem listed%d_z : listed%d.all (zOK %d) = true := by\n  simp only [listed%d, List.all_append, %s, Bool.and_self]\n'
               % (n, n, n, n, ', '.join('lz%d_%d' % (n, k) for k in range(nch))))
    out.append('\nend FanO\n')
    open(os.path.join(HERE, 'FanData%d.lean' % n), 'w').write('\n'.join(out))
    if dataonly:
        return
    # ---------------- tree files
    for fi, ks in enumerate(files):
        o = ['import FanData%d\n' % n, 'set_option linter.all false\nset_option maxRecDepth 100000\n\nnamespace FanO\n']
        for k in ks:
            T1, N1, t = chunks[k]
            o.append('def tr%d_%d : Tree := %s\n' % (n, k, tree_str(t)))
            o.append('theorem good%d_%d : Good %d listed%d %s %s :=\n  check_sound %d H%d KF%d listed%d [] H%d_eq KF%d_eq (by simp) tr%d_%d %s %s (by decide +kernel)\n'
                     % (n, k, n, n, L(T1), L(N1), n, n, n, n, n, n, n, k, L(T1), L(N1)))
        o.append('\nend FanO\n')
        open(os.path.join(HERE, 'FanTree%d_%d.lean' % (n, fi)), 'w').write('\n'.join(o))
    # ---------------- root file

    def proof(nd):
        if nd[0] == 'chunk':
            return 'good%d_%d' % (n, nd[1])
        _, f, T1, N1, z, nz = nd
        return '(good_split listed%d %d %s %s %s %s)' % (n, f, L(T1), L(N1), proof(z), proof(nz))
    o = []
    for fi in range(len(files)):
        o.append('import FanTree%d_%d' % (n, fi))
    o.append('\n/-! Completeness of the referee list for n = %d. -/\n' % n)
    o.append('set_option linter.all false\nset_option maxRecDepth 100000\n\nnamespace FanO\n')
    o.append('theorem good%d_root : Good %d listed%d [] [] :=\n  %s\n' % (n, n, n, proof(top)))
    o.append('''/-- **completeness** : every extreme ray of every cell is generated by a listed vector -/
theorem rays{n}_complete : ∀ p : Pt {n}, FanRay p → ∃ g ∈ listed{n}, ∃ c : ℝ, 0 < c ∧ p = c • ofZ {n} g := by
  intro p hp
  exact good{n}_root p (fanRay_kerLine hp) (by simp) (by simp)

/-- the extreme rays of the fan for n = {n}: exactly the {cnt} listed rays -/
theorem rays{n}_exact :
    (∀ p : Pt {n}, FanRay p → ∃ g ∈ listed{n}, ∃ c : ℝ, 0 < c ∧ p = c • ofZ {n} g) ∧
    (∀ g ∈ listed{n}, FanRay (ofZ {n} g)) ∧
    listed{n}.Pairwise (fun g h => ¬ ∃ c : ℝ, 0 < c ∧ ofZ {n} g = c • ofZ {n} h) ∧
    listed{n}.length = {cnt} :=
  ⟨rays{n}_complete, rays{n}_sound, rays{n}_distinct, rays{n}_count⟩

/-- no extreme ray has a sum `Z = X + Y` of mixed sign -/
theorem rays{n}_zsign : ∀ p : Pt {n}, FanRay p → (∀ i, 0 ≤ p.1 i + p.2 i) ∨ (∀ i, p.1 i + p.2 i ≤ 0) :=
  zsign_of listed{n} listed{n}_z rays{n}_complete

end FanO

#print axioms FanO.rays{n}_exact
#print axioms FanO.rays{n}_zsign
'''.format(n=n, cnt=len(listed)))
    open(os.path.join(HERE, 'FanRays%d.lean' % n), 'w').write('\n'.join(o))
    json.dump({'n': n, 'stats': B.stats, 'chunks': len(chunks), 'files': len(files)},
              open(os.path.join(HERE, 'gen_rays_%d.json' % n), 'w'))


if __name__ == '__main__':
    main()
