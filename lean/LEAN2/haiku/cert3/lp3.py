# Exact dual certificates for AC-superadditivity of PT on the n=3 fan.
# Variables x (13): p_A (A nonempty proper, idx 0..5), q_A (idx 6..11), lam (idx 12).
# p(univ)=1, p(empty)=0; q = lam*vm with q(univ)=lam, q(empty)=0.
from fractions import Fraction as F
import sys
from rays import rays

n = 3
FULL = (1 << n) - 1
NV = 13
LAM = 12

def pvar(mask):
    v = [F(0)] * NV
    if mask == 0: return v, F(0)
    if mask == FULL: return v, F(1)
    v[mask - 1] = F(1); return v, F(0)

def qvar(mask):
    v = [F(0)] * NV
    if mask == 0: return v, F(0)
    if mask == FULL: v[LAM] = F(1); return v, F(0)
    v[6 + mask - 1] = F(1); return v, F(0)

def add(a, b, s=1):
    return ([x + s * y for x, y in zip(a[0], b[0])], a[1] + s * b[1])

def scale(a, c):
    return ([c * x for x in a[0]], c * a[1])

ZERO = ([F(0)] * NV, F(0))

def choquet_lin(levelfun, Z):
    # Cw(Z) = sum_j (v_j - v_{j-1}) W({s: Z_s >= v_j}), v_j distinct positive values, v_0 = 0
    vals = sorted(set(z for z in Z if z > 0))
    tot = ZERO; prev = F(0)
    for v in vals:
        mask = 0
        for s in range(n):
            if Z[s] >= v: mask |= (1 << s)
        tot = add(tot, scale(levelfun(mask), v - prev))
        prev = v
    return tot

def PT_lin(X):
    Xp = [max(x, F(0)) for x in X]
    Xm = [max(-x, F(0)) for x in X]
    return add(choquet_lin(pvar, Xp), choquet_lin(qvar, Xm), -1)

def T_lin(X, Y):
    XY = [X[i] + Y[i] for i in range(n)]
    return add(add(PT_lin(XY), PT_lin(X), -1), PT_lin(Y), -1)

def comp(mask): return FULL ^ mask

def build_rows():
    R = []
    def g(name, terms):
        a = [F(0)] * NV; b = F(0)
        for c, f in terms:
            if f[0] == 'p': v, k = pvar(f[1])
            elif f[0] == 'q': v, k = qvar(f[1])
            elif f[0] == 'lam': v, k = [F(0)] * NV, F(0); v[LAM] = F(1)
            else: v, k = [F(0)] * NV, F(1)
            a = [x + c * y for x, y in zip(a, v)]; b += c * k
        R.append((name, a, b))
    subsets = range(1 << n)
    for A in subsets:
        for B in subsets:
            if A & B: continue
            U = A | B
            g(('i-a', A, B), [(1, ('p', U)), (-1, ('p', B)), (-1, ('p', A))])
            g(('i-b', A, B), [(1, ('one',)), (-1, ('p', comp(A))), (-1, ('p', U)), (1, ('p', B))])
            g(('ii-a', A, B), [(1, ('q', comp(B))), (-1, ('q', comp(U))), (-1, ('lam',)), (1, ('q', comp(A)))])
            g(('ii-b', A, B), [(1, ('q', A)), (-1, ('q', comp(B))), (1, ('q', comp(U)))])
            if A == 0:
                g(('iii-a', B), [(1, ('q', B)), (1, ('p', comp(B))), (-1, ('one',))])
            if B == 0:
                g(('iii-b', A), [(1, ('lam',)), (-1, ('q', comp(A))), (-1, ('p', A))])
    for A in subsets:
        for i in range(n):
            if not (A >> i) & 1:
                Bm = A | (1 << i)
                g(('mono-p', A, Bm), [(1, ('p', Bm)), (-1, ('p', A))])
                g(('mono-q', A, Bm), [(1, ('q', Bm)), (-1, ('q', A))])
    g(('lam>=0',), [(1, ('lam',))])
    return R

def solve_cert(t, t0, R):
    """find y>=0 with sum_i y_i a_i = t and sum_i y_i b_i <= t0 (exact two-phase simplex, Bland)."""
    m = NV; N = len(R)
    M = [[R[k][1][j] for k in range(N)] for j in range(m)]
    rhs = list(t)
    for j in range(m):
        if rhs[j] < 0:
            M[j] = [-x for x in M[j]]; rhs[j] = -rhs[j]
    T = [M[j] + [F(1) if jj == j else F(0) for jj in range(m)] + [rhs[j]] for j in range(m)]
    basis = [N + j for j in range(m)]
    def pivot(r, c):
        pv = T[r][c]
        T[r] = [x / pv for x in T[r]]
        for i in range(m):
            if i != r and T[i][c] != 0:
                f = T[i][c]
                T[i] = [a - f * b for a, b in zip(T[i], T[r])]
        basis[r] = c
    def run(cobj, allowed):
        while True:
            cb = [cobj[basis[i]] for i in range(m)]
            enter = None
            for c in sorted(allowed):
                if c in basis: continue
                rc = cobj[c] - sum(cb[i] * T[i][c] for i in range(m))
                if rc < 0:
                    enter = c; break
            if enter is None: return
            best = None
            for i in range(m):
                if T[i][enter] > 0:
                    ratio = T[i][-1] / T[i][enter]
                    if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                        best = (ratio, i)
            if best is None: raise RuntimeError('unbounded phase')
            pivot(best[1], enter)
    c1 = [F(0)] * N + [F(1)] * m
    run(c1, set(range(N + m)))
    if sum(T[i][-1] for i in range(m) if basis[i] >= N) != 0:
        return None
    for i in range(m):
        if basis[i] >= N:
            for c in range(N):
                if T[i][c] != 0:
                    pivot(i, c); break
    cost = [R[k][2] for k in range(N)]
    c2 = cost + [F(0)] * m
    run(c2, set(range(N)))
    y = [F(0)] * N
    for i in range(m):
        if basis[i] < N: y[basis[i]] = T[i][-1]
    val = sum(cost[k] * y[k] for k in range(N))
    if val > t0: return None
    return {k: y[k] for k in range(N) if y[k] != 0}, t0 - val

if __name__ == '__main__':
    R = build_rows()
    print('rows', len(R), file=sys.stderr)
    fanrays = rays(n)
    ok = 0; bad = []
    for w in fanrays:
        X = list(w[:n]); Y = list(w[n:])
        T = T_lin(X, Y)
        res = solve_cert(T[0], T[1], R)
        if res is None: bad.append(w)
        else: ok += 1
    print('fan rays', len(fanrays), 'certified', ok, 'failed', len(bad))
    for w in bad[:5]: print('FAIL', [str(x) for x in w])
