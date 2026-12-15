# Enumerate extreme rays of the AC fan for n states:
# arrangement in (X,Y) in R^{2n}: X_s-X_t, Y_s-Y_t, X_s, Y_s, (X+Y)_s-(X+Y)_t, (X+Y)_s
# restricted to anti-comonotone closure (X_s-X_t)(Y_s-Y_t) <= 0.
from fractions import Fraction as F
from itertools import combinations
import sys

def rref_null(rows, dim):
    # returns basis of nullspace of matrix rows (list of lists of Fraction), dim = #cols
    M = [r[:] for r in rows]
    piv = []
    r = 0
    for c in range(dim):
        p = None
        for i in range(r, len(M)):
            if M[i][c] != 0:
                p = i; break
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M): break
    free = [c for c in range(dim) if c not in piv]
    basis = []
    for fcol in free:
        v = [F(0)] * dim
        v[fcol] = F(1)
        for i, pc in enumerate(piv):
            v[pc] = -M[i][fcol]
        basis.append(v)
    return basis

def hyperplanes(n):
    d = 2 * n
    H = []
    def e(i, j=None, sj=1):
        v = [F(0)] * d
        v[i] += 1
        if j is not None: v[j] += -1
        return v
    for s in range(n):
        for t in range(s + 1, n):
            H.append(('X', s, t), ) if False else None
    H = []
    for s in range(n):
        for t in range(s + 1, n):
            v = [F(0)] * d; v[s] = F(1); v[t] = F(-1); H.append(('X-', s, t, v))
            v = [F(0)] * d; v[n + s] = F(1); v[n + t] = F(-1); H.append(('Y-', s, t, v))
            v = [F(0)] * d; v[s] = F(1); v[t] = F(-1); v[n+s] = F(1); v[n+t] = F(-1); H.append(('Z-', s, t, v))
    for s in range(n):
        v = [F(0)] * d; v[s] = F(1); H.append(('X0', s, None, v))
        v = [F(0)] * d; v[n + s] = F(1); H.append(('Y0', s, None, v))
        v = [F(0)] * d; v[s] = F(1); v[n+s] = F(1); H.append(('Z0', s, None, v))
    return H

def in_ac(p, n):
    X = p[:n]; Y = p[n:]
    for s in range(n):
        for t in range(n):
            if (X[s] - X[t]) * (Y[s] - Y[t]) > 0:
                return False
    return True

from math import gcd
from functools import reduce
def normalize(w):
    den = reduce(lambda a, b: a*b//gcd(a,b), [x.denominator for x in w], 1)
    ints = [int(x*den) for x in w]
    g = reduce(gcd, [abs(i) for i in ints if i], 0)
    return tuple(F(i//g) for i in ints)

def rays(n, fanmode='full'):
    d = 2 * n
    H = hyperplanes(n)
    found = set()
    for combo in combinations(range(len(H)), d - 1):
        rows = [H[i][3] for i in combo]
        B = rref_null(rows, d)
        if len(B) != 1: continue
        v = B[0]
        for sgn in (1, -1):
            w = [sgn * x for x in v]
            # 1-dim face: exactly the hyperplanes through w should span rank d-1
            zero = [i for i, h in enumerate(H) if sum(a * b for a, b in zip(h[3], w)) == 0]
            rk = len(rows)
            if len(rref_null([H[i][3] for i in zero], d)) != 1: continue
            if in_ac(w, n):
                found.add(normalize(w))
    return sorted(found)

if __name__ == '__main__':
    n = int(sys.argv[1])
    R = rays(n)
    print('n=', n, 'rays=', len(R))
