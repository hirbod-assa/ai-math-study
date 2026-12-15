# stdlib-only checker for the referee ray list (run with python3 -I)
import json
from fractions import Fraction as F
n = 3
rays = json.load(open('<PROOF>/LEAN2/haiku/cert3/rays_n3_ref.json'))
def rank(rows):
    M = [[F(x) for x in r] for r in rows]; r = 0
    if not M: return 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f*b for a, b in zip(M[i], M[r])]
        r += 1
    return r
def vec(kind, i, j=None):
    v = [0]*(2*n)
    if kind == 'x=': v[i] += 1; v[j] -= 1
    elif kind == 'x0': v[i] += 1
    elif kind == 'y=': v[n+i] += 1; v[n+j] -= 1
    elif kind == 'y0': v[n+i] += 1
    elif kind == 'z=': v[i] += 1; v[j] -= 1; v[n+i] += 1; v[n+j] -= 1  # placeholder replaced below
    return v
H = []
for i in range(n):
    for j in range(i+1, n):
        v = [0]*(2*n); v[i]=1; v[j]=-1; H.append(v)                        # x_i - x_j
        v = [0]*(2*n); v[n+i]=1; v[n+j]=-1; H.append(v)                    # y_i - y_j
        v = [0]*(2*n); v[i]=1; v[j]=-1; v[n+i]=1; v[n+j]=-1; H.append(v)   # z_i - z_j
for i in range(n):
    v = [0]*(2*n); v[i]=1; H.append(v)
    v = [0]*(2*n); v[n+i]=1; H.append(v)
    v = [0]*(2*n); v[i]=1; v[n+i]=1; H.append(v)                           # z_i
bad = []
seen = set()
for k, r in enumerate(rays):
    X = r[:n]; Y = r[n:]
    ok = len(r) == 2*n and all(isinstance(a, int) for a in r) and any(a != 0 for a in r)
    ok = ok and all(X[i] <= X[i+1] for i in range(n-1)) and all(Y[i] >= Y[i+1] for i in range(n-1))
    active = [h for h in H if sum(a*b for a, b in zip(h, r)) == 0]
    rk = rank(active)
    ok = ok and rk == 2*n - 1
    dup = tuple(r) in seen; seen.add(tuple(r))
    if not ok or dup: bad.append((k, r, rk, dup))
print('rays', len(rays), 'distinct', len(seen), 'bad', len(bad))
for b in bad[:10]: print('BAD', b)
