"""Prototype: branch and bound for the grid model (laws on {y in (1/N)Z^n_+ : sum y = 1}), float LPs (HiGHS).
s_ik = P(Y_i >= k/N); rho_w(Y_i) = (1/N) sum_k w(s_ik); feasible s = conv{e(z)}, e(z)_ik = 1{k <= z_i}.
Usage: python3 -I bb_proto.py NAME l1,l2,l3 N
"""
import sys, json, os, itertools, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from inventory_lib import PL, h_val

def env_pieces(w, l, u):
    """concave envelope of w on [l,u] as list of (a,b) with env(s) = min_j a_j + b_j s on [l,u]."""
    pts = [(l, w(l))] + [(x, w(x)) for x in w.x if l < x < u] + [(u, w(u))]
    if l == u:
        return [(w(l), Fr(0))]
    H = []
    for p in pts:
        while len(H) >= 2:
            (x1, y1), (x2, y2) = H[-2], H[-1]
            if (y2 - y1) * (p[0] - x1) <= (p[1] - y1) * (x2 - x1):
                H.pop()
            else:
                break
        H.append(p)
    out = []
    for (x1, y1), (x2, y2) in zip(H, H[1:]):
        b = (y2 - y1) / (x2 - x1)
        out.append((y1 - b * x1, b))
    return out

def solve_leaf(w, lam, N, G, box):
    n = len(lam)
    nq = len(G); idx_t = lambda i, k: nq + i * N + (k - 1)
    nv = nq + n * N
    A, b = [], []
    for i in range(n):
        for k in range(1, N + 1):
            l, u = box[(i, k)]
            for (a0, b0) in env_pieces(w, l, u):
                row = np.zeros(nv); row[idx_t(i, k)] = 1
                for zi, z in enumerate(G):
                    if z[i] >= k: row[zi] -= float(b0)
                A.append(row); b.append(float(a0))
            row = np.zeros(nv)
            for zi, z in enumerate(G):
                if z[i] >= k: row[zi] = 1
            A.append(row.copy()); b.append(float(u))
            A.append(-row); b.append(-float(l))
    Aeq = np.zeros((1, nv)); Aeq[0, :nq] = 1
    c = np.zeros(nv)
    for i in range(n):
        for k in range(1, N + 1):
            c[idx_t(i, k)] = -float(lam[i]) / N
    bounds = [(0, None)] * nq + [(None, None)] * (n * N)
    r = linprog(c, A_ub=np.array(A), b_ub=np.array(b), A_eq=Aeq, b_eq=[1], bounds=bounds, method='highs')
    if r.status == 2:
        return None, None
    q = r.x[:nq]
    s = {(i, k): sum(q[zi] for zi, z in enumerate(G) if z[i] >= k) for i in range(n) for k in range(1, N + 1)}
    return -r.fun, s

def main():
    name, lamstr, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
    inst = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'instances.json')))
    allw = dict((d['name'], d['nodes']) for k in ('r2_random', 'x2_n3', 'x2_n4') for d in inst[k])
    allw.update({k: v['nodes'] for k, v in inst['named'].items()})
    w = PL([(Fr(a), Fr(b)) for a, b in allw[name]])
    lam = [Fr(x) for x in lamstr.split(',')]
    n = len(lam)
    h = h_val(w, lam)[0]
    G = [z for z in itertools.product(range(N + 1), repeat=n) if sum(z) == N]
    root = {(i, k): (Fr(0), Fr(1)) for i in range(n) for k in range(1, N + 1)}
    stack = [root]; leaves = 0; t0 = time.time(); worst = -1
    while stack:
        box = stack.pop()
        val, s = solve_leaf(w, lam, N, G, box)
        if val is None:
            leaves += 1; continue
        if val <= float(h) + 1e-9:
            leaves += 1; continue
        # branch: largest weighted envelope gap
        best = None
        for (i, k), (l, u) in box.items():
            sv = Fr(s[(i, k)]).limit_denominator(10**6)
            sv = min(max(sv, l), u)
            e = min(a + b * sv for a, b in env_pieces(w, l, u))
            g = lam[i] * (e - w(sv))
            if best is None or g > best[0]:
                best = (g, (i, k), sv)
        g, key, sv = best
        l, u = box[key]
        # split point: the w-node in (l,u) nearest to sv, else the midpoint
        inner = [x for x in w.x if l < x < u]
        sp = min(inner, key=lambda x: abs(x - sv)) if inner else (l + u) / 2
        b1 = dict(box); b1[key] = (l, sp)
        b2 = dict(box); b2[key] = (sp, u)
        stack += [b1, b2]
        if time.time() - t0 > 600:
            print('time out; leaves', leaves, 'stack', len(stack)); return
    print('%s lam=%s N=%d h=%s: leaves %d, time %.1fs' % (name, lamstr, N, h, leaves, time.time() - t0))

main()
