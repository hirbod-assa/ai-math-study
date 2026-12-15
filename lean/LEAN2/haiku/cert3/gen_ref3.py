# Generates amb_cert3.lean from the referee ray list rays_n3.txt (46 rays).
from fractions import Fraction as F
from lp3 import build_rows, solve_cert, T_lin, NV, n
from lp_ref3 import load
import sys
VARS = ['p1','p2','p3','p4','p5','p6','q1','q2','q3','q4','q5','q6','lam']
def fr(c):
    c = F(c)
    if c.denominator == 1: return f"({c.numerator} : ℝ)"
    return f"({c.numerator} / {c.denominator} : ℝ)"
def lin(a, b):
    parts = [f"{fr(a[j])} * {VARS[j]}" for j in range(NV) if a[j] != 0]
    if b != 0 or not parts: parts.append(fr(b))
    return ' + '.join(parts).replace('+ (-', '- (').replace('+ -', '- ')
def main():
    R = build_rows()
    rays = load()
    out = ["import Mathlib\n"]
    out.append("""/-!
# amb:prop:cert, n = 3, referee ray list (46 rays)

Rays: `R2/rays_n3.json` (copied as rays_n3_ref.json; here as rays_n3.txt), each `(x1,x2,x3,y1,y2,y3)`.
Fan (referee, R2/r2_rays.py): cells of `{x_i=x_j, x_i=0, y_i=y_j, y_i=0, z_i=z_j, z_i=0}`, z=x+y,
inside K = {x nondecreasing, y nonincreasing}. These rays are referee output; this file checks,
in Lean, for each listed ray: (a) it lies in K (`ray_k_K`), (b) the exact linear certificate
`T = sum y_i g_i + c`, `y_i >= 0`, `c >= 0` (`ray_k`).

Variables: `p1..p6` = v+ on {0},{1},{0,1},{2},{0,2},{1,2}; `q1..q6` = lam * v- on the same sets;
`lam`. Rows `g_i >= 0`: families (i-a),(i-b),(ii-a),(ii-b),(iii-a),(iii-b), capacity monotonicity,
lam >= 0. T is `V(X+Y) - V(X) - V(Y)` as an affine form in (p,q,lam) at that ray.

NOT in this file: the rows are not derived in Lean from PseudoConvex/CondIII/IsCapacity, and T is
not identified in Lean with the Choquet/PT definitions (checked numerically in Python only).
-/
""")
    for k, w in enumerate(rays):
        X = [F(a) for a in w[:n]]; Y = [F(a) for a in w[n:]]
        T = T_lin(X, Y)
        res = solve_cert(T[0], T[1], R)
        assert res is not None, k
        y, c = res
        used = sorted(y.keys())
        hyps = [f"(h{i} : 0 ≤ {lin(R[i][1], R[i][2])})" for i in used]
        comb = [f"{fr(y[i])} * h{i}" for i in used]
        Xs = ', '.join(str(a) for a in w[:n]); Ys = ', '.join(str(a) for a in w[n:])
        out.append(f"/-- ref ray {k}: X = ({Xs}), Y = ({Ys}); {len(used)} rows; slack {c}. -/")
        out.append(f"theorem ray_{k}_K : ({fr(w[0])} ≤ {fr(w[1])} ∧ {fr(w[1])} ≤ {fr(w[2])}) ∧ "
                   f"({fr(w[3])} ≥ {fr(w[4])} ∧ {fr(w[4])} ≥ {fr(w[5])}) := by norm_num\n")
        out.append(f"theorem ray_{k} (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)")
        out.append(f"    {' '.join(hyps)} :")
        out.append(f"    0 ≤ {lin(T[0], T[1])} := by")
        out.append(f"  linear_combination " + ' + '.join(comb))
        out.append("")
    out.append("#print axioms ray_0")
    out.append("#print axioms ray_45")
    open('<PROOF>/LEAN2/haiku/cert3/amb_cert3.lean', 'w').write('\n'.join(out) + '\n')
    print('wrote', len(rays), 'rays')
main()
