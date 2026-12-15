from fractions import Fraction as F
from lp3 import build_rows, solve_cert, T_lin, NV, n, FULL
from rays import rays
import sys

VARS = ['p1','p2','p3','p4','p5','p6','q1','q2','q3','q4','q5','q6','lam']
MASKNAME = {1:'{0}',2:'{1}',3:'{0,1}',4:'{2}',5:'{0,2}',6:'{1,2}'}

def fr(c):
    c = F(c)
    if c.denominator == 1:
        return f"({c.numerator} : ℝ)"
    return f"({c.numerator} / {c.denominator} : ℝ)"

def lin(a, b):
    parts = []
    for j in range(NV):
        if a[j] != 0:
            parts.append(f"{fr(a[j])} * {VARS[j]}")
    if b != 0 or not parts:
        parts.append(fr(b))
    s = ' + '.join(parts)
    return s.replace('+ (-', '- (').replace('+ -', '- ')

def main():
    R = build_rows()
    fan = rays(n)
    out = []
    out.append("import Mathlib\n")
    out.append("""/-!
# amb:prop:cert, n = 3: exact dual certificates (LP-level check)

Variables (reals): `p1..p6` = v+ on the sets {0},{1},{0,1},{2},{0,2},{1,2} (mask order,
with v+(∅)=0, v+(univ)=1); `q1..q6` = lam * v- on the same sets (q(univ) = lam, q(∅)=0); `lam`.

Rows: each hypothesis `0 ≤ g` is one of the six families (i-a),(i-b),(ii-a),(ii-b),(iii-a),(iii-b)
written out for each disjoint pair (A,B), plus capacity monotonicity and `0 ≤ lam`.
(i) PseudoConvex v+ ; (ii) PseudoConvex (conj v-) multiplied by lam ; (iii) CondIII.

For each extreme ray (X,Y) of the anti-comonotone fan (n = 3), the theorem `ray_k` states
`0 ≤ T` where `T = V(X+Y) - V(X) - V(Y)` is the explicit affine form in (p,q,lam) computed for
that ray. `linear_combination` checks the exact rational identity
`T = sum_i y_i g_i + c` with `y_i ≥ 0` and the leftover constant `c ≥ 0`.

Not in this file: the identification of each `T` with `PT` of the Choquet definitions (explicit
Choquet integral evaluation at the ray), and the derivation of the rows from `PseudoConvex`,
`CondIII`, `IsCapacity` (these are checked only in the Python generator).
-/
""")
    summary = []
    for k, w in enumerate(fan):
        X = list(w[:n]); Y = list(w[n:])
        T = T_lin(X, Y)
        res = solve_cert(T[0], T[1], R)
        assert res is not None, k
        y, c = res
        used = sorted(y.keys())
        hyps = []
        comb = []
        for i in used:
            name, a, b = R[i]
            hyps.append(f"(h{i} : 0 ≤ {lin(a, b)})")
            comb.append(f"{fr(y[i])} * h{i}")
        Tstr = lin(T[0], T[1])
        Xs = ', '.join(str(x) for x in X); Ys = ', '.join(str(x) for x in Y)
        out.append(f"/-- ray {k}: X = ({Xs}), Y = ({Ys}); certificate multipliers on {len(used)} rows; slack c = {c}. -/")
        hs = ' '.join(hyps)
        out.append(f"theorem ray_{k} (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 lam : ℝ)")
        out.append(f"    {hs} :")
        out.append(f"    0 ≤ {Tstr} := by")
        out.append(f"  linear_combination " + ' + '.join(comb))
        out.append("")
        summary.append(f"ray_{k}")
    out.append("#print axioms ray_0")
    out.append("#print axioms ray_173")
    open('<PROOF>/LEAN2/haiku/cert3/amb_cert3.lean', 'w').write('\n'.join(out) + '\n')
    print('rays', len(fan), 'theorems', len(summary))

main()
