"""Design study only (floating point, NOT a proof): how coarse can the (iv) lower Riemann sum
(proof text, Lemma depP:gauss:l:sum, n=3, rho=1/10, equal weights) be while a chain 2 -> 87 still
closes?  Uses the H5team/C3 float prototype formula (lower_sum) on piecewise-uniform grids, then
greedily builds a chain t_j -> t_{j+1} with t_j * L(t_{j+1}) > 1 (L evaluated in floats with a
1e-6 relative safety factor).  Reports cells per level, links, total cell evaluations."""
import sys, math, numpy as np
sys.path.insert(0, '<PROOF>/LEAN2/../PROOF/H5team/C3')
from proto_float import lower_sum, nodes_axis, r
from scipy.special import ndtri

def grid(t, h, hf, L=7.0):
    q = ndtri(1/(3*t))
    x1 = nodes_axis(-L, L, [(q - 0.3, q + 1.5, hf)], h)
    x2 = nodes_axis(-L, L, [((q - 0.6)/r, (q + 2.0)/r, hf*4)], h)
    return x1, x2

def Lb(t, h, hf):
    x1, x2 = grid(t, h, hf)
    v, n = lower_sum(t, x1, x2)
    return v*(1 - 1e-6), n

def chain(h, hf, t0=2.0, t1=87.0):
    t = t0; links = 0; cells = 0
    while t < t1:
        # largest step s.t. t*L(t') > 1, by bisection on t' in (t, 2t]
        lo, hi = t, min(2*t, t1)
        v, n = Lb(hi, h, hf)
        if t*v > 1:
            tn = hi
        else:
            for _ in range(30):
                mid = (lo + hi)/2
                v, n = Lb(mid, h, hf)
                if t*v > 1: lo = mid
                else: hi = mid
            tn = lo
        if tn <= t*(1 + 1e-4):
            return None, links, cells
        links += 1; cells += n; t = tn
    return t, links, cells

if __name__ == "__main__":
    for h, hf in [(0.05, 0.002), (0.1, 0.01), (0.2, 0.02), (0.25, 0.05), (0.5, 0.1)]:
        end, links, cells = chain(h, hf)
        print("h=%.3f hf=%.3f  chain_end=%s links=%d  total cells=%d (%.0f per level)" %
              (h, hf, end, links, cells, cells/max(links, 1)), flush=True)
