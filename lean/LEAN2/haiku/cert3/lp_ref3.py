# LP certificates for the referee n=3 ray list (rays_n3.txt), exact Fractions.
from fractions import Fraction as F
import sys
from lp3 import build_rows, solve_cert, T_lin, n
def load():
    return [[int(a) for a in line.split()] for line in open('<PROOF>/LEAN2/haiku/cert3/rays_n3.txt') if line.strip()]
if __name__ == '__main__':
    R = build_rows()
    rays = load()
    ok = 0; fails = []
    for w in rays:
        X = [F(a) for a in w[:n]]; Y = [F(a) for a in w[n:]]
        T = T_lin(X, Y)
        res = solve_cert(T[0], T[1], R)
        if res is None: fails.append(w)
        else: ok += 1
    print('rays', len(rays), 'certified', ok, 'failed', len(fails))
    for w in fails: print('FAIL', w)
