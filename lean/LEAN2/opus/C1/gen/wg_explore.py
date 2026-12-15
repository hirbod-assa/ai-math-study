#!/usr/bin/env python3
"""Explore the w_g interpolant remark of eq:ups:C1 (iii): node values, shape, gamma, and the
pointwise minimum of the weighted F on T (branch-and-bound with LP relaxations)."""
import mpmath as mp
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
import sys

mp.mp.dps = 50
g = mp.mpf(71) / 100


def wg(p):
    p = mp.mpf(p)
    if p == 0:
        return mp.mpf(0)
    if p == 1:
        return mp.mpf(1)
    a = p ** g
    b = (1 - p) ** g
    return a / (a + b) ** (1 / g)


def nodes(N):
    return [Fr(int(mp.nint(wg(mp.mpf(k) / N) * 10**6)), 10**6) for k in range(N + 1)]


def shape(V):
    N = len(V) - 1
    sl = [(V[k + 1] - V[k]) * N for k in range(N)]
    return sl


def gamma(V):
    """largest node index j such that w = concave envelope on [0, j/N] (piecewise linear)"""
    N = len(V) - 1
    # upper concave hull of nodes
    hull = []
    for k in range(N + 1):
        while len(hull) >= 2:
            a, b = hull[-2], hull[-1]
            if (V[b] - V[a]) * (k - a) <= (V[k] - V[a]) * (b - a):
                hull.pop()
            else:
                break
        hull.append(k)
    # w = envelope on [0, j/N] iff nodes 0..j all on hull consecutively
    j = 0
    while j + 1 < len(hull) and hull[j + 1] == j + 1:
        j += 1
    return hull, Fr(j, N)


if __name__ == '__main__':
    for N in (10, 20):
        V = nodes(N)
        print(N, [str(v) for v in V])
        sl = shape(V)
        print(' slopes', [float(s) for s in sl])
        print(' hull/gamma', gamma(V))
