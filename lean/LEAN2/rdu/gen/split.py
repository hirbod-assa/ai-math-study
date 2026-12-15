"""Splitting of a large certificate into several kernel checks (numbers of leaves are exact)."""
from functools import lru_cache

@lru_cache(None)
def nC(r, s):            # leaves of dfsC with r remaining entries, s knots in the suffix
    if r == 0: return 1
    return sum(nC(r-1, t) for t in range(1, s+1))

@lru_cache(None)
def nB(r, s):
    if r == 0: return 1
    return nB(r-1, s) + sum(nC(r-1, t) for t in range(1, s+1))

@lru_cache(None)
def nA(r, s):
    if r == 0: return 1
    return sum(nA(r-1, t) for t in range(1, s+1)) + nB(r-1, s)

def total(k, nk):
    return k * nA(k, nk)
