"""Exact rational LP (dense tableau simplex, Bland's rule), standard library only.

solve(c, Aeq, beq, Aub, bub)  minimises c.x  s.t.  Aeq x = beq,  Aub x <= bub,  x >= 0.
Returns ('opt', x, val, yeq, yub) with exact Fractions, where (yeq, yub) is an optimal dual:
  yub <= 0,  c_j - yeq.Aeq_j - yub.Aub_j >= 0 for all j,  val = yeq.beq + yub.bub;
or ('infeasible', None, None, yeq, yub) with a Farkas certificate:
  yeq.Aeq_j + yub.Aub_j <= 0 for all j,  yub >= 0 ... (see farkas below);
or ('unbounded', ...).
Every returned object is re-verified by the caller in exact arithmetic; this module is only a
search tool.
"""
from fractions import Fraction as Fr


def _pivot(T, r, c):
    pr = T[r]
    p = pr[c]
    if p != 1:
        inv = 1 / p
        pr = [v * inv for v in pr]
        T[r] = pr
    for i, row in enumerate(T):
        if i != r:
            f = row[c]
            if f != 0:
                T[i] = [a - f * b for a, b in zip(row, pr)]


def _simplex(T, basis, cost, allowed):
    """T: rows (constraints) each of length ncol+1 (last = rhs). cost: list len ncol.
    Minimise cost.x over the tableau; Bland's rule. Returns 'opt' or 'unbounded'."""
    m = len(T)
    ncol = len(cost)
    while True:
        # reduced costs
        cb = [cost[b] for b in basis]
        enter = None
        for j in range(ncol):
            if not allowed[j] or j in basis:
                continue
            rc = cost[j] - sum(cb[i] * T[i][j] for i in range(m) if T[i][j] != 0)
            if rc < 0:
                enter = j
                break
        if enter is None:
            return 'opt'
        best = None
        for i in range(m):
            a = T[i][enter]
            if a > 0:
                ratio = T[i][-1] / a
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        if best is None:
            return 'unbounded'
        r = best[1]
        _pivot(T, r, enter)
        basis[r] = enter


def _solve_lin(M, rhs):
    """solve square system M y = rhs exactly (Gauss-Jordan); returns None if singular"""
    n = len(M)
    A = [list(M[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [v / p for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [a - f * b for a, b in zip(A[r], A[col])]
    return [A[i][n] for i in range(n)]


def solve(c, Aeq, beq, Aub=(), bub=()):
    c = [Fr(v) for v in c]
    n = len(c)
    rows = [([Fr(v) for v in a], Fr(b), 'eq', i) for i, (a, b) in enumerate(zip(Aeq, beq))]
    rows += [([Fr(v) for v in a], Fr(b), 'ub', i) for i, (a, b) in enumerate(zip(Aub, bub))]
    m = len(rows)
    nub = len(Aub)
    # columns: x (n), slacks (nub), artificials (m)
    ncol = n + nub + m
    T = []
    sign = []
    for r, (a, b, kind, idx) in enumerate(rows):
        row = a + [Fr(0)] * (nub + m) + [b]
        if kind == 'ub':
            row[n + idx] = Fr(1)
        s = 1
        if b < 0:
            row = [-v for v in row]
            s = -1
        row[n + nub + r] = Fr(1)
        T.append(row)
        sign.append(s)
    basis = [n + nub + r for r in range(m)]
    # phase 1
    cost1 = [Fr(0)] * (n + nub) + [Fr(1)] * m
    allowed = [True] * ncol
    _simplex(T, basis, cost1, allowed)
    ph1 = sum(T[i][-1] for i in range(m) if basis[i] >= n + nub)
    # original columns (with slacks) as a matrix, for dual recovery
    orig = []
    for r, (a, b, kind, idx) in enumerate(rows):
        row = a + [Fr(0)] * nub
        if kind == 'ub':
            row[n + idx] = Fr(1)
        orig.append(row)
    if ph1 > 0:
        # Farkas: duals of phase 1 problem
        y = _duals(T, basis, cost1, orig, sign, n, nub, m)
        return ('infeasible', None, ph1, y[:len(Aeq)], y[len(Aeq):])
    # drive artificials out
    for i in range(m):
        if basis[i] >= n + nub:
            for j in range(n + nub):
                if T[i][j] != 0 and j not in basis:
                    _pivot(T, i, j)
                    basis[i] = j
                    break
    # artificials still basic sit in redundant rows (all-zero outside artificials) and stay 0
    cost2 = c + [Fr(0)] * nub + [Fr(0)] * m
    st = _simplex(T, basis, cost2, [j < n + nub for j in range(ncol)])
    if st == 'unbounded':
        return ('unbounded', None, None, None, None)
    x = [Fr(0)] * ncol
    for i in range(m):
        x[basis[i]] = T[i][-1]
    val = sum(c[j] * x[j] for j in range(n))
    y = _duals(T, basis, cost2, orig, sign, n, nub, m)
    return ('opt', x[:n], val, y[:len(Aeq)], y[len(Aeq):])


def _duals(T, basis, cost, orig, sign, n, nub, m):
    """y with y^T B = c_B where B = basis columns of the (sign-adjusted) constraint matrix;
    returned in the original row orientation."""
    # column j of the sign-adjusted full matrix
    def col(j):
        if j < n + nub:
            return [sign[r] * orig[r][j] for r in range(m)]
        e = [Fr(0)] * m
        e[j - n - nub] = Fr(1)
        return e
    B = [col(b) for b in basis]  # B[i] = column of basis var i
    # y^T B = c_B  <=>  for each i: sum_r y_r B[i][r] = c_{basis i}
    y = _solve_lin(B, [cost[b] for b in basis])
    if y is None:
        raise RuntimeError('singular basis')
    return [sign[r] * y[r] for r in range(m)]
