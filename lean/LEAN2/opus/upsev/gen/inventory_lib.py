"""Exact PL helpers shared by the opus/upsev generators."""
from fractions import Fraction as Fr
from itertools import product


class PL:
    def __init__(self, nodes):
        self.x = [Fr(a) for a, _ in nodes]
        self.y = [Fr(b) for _, b in nodes]
        assert self.x[0] == 0 and self.x[-1] == 1

    def __call__(self, s):
        for k in range(len(self.x) - 1):
            if self.x[k] <= s <= self.x[k + 1]:
                return self.y[k] + (self.y[k + 1] - self.y[k]) * (s - self.x[k]) / (self.x[k + 1] - self.x[k])
        raise ValueError(s)

    def slopes(self):
        return [(self.y[k + 1] - self.y[k]) / (self.x[k + 1] - self.x[k]) for k in range(len(self.x) - 1)]

    def is_weight(self):
        return self.y[0] == 0 and self.y[-1] == 1 and all(s >= 0 for s in self.slopes())

    def is_cavex(self):
        sl = self.slopes(); k = 0
        while k + 1 < len(sl) and sl[k + 1] <= sl[k]:
            k += 1
        return all(sl[j + 1] >= sl[j] for j in range(k, len(sl) - 1))

    def hull(self):
        pts = list(zip(self.x, self.y)); H = []
        for p in pts:
            while len(H) >= 2:
                (x1, y1), (x2, y2) = H[-2], H[-1]
                if (y2 - y1) * (p[0] - x1) <= (p[1] - y1) * (x2 - x1):
                    H.pop()
                else:
                    break
            H.append(p)
        return H

    def wbar(self):
        return PL(self.hull())

    def gamma(self):
        """max p with w = wbar on [0,p]; for PL w the contact set is a union of node intervals."""
        wb = self.wbar()
        g = Fr(0)
        for k in range(len(self.x) - 1):
            a, b = self.x[k], self.x[k + 1]
            if self(a) == wb(a) and self(b) == wb(b) and all(self(t) == wb(t) for t in wb.x if a <= t <= b):
                g = b
            else:
                break
        return g


def Hsep(fs):
    """max_{p in simplex} sum_i f_i(p_i) for PL f_i (exact): n-1 coordinates at breakpoints."""
    n = len(fs); best = None
    for free in range(n):
        others = [i for i in range(n) if i != free]
        for combo in product(*[fs[i].x for i in others]):
            s = sum(combo)
            if s > 1:
                continue
            p = [None] * n
            for i, v in zip(others, combo):
                p[i] = v
            p[free] = 1 - s
            val = sum(f(pi) for f, pi in zip(fs, p))
            if best is None or val > best[0]:
                best = (val, p)
    return best


def scaled(f, c):
    return PL([(x, c * y) for x, y in zip(f.x, f.y)])


def h_val(w, lam):
    return Hsep([scaled(w, l) for l in lam])


def mixed_val(w, lam, b, t):
    wb = w.wbar()
    return Hsep([scaled(w if i in (b, t) else wb, l) for i, l in enumerate(lam)])[0]


