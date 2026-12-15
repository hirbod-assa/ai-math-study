"""Python mirror of the Lean checker (CxEnum.decS/decF/entryOK, CxSound.scheck/fcheck), used
only to catch format errors before a Lean run.  usage: python3 pycheck.py K"""
import sys, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mklean


def getD(L, i):
    return L[i] if i < len(L) else 0


def zz(n):
    return n // 2 if n % 2 == 0 else -(n // 2) - 1


def ents(f, L):
    out = []
    for _ in range(f):
        out.append((getD(L, 0), getD(L, 1), getD(L, 2), getD(L, 3)))
        L = L[4:]
    return out


def decS(L):
    k = getD(L, 0)
    R = L[1 + k:]
    nc = getD(R, 0)
    R2 = R[1 + 4 * nc:]
    levels = []
    LL = R2[3:]
    for _ in range(getD(R2, 2)):
        levels.append((getD(LL, 0), getD(LL, 1), [zz(v) for v in LL[2:2 + k]]))
        LL = LL[2 + k:]
    return dict(atoms=L[1:1 + k], coup=ents(nc, R[1:]), lo=getD(R2, 0), hi=getD(R2, 1), levels=levels)


def decF(L):
    k = getD(L, 0)
    R = L[1 + k:]
    nu = getD(R, 1)
    S = R[2:]
    ups = []
    for _ in range(nu):
        n = getD(S, 1)
        ups.append((getD(S, 0), ents(n, S[2:])))
        S = S[2 + 4 * n:]
    return dict(atoms=L[1:1 + k], ups=ups, lam=S[:nu], v=[zz(v) for v in S[nu:nu + k]]), getD(R, 0)


def wt(C):
    return sum(e[0] for e in C)


def esum(e):
    return e[1] + e[2] + e[3]


def coupOK(l, C):
    if not wt(C) > 0:
        return False
    if not all(e[1] in l and e[2] in l and e[3] in l for e in C):
        return False
    return all(len(l) * sum(e[0] * ((e[1] == x) + (e[2] == x) + (e[3] == x)) for e in C) == 3 * wt(C) for x in l)


def dualOK(l, g, v):
    k = len(l)
    if len(v) != k:
        return False
    for i in range(k):
        for j in range(i, k):
            for m in range(j, k):
                if not v[i] + v[j] + v[m] <= g(l[i] + l[j] + l[m]):
                    return False
    return True


def nval(C, t):
    return sum(e[0] * max(esum(e) - t, 0) for e in C)


def levelOK(l, C, L):
    t, D, v = L
    return D > 0 and dualOK(l, lambda s: D * max(s - t, 0), v) and len(l) * D * nval(C, t) <= 3 * wt(C) * sum(v)


def scheck(c):
    l, C = c['atoms'], c['coup']
    if not l or len(set(l)) != len(l) or not coupOK(l, C):
        return False
    if not all(c['lo'] <= esum(e) + 1 and esum(e) <= c['hi'] + 1 for e in C):
        return False
    for t in range(c['lo'], c['hi'] + 1):
        if not any(L[0] == t and levelOK(l, C, L) for L in c['levels']):
            return False
    return True


def fcheck(c, W):
    l = c['atoms']
    if not l or len(set(l)) != len(l):
        return False
    if not all(coupOK(l, u[1]) and wt(u[1]) == W for u in c['ups']):
        return False
    Q = list(zip(c['ups'], c['lam']))
    g = lambda s: sum(q[1] * max(s - q[0][0], 0) for q in Q)
    if not dualOK(l, g, c['v']):
        return False
    return len(l) * sum(q[1] * nval(q[0][1], q[0][0]) for q in Q) < 3 * W * sum(c['v'])


def entryOK(l, d):
    if not d:
        return None
    if d[0] == 0:
        c = decS(d[1:])
        return True if (c['atoms'] == l and scheck(c)) else None
    c, W = decF(d[1:])
    return False if (c['atoms'] == l and fcheck(c, W)) else None


if __name__ == '__main__':
    K = int(sys.argv[1])
    bad = 0
    n = 0
    for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', f'k{K}.jsonl')):
        r = json.loads(line)
        res = entryOK(r['x'], mklean.stream(r))
        n += 1
        if res is None or res != r['ok']:
            bad += 1
            print('BAD', r['x'])
    print(K, n, 'bad', bad)
