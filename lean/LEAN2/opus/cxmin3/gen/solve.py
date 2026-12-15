"""Per-law exact analysis, n = 3, F uniform on the integer atoms x (sorted, distinct).

analyse(x) returns a dict:
  ok=True : 'coup' = [(w, a, b, c)] integer weights on atom VALUES a<=b<=c (cyclic coupling),
            'levels' = [(t, D, v)] integer duals with v_a+v_b+v_c <= D (a+b+c-t)_+ and
            3 W sum(v) >= k D sum_e w_e (s_e - t)_+, for every integer t with smin < t < smax.
  ok=False: 'ups' = [(t, coupling)] couplings (common total weight W), 'lam' = [c_t] (integers
            >= 0, aligned with ups), 'v' = integer dual with
            v_a+v_b+v_c <= sum_t c_t (a+b+c-t)_+  and  3 W sum(v) > k sum_t c_t N_t,
            N_t = sum_e w_e (s_e - t)_+ for the coupling of level t.
Everything is checked in exact arithmetic (check_*) before being returned.
"""
import itertools, math
from fractions import Fraction as Fr
from exlp import solve


def lcm_list(xs):
    l = 1
    for v in xs:
        l = l * v // math.gcd(l, v)
    return l


def setup(x):
    k = len(x)
    Ms = list(itertools.combinations_with_replacement(range(k), 3))
    S = [x[a] + x[b] + x[c] for (a, b, c) in Ms]
    Aeq = [[M.count(a) for M in Ms] for a in range(k)]
    beq = [Fr(3, k)] * k
    return k, Ms, S, Aeq, beq


def analyse(x):
    k, Ms, S, Aeq, beq = setup(x)
    mean3 = Fr(3 * sum(x), k)
    cache = {}

    def m(t):
        if t not in cache:
            st, p, val, y, _ = solve([max(s - t, 0) for s in S], Aeq, beq)
            assert st == 'opt'
            cache[t] = (val, p, y)
        return cache[t]
    t = math.ceil(mean3)
    while m(t)[0] != 0:
        t += 1
    t_hi = t
    t = math.floor(mean3)
    while m(t)[0] != mean3 - t:
        t -= 1
    t_lo = t
    ts = list(range(t_lo, t_hi + 1))
    Aub = [[max(s - t, 0) for s in S] for t in ts]
    bub = [m(t)[0] for t in ts]
    st, p, val, yeq, yub = solve([0] * len(Ms), Aeq, beq, Aub, bub)
    if st == 'opt':
        sup = [i for i in range(len(Ms)) if p[i] != 0]
        W = lcm_list([p[i].denominator for i in sup])
        coup = [(int(p[i] * W), x[Ms[i][0]], x[Ms[i][1]], x[Ms[i][2]]) for i in sup]
        sums = [S[i] for i in sup]
        smin, smax = min(sums), max(sums)
        levels = []
        for t in range(smin + 1, smax):
            v = m(t)[2]
            D = lcm_list([f.denominator for f in v])
            levels.append((t, D, [int(f * D) for f in v]))
        res = dict(x=x, ok=True, coup=coup, levels=levels, t_lo=t_lo, t_hi=t_hi)
        assert check_success(res)
        return res
    # failure: Farkas certificate
    lam = [-f for f in yub]
    v = yeq
    used = [i for i, l in enumerate(lam) if l != 0]
    ups = []
    for i in used:
        t = ts[i]
        pt = m(t)[1]
        ups.append((t, pt))
    W = lcm_list([f.denominator for (_, pt) in ups for f in pt if f != 0])
    upsI = [(t, [(int(f * W), x[Ms[j][0]], x[Ms[j][1]], x[Ms[j][2]]) for j, f in enumerate(pt) if f != 0])
            for (t, pt) in ups]
    L = lcm_list([lam[i].denominator for i in used] + [f.denominator for f in v])
    lamI = [int(lam[i] * L) for i in used]
    vI = [int(f * L) for f in v]
    res = dict(x=x, ok=False, ups=upsI, lam=lamI, v=vI, t_lo=t_lo, t_hi=t_hi,
               gap=Fr(3, k) * sum(v) - sum(lam[i] * m(ts[i])[0] for i in used))
    assert check_failure(res)
    return res


def check_coup(x, coup):
    k = len(x)
    W = sum(e[0] for e in coup)
    if W <= 0 or any(e[0] < 0 for e in coup):
        return False
    if any(a not in x or b not in x or c not in x for (_, a, b, c) in coup):
        return False
    for z in x:
        if k * sum(w * [a, b, c].count(z) for (w, a, b, c) in coup) != 3 * W:
            return False
    return True


def check_success(r):
    x, coup = r['x'], r['coup']
    k = len(x)
    if not check_coup(x, coup):
        return False
    W = sum(e[0] for e in coup)
    sums = [a + b + c for (_, a, b, c) in coup]
    lv = {t: (D, v) for (t, D, v) in r['levels']}
    for t in range(min(sums) + 1, max(sums)):
        if t not in lv:
            return False
        D, v = lv[t]
        if D <= 0 or len(v) != k:
            return False
        for (i, j, l) in itertools.combinations_with_replacement(range(k), 3):
            if v[i] + v[j] + v[l] > D * max(x[i] + x[j] + x[l] - t, 0):
                return False
        if 3 * W * sum(v) < k * D * sum(w * max(a + b + c - t, 0) for (w, a, b, c) in coup):
            return False
    return True


def check_failure(r):
    x = r['x']
    k = len(x)
    Ws = set()
    for (t, cp) in r['ups']:
        if not check_coup(x, cp):
            return False
        Ws.add(sum(e[0] for e in cp))
    if len(Ws) != 1:
        return False
    W = Ws.pop()
    lam, v = r['lam'], r['v']
    if any(l < 0 for l in lam) or len(v) != k:
        return False
    ts = [t for (t, _) in r['ups']]
    for (i, j, l) in itertools.combinations_with_replacement(range(k), 3):
        s = x[i] + x[j] + x[l]
        if v[i] + v[j] + v[l] > sum(c * max(s - t, 0) for c, t in zip(lam, ts)):
            return False
    N = [sum(w * max(a + b + c - t, 0) for (w, a, b, c) in cp) for (t, cp) in r['ups']]
    return 3 * W * sum(v) > k * sum(c * n for c, n in zip(lam, N))


if __name__ == '__main__':
    import sys, time
    for s in sys.argv[1:]:
        x = [int(v) for v in s.split(',')]
        t0 = time.time()
        r = analyse(x)
        print(time.time() - t0, r)
