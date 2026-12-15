"""Parse the instance tables of APPROACH/proofs/rdu.tex into exact rationals, re-check them in Python."""
import re
from fractions import Fraction as F
TEX = open('<project>/APPROACH/proofs/rdu.tex').read()

def val(s):
    s = s.strip()
    if s in ('', '--'): return None
    s = s.replace('$', '').replace(r'\\', '').replace(r'\hline', '').replace(r'\midrule', '').strip()
    s = re.sub(r'\\[dt]?frac\{((?:[^{}]|\{[^{}]*\})*)\}\{((?:[^{}]|\{[^{}]*\})*)\}', r'((\1)/(\2))', s)
    s = re.sub(r'\^\{(\d+)\}', r'**\1', s).replace(r'\cdot', '*')
    s = re.sub(r'(\d+)', r'F(\1)', s)
    s = re.sub(r'\*\*F\((\d+)\)', r'**\1', s)
    return eval(s, {'F': F})

def rows(block):
    out = []
    for line in block.split('\n'):
        if '&' not in line or not re.match(r'\s*\d+\s*&', line): continue
        out.append([c for c in line.split('\\\\')[0].split('&')])
    return out

def sr_pair(name):
    i = TEX.index(r'\paragraph{Pair %s,' % name)
    j = TEX.index(r'\end{tabular}', i)
    head = TEX[i:j]
    gap = re.search(r'gap\}_h\(X\)=\\tfrac\{(\d+)\}\{(\d+)\}', head)
    knots, jumps, lot = [], [], []
    for r in rows(head):
        knots.append((val(r[1]), val(r[2])))
        if val(r[3]) is not None: jumps.append((val(r[4]), val(r[5])))
        if val(r[6]) is not None: lot.append((val(r[6]), val(r[7])))
    return dict(knots=knots, jumps=jumps, lot=lot, gap=F(int(gap[1]), int(gap[2])))

def winst(k):
    i = TEX.index(r'\paragraph{Instance $k=%d$}' % k)
    j = TEX.index(r'\rdugap', i)
    blk = TEX[i:j+200]
    a = blk.index(r'\begin{tabular}'); b = blk.index(r'\end{tabular}', a)
    c = blk.index(r'\begin{tabular}', b); d = blk.index(r'\end{tabular}', c)
    t1, t2 = rows(blk[a:b]), rows(blk[c:d])
    if k <= 5:
        knots = [(val(r[1]), val(r[2])) for r in t1]
        jumps = [(val(r[1]), val(r[3])) for r in t2]
        z = [val(r[5]) for r in t2]
    else:
        eps = F(1, 10**k)
        knots = [(val(r[1]), val(r[1]) + eps * val(r[3])) for r in t1]
        tau = [val(r[1]) for r in t2]; e = [val(r[3]) for r in t2]
        jumps = []
        for q in range(len(tau)):
            dt = tau[q] - (tau[q-1] if q else 0)
            jumps.append((tau[q], dt - eps * (e[q] - (e[q-1] if q else 0))))
        z = [val(r[4]) for r in t2]
    taus = [t for t, _ in jumps]
    dts = [t - (taus[q-1] if q else 0) for q, t in enumerate(taus)]
    lot = [(z[q], dts[q]) for q in range(len(z))][::-1]
    return dict(knots=knots, jumps=jumps, lot=lot, gap=None)

def u_of(knots, x):
    for (a, va), (b, vb) in zip(knots, knots[1:]):
        if x <= b: return va + (vb - va) / (b - a) * (x - a)
    raise ValueError(x)

def prepare(d):
    K, jumps, lot = d['knots'], d['jumps'], d['lot']
    taus = [t for t, _ in jumps]
    dts = [t - (taus[q-1] if q else 0) for q, t in enumerate(taus)]
    rem = [(g, dts[q]) for q, (_, g) in enumerate(jumps)][::-1]   # ascending values
    z = [x for x, _ in lot]
    assert [p for _, p in lot] == [p for _, p in rem], 'masses'
    assert z == sorted(z) and len(set(z)) == len(z)
    assert sum(g for g, _ in rem) == 1 and taus[-1] == 1
    assert K[0][0] == 0 and K[-1][0] == 1
    m = sum(x * p for x, p in lot)
    gap = sum(g * u_of(K, x) for (g, _), x in zip(rem, z)) - u_of(K, m)
    if d['gap'] is not None: assert gap == d['gap'], ('gap', gap, d['gap'])
    assert gap > 0
    from math import lcm
    Dc = lcm(*[c.denominator for c, _ in K]); Du = lcm(*[v.denominator for _, v in K])
    Dg = lcm(*[g.denominator for g, _ in rem]); Dp = lcm(*[p.denominator for _, p in rem])
    return dict(K=[(int(c*Dc), int(v*Du)) for c, v in K], Dc=Dc, Du=Du, Dg=Dg, Dp=Dp,
                rem=[(int(g*Dg), int(p*Dp)) for g, p in rem], z=z, gap=gap, mean=m,
                um=u_of(K, m), knots=K)

INST = {}
for n in ['SA','SB','SC','SD','SE','SF','RA','RB','RC','RD','RE','RF']:
    INST[n] = lambda n=n: prepare(sr_pair(n))
for k in range(3, 8):
    INST['W%d' % k] = lambda k=k: prepare(winst(k))
