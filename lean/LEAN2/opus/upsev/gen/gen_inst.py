"""Generate the Lean instance modules UpsEvInstA.lean, UpsEvInstB.lean, ... (opus/upsev).
For every recorded weighting function with gamma >= 1/3 (the 39 R2 random w of the cell-MILP runs, regenerated
from R2's seeds by inventory.py, and the named w cav3c, hrdu2, cavex2, cavex3, kink3):
  * `w_<name>` : the piecewise-linear function through the recorded nodes (if-chain, exact rationals);
  * `<name>_weight` : IsWeight;
  * `g_<name>` : the upper hull as an infimum of affine functions; `<name>_third` : w = env w on [0,1/3]
    (concave majorant agreeing with w on [0,1/3], then UpsEvCor.eq_env_of_majorant).
Run: python3 -I gen_inst.py   (reads instances.json; writes ../UpsEvInst*.lean)
"""
import json, os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
inst = json.load(open(os.path.join(HERE, 'instances.json')))


def q(x):
    x = Fr(x)
    if x.denominator == 1:
        return '(%d:ℝ)' % x.numerator if x >= 0 else '(-%d:ℝ)' % (-x.numerator)
    if x >= 0:
        return '(%d/%d:ℝ)' % (x.numerator, x.denominator)
    return '(-%d/%d:ℝ)' % (-x.numerator, x.denominator)


def hull(pts):
    H = []
    for p in pts:
        while len(H) >= 2:
            (x1, y1), (x2, y2) = H[-2], H[-1]
            if (y2 - y1) * (p[0] - x1) <= (p[1] - y1) * (x2 - x1):
                H.pop()
            else:
                break
        H.append(p)
    return H


def gen_one(name, nodes):
    xs = [Fr(a) for a, _ in nodes]; ys = [Fr(b) for _, b in nodes]
    K = len(xs) - 1
    assert xs[0] == 0 and ys[0] == 0 and xs[-1] == 1 and ys[-1] == 1
    sl = [(ys[k + 1] - ys[k]) / (xs[k + 1] - xs[k]) for k in range(K)]
    assert all(m >= 0 for m in sl)
    Ls = [xs[k + 1] - xs[k] for k in range(K)]
    body = ' + '.join('%s * UpsEvPL.ramp %s %s s' % (q(sl[k]), q(xs[k]), q(Ls[k])) for k in range(K))
    H = hull(list(zip(xs, ys)))
    lines = []
    for (x1, y1), (x2, y2) in zip(H, H[1:]):
        b = (y2 - y1) / (x2 - x1); a = y1 - b * x1
        lines.append((a, b, x1, x2))
    piece_line = {}
    for k in range(K):
        if xs[k] < Fr(1, 3):
            for j, (a, b, x1, x2) in enumerate(lines):
                if x1 <= xs[k] and xs[k + 1] <= x2 and a + b * xs[k] == ys[k] and a + b * xs[k + 1] == ys[k + 1]:
                    piece_line[k] = j
                    break
            assert k in piece_line, (name, k)
    km = max(piece_line) + 1          # x_km is the first node >= 1/3
    assert xs[km] >= Fr(1, 3)
    r = len(lines)
    out = []
    out.append('/-- recorded weighting function `%s`: nodes %s -/' % (name, ', '.join('(%s,%s)' % (a, b) for a, b in nodes)))
    out.append('noncomputable def w_%s (s : ℝ) : ℝ :=\n  %s' % (name, body))
    out.append('')
    for k in range(K):
        rws = []
        for j in range(K):
            if j < k:
                rws.append('UpsEvPL.ramp_full (a := %s) (L := %s) (by linarith [hs.1]) (by norm_num)' % (q(xs[j]), q(Ls[j])))
            elif j == k:
                rws.append('UpsEvPL.ramp_mid (a := %s) (L := %s) (by linarith [hs.1]) (by linarith [hs.2])' % (q(xs[j]), q(Ls[j])))
            else:
                rws.append('UpsEvPL.ramp_zero (a := %s) (L := %s) (by linarith [hs.2]) (by norm_num)' % (q(xs[j]), q(Ls[j])))
        out.append('theorem %s_p%d : ∀ s ∈ Icc %s %s, w_%s s = %s + %s * (s - %s) := by' % (
            name, k, q(xs[k]), q(xs[k + 1]), name, q(ys[k]), q(sl[k]), q(xs[k])))
        out.append('  intro s hs\n  simp only [w_%s]\n  rw [%s]\n  ring' % (name, ',\n    '.join(rws)))
        out.append('')
    rm = lambda k: '(UpsEvPL.ramp_mono (m := %s) (by norm_num) %s %s)' % (q(sl[k]), q(xs[k]), q(Ls[k]))
    mono = rm(0)
    for k in range(1, K):
        mono = '(%s).add %s' % (mono, rm(k))
    out.append('theorem %s_weight : IsWeight w_%s where' % (name, name))
    out.append('  mono := fun _ _ _ _ hab => (%s) hab' % mono)
    out.append('  zero := by rw [%s_p0 0 ⟨le_rfl, by norm_num⟩]; norm_num' % name)
    out.append('  one := by rw [%s_p%d 1 ⟨by norm_num, le_rfl⟩]; norm_num' % (name, K - 1))
    out.append('')
    def glue(lemmas):
        e = lemmas[0]
        for l in lemmas[1:]:
            e = 'UpsEvPL.glue (%s) (%s)' % (e, l)
        return e
    for j, (a, b, _, _) in enumerate(lines):
        pcs = ['fun s hs => by rw [%s_p%d s hs]; linarith [hs.1, hs.2]' % (name, k) for k in range(K)]
        out.append('theorem %s_line%d : ∀ s ∈ Icc (0:ℝ) (1:ℝ), w_%s s ≤ %s + %s * s :=\n  %s' % (
            name, j, name, q(a), q(b), glue(pcs)))
        out.append('')
    terms = ['(fun s : ℝ => %s + %s * s)' % (q(a), q(b)) for a, b, _, _ in lines]
    e = terms[-1]
    for t in reversed(terms[:-1]):
        e = '%s ⊓ (%s)' % (t, e)
    out.append('/-- the upper hull of the nodes, as an infimum of %d affine functions -/' % r)
    out.append('noncomputable def g_%s : ℝ → ℝ :=\n  %s' % (name, e))
    out.append('')
    def rec(j):
        if j == r - 1:
            return 'EqBase.concaveOn_affine _ (convex_Icc 0 1) _ _'
        return '(EqBase.concaveOn_affine _ (convex_Icc 0 1) _ _).inf (%s)' % rec(j + 1)
    out.append('theorem %s_gconc : ConcaveOn ℝ (Icc 0 1) g_%s := %s' % (name, name, rec(0)))
    out.append('')
    out.append('theorem %s_gmaj : ∀ x ∈ Icc (0:ℝ) 1, w_%s x ≤ g_%s x := by' % (name, name, name))
    out.append('  intro x hx\n  simp only [g_%s, Pi.inf_apply, le_inf_iff]' % name)
    out.append('  exact %s' % ('⟨' + ', '.join('%s_line%d x hx' % (name, j) for j in range(r)) + '⟩' if r > 1 else '%s_line0 x hx' % name))
    out.append('')
    def path(j):
        if r == 1:
            return ''
        s = ''
        for _ in range(j):
            s += 'apply inf_le_of_right_le; '
        if j < r - 1:
            s += 'apply inf_le_of_left_le; '
        return s
    pcs = ['fun s hs => by rw [%s_p%d s hs]; simp only [g_%s, Pi.inf_apply]; %slinarith [hs.1, hs.2]' % (
        name, k, name, path(piece_line[k])) for k in range(km)]
    out.append('theorem %s_gle0 : ∀ x ∈ Icc (0:ℝ) %s, g_%s x ≤ w_%s x :=\n  %s' % (name, q(xs[km]), name, name, glue(pcs)))
    out.append('')
    out.append('theorem %s_gle : ∀ x ∈ Icc (0:ℝ) (1/3), g_%s x ≤ w_%s x := fun x hx =>\n  %s_gle0 x ⟨hx.1, hx.2.trans (by norm_num)⟩' % (
        name, name, name, name))
    out.append('')
    out.append('/-- `w = w̄` on `[0,1/3]`, i.e. `γ(w) ≥ 1/3` -/')
    out.append('theorem %s_third : ∀ s ∈ Icc (0:ℝ) (1/3), w_%s s = UpsEvCor.env w_%s s :=' % (name, name, name))
    out.append('  UpsEvCor.eq_env_of_majorant (UpsEvCor.env_isConcEnv %s_weight) %s_gconc %s_gmaj (by norm_num) %s_gle' % (
        name, name, name, name))
    out.append('')
    return '\n'.join(out)


ws = [(d['name'], d['nodes']) for d in inst['r2_random']]
named = [(nm, inst['named'][nm]['nodes']) for nm in ['cav3c', 'hrdu2', 'cavex2', 'cavex3', 'kink3']]
batches = [
    ('UpsEvInstA', ws[:13]), ('UpsEvInstB', ws[13:25]),
    ('UpsEvInstC', ws[25:29]), ('UpsEvInstC2', ws[29:32]),
    ('UpsEvInstD', ws[32:36]), ('UpsEvInstD2', ws[36:]),
    ('UpsEvInstE', named),
]
for mod, lst in batches:
    hdr = ('/-\n%s (opus/upsev, generated by gen/gen_inst.py from gen/instances.json): recorded weighting functions\n'
           'with gamma(w) >= 1/3 of the runs behind Example eq:ups:ev: IsWeight, and w = wbar on [0,1/3] via an explicit\n'
           'concave majorant (the upper hull). Instances: %s\n-/\nimport UpsEvPL\n\nopen Set EqBase\n\nnamespace UpsEvInst\n\n'
           % (mod, ', '.join(n for n, _ in lst)))
    body = '\n'.join(gen_one(n, nd) for n, nd in lst)
    tail = '\nend UpsEvInst\n\n' + '\n'.join('#print axioms UpsEvInst.%s_third' % n for n, _ in lst) + '\n'
    open(os.path.join(ROOT, mod + '.lean'), 'w').write(hdr + body + tail)
    print('wrote', mod, len(lst))
