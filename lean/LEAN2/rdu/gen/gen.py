"""Emit the Lean code of one instance."""
from fractions import Fraction as F
from data import INST
from split import nA, nB, nC

def q(x):
    x = F(x)
    return f'({x.numerator}/{x.denominator} : ℝ)' if x.denominator != 1 else f'({x.numerator} : ℝ)'

def pts(l):
    return '[' + ',\n      '.join(f'({a}, {b})' for a, b in l) + ']'

def shape_index(d):
    K = d['knots']
    s = [(vb - va) / (b - a) for (a, va), (b, vb) in zip(K, K[1:])]
    up = lambda l: all(x <= y for x, y in zip(l, l[1:]))
    dn = lambda l: all(x >= y for x, y in zip(l, l[1:]))
    for m in range(1, len(K) - 1):
        if up(s[:m]) and dn(s[m:]): return 'S', m
    for m in range(1, len(K) - 1):
        if dn(s[:m]) and up(s[m:]): return 'RS', m
    return None, None

LIMIT = 40000

def lst(l):
    return '[' + ', '.join(f'({a}, {b})' for a, b in l) + ']'

def merged(d, i):
    r = d['rem']
    return r[:i] + [(r[i][0] + r[i+1][0], r[i][1] + r[i+1][1])] + r[i+2:]

def merge_code(d, i):
    """theorem m{i}, split into several kernel checks when the search is large."""
    rem = merged(d, i); K = d['K']; k = len(rem)
    if nA(k, len(K)) <= LIMIT:
        return [f'theorem m{i} : I.mergedOk {i} = true := by decide +kernel']
    out = []; cnt = [0]
    pre = '(convs I.K) I.Dg I.Dp'
    def fresh():
        cnt[0] += 1
        return f'm{i}_{cnt[0]}'
    def emit(stmt, proof):
        name = fresh()
        out.append(f'theorem {name} : {stmt} = true := {proof}')
        return name
    def goA(rm, suf, V, M):
        stmt = f'dfsA I.K {pre} (lastC I.K) {lst(rm)} {lst(suf)} {V} {M}'
        if nA(len(rm), len(suf)) <= LIMIT:
            return emit(stmt, 'by decide +kernel')
        g, rest = rm[0], rm[1:]
        parts = [goA(rest, suf[n:], V + g[0]*a[1], M + g[1]*a[0]) for n, a in enumerate(suf)]
        b = goB(suf[0][0], rest, suf, V, M, g[0], g[1])
        return emit(stmt, 'by\n  rw [dfsA_cons]\n  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]\n'
                    f'  exact ⟨⟨{", ".join(parts)}⟩, {b}⟩')
    def goB(lo, rm, suf, V, M, G, P):
        stmt = f'dfsB I.K {pre} (lastC I.K) {lo} {lst(rm)} {lst(suf)} {V} {M} {G} {P}'
        if nB(len(rm), len(suf)) <= LIMIT:
            return emit(stmt, 'by decide +kernel')
        g, rest = rm[0], rm[1:]
        b = goB(lo, rest, suf, V, M, G + g[0], P + g[1])
        parts = [goC(G, P, lo, a[0], rest, suf[n:], V + g[0]*a[1], M + g[1]*a[0]) for n, a in enumerate(suf)]
        return emit(stmt, 'by\n  rw [dfsB_cons]\n  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true]\n'
                    f'  exact ⟨{b}, {", ".join(parts)}⟩')
    def goC(G, P, lo, hi, rm, suf, V, M):
        stmt = f'dfsC I.K {pre} {G} {P} {lo} {hi} {lst(rm)} {lst(suf)} {V} {M}'
        if nC(len(rm), len(suf)) <= LIMIT:
            return emit(stmt, 'by decide +kernel')
        g, rest = rm[0], rm[1:]
        parts = [goC(G, P, lo, hi, rest, suf[n:], V + g[0]*a[1], M + g[1]*a[0]) for n, a in enumerate(suf)]
        return emit(stmt, 'by\n  rw [dfsC_cons]\n  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true]\n'
                    f'  exact ⟨{", ".join(parts)}⟩')
    top = goA(rem, K, 0, 0)
    out.append(f'theorem m{i} : I.mergedOk {i} = true := by\n'
               f'  have e : I.merged {i} = {lst(rem)} := by decide +kernel\n'
               f'  have eK : I.K = {lst(K)} := by decide +kernel\n'
               f'  unfold Inst.mergedOk check\n  rw [e]\n  conv_lhs => arg 7; rw [eK]\n  exact {top}')
    return out

def lean(name, want_shape):
    d = INST[name]()
    J = len(d['rem']); k = J - 1
    shape, m = shape_index(d)
    if want_shape: assert shape == want_shape, (name, shape)
    out = [f'namespace {name}', '',
        f'/-- Data of the pair {name} (k = {k}). -/',
        'def I : Inst :=',
        f'  {{ a0 := ({d["K"][0][0]}, {d["K"][0][1]}),',
        f'    kt := {pts(d["K"][1:])},',
        f'    Dc := {d["Dc"]}, Du := {d["Du"]}, Dg := {d["Dg"]}, Dp := {d["Dp"]},',
        f'    rem := {pts(d["rem"])} }}', '',
        'theorem ok : I.ok = true := by decide +kernel',
        'theorem jumps_pos : I.rem.all (fun a => decide (0 < a.1)) = true := by decide +kernel']
    for i in range(k):
        out += merge_code(d, i)
    out += ['', f'theorem kwra : kWRA {k} 0 1 I.u I.h := by',
        f'  refine Inst.kWRA_of ok {k} rfl (fun i hi => ?_)',
        '  match i, hi with']
    out += [f'  | {i}, _ => exact m{i}' for i in range(k)]
    out += [f'  | n+{k}, h => exact absurd h (by omega)', '',
        '/-- values of the bad lottery -/',
        'noncomputable def z (i : ℕ) : ℝ :=',
        '  [' + ', '.join(q(x) for x in d['z']) + '].getD i 0', '',
        f'theorem violation : ∃ X : Lottery, X.InI 0 1 ∧ X.supp.card = {J} ∧ X.mean = {q(d["mean"])} ∧',
        f'    gap I.u I.h X = {q(d["gap"])} := by',
        f'  have hJ : I.J = {J} := rfl',
        '  have hz : ∀ i j, i < j → j < I.J → z i < z j := by',
        '    intro i j hij hj',
        f'    rw [hJ] at hj',
        '    interval_cases j <;> interval_cases i <;> norm_num [z]',
        '  have hzI : ∀ i < I.J, z i ∈ Set.Icc (0:ℝ) 1 := by',
        '    intro i hi',
        '    rw [hJ] at hi',
        '    interval_cases i <;> norm_num [z]',
        f'  obtain ⟨X, h1, h2, h3, h4⟩ := Inst.bad ok {k} rfl z hz hzI',
        '  have hm : ∑ i ∈ Finset.range I.J, I.mass i * z i = ' + q(d['mean']) + ' := by',
        '    rw [hJ]',
        '    simp only [Finset.sum_range_succ, Finset.sum_range_zero]',
        '    norm_num [Inst.mass, Inst.r, I, z]']
    for i, x in enumerate(d['z']):
        from data import u_of
        v = u_of(d['knots'], x)
        out += [f'  have v{i} : I.u (z {i}) = {q(v)} := by',
                f'    have e : z {i} = {q(x)} := by norm_num [z]',
                '    rw [e]; norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]']
    out += [f'  have um : I.u {q(d["mean"])} = {q(d["um"])} := by',
        '    norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]',
        '  refine ⟨X, h1, h2, h3.trans hm, ?_⟩',
        '  rw [h4, hm, um, hJ]',
        '  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ' + ', '.join(f'v{i}' for i in range(J)) + ']',
        '  norm_num [Inst.jump, Inst.r, I]', '']
    concl = [f'IsUtility 0 1 I.u']
    prf = ['Inst.isUtility F']
    if want_shape:
        concl.append(('SShaped' if want_shape == 'S' else 'RSShaped') + ' I.u')
        out += [f'theorem shape : {concl[-1]} := by',
                f'  have F := I.facts ok',
                f'  have h : shapeOk {"true" if want_shape == "S" else "false"} I.K {m} = true := by decide +kernel',
                '  exact Inst.shape F h', '']
        prf.append('shape')
    concl += ['IsWeighting I.h', f'kWRA {k} 0 1 I.u I.h',
              f'(∃ X : Lottery, X.InI 0 1 ∧ X.supp.card = {J} ∧ gap I.u I.h X = {q(d["gap"])})',
              f'(0:ℝ) < {q(d["gap"])[1:-5]}', '¬ WRA 0 1 I.u I.h']
    out += ['/-- The full statement for this pair. -/',
        'theorem pair : ' + ' ∧\n    '.join(concl) + ' := by',
        '  have F := I.facts ok',
        '  obtain ⟨X, h1, h2, _, h4⟩ := violation',
        f'  have hpos : (0:ℝ) < {q(d["gap"])[1:-5]} := by norm_num',
        '  refine ⟨' + ', '.join(prf) + ', Inst.isWeighting F, kwra, ⟨X, h1, h2, h4⟩, hpos, fun hW => ?_⟩',
        '  have := hW X h1',
        '  rw [h4] at this',
        '  linarith', '', f'end {name}', '']
    return '\n'.join(out)

def block(names, shape):
    return '\nnamespace LPB1\nopen Cert\n\n' + '\n'.join(lean(n, shape) for n in names) + '\nend LPB1\n'
