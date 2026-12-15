"""Assemble the self-contained result files."""
import os, sys
D = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(D, 'gen'))
from gen import lean
S = os.path.join(D, 'src')

def build(out, hdr, frags, tail='', axioms=()):
    txt = open(os.path.join(S, 'hdr', hdr)).read().rstrip() + '\nimport Mathlib\n\nopen Finset\n'
    for n in frags:
        t = open(os.path.join(S, n)).read()
        t = '\n'.join(l for l in t.split('\n') if l not in ('import Mathlib', 'open Finset'))
        if n == '00_Defs.lean':
            t = t[t.index('namespace LPB1'):]
        txt += '\n' + t
    txt += tail
    txt += '\n' + ''.join(f'#print axioms {a}\n' for a in axioms)
    open(os.path.join(D, out), 'w').write(txt)
    print('wrote', out)

CERT = ['00_Defs.lean', '05_Bridge.lean', '10_Vec.lean', '12_Quant.lean', '20_Extremal.lean',
        '30_Cert.lean', '35_CertMain.lean', '40_Inst.lean', '41_Shape.lean']

def block(names, shape):
    return '\nnamespace LPB1\nopen Cert\n\n' + '\n'.join(lean(n, shape) for n in names) + '\nend LPB1\n'

def kappa(name, cls, pairs, top):
    """for every k <= top a pair in the class which is k-WRA and not WRA; pairs = [(k, ns)]"""
    cond = {'S': 'SShaped u', 'RS': 'RSShaped u', None: 'True'}[cls]
    s = (f'\nnamespace LPB1\nopen Cert\n\ntheorem {name} : ∀ k ≤ {top}, ∃ u h : ℝ → ℝ, IsUtility 0 1 u ∧ {cond} ∧\n'
         '    IsWeighting h ∧ kWRA k 0 1 u h ∧ ¬ WRA 0 1 u h := by\n  intro k hk\n')
    for kk, ns in pairs:
        get = (f'  · obtain ⟨a, s, b, c, _, _, d⟩ := {ns}.pair\n' if cls else
               f'  · obtain ⟨a, b, c, _, _, d⟩ := {ns}.pair\n')
        sh = 's' if cls else 'trivial'
        ex = f'    exact ⟨{ns}.I.u, {ns}.I.h, a, {sh}, b, kWRA_mono (by omega) c, d⟩\n'
        if kk != pairs[-1][0]:
            s += f'  by_cases h{kk} : k ≤ {kk}\n' + get + ex
        else:
            s += get + ex
    return s + '\nend LPB1\n'

def uk(name, base, cls, top):
    lem = 'InU_of_SShaped' if cls == 'S' else 'InU_of_RSShaped'
    return (f'\nnamespace LPB1\nopen Cert\n\ntheorem {name} (r : ℕ) (hr : 1 ≤ r) : ∀ k ≤ {top}, ∃ u h : ℝ → ℝ, IsUtility 0 1 u ∧ InU r u ∧\n'
            '    IsWeighting h ∧ kWRA k 0 1 u h ∧ ¬ WRA 0 1 u h := by\n  intro k hk\n'
            f'  obtain ⟨u, h, a, s, b, c, d⟩ := {base} k hk\n'
            f'  exact ⟨u, h, a, {lem} s r hr, b, c, d⟩\n\nend LPB1\n')

def pieces(ks):
    s = '\nnamespace LPB1\n\n'
    for k in ks:
        s += (f'/-- 2k-1 pieces (so 2k knots), k+1 jumps, the largest jump point equal to 1. -/\n'
              f'theorem W{k}.pieces : W{k}.I.K.length = {2*k} ∧ W{k}.I.J = {k+1} ∧ W{k}.I.level 0 = 1 ∧\n'
              f'    (∀ s, ContinuousWithinAt W{k}.I.h (Set.Ici s) s) ∧ (∀ i < W{k}.I.J, 0 < W{k}.I.jump i) := by\n'
              f'  have F := W{k}.I.facts W{k}.ok\n'
              f'  refine ⟨rfl, rfl, Cert.Inst.level_zero F, W{k}.I.rightCont, fun i hi => ?_⟩\n'
              '  have hm : W%d.I.r i ∈ W%d.I.rem := by\n' % (k, k) +
              '    unfold Cert.Inst.r\n'
              '    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]\n'
              '    exact List.getElem_mem hi\n'
              f'  have h := List.all_eq_true.1 W{k}.jumps_pos _ hm\n'
              '  rw [decide_eq_true_eq] at h\n'
              '  unfold Cert.Inst.jump\n'
              f'  exact div_pos (by exact_mod_cast h) (by exact_mod_cast F.Dg)\n\n')
    return s + 'end LPB1\n'

def smoothed_kappa():
    s = ('\nnamespace LPB1\nopen Cert\n\ntheorem kappa_S_ge_8_continuous : ∀ k ≤ 7, ∃ u h : ℝ → ℝ, IsUtility 0 1 u ∧ SShaped u ∧\n'
         '    ContinuousOn h (Set.Icc 0 1) ∧ StrictMonoOn h (Set.Icc 0 1) ∧\n'
         '    IsWeighting h ∧ kWRA k 0 1 u h ∧ ¬ WRA 0 1 u h := by\n  intro k hk\n')
    pairs = [(3,'SA'),(4,'SB'),(5,'SC'),(6,'SD'),(7,'SE')]
    for kk, ns in pairs:
        body = (f'    obtain ⟨a, s, _, c, _, _, d⟩ := {ns}.pair\n'
                f'    obtain ⟨h\', p, q, r, t, w⟩ := Inst.smoothed {ns}.I {ns}.ok (by decide) k (kWRA_mono (by omega) c) d\n'
                f'    exact ⟨{ns}.I.u, h\', a, s, p, q, r, t, w⟩\n')
        if kk != 7:
            s += f'  by_cases h{kk} : k ≤ {kk}\n  ·' + body[3:]
        else:
            s += '  ·' + body[3:]
    return s + '\nend LPB1\n'

WMAIN8 = '''
namespace LPB1
open Cert

/-- Partial result for rdu:wmain: for every `k ≤ 8` there are a continuous strictly increasing utility on `[0,1]`
and a weighting with `k`-WRA and not WRA (so no `k ≤ 8` is universal); the utility is piecewise linear (S-shaped),
not `C^1`, and the interval is `[0,1]`. -/
theorem no_universal_le_8 : ∀ k ≤ 8, ∃ u h : ℝ → ℝ, IsUtility 0 1 u ∧ IsWeighting h ∧ kWRA k 0 1 u h ∧ ¬ WRA 0 1 u h := by
  intro k hk
  obtain ⟨u, h, a, _, b, c, d⟩ := kappa_S_ge_9 k hk
  exact ⟨u, h, a, b, c, d⟩

end LPB1
'''

INSTANCES = {
 'S8': lambda: build('rduS8.lean', 'S8.txt', CERT,
        block(['SA','SB','SC','SD','SE'], 'S') + kappa('kappa_S_ge_8', 'S', [(3,'SA'),(4,'SB'),(5,'SC'),(6,'SD'),(7,'SE')], 7)
        + uk('kappa_U_ge_8', 'kappa_S_ge_8', 'S', 7),
        [f'LPB1.{n}.pair' for n in ['SA','SB','SC','SD','SE']] + ['LPB1.kappa_S_ge_8','LPB1.kappa_U_ge_8']),
 'S9': lambda: build('rduS9.lean', 'S9.txt', CERT,
        block(['SF'], 'S') + kappa('kappa_S_ge_9', 'S', [(8,'SF')], 8) + WMAIN8, ['LPB1.SF.pair','LPB1.kappa_S_ge_9','LPB1.no_universal_le_8']),
 'RS9': lambda: build('rduRS9.lean', 'RS9.txt', CERT,
        block(['RA','RB','RC','RD','RE','RF'], 'RS') + kappa('kappa_RS_ge_9', 'RS', [(3,'RA'),(4,'RB'),(5,'RC'),(6,'RD'),(7,'RE'),(8,'RF')], 8)
        + uk('kappa_U_ge_9', 'kappa_RS_ge_9', 'RS', 8),
        [f'LPB1.{n}.pair' for n in ['RA','RB','RC','RD','RE','RF']] + ['LPB1.kappa_RS_ge_9','LPB1.kappa_U_ge_9']),
 'winst': lambda: build('rduwinst.lean', 'winst.txt', CERT,
        block(['W3','W4','W5','W6'], None) + pieces([3,4,5,6]) + kappa('no_universal_le_6', None, [(3,'W3'),(4,'W4'),(5,'W5'),(6,'W6')], 6),
        [f'LPB1.W{k}.pair' for k in [3,4,5,6]] + [f'LPB1.W{k}.pieces' for k in [3,4,5,6]] + ['LPB1.no_universal_le_6']),
 'winst7': lambda: build('rduwinst7.lean', 'winst7.txt', CERT,
        block(['W7'], None) + pieces([7]) + kappa('no_universal_le_7', None, [(7,'W7')], 7),
        ['LPB1.W7.pair', 'LPB1.W7.pieces', 'LPB1.no_universal_le_7']),
 'smoothS': lambda: build('rdusmoothS.lean', 'smoothS.txt', CERT + ['50_Smooth.lean', '42_SmoothS.lean'],
        block(['SA','SB','SC','SD','SE'], 'S') + smoothed_kappa(), ['LPB1.kappa_S_ge_8_continuous']),
}
PHI = ['00_Defs.lean', '05_Bridge.lean', '10_Vec.lean', '60_Phi.lean']
CLAIMS = {
 'wcex': lambda: build('rduwcex.lean', 'wcex.txt', PHI + ['61_Cex.lean', '62_Wcex.lean'], '', ['LPB1.wcex1']),
 'wthree': lambda: build('rduwthree.lean', 'wthree.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','20_Extremal.lean','60_Phi.lean','64_Block.lean','65_Three.lean'], '', ['LPB1.wthree_a','LPB1.wthree_a_compact','LPB1.wthree_b']),
 'wPL': lambda: build('rduwPL.lean', 'wPL.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','20_Extremal.lean','64_Block.lean','66_PL.lean'], '', ['LPB1.wPL','LPB1.wPL_free']),
 'wcompact': lambda: build('rduwcompact.lean', 'wcompact.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','12_Quant.lean','20_Extremal.lean','60_Phi.lean','61_Cex.lean','64_Block.lean','65_Three.lean','67_Compact.lean'], '', ['LPB1.wcompact_a','LPB1.wcompact_b','LPB1.wcompact_c','LPB1.wstepk']),
 'wjumps': lambda: build('rduwjumps.lean', 'wjumps.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','12_Quant.lean','20_Extremal.lean','64_Block.lean','68_Jumps.lean'], '', ['LPB1.wjumps','LPB1.step_reduction']),
 'mirror': lambda: build('rdumirror.lean', 'mirror.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','69_Mirror.lean'], '', ['LPB1.mirror_i','LPB1.mirror_ii']),
 'wunb': lambda: build('rduwunb.lean', 'wunb.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','20_Extremal.lean','60_Phi.lean','64_Block.lean','65_Three.lean','70_Unb.lean'], '', ['LPB1.wunb_above','LPB1.wunb_below','LPB1.wunb_formula_above','LPB1.wunb_formula_below']),
 'wlattice': lambda: build('rduwlattice.lean', 'wlattice.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','12_Quant.lean','20_Extremal.lean','60_Phi.lean','61_Cex.lean','64_Block.lean','65_Three.lean','67_Compact.lean','71_Lattice.lean'], '', ['LPB1.wlattice']),
 'wpieces': lambda: build('rduwpieces.lean', 'wpieces.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','20_Extremal.lean','60_Phi.lean','61_Cex.lean','64_Block.lean','66_PL.lean','72_Pieces.lean'], '', ['LPB1.wpieces_a','LPB1.wpieces_b','LPB1.wpieces_convex_a','LPB1.wpieces_convex_b']),
 'whalf': lambda: build('rduwhalf.lean', 'whalf.txt', PHI + ['20_Extremal.lean', '61_Cex.lean', '63_Wcex2.lean', '64_Block.lean', '66_PL.lean', '72_Pieces.lean', '73_Half.lean'], '', ['LPB1.whalf']),
 'smoothPL': lambda: build('rdusmoothPL.lean', 'smoothPL.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','50_Smooth.lean','74_SmoothPL.lean','75_SmoothPL2.lean'], '', ['LPB1.smoothing_general_PL']),
 'red': lambda: build('rdured.lean', 'red.txt', ['00_Defs.lean','05_Bridge.lean','10_Vec.lean','20_Extremal.lean','64_Block.lean','66_PL.lean','76_Red.lean'], '', ['LPB1.red_vertex']),
 'wfam': lambda: build('rduwfam.lean', 'wfam.txt', PHI + ['20_Extremal.lean', '61_Cex.lean', '64_Block.lean', '66_PL.lean', '72_Pieces.lean', '77_Fam.lean', '78_Fam2.lean', '79_Fam3.lean'], '', ['LPB1.wfam_a', 'LPB1.wfam_a_not_strong', 'LPB1.wfam_b', 'LPB1.wfam_b_not_strong']),
 'wR': lambda: build('rduwR.lean', 'wR.txt', PHI + ['20_Extremal.lean', '64_Block.lean', '66_PL.lean', '72_Pieces.lean', '81_WR.lean'], '', ['LPB1.wR_lower']),
 'wcts': lambda: build('rduwcts.lean', 'wcts.txt', PHI + ['12_Quant.lean', '20_Extremal.lean', '61_Cex.lean', '63_Wcex2.lean', '64_Block.lean', '65_Three.lean', '67_Compact.lean', '71_Lattice.lean', '82_Cts.lean', '83_Cts2.lean', '84_Cts3.lean'], '', ['LPB1.H1_props', 'LPB1.H2_props', 'LPB1.Hm_props', 'LPB1.gap_Hm', 'LPB1.wcts_not_WRA', 'LPB1.wcts_iii', 'LPB1.wcts_ii_le', 'LPB1.wcts_iii_cond']),
 'wcex2': lambda: build('rduwcex2.lean', 'wcex2.txt', PHI + ['61_Cex.lean', '63_Wcex2.lean'], '', ['LPB1.wcex2', 'LPB1.wcex3']),
}
FILES = dict(INSTANCES)
FILES.update(CLAIMS)
if __name__ == '__main__':
    for n in sys.argv[1:]:
        FILES[n]()
