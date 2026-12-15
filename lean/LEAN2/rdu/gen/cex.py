"""Emit src/62_Wcex.lean (rdu:wcex) and src/63_Wcex2.lean (rdu:wcex2) from the printed data."""
import os
from fractions import Fraction as F
D = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def r(q):
    q = F(q)
    return str(q.numerator) if q.denominator == 1 else f'({q.numerator}/{q.denominator})'

def inst(n, s2, c2, s3, c3, B, knots, vals, pa, A, pb, Bv, wa, wb, X, P, V, gapv, mean):
    """pa<pb jump points with phi = A, Bv attained at wa, wb; lottery X with masses P."""
    u, h, I = f'u{n}', f'h{n}', f'(Set.Icc 0 {B})'
    x, y, z = map(r, X); p, q, s = map(r, P)
    k0, k1, k2, k3 = map(r, knots); v = list(map(r, vals))
    t = f'''
noncomputable def {u} : ℝ → ℝ := max3 {s2} {c2} {s3} {c3}
noncomputable def {h} : ℝ → ℝ := step3 {r(pa)} {r(pb)} {r(A)} {r(Bv)}

lemma {u}_mono : StrictMono {u} := max3_strictMono (by norm_num) (by norm_num)

lemma {u}_pieces : (∀ t ∈ Set.Icc (0:ℝ) {k1}, {u} t = t) ∧
    (∀ t ∈ Set.Icc ({k1}:ℝ) {k2}, {u} t = {s2} * t - {c2}) ∧
    (∀ t ∈ Set.Icc ({k2}:ℝ) {k3}, {u} t = {s3} * t - {c3}) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;> obtain ⟨a, b⟩ := ht <;>
    have G := max3_ge {s2} {c2} {s3} {c3} t <;>
    rcases max3_cases {s2} {c2} {s3} {c3} t with e | e | e <;> unfold {u} <;>
    linarith [G.1, G.2.1, G.2.2]
'''
    for name, pp, val, w in (('a', pa, A, wa), ('b', pb, Bv, wb)):
        t += f'''
lemma {u}_bound_{name} (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ {B}) :
    {u} y + {r(val)} * ({u} x - {u} y) ≤ {u} (y + {r(pp)} * (x - y)) := by
  unfold {u}
  have Z := max3_ge {s2} {c2} {s3} {c3} (y + {r(pp)} * (x - y))
  have Y := max3_ge {s2} {c2} {s3} {c3} y
  have X := max3_ge {s2} {c2} {s3} {c3} x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases {s2} {c2} {s3} {c3} y with ey | ey | ey <;>
  rcases max3_cases {s2} {c2} {s3} {c3} x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma {u}_phi_{name} : phi {I} {u} {r(pp)} = {r(val)} := by
  have hI : IsInterval {I} := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn {u} {I} := {u}_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := {r(w[0])}) (x := {r(w[1])})
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr {u} max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 ({u}_mono hyx))]
    have := {u}_bound_{name} y x hy.1 hyx hx.2
    linarith
'''
    ssum = f'{p} + {q} + {s}'
    t += f'''
lemma X{n}_vec : IsVec 3 (v3 {x} {y} {z}) (v3 {p} {q} {s}) :=
  v3_isVec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The lottery of the statement: values `{x}, {y}, {z}` with probabilities `{p}, {q}, {s}`. -/
noncomputable def X{n} : Lottery := ofVec 3 (v3 {x} {y} {z}) (v3 {p} {q} {s}) X{n}_vec

theorem wcex{n} :
    -- the utility: continuous, strictly increasing, convex, piecewise linear with the stated knots
    IsUtility 0 {B} {u} ∧ ConvexOn ℝ Set.univ {u} ∧
    ({u} 0 = {v[0]} ∧ {u} {k1} = {v[1]} ∧ {u} {k2} = {v[2]} ∧ {u} {k3} = {v[3]}) ∧
    (∀ t ∈ Set.Icc (0:ℝ) {k1}, {u} t = t) ∧
    (∀ t ∈ Set.Icc ({k1}:ℝ) {k2}, {u} t = {s2} * t - {c2}) ∧
    (∀ t ∈ Set.Icc ({k2}:ℝ) {k3}, {u} t = {s3} * t - {c3}) ∧
    -- the weighting
    IsWeighting {h} ∧ (∀ s, ContinuousWithinAt {h} (Set.Ici s) s) ∧
    -- the binary bound
    phi {I} {u} {r(pa)} = {r(A)} ∧ phi {I} {u} {r(pb)} = {r(Bv)} ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, {h} p ≤ phi {I} {u} p) ∧ kWRA 2 0 {B} {u} {h} ∧
    -- the lottery
    X{n}.InI 0 {B} ∧ X{n}.supp.card ≤ 3 ∧ X{n}.mean = {r(mean)} ∧ V {u} {h} X{n} = {r(V)} ∧
    gap {u} {h} X{n} = {r(gapv)} ∧ gap {u} (phi {I} {u}) X{n} = {r(gapv)} ∧ 0 < gap {u} {h} X{n} ∧
    -- conclusions
    ¬ WRA 0 {B} {u} {h} ∧ ¬ StrongForm {I} {u} := by
  have hI : IsInterval {I} := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn {u} {I} := {u}_mono.strictMonoOn _
  have hw : IsWeighting {h} :=
    step3_isWeighting (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ea := {u}_phi_a
  have eb := {u}_phi_b
  have hle : ∀ p ∈ Set.Icc (0:ℝ) 1, {h} p ≤ phi {I} {u} p :=
    step3_le_phi hI hu (by norm_num) (by norm_num) (by norm_num) ea eb
  have hbin : kWRA 2 0 {B} {u} {h} := (two_WRA_iff hI hu hw).2 hle
  have hin : X{n}.InI 0 {B} := v3_in X{n}_vec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hmean : X{n}.mean = {r(mean)} := by
    unfold X{n}; rw [v3_mean]; norm_num
  have hVg : ∀ g : ℝ → ℝ, g 0 = 0 → g 1 = 1 → g {r(pa)} = {r(A)} → g {r(pb)} = {r(Bv)} →
      V {u} g X{n} = {r(V)} := by
    intro g g0 g1 ga gb
    unfold X{n}
    rw [v3_V X{n}_vec _ _ (by norm_num)]
    have e1 : ({q}:ℝ) + {s} = {r(pb)} := by norm_num
    have e2 : ({s}:ℝ) = {r(pa)} := by norm_num
    rw [e1, show g {s} = {r(A)} by rw [e2]; exact ga, g0, g1, gb]
    unfold {u} max3
    norm_num [max_def]
  have ha : {h} {r(pa)} = {r(A)} := by unfold {h} step3; norm_num
  have hb : {h} {r(pb)} = {r(Bv)} := by unfold {h} step3; norm_num
  have hV : V {u} {h} X{n} = {r(V)} := hVg _ hw.2.1 hw.2.2.1 ha hb
  have hum : {u} {r(mean)} = {r(F(V) - F(gapv))} := by unfold {u} max3; norm_num [max_def]
  have hgap : gap {u} {h} X{n} = {r(gapv)} := by
    unfold gap; rw [hV, hmean, hum]; norm_num
  have hgphi : gap {u} (phi {I} {u}) X{n} = {r(gapv)} := by
    unfold gap
    rw [hVg _ (phi_zero _ _) (phi_one _ _) ea eb, hmean, hum]; norm_num
  have hpos : 0 < gap {u} {h} X{n} := by rw [hgap]; norm_num
  have hnot : ¬ WRA 0 {B} {u} {h} := fun H => absurd (H X{n} hin) (not_le.2 hpos)
  refine ⟨⟨(max3_continuous _ _ _ _).continuousOn, hu⟩, max3_convex _ _ _ _, ?_,
    {u}_pieces.1, {u}_pieces.2.1, {u}_pieces.2.2, hw, step3_rightCont, ea, eb, hle, hbin, hin,
    v3_card X{n}_vec, hmean, hV, hgap, hgphi, hpos, hnot, fun H => ?_⟩
  · unfold {u} max3
    norm_num [max_def]
  · exact hnot ((H _ hw).2 hle)
'''
    return t

W1 = inst('1', 3, 2, 6, 17, 6, [0,1,5,6], [0,1,13,19], F(1,10), F(5,167), F(1,5), F(1,13),
          (F(4,9),6), (0,5), [0,4,6], [F(4,5),F(1,10),F(1,10)], F(2255,2171), F(84,2171), 1)
W2a = inst('2', 2, 1, 4, 15, 8, [0,1,7,8], [0,1,13,17], F(6,7), F(89,119), F(23,25), F(299,355),
          (0,8), (0,F(175,23)), [0,F(8,3),8], [F(2,25),F(11,175),F(6,7)], F(1663163,126735), F(5092,211225), F(3688,525))
W2b = inst('3', 3, 36, 11, 460, 60, [0,18,53,60], [0,18,123,200], F(33,40), F(9,16), F(19,20), F(2337,2920),
          (0,60), (0,F(1060,19)), [0,28,60], [F(1,20),F(1,8),F(33,40)], F(90459,730), F(669,730), 53)
open(os.path.join(D, 'src', '62_Wcex.lean'), 'w').write('namespace LPB1\n' + W1 + '\nend LPB1\n')
open(os.path.join(D, 'src', '63_Wcex2.lean'), 'w').write('namespace LPB1\n' + W2a + W2b + '\nend LPB1\n')
