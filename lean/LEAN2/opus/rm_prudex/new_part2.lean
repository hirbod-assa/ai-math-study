
/-! ## New, round 2 (opus, 11 Dec 2026): (ii) on every atomless space, and the utility definition of <=_3

Definitions (general probability space `P`, bounded measurable variables `Bdd`):
* `VaR P u X = inf {x : u <= P(X <= x)}` (the lower u-quantile) and
  `ES P α X = 1/(1-α) * ∫_α^1 VaR P u X du`: the claim's definition of ES_α.
* `IsExpectile P α X e` : `α E(X-e)_+ = (1-α) E(e-X)_+`; the claim's expectile is the unique such `e`.
* `U3 u` : u is three times differentiable (u, u', u'' differentiable on ℝ) with u', u'', u''' >= 0 on ℝ;
  `Le3U P X Y` : `E u(X) <= E u(Y)` for every `u` with `U3 u`: the claim's definition of `X <=_3 Y`.
Results:
* `es_violation`, `expectile_violation`: (ii) on every atomless space, every α (the finite witnesses
  `RmPrudEx.es_finite_violation`, `RmPrudEx.expectile_finite_violation` realised by a random label).
* `le3U_iff`: for bounded X, Y, `Le3U P X Y ↔ Le3 P X Y` (utility definition = stop-loss form).
  - stop-loss => utility: Taylor with integral remainder (`taylor3`, FTC applied to
    s ↦ u(s) + u'(s)(x-s) + u''(s)(x-s)^2/2) and Fubini (`fubK`); u''' is integrable on bounded
    intervals as a non-negative derivative (`intervalIntegral.integrableOn_deriv_of_nonneg`).
  - utility => stop-loss: u(x) = x, and v_ε(x) = ((x-t) + sqrt((x-t)^2+ε^2))^2/4, which is smooth with
    v_ε' = (z+r)^2/(2r), v_ε'' = (z+r)^2(2r-z)/(2r^3), v_ε''' = 3(r^2-z^2)^2/(2r^5) (z = x-t,
    r = sqrt(z^2+ε^2)), all >= 0, and (x-t)_+^2 <= v_ε(x) <= (x-t)_+^2 + ε(|x-t|+ε).
* `rm_prud_ex_i_U`, `rm_prud_ex_ii_U`, `rm_prud_ex_iii_U`: the proposition with the utility definition.
-/
noncomputable section
namespace RmPrudQ

open MeasureTheory Set Filter RmPrudP2 RmPrudP
open scoped Interval

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- lower quantile `VaR_u(X) = inf {x : P(X <= x) >= u}` -/
def VaR (u : ℝ) (X : Ω → ℝ) : ℝ := sInf {x : ℝ | u ≤ P.real {ω | X ω ≤ x}}

/-- `ES_α(X) = 1/(1-α) ∫_α^1 VaR_u(X) du` -/
def ES (α : ℝ) (X : Ω → ℝ) : ℝ := 1 / (1 - α) * ∫ u in α..1, VaR P u X

/-- `e` solves the expectile equation `α E(X-e)_+ = (1-α) E(e-X)_+` -/
def IsExpectile (α : ℝ) (X : Ω → ℝ) (e : ℝ) : Prop :=
  α * ∫ ω, max (X ω - e) 0 ∂P = (1 - α) * ∫ ω, max (e - X ω) 0 ∂P

/-- the utility class of rm.tex for n = 3 -/
def U3 (u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧ Differentiable ℝ (deriv (deriv u)) ∧
    ∀ x, 0 ≤ deriv u x ∧ 0 ≤ deriv (deriv u) x ∧ 0 ≤ deriv (deriv (deriv u)) x

/-- the claim's definition of `X <=_3 Y` -/
def Le3U (X Y : Ω → ℝ) : Prop := ∀ u : ℝ → ℝ, U3 u → ∫ ω, u (X ω) ∂P ≤ ∫ ω, u (Y ω) ∂P

variable {P}

/-! ### transfer of finite laws -/

theorem int_label2 {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) {w : Fin (n+1) → ℝ}
    (hZq : ∀ m, P.real (Z ⁻¹' {m}) = w m) (F : Fin (n+1) → ℝ) :
    ∫ ω, F (Z ω) ∂P = ∑ m, w m * F m := by
  rw [int_label hZ hZq]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem le3_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) {w : Fin (n+1) → ℝ}
    (hZq : ∀ m, P.real (Z ⁻¹' {m}) = w m) {x y : Fin (n+1) → ℝ} (h : RmPrudEx.Le3 w x y) :
    Le3 P (fun ω => x (Z ω)) (fun ω => y (Z ω)) := by
  refine ⟨?_, fun t => ?_⟩
  · have a1 : ∫ ω, x (Z ω) ∂P = ∑ m, w m * x m := int_label2 hZ hZq x
    have a2 : ∫ ω, y (Z ω) ∂P = ∑ m, w m * y m := int_label2 hZ hZq y
    show ∫ ω, x (Z ω) ∂P ≤ ∫ ω, y (Z ω) ∂P
    rw [a1, a2]; exact h.1
  · have a1 : ∫ ω, (max (x (Z ω) - t) 0) ^ 2 ∂P = ∑ m, w m * (max (x m - t) 0) ^ 2 :=
      int_label2 hZ hZq (fun m => (max (x m - t) 0) ^ 2)
    have a2 : ∫ ω, (max (y (Z ω) - t) 0) ^ 2 ∂P = ∑ m, w m * (max (y m - t) 0) ^ 2 :=
      int_label2 hZ hZq (fun m => (max (y m - t) 0) ^ 2)
    show ∫ ω, (max (x (Z ω) - t) 0) ^ 2 ∂P ≤ ∫ ω, (max (y (Z ω) - t) 0) ^ 2 ∂P
    rw [a1, a2]; exact h.2 t

theorem prob_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) {w : Fin (n+1) → ℝ}
    (hZq : ∀ m, P.real (Z ⁻¹' {m}) = w m) (f : Fin (n+1) → ℝ) (x : ℝ) :
    P.real {ω | f (Z ω) ≤ x} = ∑ i, if f i ≤ x then w i else 0 := by
  have h := AtomlessFinite.measureReal_label (μ := P) hZ {i | f i ≤ x}
  rw [show {ω | f (Z ω) ≤ x} = Z ⁻¹' {i | f i ≤ x} from rfl, h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hZq m]
  by_cases hm : f m ≤ x
  · simp [Set.indicator, hm]
  · simp [Set.indicator, hm]

/-- the lower quantile of a monotone function of a label -/
theorem var_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) {w : Fin (n+1) → ℝ}
    (hZq : ∀ m, P.real (Z ⁻¹' {m}) = w m) (hw : ∀ i, 0 ≤ w i) {f : Fin (n+1) → ℝ}
    (hf : Monotone f) (k : Fin (n+1)) {u : ℝ}
    (h1 : (∑ i, if i.val < k.val then w i else 0) < u)
    (h2 : u ≤ ∑ i, if i.val ≤ k.val then w i else 0) :
    VaR P u (fun ω => f (Z ω)) = f k := by
  apply IsLeast.csInf_eq
  refine ⟨?_, fun x hx => ?_⟩
  · show u ≤ P.real {ω | f (Z ω) ≤ f k}
    rw [prob_label hZ hZq]
    refine h2.trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : i.val ≤ k.val
    · rw [if_pos hi, if_pos (hf (Fin.le_iff_val_le_val.mpr hi))]
    · rw [if_neg hi]; split_ifs <;> linarith [hw i]
  · have hx' : u ≤ P.real {ω | f (Z ω) ≤ x} := hx
    rw [prob_label hZ hZq] at hx'
    by_contra hlt
    have hlt' : x < f k := lt_of_not_ge hlt
    have : (∑ i, if f i ≤ x then w i else 0) ≤ ∑ i, if i.val < k.val then w i else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : f i ≤ x
      · have hik : i.val < k.val := by
          by_contra hc
          have := hf (Fin.le_iff_val_le_val.mpr (le_of_not_gt hc))
          linarith
        rw [if_pos hi, if_pos hik]
      · rw [if_neg hi]; split_ifs <;> linarith [hw i]
    linarith

theorem piece {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (h : ∀ u ∈ Ioc a b, g u = c) :
    IntervalIntegrable g volume a b ∧ ∫ u in a..b, g u = (b - a) * c := by
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ι a b → g u = c :=
    Eventually.of_forall fun u hu => h u (by rwa [uIoc_of_le hab] at hu)
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hc : IntervalIntegrable (fun _ : ℝ => c) volume a b := continuous_const.intervalIntegrable a b
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hc).congr_fun
      (fun u hu => (h u hu).symm) measurableSet_Ioc
  · rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]

/-- ES of a monotone function of a six-point label whose upper block {3,4,5} has mass `1 - α` -/
theorem es_label {Z : Ω → Fin 6} (hZ : Measurable Z) {w : Fin 6 → ℝ}
    (hZq : ∀ m, P.real (Z ⁻¹' {m}) = w m) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {α : ℝ}
    (hcut : (∑ i, if 3 ≤ i.val then w i else 0) = 1 - α) {f : Fin 6 → ℝ} (hf : Monotone f) :
    ES P α (fun ω => f (Z ω)) = RmPrudEx.esAtCut α w f 3 := by
  have hs' : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1 := by
    rw [← hs, Fin.sum_univ_six]
  have hc' : w 3 + w 4 + w 5 = 1 - α := by
    rw [← hcut, Fin.sum_univ_six]; simp
  have hlt3 : (∑ i : Fin 6, if i.val < (3 : Fin 6).val then w i else 0) = w 0 + w 1 + w 2 := by
    rw [Fin.sum_univ_six]; simp
  have hle3 : (∑ i : Fin 6, if i.val ≤ (3 : Fin 6).val then w i else 0) = w 0 + w 1 + w 2 + w 3 := by
    rw [Fin.sum_univ_six]; simp
  have hlt4 : (∑ i : Fin 6, if i.val < (4 : Fin 6).val then w i else 0) = w 0 + w 1 + w 2 + w 3 := by
    rw [Fin.sum_univ_six]; simp
  have hle4 : (∑ i : Fin 6, if i.val ≤ (4 : Fin 6).val then w i else 0) =
      w 0 + w 1 + w 2 + w 3 + w 4 := by
    rw [Fin.sum_univ_six]; simp
  have hlt5 : (∑ i : Fin 6, if i.val < (5 : Fin 6).val then w i else 0) =
      w 0 + w 1 + w 2 + w 3 + w 4 := by
    rw [Fin.sum_univ_six]; simp
  have hle5 : (∑ i : Fin 6, if i.val ≤ (5 : Fin 6).val then w i else 0) = 1 := by
    rw [Fin.sum_univ_six]; simp; linarith
  have hnum : (∑ i : Fin 6, if 3 ≤ i.val then w i * f i else 0) = w 3 * f 3 + w 4 * f 4 + w 5 * f 5 := by
    rw [Fin.sum_univ_six]; simp
  have w3 := hw 3; have w4 := hw 4; have w5 := hw 5
  set b1 := α + w 3
  set b2 := α + w 3 + w 4
  obtain ⟨I1, e1⟩ := piece (g := fun u => VaR P u (fun ω => f (Z ω))) (c := f 3)
    (show α ≤ b1 by simp only [b1]; linarith) (fun u hu => var_label hZ hZq hw hf 3
      (by rw [hlt3]; linarith [hu.1]) (by rw [hle3]; simp only [b1] at hu; linarith [hu.2]))
  obtain ⟨I2, e2⟩ := piece (g := fun u => VaR P u (fun ω => f (Z ω))) (c := f 4)
    (show b1 ≤ b2 by simp only [b1, b2]; linarith) (fun u hu => var_label hZ hZq hw hf 4
      (by rw [hlt4]; simp only [b1] at hu; linarith [hu.1])
      (by rw [hle4]; simp only [b2] at hu; linarith [hu.2]))
  obtain ⟨I3, e3⟩ := piece (g := fun u => VaR P u (fun ω => f (Z ω))) (c := f 5)
    (show b2 ≤ 1 by simp only [b2]; linarith) (fun u hu => var_label hZ hZq hw hf 5
      (by rw [hlt5]; simp only [b2] at hu; linarith [hu.1]) (by rw [hle5]; exact hu.2))
  have hint : ∫ u in α..1, VaR P u (fun ω => f (Z ω)) = w 3 * f 3 + w 4 * f 4 + w 5 * f 5 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (I1.trans I2) I3,
      ← intervalIntegral.integral_add_adjacent_intervals I1 I2]
    try simp only at e1 e2 e3
    rw [e1, e2, e3]
    simp only [b1, b2]
    have : w 5 = 1 - α - w 3 - w 4 := by linarith
    rw [this]; ring
  unfold ES RmPrudEx.esAtCut
  rw [hint, hnum]; ring

/-- **(ii), ES: on every atomless space, for every α in (0,1), ES_α is not <=_3-consistent.** -/
theorem es_violation (ha : EqAtomless.Atomless P) {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ X Y : Ω → ℝ, Bdd X ∧ Bdd Y ∧ (Set.range X).Finite ∧ (Set.range Y).Finite ∧
      Le3 P X Y ∧ ES P α Y < ES P α X := by
  obtain ⟨w, x, y, hw, hs, hx, hy, hcut, hle, hlt⟩ := RmPrudEx.es_finite_violation hα hα'
  obtain ⟨Z, hZ, hZq⟩ := AtomlessFinite.exists_label (n := 5) ha w hw hs
  refine ⟨fun ω => x (Z ω), fun ω => y (Z ω), bdd_label hZ x, bdd_label hZ y,
    (Set.finite_range x).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩),
    (Set.finite_range y).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩),
    le3_label hZ hZq hle, ?_⟩
  rw [es_label hZ hZq hw hs hcut hx, es_label hZ hZq hw hs hcut hy]
  exact hlt

theorem isExpectile_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) {w : Fin (n+1) → ℝ}
    (hZq : ∀ m, P.real (Z ⁻¹' {m}) = w m) (a : ℝ) (x : Fin (n+1) → ℝ) (e : ℝ) :
    IsExpectile P a (fun ω => x (Z ω)) e ↔ RmPrudEx.expectileBalance a w x e = 0 := by
  have a1 : ∫ ω, max (x (Z ω) - e) 0 ∂P = ∑ m, w m * max (x m - e) 0 :=
    int_label2 hZ hZq (fun m => max (x m - e) 0)
  have a2 : ∫ ω, max (e - x (Z ω)) 0 ∂P = ∑ m, w m * max (e - x m) 0 :=
    int_label2 hZ hZq (fun m => max (e - x m) 0)
  have hb : RmPrudEx.expectileBalance a w x e =
      a * ∑ i, w i * max (x i - e) 0 - (1 - a) * ∑ i, w i * max (e - x i) 0 := by
    unfold RmPrudEx.expectileBalance
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  show a * ∫ ω, max (x (Z ω) - e) 0 ∂P = (1 - a) * ∫ ω, max (e - x (Z ω)) 0 ∂P ↔ _
  rw [a1, a2, hb]
  constructor <;> intro h <;> linarith

/-- **(ii), expectiles: on every atomless space, for every α in (1/2,1), the α-expectile (the unique
root of the expectile equation) is not <=_3-consistent.** -/
theorem expectile_violation (ha : EqAtomless.Atomless P) {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) :
    ∃ X Y : Ω → ℝ, Bdd X ∧ Bdd Y ∧ (Set.range X).Finite ∧ (Set.range Y).Finite ∧ Le3 P X Y ∧
      (∃! e, IsExpectile P α X e) ∧ (∃! e, IsExpectile P α Y e) ∧
      ∀ eX eY, IsExpectile P α X eX → IsExpectile P α Y eY → eY < eX := by
  obtain ⟨w, x, y, hw, hs, hle, ⟨eX0, hX0, uX⟩, ⟨eY0, hY0, uY⟩, e, he, hX2, hYe⟩ :=
    RmPrudEx.expectile_finite_violation h1 h2
  obtain ⟨Z, hZ, hZq⟩ := AtomlessFinite.exists_label (n := 4) ha w (fun i => (hw i).le) hs
  have iffX := fun r => isExpectile_label hZ hZq α x r
  have iffY := fun r => isExpectile_label hZ hZq α y r
  refine ⟨fun ω => x (Z ω), fun ω => y (Z ω), bdd_label hZ x, bdd_label hZ y,
    (Set.finite_range x).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩),
    (Set.finite_range y).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩),
    le3_label hZ hZq hle, ⟨eX0, (iffX _).2 hX0, fun r hr => uX r ((iffX r).1 hr)⟩,
    ⟨eY0, (iffY _).2 hY0, fun r hr => uY r ((iffY r).1 hr)⟩, fun a b hA hB => ?_⟩
  have ea : a = 2 := (uX a ((iffX a).1 hA)).trans (uX 2 hX2).symm
  have eb : b = e := (uY b ((iffY b).1 hB)).trans (uY e hYe).symm
  rw [ea, eb]; exact he

/-! ### stop-loss form => utility form -/

theorem int4 {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P)
    (A B C D : ℝ) :
    ∫ ω, (A + B * f ω + C * g ω + D * h ω) ∂P =
      A + B * ∫ ω, f ω ∂P + C * ∫ ω, g ω ∂P + D * ∫ ω, h ω ∂P := by
  have i1 : Integrable (fun ω => A + B * f ω) P := (integrable_const A).add (hf.const_mul B)
  have i2 : Integrable (fun ω => A + B * f ω + C * g ω) P := i1.add (hg.const_mul C)
  rw [integral_add i2 (hh.const_mul D), integral_add i1 (hg.const_mul C),
    integral_add (integrable_const A) (hf.const_mul B), integral_const, integral_const_mul,
    integral_const_mul, integral_const_mul, probReal_univ, one_smul]

/-- Fubini for a kernel `k >= 0` integrable on `(a, b]` against the order-2 stop-loss -/
theorem fubK {k : ℝ → ℝ} (hkm : Measurable k) {a b : ℝ} (hk : IntegrableOn k (Ioc a b))
    (hk0 : ∀ s ∈ Ioc a b, 0 ≤ k s) {Z : Ω → ℝ} (hZ : Bdd Z) :
    Integrable (fun ω => ∫ s in Ioc a b, k s * (max (Z ω - s) 0) ^ 2) P ∧
    ∫ ω, (∫ s in Ioc a b, k s * (max (Z ω - s) 0) ^ 2) ∂P =
      ∫ s in Ioc a b, k s * ∫ ω, (max (Z ω - s) 0) ^ 2 ∂P ∧
    IntegrableOn (fun s => k s * ∫ ω, (max (Z ω - s) 0) ^ 2 ∂P) (Ioc a b) := by
  obtain ⟨hZm, K, hK⟩ := hZ
  set ν : Measure ℝ := volume.restrict (Ioc a b)
  set F : Ω → ℝ → ℝ := fun ω s => k s * (max (Z ω - s) 0) ^ 2
  have hFm : Measurable (Function.uncurry F) :=
    (hkm.comp measurable_snd).mul
      ((((hZm.comp measurable_fst).sub measurable_snd).max measurable_const).pow_const 2)
  have hmem : ∀ᵐ z ∂(P.prod ν), z.2 ∈ Ioc a b :=
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν)).ae
      (ae_restrict_mem measurableSet_Ioc)
  have hFi : Integrable (Function.uncurry F) (P.prod ν) := by
    refine Integrable.mono' ((integrable_const ((max (K - a) 0) ^ 2)).mul_prod hk)
      hFm.aestronglyMeasurable ?_
    filter_upwards [hmem] with z hz
    have hk0' := hk0 z.2 hz
    have hb : (max (Z z.1 - z.2) 0) ^ 2 ≤ (max (K - a) 0) ^ 2 := by
      apply pow_le_pow_left₀ (le_max_right _ _)
      apply max_le_max _ le_rfl
      linarith [(abs_le.mp (hK z.1)).2, hz.1]
    simp only [Function.uncurry, F, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hk0' (sq_nonneg _))]
    nlinarith
  have hinner : ∀ s, ∫ ω, F ω s ∂P = k s * ∫ ω, (max (Z ω - s) 0) ^ 2 ∂P :=
    fun s => integral_const_mul _ _
  refine ⟨hFi.integral_prod_left, ?_, ?_⟩
  · rw [integral_integral_swap hFi]
    exact integral_congr_ae (Eventually.of_forall hinner)
  · exact hFi.integral_prod_right.congr (Eventually.of_forall hinner)

/-- Taylor's formula with integral remainder on `[a, b]` for `u` in the class `U3` -/
theorem taylor3 {u : ℝ → ℝ} (hu : U3 u) {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    u x = u a + deriv u a * (x - a) + deriv (deriv u) a / 2 * (x - a) ^ 2 +
      1 / 2 * ∫ s in Ioc a b, deriv (deriv (deriv u)) s * (max (x - s) 0) ^ 2 := by
  obtain ⟨h0, h1, h2, hpos⟩ := hu
  set d1 := deriv u
  set d2 := deriv d1
  set d3 := deriv d2
  have D0 : ∀ s, HasDerivAt u (d1 s) s := fun s => (h0 s).hasDerivAt
  have D1 : ∀ s, HasDerivAt d1 (d2 s) s := fun s => (h1 s).hasDerivAt
  have D2 : ∀ s, HasDerivAt d2 (d3 s) s := fun s => (h2 s).hasDerivAt
  have hab : a ≤ b := hax.trans hxb
  have i3 : IntervalIntegrable d3 volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (intervalIntegral.integrableOn_deriv_of_nonneg h2.continuous.continuousOn (fun s _ => D2 s)
        (fun s _ => (hpos s).2.2))
  have ig : ∀ c d : ℝ, a ≤ c → d ≤ b → c ≤ d →
      IntervalIntegrable (fun s => d3 s * (max (x - s) 0) ^ 2) volume c d := by
    intro c d hc hd hcd
    exact (i3.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Icc_subset_Icc hc hd)).mul_continuousOn
      (by fun_prop)
  have hφ : ∀ s, HasDerivAt (fun s => u s + (d1 s * (x - s) + d2 s * (x - s) ^ 2 / 2))
      (d3 s * (x - s) ^ 2 / 2) s := by
    intro s
    have hl := (hasDerivAt_id' s).const_sub x
    have := (D0 s).add (((D1 s).mul hl).add (((D2 s).mul (hl.fun_pow 2)).div_const 2))
    convert this using 1
    norm_num
    ring
  have i3x : IntervalIntegrable (fun s => d3 s * (x - s) ^ 2 / 2) volume a x :=
    ((i3.mono_set (by rw [uIcc_of_le hax, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hxb)).mul_continuousOn
      (by fun_prop)).div_const 2
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ s) i3x
  have split : ∫ s in Ioc a b, d3 s * (max (x - s) 0) ^ 2 = ∫ s in a..x, d3 s * (x - s) ^ 2 := by
    rw [← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_add_adjacent_intervals (b := x) (ig a x le_rfl hxb hax)
        (ig x b hax le_rfl hxb)]
    have z2 : ∫ s in x..b, d3 s * (max (x - s) 0) ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le hxb,
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ))]
      · simp
      · intro s hs
        have : max (x - s) 0 = 0 := max_eq_right (by linarith [hs.1])
        simp [this]
    rw [z2, add_zero]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hax] at hs
    simp only
    rw [max_eq_left (by linarith [hs.2])]
  have e : ∫ s in a..x, d3 s * (x - s) ^ 2 / 2 = (∫ s in a..x, d3 s * (x - s) ^ 2) / 2 :=
    intervalIntegral.integral_div _ _
  rw [e] at ftc
  rw [split]
  linear_combination (-1 : ℝ) * ftc

/-- **stop-loss form implies the utility definition (bounded variables)** -/
theorem le3U_of_le3 {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : Le3 P X Y) : Le3U P X Y := by
  intro u hu
  obtain ⟨KX, hKX⟩ := hX.2
  obtain ⟨KY, hKY⟩ := hY.2
  set b := |KX| + |KY|
  set a := -b
  have hXa : ∀ ω, a ≤ X ω ∧ X ω ≤ b := fun ω => by
    have := abs_le.mp (hKX ω); have := le_abs_self KX; have := abs_nonneg KY
    simp only [a, b]; constructor <;> linarith
  have hYa : ∀ ω, a ≤ Y ω ∧ Y ω ≤ b := fun ω => by
    have := abs_le.mp (hKY ω); have := le_abs_self KY; have := abs_nonneg KX
    simp only [a, b]; constructor <;> linarith
  set d3 := deriv (deriv (deriv u))
  have hk0 : ∀ s ∈ Ioc a b, 0 ≤ d3 s := fun s _ => (hu.2.2.2 s).2.2
  have hab : a ≤ b := by simp only [a, b]; have := abs_nonneg KX; have := abs_nonneg KY; linarith
  have hk : IntegrableOn d3 (Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hu.2.2.1.continuous.continuousOn
      (fun s _ => (hu.2.2.1 s).hasDerivAt) (fun s _ => (hu.2.2.2 s).2.2)
  have hkm : Measurable d3 := measurable_deriv _
  have rep : ∀ Z : Ω → ℝ, Bdd Z → (∀ ω, a ≤ Z ω ∧ Z ω ≤ b) →
      ∫ ω, u (Z ω) ∂P = (u a - deriv u a * a) + deriv u a * ∫ ω, Z ω ∂P +
        deriv (deriv u) a / 2 * ∫ ω, (max (Z ω - a) 0) ^ 2 ∂P +
        1 / 2 * ∫ s in Ioc a b, d3 s * ∫ ω, (max (Z ω - s) 0) ^ 2 ∂P := by
    intro Z hZ hZa
    obtain ⟨iI, eI, -⟩ := fubK (P := P) hkm hk hk0 hZ
    have hpt : ∀ ω, u (Z ω) = (u a - deriv u a * a) + deriv u a * Z ω +
        deriv (deriv u) a / 2 * (max (Z ω - a) 0) ^ 2 +
        1 / 2 * ∫ s in Ioc a b, d3 s * (max (Z ω - s) 0) ^ 2 := by
      intro ω
      rw [taylor3 hu (hZa ω).1 (hZa ω).2, max_eq_left (by linarith [(hZa ω).1])]
      ring
    rw [integral_congr_ae (Eventually.of_forall hpt), ← eI]
    exact int4 (f := fun ω => Z ω) (g := fun ω => (max (Z ω - a) 0) ^ 2)
      (h := fun ω => ∫ s in Ioc a b, d3 s * (max (Z ω - s) 0) ^ 2)
      (intg1 hZ id continuous_id) (intg1 hZ (fun z => (max (z - a) 0) ^ 2) (by fun_prop)) iI _ _ _ _
  rw [rep X hX hXa, rep Y hY hYa]
  obtain ⟨-, -, iSX⟩ := fubK (P := P) hkm hk hk0 hX
  obtain ⟨-, -, iSY⟩ := fubK (P := P) hkm hk hk0 hY
  have m3 : ∫ s in Ioc a b, d3 s * ∫ ω, (max (X ω - s) 0) ^ 2 ∂P ≤
      ∫ s in Ioc a b, d3 s * ∫ ω, (max (Y ω - s) 0) ^ 2 ∂P :=
    setIntegral_mono_on iSX iSY measurableSet_Ioc fun s hs =>
      mul_le_mul_of_nonneg_left (h.2 s) (hk0 s hs)
  have p1 := (hu.2.2.2 a).1
  have p2 : 0 ≤ deriv (deriv u) a / 2 := by have := (hu.2.2.2 a).2.1; positivity
  nlinarith [mul_le_mul_of_nonneg_left h.1 p1, mul_le_mul_of_nonneg_left (h.2 a) p2]

/-! ### utility form => stop-loss form -/

theorem U3_id : U3 (fun x : ℝ => x) := by
  have e1 : deriv (fun x : ℝ => x) = fun _ => 1 := deriv_id''
  have e2 : deriv (fun _ : ℝ => (1:ℝ)) = fun _ => 0 := deriv_const' (1:ℝ)
  have e3 : deriv (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := deriv_const' (0:ℝ)
  refine ⟨fun x => (hasDerivAt_id' x).differentiableAt, ?_, ?_, fun x => ?_⟩
  · rw [e1]; exact differentiable_const _
  · rw [e1, e2]; exact differentiable_const _
  · rw [e1, e2, e3]; norm_num

def rr (ε t x : ℝ) : ℝ := √((x - t) ^ 2 + ε ^ 2)
def v0 (ε t x : ℝ) : ℝ := ((x - t) + rr ε t x) ^ 2 / 4
def v1 (ε t x : ℝ) : ℝ := ((x - t) + rr ε t x) ^ 2 / (2 * rr ε t x)
def v2 (ε t x : ℝ) : ℝ := 1 + 3 * (x - t) / (2 * rr ε t x) - (x - t) ^ 3 / (2 * rr ε t x ^ 3)
def v3 (ε t x : ℝ) : ℝ := 3 * (rr ε t x ^ 2 - (x - t) ^ 2) ^ 2 / (2 * rr ε t x ^ 5)

variable {ε t : ℝ}

theorem rr_pos (hε : 0 < ε) (x : ℝ) : 0 < rr ε t x := Real.sqrt_pos.mpr (by positivity)

theorem rr_ge (x : ℝ) : |x - t| ≤ rr ε t x := Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])

theorem rr_le (hε : 0 ≤ ε) (x : ℝ) : rr ε t x ≤ |x - t| + ε := by
  unfold rr
  rw [show |x - t| + ε = √((|x - t| + ε) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_abs (x - t), abs_nonneg (x - t)]

theorem hasDerivAt_rr (hε : 0 < ε) (x : ℝ) : HasDerivAt (rr ε t) ((x - t) / rr ε t x) x := by
  have h1 : HasDerivAt (fun y => (y - t) ^ 2 + ε ^ 2) (2 * (x - t)) x := by
    have := (((hasDerivAt_id' x).sub_const t).fun_pow 2).add_const (ε ^ 2)
    convert this using 1
    norm_num
  have h2 := h1.sqrt (by positivity : (x - t) ^ 2 + ε ^ 2 ≠ 0)
  have hp := rr_pos (t := t) hε x
  convert h2 using 1
  · rfl
  show (x - t) / rr ε t x = 2 * (x - t) / (2 * rr ε t x)
  rw [mul_div_mul_left _ _ two_ne_zero]

theorem hasDerivAt_v0 (hε : 0 < ε) (x : ℝ) : HasDerivAt (v0 ε t) (v1 ε t x) x := by
  have hr := hasDerivAt_rr (t := t) hε x
  have hp := rr_pos (t := t) hε x
  have := ((((hasDerivAt_id' x).sub_const t).add hr).fun_pow 2).div_const 4
  convert this using 1
  · funext y; rfl
  · unfold v1
    try simp only [Pi.add_apply, Pi.div_apply, Pi.sub_apply]
    norm_num
    field_simp
    try ring

theorem hasDerivAt_v1 (hε : 0 < ε) (x : ℝ) : HasDerivAt (v1 ε t) (v2 ε t x) x := by
  have hr := hasDerivAt_rr (t := t) hε x
  have hp := rr_pos (t := t) hε x
  have := ((((hasDerivAt_id' x).sub_const t).add hr).fun_pow 2).div (hr.const_mul 2) (by positivity)
  convert this using 1
  · funext y; rfl
  · unfold v2
    try simp only [Pi.add_apply, Pi.div_apply, Pi.sub_apply]
    norm_num
    field_simp
    try ring

theorem hasDerivAt_v2 (hε : 0 < ε) (x : ℝ) : HasDerivAt (v2 ε t) (v3 ε t x) x := by
  have hr := hasDerivAt_rr (t := t) hε x
  have hp := rr_pos (t := t) hε x
  have hz := (hasDerivAt_id' x).sub_const t
  have := ((((hz.const_mul 3).div (hr.const_mul 2) (by positivity)).const_add 1).sub
    ((hz.fun_pow 3).div ((hr.fun_pow 3).const_mul 2) (by positivity)))
  convert this using 1
  · funext y; rfl
  · unfold v3
    try simp only [Pi.add_apply, Pi.div_apply, Pi.sub_apply]
    norm_num
    field_simp
    try ring

theorem v1_nonneg (hε : 0 < ε) (x : ℝ) : 0 ≤ v1 ε t x :=
  div_nonneg (sq_nonneg _) (by have := rr_pos (t := t) hε x; positivity)

theorem v2_nonneg (hε : 0 < ε) (x : ℝ) : 0 ≤ v2 ε t x := by
  have hp := rr_pos (t := t) hε x
  have hg := rr_ge (ε := ε) (t := t) x
  have e : v2 ε t x = ((x - t) + rr ε t x) ^ 2 * (2 * rr ε t x - (x - t)) / (2 * rr ε t x ^ 3) := by
    unfold v2; field_simp; ring
  rw [e]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (sq_nonneg _)
  linarith [le_abs_self (x - t)]

theorem v3_nonneg (hε : 0 < ε) (x : ℝ) : 0 ≤ v3 ε t x :=
  div_nonneg (by positivity) (by have := rr_pos (t := t) hε x; positivity)

theorem U3_v0 (hε : 0 < ε) : U3 (v0 ε t) := by
  have d0 : deriv (v0 ε t) = v1 ε t := funext fun x => (hasDerivAt_v0 hε x).deriv
  have d1 : deriv (v1 ε t) = v2 ε t := funext fun x => (hasDerivAt_v1 hε x).deriv
  have d2 : deriv (v2 ε t) = v3 ε t := funext fun x => (hasDerivAt_v2 hε x).deriv
  refine ⟨fun x => (hasDerivAt_v0 hε x).differentiableAt, ?_, ?_, fun x => ?_⟩
  · rw [d0]; exact fun x => (hasDerivAt_v1 hε x).differentiableAt
  · rw [d0, d1]; exact fun x => (hasDerivAt_v2 hε x).differentiableAt
  · rw [d0, d1, d2]; exact ⟨v1_nonneg hε x, v2_nonneg hε x, v3_nonneg hε x⟩

theorem v0_bounds (hε : 0 < ε) (x : ℝ) :
    (max (x - t) 0) ^ 2 ≤ v0 ε t x ∧ v0 ε t x ≤ (max (x - t) 0) ^ 2 + ε * (|x - t| + ε) := by
  have hge := rr_ge (ε := ε) (t := t) x
  have hle := rr_le (t := t) hε.le x
  have hv : v0 ε t x = (((x - t) + rr ε t x) / 2) ^ 2 := by unfold v0; ring
  rw [hv]
  set z := x - t
  set r := rr ε t x
  have hm0 : 0 ≤ max z 0 := le_max_right _ _
  have hmz : max z 0 ≤ |z| := max_le (le_abs_self z) (abs_nonneg z)
  have h1 : max z 0 ≤ (z + r) / 2 := by
    apply max_le <;> linarith [le_abs_self z, neg_abs_le z]
  have h2 : (z + r) / 2 ≤ max z 0 + ε / 2 := by
    rcases le_total 0 z with hz | hz
    · have := abs_of_nonneg hz; have := max_eq_left hz; linarith
    · have := abs_of_nonpos hz; have := max_eq_right hz; linarith
  refine ⟨pow_le_pow_left₀ hm0 h1 2, ?_⟩
  have hprod : ((z + r) / 2 - max z 0) * ((z + r) / 2 + max z 0) ≤ (ε / 2) * (2 * |z| + ε / 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith [sq_nonneg ε, abs_nonneg z]

/-- **the utility definition implies the stop-loss form (bounded variables)** -/
theorem le3_of_le3U {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : Le3U P X Y) : Le3 P X Y := by
  refine ⟨h _ U3_id, fun t => ?_⟩
  obtain ⟨KY, hKY⟩ := hY.2
  set B := |KY| + |t|
  have hB : 0 ≤ B := by positivity
  by_contra hcon
  have hlt : ∫ ω, (max (Y ω - t) 0) ^ 2 ∂P < ∫ ω, (max (X ω - t) 0) ^ 2 ∂P := lt_of_not_ge hcon
  set δ := ∫ ω, (max (X ω - t) 0) ^ 2 ∂P - ∫ ω, (max (Y ω - t) 0) ^ 2 ∂P
  have hδ : 0 < δ := by simp only [δ]; linarith
  set ε := min 1 (δ / (2 * (B + 1)))
  have hε : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεB : ε * (B + 1) ≤ δ / 2 := by
    have := min_le_right 1 (δ / (2 * (B + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hcont : Continuous (v0 ε t) :=
    (show Differentiable ℝ (v0 ε t) from fun x => (hasDerivAt_v0 hε x).differentiableAt).continuous
  have hu := h _ (U3_v0 (t := t) hε)
  have iX : ∫ ω, (max (X ω - t) 0) ^ 2 ∂P ≤ ∫ ω, v0 ε t (X ω) ∂P :=
    integral_mono (intg1 hX (fun x => (max (x - t) 0) ^ 2) (by fun_prop)) (intg1 hX _ hcont)
      (fun ω => (v0_bounds hε _).1)
  have iY : ∫ ω, v0 ε t (Y ω) ∂P ≤ ∫ ω, ((max (Y ω - t) 0) ^ 2 + ε * (B + 1)) ∂P := by
    refine integral_mono (intg1 hY _ hcont)
      ((intg1 hY (fun x => (max (x - t) 0) ^ 2) (by fun_prop)).add (integrable_const _)) fun ω => ?_
    refine (v0_bounds hε _).2.trans ?_
    have hYt : |Y ω - t| ≤ B := by
      have := abs_le.mp (hKY ω); have := le_abs_self KY; have := le_abs_self t
      have := neg_abs_le t
      exact abs_le.mpr ⟨by simp only [B]; linarith, by simp only [B]; linarith⟩
    have : ε * (|Y ω - t| + ε) ≤ ε * (B + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  rw [integral_add (intg1 hY (fun x => (max (x - t) 0) ^ 2) (by fun_prop)) (integrable_const _),
    integral_const, probReal_univ, one_smul] at iY
  simp only [δ] at hεB
  linarith

/-- **for bounded variables the utility definition of <=_3 (rm.tex) is equivalent to the stop-loss form** -/
theorem le3U_iff {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) : Le3U P X Y ↔ Le3 P X Y :=
  ⟨le3_of_le3U hX hY, le3U_of_le3 hX hY⟩

/-! ### the proposition with the utility definition -/

/-- **rm:prud:ex (i), utility definition of <=_3.** -/
theorem rm_prud_ex_i_U (ha : EqAtomless.Atomless P) :
    (∀ p c : ℝ, 2 ≤ p → 0 ≤ c → c ≤ 1 →
      (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → rhoP P p c X = rhoP P p c Y) ∧
      (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
        rhoP P p c (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * rhoP P p c X + (1 - l) * rhoP P p c Y) ∧
      (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → rhoP P p c X ≤ rhoP P p c Y) ∧
      (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, rhoP P p c (fun ω => X ω + m) = rhoP P p c X + m) ∧
      (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3U P X Y → rhoP P p c X ≤ rhoP P p c Y)) ∧
    (∀ p c : ℝ, 1 ≤ p → p < 2 → 0 < c →
      ∃ X Y : Ω → ℝ, Bdd X ∧ Bdd Y ∧ (Set.range X).Finite ∧ (Set.range Y).Finite ∧
        Le3U P X Y ∧ rhoP P p c Y < rhoP P p c X) := by
  refine ⟨fun p c hp hc0 hc1 => ?_, fun p c hp1 hp2 hc => ?_⟩
  · obtain ⟨a, b, d, e, f⟩ := rhoP_S_consistent (P := P) hp hc0 hc1
    exact ⟨a, b, d, e, fun X Y hX hY h => f X Y hX hY (le3_of_le3U hX hY h)⟩
  · obtain ⟨X, Y, hX, hY, fX, fY, h, hr⟩ := rhoP_not_consistent ha hp1 hp2 hc
    exact ⟨X, Y, hX, hY, fX, fY, le3U_of_le3 hX hY h, hr⟩

/-- **rm:prud:ex (ii), utility definition of <=_3, on every atomless space.** -/
theorem rm_prud_ex_ii_U (ha : EqAtomless.Atomless P) :
    (∀ α : ℝ, 0 < α → α < 1 →
      ∃ X Y : Ω → ℝ, Bdd X ∧ Bdd Y ∧ (Set.range X).Finite ∧ (Set.range Y).Finite ∧
        Le3U P X Y ∧ ES P α Y < ES P α X) ∧
    (∀ α : ℝ, 1/2 < α → α < 1 →
      ∃ X Y : Ω → ℝ, Bdd X ∧ Bdd Y ∧ (Set.range X).Finite ∧ (Set.range Y).Finite ∧ Le3U P X Y ∧
        (∃! e, IsExpectile P α X e) ∧ (∃! e, IsExpectile P α Y e) ∧
        ∀ eX eY, IsExpectile P α X eX → IsExpectile P α Y eY → eY < eX) := by
  refine ⟨fun α h1 h2 => ?_, fun α h1 h2 => ?_⟩
  · obtain ⟨X, Y, hX, hY, fX, fY, h, hr⟩ := es_violation ha h1 h2
    exact ⟨X, Y, hX, hY, fX, fY, le3U_of_le3 hX hY h, hr⟩
  · obtain ⟨X, Y, hX, hY, fX, fY, h, hr⟩ := expectile_violation ha h1 h2
    exact ⟨X, Y, hX, hY, fX, fY, le3U_of_le3 hX hY h, hr⟩

/-- **rm:prud:ex (iii), utility definition of <=_3.** -/
theorem rm_prud_ex_iii_U (ha : EqAtomless.Atomless P) :
    let ρ : (Ω → ℝ) → ℝ := fun X => min (rho1 P X) (rhoP P 2 1 X)
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → ρ X = ρ Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → ρ X ≤ ρ Y) ∧
    (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, ρ (fun ω => X ω + m) = ρ X + m) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3U P X Y → ρ X ≤ ρ Y) ∧
    ∃ X : Ω → ℝ, Bdd X ∧ (Set.range X).Finite ∧
      ¬ ∃ W : Ω → ℝ, Integrable W P ∧
        ∀ Y : Ω → ℝ, Bdd Y → ρ X + ∫ ω, W ω * (Y ω - X ω) ∂P ≤ ρ Y := by
  intro ρ
  have H := rm_prud_ex_iii (P := P) ha
  obtain ⟨a, b, c, d, e⟩ := H
  exact ⟨a, b, c, fun X Y hX hY h => d X Y hX hY (le3_of_le3U hX hY h), e⟩

end RmPrudQ
end

#print axioms RmPrudQ.es_violation
#print axioms RmPrudQ.expectile_violation
#print axioms RmPrudQ.le3U_iff
#print axioms RmPrudQ.rm_prud_ex_i_U
#print axioms RmPrudQ.rm_prud_ex_ii_U
#print axioms RmPrudQ.rm_prud_ex_iii_U
