
/-! ## New (opus, 11 Dec 2026): part (i) for every p >= 2 and the negative part of (i) for every 1 <= p < 2

Definitions (general probability space `P`, bounded measurable variables `Bdd`, as in RmPrudP2 above):
* `Np P p f = (∫ f^p)^(1/p)` (real `rpow`), used for `f >= 0`, so `Np P p f = ‖f‖_p`.
* `SDp P p X = Np P p ((X - E X)_+)` and `rhoP P p c X = E X + c * SDp P p X`: exactly
  `ρ_{p,c}(X) = E X + c ‖(X - E X)_+‖_p` of the claim.
* `<=_3` is `RmPrudP2.Le3`: `E X <= E Y` and `E(X-t)_+^2 <= E(Y-t)_+^2` for all `t`. This is the stop-loss
  form that the claim states as a fact for bounded variables; the utility definition and that
  equivalence are NOT formalised (same convention as the files copied above).
Results:
* `rhoP_S_consistent` (any probability space, p >= 2, 0 <= c <= 1): law-invariant, convex, monotone,
  cash-additive, <=_3-consistent. The step from the order-2 stop-loss to order p is
  `stoploss_p_le`: for p > 2, `(x-t)_+^p = C ∫_t^M (s-t)^(p-3) (x-s)_+^2 ds` with
  `C = p(p-1)(p-2)/2` (`kernel`), and Fubini.
* `rhoP_S` : (S) holds for every p >= 1, 0 <= c <= 1 (convexity by Minkowski from Mathlib's
  `eLpNorm_add_le`).
* `rhoP_not_consistent` (any atomless space, 1 <= p < 2, c > 0): explicit bounded simple X, Y with
  X <=_3 Y and rho_{p,c}(Y) < rho_{p,c}(X). For p in (1,2): five atoms, weights (1/2,1/8,1/8,1/8,1/8),
  X = (-3/2,0,2,2,2), Y = (-3/2,1,1,1,3) (equal means 0, equal variances; the block {0,2,2,2} vs
  {1,1,1,3} is the prudence lottery), and rho(X) > rho(Y) iff 3*2^p > 3 + 3^p, which is strict
  concavity of y^(p-1). For p = 1: the document's pair (0,1,3,4) vs (0,7/6,5/2,13/3).
-/
noncomputable section
namespace RmPrudP

open MeasureTheory Set Filter RmPrudP2

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def Np (p : ℝ) (f : Ω → ℝ) : ℝ := (∫ ω, f ω ^ p ∂P) ^ (1 / p)

def SDp (p : ℝ) (X : Ω → ℝ) : ℝ := Np P p (fun ω => max (X ω - ∫ ω', X ω' ∂P) 0)

/-- `ρ_{p,c}(X) = E X + c ‖(X - E X)_+‖_p` -/
def rhoP (p c : ℝ) (X : Ω → ℝ) : ℝ := ∫ ω, X ω ∂P + c * SDp P p X

variable {P}

/-! ### L^p facts for non-negative bounded variables -/

theorem intg_rpow {f : Ω → ℝ} (hf : Bdd f) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω => f ω ^ p) P :=
  intg1 hf (fun x => x ^ p) (Real.continuous_rpow_const hp)

theorem Np_nonneg (p : ℝ) (f : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) : 0 ≤ Np P p f :=
  Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (hf0 ω) _) _

theorem Np_mono {p : ℝ} (hp : 0 < p) {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) (hf0 : ∀ ω, 0 ≤ f ω)
    (hfg : ∀ ω, f ω ≤ g ω) : Np P p f ≤ Np P p g := by
  unfold Np
  apply Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (hf0 ω) _) _ (by positivity)
  exact integral_mono (intg_rpow hf hp.le) (intg_rpow hg hp.le)
    (fun ω => Real.rpow_le_rpow (hf0 ω) (hfg ω) hp.le)

theorem Np_smul {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 ≤ a) :
    Np P p (fun ω => a * f ω) = a * Np P p f := by
  unfold Np
  have e : (fun ω => (a * f ω) ^ p) = fun ω => a ^ p * f ω ^ p := by
    funext ω; rw [Real.mul_rpow ha (hf0 ω)]
  rw [e, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg ha _) (integral_nonneg fun ω => Real.rpow_nonneg (hf0 ω) _),
    one_div, Real.rpow_rpow_inv ha hp.ne']

theorem Np_const {p : ℝ} (hp : 0 < p) {d : ℝ} (hd : 0 ≤ d) : Np P p (fun _ => d) = d := by
  unfold Np
  rw [integral_const, probReal_univ, one_smul, one_div, Real.rpow_rpow_inv hd hp.ne']

theorem eLpNorm_eq_Np {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf : Bdd f) (hf0 : ∀ ω, 0 ≤ f ω) :
    eLpNorm f (ENNReal.ofReal p) P = ENNReal.ofReal (Np P p f) := by
  obtain ⟨hfm, K, hK⟩ := hf
  have hm : MemLp f (ENNReal.ofReal p) P :=
    MemLp.of_bound hfm.aestronglyMeasurable K
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hK ω)
  rw [hm.eLpNorm_eq_integral_rpow_norm (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, Np, one_div]
  congr 3
  funext ω
  rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]

/-- Minkowski in L^p, p >= 1, for non-negative bounded variables -/
theorem Np_add {p : ℝ} (hp : 1 ≤ p) {f g : Ω → ℝ} (hf : Bdd f) (hg : Bdd g) (hf0 : ∀ ω, 0 ≤ f ω)
    (hg0 : ∀ ω, 0 ≤ g ω) : Np P p (fun ω => f ω + g ω) ≤ Np P p f + Np P p g := by
  have hp0 : 0 < p := by linarith
  have h := eLpNorm_add_le (μ := P) (f := f) (g := g) (ENNReal.one_le_ofReal.mpr hp)
  have hfg : (f + g) = fun ω => f ω + g ω := rfl
  rw [hfg, eLpNorm_eq_Np hp0 (bdd_add hf hg) (fun ω => add_nonneg (hf0 ω) (hg0 ω)),
    eLpNorm_eq_Np hp0 hf hf0, eLpNorm_eq_Np hp0 hg hg0,
    ← ENNReal.ofReal_add (Np_nonneg p f hf0) (Np_nonneg p g hg0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Np_nonneg p f hf0) (Np_nonneg p g hg0))).1 h

/-! ### the kernel identity and the order-p stop-loss inequality -/

/-- `∫_0^a u^(p-3) (a-u)^2 du = 2 a^p / (p(p-1)(p-2))` for `p > 2`, `a >= 0` -/
theorem kernel0 {p : ℝ} (hp : 2 < p) {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in (0:ℝ)..a, u ^ (p - 3) * (a - u) ^ 2 = 2 / (p * (p - 1) * (p - 2)) * a ^ p := by
  have e : ∀ u ∈ uIcc (0:ℝ) a, u ^ (p - 3) * (a - u) ^ 2 =
      a ^ 2 * u ^ (p - 3) - (2 * a) * u ^ (p - 2) + u ^ (p - 1) := by
    intro u hu
    rw [uIcc_of_le ha] at hu
    have hu0 : 0 ≤ u := hu.1
    have h1 : u ^ (p - 2) = u ^ (p - 3) * u := by
      rw [show p - 2 = (p - 3) + 1 by ring, Real.rpow_add' hu0 (by linarith), Real.rpow_one]
    have h2 : u ^ (p - 1) = u ^ (p - 3) * u ^ 2 := by
      rw [show p - 1 = (p - 3) + 2 by ring, Real.rpow_add' hu0 (by linarith), Real.rpow_two]
    rw [h1, h2]; ring
  rw [intervalIntegral.integral_congr e]
  have i1 : IntervalIntegrable (fun u : ℝ => u ^ (p - 3)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun u : ℝ => u ^ (p - 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i3 : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_add ((i1.const_mul _).sub (i2.const_mul _)) i3,
    intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
    show p - 3 + 1 = p - 2 by ring, show p - 2 + 1 = p - 1 by ring, show p - 1 + 1 = p by ring]
  have ea : a ^ (p - 1) = a ^ (p - 2) * a := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add' ha (by linarith), Real.rpow_one]
  have eb : a ^ p = a ^ (p - 2) * a ^ 2 := by
    rw [show p = (p - 2) + 2 by ring, Real.rpow_add' ha (by linarith), Real.rpow_two]
    norm_num
  rw [ea, eb]
  have h1 : p - 2 ≠ 0 := by linarith
  have h2 : p - 1 ≠ 0 := by linarith
  have h3 : p ≠ 0 := by linarith
  field_simp
  ring

theorem kint {p t a b : ℝ} (hp : 2 < p) :
    IntervalIntegrable (fun s : ℝ => (s - t) ^ (p - 3)) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := a - t) (b := b - t)
    (r := p - 3) (by linarith)).comp_sub_right t
  simpa using h

theorem gint {p t x a b : ℝ} (hp : 2 < p) :
    IntervalIntegrable (fun s : ℝ => (s - t) ^ (p - 3) * (max (x - s) 0) ^ 2) volume a b :=
  (kint hp).mul_continuousOn (by fun_prop)

/-- `∫_t^M (s-t)^(p-3) (x-s)_+^2 ds = 2 (x-t)_+^p / (p(p-1)(p-2))` for `x <= M`, `t <= M` -/
theorem kernel {p : ℝ} (hp : 2 < p) {t M x : ℝ} (htM : t ≤ M) (hxM : x ≤ M) :
    ∫ s in t..M, (s - t) ^ (p - 3) * (max (x - s) 0) ^ 2 =
      2 / (p * (p - 1) * (p - 2)) * (max (x - t) 0) ^ p := by
  have zero_on : ∀ a b : ℝ, x ≤ a → a ≤ b →
      ∫ s in a..b, (s - t) ^ (p - 3) * (max (x - s) 0) ^ 2 = 0 := by
    intro a b hxa hab
    rw [intervalIntegral.integral_of_le hab]
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      have : max (x - s) 0 = 0 := max_eq_right (by linarith [hs.1])
      simp [this]
  rcases le_or_gt x t with hxt | htx
  · rw [zero_on t M hxt htM, max_eq_right (by linarith : x - t ≤ 0),
      Real.zero_rpow (by linarith), mul_zero]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (gint hp) (gint hp),
      zero_on x M le_rfl hxM, add_zero, max_eq_left (by linarith : 0 ≤ x - t)]
    have e : ∀ s ∈ uIcc t x, (s - t) ^ (p - 3) * (max (x - s) 0) ^ 2 =
        (fun u => u ^ (p - 3) * ((x - t) - u) ^ 2) (s - t) := by
      intro s hs
      rw [uIcc_of_le htx.le] at hs
      rw [max_eq_left (by linarith [hs.2])]
      ring_nf
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_comp_sub_right
      (fun u => u ^ (p - 3) * ((x - t) - u) ^ 2) t, sub_self]
    exact kernel0 hp (by linarith)

/-- representation of the order-p stop-loss by the order-2 stop-loss (Fubini) -/
theorem stoploss_repr {p : ℝ} (hp : 2 < p) {Z : Ω → ℝ} (hZ : Bdd Z) {t M : ℝ} (htM : t ≤ M)
    (hZM : ∀ ω, Z ω ≤ M) :
    ∫ ω, (max (Z ω - t) 0) ^ p ∂P =
        (2 / (p * (p - 1) * (p - 2)))⁻¹ *
          ∫ s in Ioc t M, (s - t) ^ (p - 3) * ∫ ω, (max (Z ω - s) 0) ^ 2 ∂P ∧
      IntegrableOn (fun s => (s - t) ^ (p - 3) * ∫ ω, (max (Z ω - s) 0) ^ 2 ∂P) (Ioc t M) := by
  have hC : 0 < 2 / (p * (p - 1) * (p - 2)) := by
    apply div_pos two_pos
    have : 0 < p - 1 := by linarith
    have : 0 < p - 2 := by linarith
    positivity
  set C := 2 / (p * (p - 1) * (p - 2))
  obtain ⟨hZm, K, hK⟩ := hZ
  set ν : Measure ℝ := volume.restrict (Ioc t M)
  set F : Ω → ℝ → ℝ := fun ω s => (s - t) ^ (p - 3) * (max (Z ω - s) 0) ^ 2
  have hk : Integrable (fun s : ℝ => (s - t) ^ (p - 3)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le htM).1 (kint hp)
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun z : Ω × ℝ => (z.2 - t) ^ (p - 3)) :=
      (measurable_snd.sub_const t).pow_const _
    have h2 : Measurable (fun z : Ω × ℝ => (max (Z z.1 - z.2) 0) ^ 2) :=
      (((hZm.comp measurable_fst).sub measurable_snd).max measurable_const).pow_const 2
    exact h1.mul h2
  have hmem : ∀ᵐ z ∂(P.prod ν), z.2 ∈ Ioc t M :=
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν)).ae
      (ae_restrict_mem measurableSet_Ioc)
  have hFi : Integrable (Function.uncurry F) (P.prod ν) := by
    refine Integrable.mono' ((integrable_const ((max (K - t) 0) ^ 2)).mul_prod hk)
      hFm.aestronglyMeasurable ?_
    filter_upwards [hmem] with z hz
    have hk0 : 0 ≤ (z.2 - t) ^ (p - 3) := Real.rpow_nonneg (by linarith [hz.1]) _
    have hb : (max (Z z.1 - z.2) 0) ^ 2 ≤ (max (K - t) 0) ^ 2 := by
      apply pow_le_pow_left₀ (le_max_right _ _)
      apply max_le_max _ le_rfl
      linarith [(abs_le.mp (hK z.1)).2, hz.1]
    simp only [Function.uncurry, F, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg hk0 (sq_nonneg _))]
    nlinarith
  have hswap := integral_integral_swap hFi
  have hinner : ∀ s, ∫ ω, F ω s ∂P = (s - t) ^ (p - 3) * ∫ ω, (max (Z ω - s) 0) ^ 2 ∂P :=
    fun s => integral_const_mul _ _
  refine ⟨?_, ?_⟩
  · have hpt : ∀ ω, (max (Z ω - t) 0) ^ p = C⁻¹ * ∫ s, F ω s ∂ν := by
      intro ω
      have hk := kernel hp htM (hZM ω)
      rw [intervalIntegral.integral_of_le htM] at hk
      have e : ∫ s, F ω s ∂ν = C * (max (Z ω - t) 0) ^ p := hk
      rw [e, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, hswap]
    congr 1
    exact integral_congr_ae (Eventually.of_forall hinner)
  · have := hFi.integral_prod_right
    refine this.congr (Eventually.of_forall fun s => ?_)
    exact hinner s

/-- **order-2 stop-loss dominance implies order-p stop-loss dominance, p > 2** -/
theorem stoploss_p_le {p : ℝ} (hp : 2 < p) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    (h : ∀ s, ∫ ω, (max (X ω - s) 0) ^ 2 ∂P ≤ ∫ ω, (max (Y ω - s) 0) ^ 2 ∂P) (t : ℝ) :
    ∫ ω, (max (X ω - t) 0) ^ p ∂P ≤ ∫ ω, (max (Y ω - t) 0) ^ p ∂P := by
  obtain ⟨KX, hKX⟩ := hX.2
  obtain ⟨KY, hKY⟩ := hY.2
  set M := |t| + |KX| + |KY|
  have htM : t ≤ M := by
    have := le_abs_self t; have := abs_nonneg KX; have := abs_nonneg KY; simp only [M]; linarith
  have hXM : ∀ ω, X ω ≤ M := fun ω => by
    have := (abs_le.mp (hKX ω)).2; have := le_abs_self KX; have := abs_nonneg t
    have := abs_nonneg KY; simp only [M]; linarith
  have hYM : ∀ ω, Y ω ≤ M := fun ω => by
    have := (abs_le.mp (hKY ω)).2; have := le_abs_self KY; have := abs_nonneg t
    have := abs_nonneg KX; simp only [M]; linarith
  obtain ⟨eX, iX⟩ := stoploss_repr (P := P) hp hX htM hXM
  obtain ⟨eY, iY⟩ := stoploss_repr (P := P) hp hY htM hYM
  rw [eX, eY]
  have hC : 0 < 2 / (p * (p - 1) * (p - 2)) := by
    apply div_pos two_pos
    have : 0 < p - 1 := by linarith
    have : 0 < p - 2 := by linarith
    positivity
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hC.le)
  refine setIntegral_mono_on iX iY measurableSet_Ioc fun s hs => ?_
  exact mul_le_mul_of_nonneg_left (h s) (Real.rpow_nonneg (by linarith [hs.1]) _)

/-! ### (S) and consistency -/

theorem bdd_posp {X : Ω → ℝ} (hX : Bdd X) (m : ℝ) : Bdd (fun ω => max (X ω - m) 0) := bdd_pos hX m

/-- the common step: if `E X <= E Y` and `‖(X - E Y)_+‖_p <= ‖(Y - E Y)_+‖_p`, then
`rho_{p,c}(X) <= rho_{p,c}(Y)` (p >= 1, 0 <= c <= 1) -/
theorem core {p c : ℝ} (hp : 1 ≤ p) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {X Y : Ω → ℝ} (hX : Bdd X)
    (hY : Bdd Y) (hμν : ∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂P)
    (h : Np P p (fun ω => max (X ω - ∫ ω', Y ω' ∂P) 0) ≤
      Np P p (fun ω => max (Y ω - ∫ ω', Y ω' ∂P) 0)) :
    rhoP P p c X ≤ rhoP P p c Y := by
  have hp0 : 0 < p := by linarith
  set μ := ∫ ω, X ω ∂P
  set ν := ∫ ω, Y ω ∂P
  have hd : 0 ≤ ν - μ := by linarith
  have h1 : SDp P p X ≤ Np P p (fun ω => max (X ω - ν) 0 + (ν - μ)) := by
    apply Np_mono hp0 (bdd_posp hX μ) (bdd_add (bdd_posp hX ν) (bdd_const _))
      (fun ω => le_max_right _ _)
    intro ω
    apply max_le
    · linarith [le_max_left (X ω - ν) 0]
    · linarith [le_max_right (X ω - ν) 0]
  have h2 : Np P p (fun ω => max (X ω - ν) 0 + (ν - μ)) ≤
      Np P p (fun ω => max (X ω - ν) 0) + (ν - μ) := by
    have := Np_add (P := P) hp (bdd_posp hX ν) (bdd_const (ν - μ)) (fun ω => le_max_right _ _)
      (fun _ => hd)
    rwa [Np_const hp0 hd] at this
  have h3 : SDp P p X ≤ SDp P p Y + (ν - μ) := by
    have : SDp P p Y = Np P p (fun ω => max (Y ω - ν) 0) := rfl
    linarith
  unfold rhoP
  change μ + c * SDp P p X ≤ ν + c * SDp P p Y
  have hSY : 0 ≤ SDp P p Y := Np_nonneg p _ (fun ω => le_max_right _ _)
  nlinarith [mul_le_mul_of_nonneg_left h3 hc0]

theorem rhoP_monotone {p c : ℝ} (hp : 1 ≤ p) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {X Y : Ω → ℝ}
    (hX : Bdd X) (hY : Bdd Y) (h : ∀ ω, X ω ≤ Y ω) : rhoP P p c X ≤ rhoP P p c Y := by
  apply core hp hc0 hc1 hX hY (integral_mono (intg1 hX id continuous_id) (intg1 hY id continuous_id) h)
  exact Np_mono (by linarith) (bdd_posp hX _) (bdd_posp hY _) (fun ω => le_max_right _ _)
    (fun ω => max_le_max (by linarith [h ω]) le_rfl)

/-- **(i), positive part: for p >= 2 and 0 <= c <= 1, rho_{p,c} is <=_3-consistent.** -/
theorem rhoP_consistent {p c : ℝ} (hp : 2 ≤ p) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {X Y : Ω → ℝ}
    (hX : Bdd X) (hY : Bdd Y) (h : Le3 P X Y) : rhoP P p c X ≤ rhoP P p c Y := by
  apply core (by linarith) hc0 hc1 hX hY h.1
  apply Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (le_max_right _ _) _) _
    (by have : 0 < p := by linarith
        positivity)
  rcases hp.eq_or_lt with h2 | h2
  · subst h2
    simp only [Real.rpow_two]
    exact h.2 _
  · exact stoploss_p_le h2 hX hY h.2 _

theorem rhoP_cash {p c : ℝ} {X : Ω → ℝ} (hX : Bdd X) (m : ℝ) :
    rhoP P p c (fun ω => X ω + m) = rhoP P p c X + m := by
  have hm : ∫ ω, (X ω + m) ∂P = ∫ ω, X ω ∂P + m := by
    have i1 : Integrable (fun ω => X ω) P := intg1 hX id continuous_id
    have i3 : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const 1
    have : (fun ω => X ω + m) = fun ω => 1 * X ω + m * 1 := by funext ω; ring
    rw [this, int_lin2 i1 i3]; simp
  unfold rhoP SDp
  rw [hm]
  have : (fun ω => max (X ω + m - (∫ ω', X ω' ∂P + m)) 0) =
      fun ω => max (X ω - ∫ ω', X ω' ∂P) 0 := by
    funext ω; rw [show X ω + m - (∫ ω', X ω' ∂P + m) = X ω - ∫ ω', X ω' ∂P by ring]
  rw [this]; ring

theorem rhoP_lawinv {p c : ℝ} (hp : 0 ≤ p) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    (h : P.map X = P.map Y) : rhoP P p c X = rhoP P p c Y := by
  have key : ∀ g : ℝ → ℝ, Continuous g → ∫ ω, g (X ω) ∂P = ∫ ω, g (Y ω) ∂P := by
    intro g hg
    rw [← integral_map hX.1.aemeasurable hg.aestronglyMeasurable,
      ← integral_map hY.1.aemeasurable hg.aestronglyMeasurable, h]
  have hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P := key id continuous_id
  unfold rhoP SDp Np
  rw [hm, key (fun x => (max (x - ∫ ω', Y ω' ∂P) 0) ^ p)
    ((Real.continuous_rpow_const hp).comp ((continuous_id.sub continuous_const).max continuous_const))]

theorem rhoP_convex {p c : ℝ} (hp : 1 ≤ p) (hc0 : 0 ≤ c) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    rhoP P p c (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * rhoP P p c X + (1 - l) * rhoP P p c Y := by
  have hp0 : 0 < p := by linarith
  have h1l : 0 ≤ 1 - l := by linarith
  set μ := ∫ ω, X ω ∂P
  set ν := ∫ ω, Y ω ∂P
  have hZm : ∫ ω, (l * X ω + (1 - l) * Y ω) ∂P = l * μ + (1 - l) * ν := by
    have i1 : Integrable (fun ω => X ω) P := intg1 hX id continuous_id
    have i2 : Integrable (fun ω => Y ω) P := intg1 hY id continuous_id
    rw [int_lin2 i1 i2]
  set a : Ω → ℝ := fun ω => max (X ω - μ) 0
  set b : Ω → ℝ := fun ω => max (Y ω - ν) 0
  have ha : Bdd a := bdd_pos hX μ
  have hb : Bdd b := bdd_pos hY ν
  have ha0 : ∀ ω, 0 ≤ a ω := fun ω => le_max_right _ _
  have hb0 : ∀ ω, 0 ≤ b ω := fun ω => le_max_right _ _
  have hZb : Bdd (fun ω => l * X ω + (1 - l) * Y ω) :=
    bdd_add (bdd_smul hX l) (bdd_smul hY (1 - l))
  have hsd : SDp P p (fun ω => l * X ω + (1 - l) * Y ω) ≤
      Np P p (fun ω => l * a ω + (1 - l) * b ω) := by
    unfold SDp
    rw [hZm]
    apply Np_mono hp0 (bdd_pos hZb _) (bdd_add (bdd_smul ha l) (bdd_smul hb (1 - l)))
      (fun ω => le_max_right _ _)
    intro ω
    apply max_le
    · have := mul_le_mul_of_nonneg_left (le_max_left (X ω - μ) 0) hl0
      have := mul_le_mul_of_nonneg_left (le_max_left (Y ω - ν) 0) h1l
      simp only [a, b]; nlinarith
    · have := mul_nonneg hl0 (ha0 ω)
      have := mul_nonneg h1l (hb0 ω)
      linarith
  have hmk : Np P p (fun ω => l * a ω + (1 - l) * b ω) ≤ l * Np P p a + (1 - l) * Np P p b := by
    have := Np_add (P := P) hp (bdd_smul ha l) (bdd_smul hb (1 - l))
      (fun ω => mul_nonneg hl0 (ha0 ω)) (fun ω => mul_nonneg h1l (hb0 ω))
    rwa [Np_smul hp0 ha0 hl0, Np_smul hp0 hb0 h1l] at this
  unfold rhoP
  rw [hZm]
  change l * μ + (1 - l) * ν + c * SDp P p _ ≤
    l * (μ + c * Np P p a) + (1 - l) * (ν + c * Np P p b)
  nlinarith [mul_le_mul_of_nonneg_left (hsd.trans hmk) hc0]

/-- **(S) for rho_{p,c}, every p >= 1, 0 <= c <= 1.** -/
theorem rhoP_S {p c : ℝ} (hp : 1 ≤ p) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → rhoP P p c X = rhoP P p c Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      rhoP P p c (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * rhoP P p c X + (1 - l) * rhoP P p c Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → rhoP P p c X ≤ rhoP P p c Y) ∧
    (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, rhoP P p c (fun ω => X ω + m) = rhoP P p c X + m) :=
  ⟨fun _ _ hX hY h => rhoP_lawinv (by linarith) hX hY h,
   fun _ _ hX hY _ hl0 hl1 => rhoP_convex hp hc0 hX hY hl0 hl1,
   fun _ _ hX hY h => rhoP_monotone hp hc0 hc1 hX hY h,
   fun _ hX m => rhoP_cash hX m⟩

/-- **Part (i), positive half, in full (stop-loss form of <=_3): for p >= 2 and 0 <= c <= 1,
rho_{p,c} satisfies (S) and is <=_3-consistent.** -/
theorem rhoP_S_consistent {p c : ℝ} (hp : 2 ≤ p) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → rhoP P p c X = rhoP P p c Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      rhoP P p c (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * rhoP P p c X + (1 - l) * rhoP P p c Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → rhoP P p c X ≤ rhoP P p c Y) ∧
    (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, rhoP P p c (fun ω => X ω + m) = rhoP P p c X + m) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3 P X Y → rhoP P p c X ≤ rhoP P p c Y) :=
  ⟨(rhoP_S (by linarith) hc0 hc1).1, (rhoP_S (by linarith) hc0 hc1).2.1,
   (rhoP_S (by linarith) hc0 hc1).2.2.1, (rhoP_S (by linarith) hc0 hc1).2.2.2,
   fun _ _ hX hY h => rhoP_consistent hp hc0 hc1 hX hY h⟩

/-! ### (i), negative part on an atomless space: 1 <= p < 2, c > 0 -/

/-- `3 + 3^p < 3 * 2^p` for `1 < p < 2` (strict concavity of `y^(p-1)`) -/
theorem key_ineq {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) : 3 + (3:ℝ) ^ p < 3 * (2:ℝ) ^ p := by
  set r := p - 1
  have hr0 : 0 < r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  have hc := (Real.strictConcaveOn_rpow hr0 hr1).2 (show (1:ℝ) ∈ Ici 0 by norm_num)
    (show (3:ℝ) ∈ Ici 0 by norm_num) (by norm_num : (1:ℝ) ≠ 3) (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  simp only [smul_eq_mul, Real.one_rpow] at hc
  have e2 : (1/2 * 1 + 1/2 * 3 : ℝ) = 2 := by norm_num
  rw [e2] at hc
  have h3 : (3:ℝ) ^ p = 3 ^ r * 3 := by
    rw [show p = r + 1 by simp only [r]; ring, Real.rpow_add (by norm_num), Real.rpow_one]
  have h2 : (2:ℝ) ^ p = 2 ^ r * 2 := by
    rw [show p = r + 1 by simp only [r]; ring, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h3, h2]
  linarith

theorem int_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) {q : Fin (n+1) → ℝ}
    (hZq : ∀ m, P.real (Z ⁻¹' {m}) = q m) (F : Fin (n+1) → ℝ) :
    ∫ ω, F (Z ω) ∂P = ∑ m, F m * q m := by
  rw [AtomlessFinite.integral_label hZ]
  congr 1; funext m; rw [hZq m]

theorem bdd_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) (f : Fin (n+1) → ℝ) :
    Bdd (fun ω => f (Z ω)) := by
  refine ⟨(measurable_from_top (f := f)).comp hZ, ∑ m, |f m|, fun ω => ?_⟩
  exact Finset.single_le_sum (f := fun m => |f m|) (fun m _ => abs_nonneg _) (Finset.mem_univ _)

def fx : Fin 5 → ℝ := ![-3/2, 0, 2, 2, 2]
def fy : Fin 5 → ℝ := ![-3/2, 1, 1, 1, 3]
def qw : Fin 5 → ℝ := ![1/2, 1/8, 1/8, 1/8, 1/8]

theorem fx_vals : fx 0 = -3/2 ∧ fx 1 = 0 ∧ fx 2 = 2 ∧ fx 3 = 2 ∧ fx 4 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem fy_vals : fy 0 = -3/2 ∧ fy 1 = 1 ∧ fy 2 = 1 ∧ fy 3 = 1 ∧ fy 4 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem qw_vals : qw 0 = 1/2 ∧ qw 1 = 1/8 ∧ qw 2 = 1/8 ∧ qw 3 = 1/8 ∧ qw 4 = 1/8 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- the stop-loss comparison of the blocks {0,2,2,2} and {1,1,1,3} -/
theorem blk (t : ℝ) :
    (max (0 - t) 0) ^ 2 + 3 * (max (2 - t) 0) ^ 2 ≤ 3 * (max (1 - t) 0) ^ 2 + (max (3 - t) 0) ^ 2 := by
  rcases le_total t 0 with h0 | h0
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    nlinarith
  rcases le_total t 1 with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    nlinarith [sq_nonneg t]
  rcases le_total t 2 with h2 | h2
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
      max_eq_left (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  rcases le_total t 3 with h3 | h3
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_left (by linarith)]
    nlinarith [sq_nonneg (3 - t)]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    norm_num

theorem witness_lt2 (ha : EqAtomless.Atomless P) {p c : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hc : 0 < c) :
    ∃ X Y : Ω → ℝ, Bdd X ∧ Bdd Y ∧ (Set.range X).Finite ∧ (Set.range Y).Finite ∧
      Le3 P X Y ∧ rhoP P p c Y < rhoP P p c X := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x0, x1, x2, x3, x4⟩ := fx_vals
  obtain ⟨y0, y1, y2, y3, y4⟩ := fy_vals
  obtain ⟨q0, q1, q2, q3, q4⟩ := qw_vals
  obtain ⟨Z, hZ, hZq⟩ := AtomlessFinite.exists_label (n := 4) ha qw
    (fun m => by fin_cases m <;> simp [qw] <;> norm_num)
    (by simp [qw, Fin.sum_univ_five]; norm_num)
  have I : ∀ F : Fin 5 → ℝ, ∫ ω, F (Z ω) ∂P = ∑ m, F m * qw m := int_label (P := P) hZ hZq
  have hEX : ∫ ω, fx (Z ω) ∂P = 0 := by
    rw [I, Fin.sum_univ_five, x0, x1, x2, x3, x4, q0, q1, q2, q3, q4]; norm_num
  have hEY : ∫ ω, fy (Z ω) ∂P = 0 := by
    rw [I, Fin.sum_univ_five, y0, y1, y2, y3, y4, q0, q1, q2, q3, q4]; norm_num
  refine ⟨fun ω => fx (Z ω), fun ω => fy (Z ω), bdd_label hZ fx, bdd_label hZ fy,
    (Set.finite_range fx).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩),
    (Set.finite_range fy).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩), ⟨?_, fun t => ?_⟩, ?_⟩
  · rw [hEX, hEY]
  · have a1 := I (fun m => (max (fx m - t) 0) ^ 2)
    have a2 := I (fun m => (max (fy m - t) 0) ^ 2)
    try simp only at a1 a2
    rw [a1, a2, Fin.sum_univ_five, Fin.sum_univ_five, x0, x1, x2, x3, x4, y0, y1, y2, y3, y4,
      q0, q1, q2, q3, q4]
    have := blk t
    linarith
  · unfold rhoP SDp Np
    rw [hEX, hEY]
    have a1 := I (fun m => (max (fx m - 0) 0) ^ p)
    have a2 := I (fun m => (max (fy m - 0) 0) ^ p)
    try simp only at a1 a2
    rw [a1, a2, Fin.sum_univ_five, Fin.sum_univ_five, x0, x1, x2, x3, x4, y0, y1, y2, y3, y4,
      q0, q1, q2, q3, q4]
    have m1 : max ((-3/2 : ℝ) - 0) 0 = 0 := by norm_num
    have m2 : max ((0 : ℝ) - 0) 0 = 0 := by norm_num
    have m3 : max ((2 : ℝ) - 0) 0 = 2 := by norm_num
    have m4 : max ((1 : ℝ) - 0) 0 = 1 := by norm_num
    have m5 : max ((3 : ℝ) - 0) 0 = 3 := by norm_num
    rw [m1, m2, m3, m4, m5, Real.zero_rpow hp0.ne', Real.one_rpow]
    have hk := key_ineq hp1 hp2
    have hlt : (3 + (3:ℝ) ^ p) / 8 < 3 * (2:ℝ) ^ p / 8 := by linarith
    have hA : 0 ≤ (3 + (3:ℝ) ^ p) / 8 := by positivity
    have h1 := Real.rpow_lt_rpow hA hlt (show 0 < 1 / p by positivity)
    have h2 := mul_lt_mul_of_pos_left h1 hc
    convert h2 using 3 <;> ring

def gx : Fin 4 → ℝ := ![0, 1, 3, 4]
def gy : Fin 4 → ℝ := ![0, 7/6, 5/2, 13/3]

theorem witness_one (ha : EqAtomless.Atomless P) {c : ℝ} (hc : 0 < c) :
    ∃ X Y : Ω → ℝ, Bdd X ∧ Bdd Y ∧ (Set.range X).Finite ∧ (Set.range Y).Finite ∧
      Le3 P X Y ∧ rhoP P 1 c Y < rhoP P 1 c X := by
  have x0 : gx 0 = 0 := rfl
  have x1 : gx 1 = 1 := rfl
  have x2 : gx 2 = 3 := rfl
  have x3 : gx 3 = 4 := rfl
  have y0 : gy 0 = 0 := rfl
  have y1 : gy 1 = 7/6 := rfl
  have y2 : gy 2 = 5/2 := rfl
  have y3 : gy 3 = 13/3 := rfl
  obtain ⟨Z, hZ, hZq⟩ := AtomlessFinite.exists_label (n := 3) ha (fun _ => 1/4)
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_four])
  have I : ∀ F : Fin 4 → ℝ, ∫ ω, F (Z ω) ∂P = ∑ m, F m * (1/4) := int_label (P := P) hZ hZq
  have hEX : ∫ ω, gx (Z ω) ∂P = 2 := by
    rw [I, Fin.sum_univ_four, x0, x1, x2, x3]; norm_num
  have hEY : ∫ ω, gy (Z ω) ∂P = 2 := by
    rw [I, Fin.sum_univ_four, y0, y1, y2, y3]; norm_num
  refine ⟨fun ω => gx (Z ω), fun ω => gy (Z ω), bdd_label hZ gx, bdd_label hZ gy,
    (Set.finite_range gx).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩),
    (Set.finite_range gy).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩), ⟨?_, fun t => ?_⟩, ?_⟩
  · rw [hEX, hEY]
  · have a1 := I (fun m => (max (gx m - t) 0) ^ 2)
    have a2 := I (fun m => (max (gy m - t) 0) ^ 2)
    try simp only at a1 a2
    rw [a1, a2, Fin.sum_univ_four, Fin.sum_univ_four, x0, x1, x2, x3, y0, y1, y2, y3]
    have := (RMPrudDeg.p_one_witness c hc).1 t
    simp only [RMPrudDeg.stopLossSq, RMPrudDeg.positivePart] at this
    linarith
  · unfold rhoP SDp Np
    rw [hEX, hEY]
    have a1 := I (fun m => (max (gx m - 2) 0) ^ (1:ℝ))
    have a2 := I (fun m => (max (gy m - 2) 0) ^ (1:ℝ))
    try simp only at a1 a2
    rw [a1, a2, Fin.sum_univ_four, Fin.sum_univ_four, x0, x1, x2, x3, y0, y1, y2, y3]
    simp only [Real.rpow_one, div_one]
    have m1 : max ((0 : ℝ) - 2) 0 = 0 := by norm_num
    have m2 : max ((1 : ℝ) - 2) 0 = 0 := by norm_num
    have m3 : max ((3 : ℝ) - 2) 0 = 1 := by norm_num
    have m4 : max ((4 : ℝ) - 2) 0 = 2 := by norm_num
    have m5 : max ((7/6 : ℝ) - 2) 0 = 0 := by norm_num
    have m6 : max ((5/2 : ℝ) - 2) 0 = 1/2 := by norm_num
    have m7 : max ((13/3 : ℝ) - 2) 0 = 7/3 := by norm_num
    rw [m1, m2, m3, m4, m5, m6, m7]
    nlinarith [hc]

/-- **Part (i), negative half, on every atomless space: for 1 <= p < 2 and c > 0, rho_{p,c} is not
<=_3-consistent** (explicit simple bounded X <=_3 Y with rho_{p,c}(X) > rho_{p,c}(Y)). -/
theorem rhoP_not_consistent (ha : EqAtomless.Atomless P) {p c : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hc : 0 < c) :
    ∃ X Y : Ω → ℝ, Bdd X ∧ Bdd Y ∧ (Set.range X).Finite ∧ (Set.range Y).Finite ∧
      Le3 P X Y ∧ rhoP P p c Y < rhoP P p c X := by
  rcases hp1.eq_or_lt with h | h
  · subst h; exact witness_one ha hc
  · exact witness_lt2 ha h hp2 hc

/-- **(iii), consistency of the minimum restated with rho_{2,1} = rhoP 2 1**: the two definitions of
rho_{2,1} agree, so `RmPrudP2.rhoMin_props` is about `min{(E + ess sup)/2, rho_{2,1}}`. -/
theorem rho2_eq_rhoP (c : ℝ) (X : Ω → ℝ) : rho2 P c X = rhoP P 2 c X := by
  unfold rho2 rhoP SDp Np SD2
  simp only [Real.rpow_two, Real.sqrt_eq_rpow, one_div]

/-- **Proposition rm:prud:ex (i), both halves** (stop-loss form of <=_3; atomless space only needed for
the negative half). -/
theorem rm_prud_ex_i (ha : EqAtomless.Atomless P) :
    (∀ p c : ℝ, 2 ≤ p → 0 ≤ c → c ≤ 1 →
      (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → rhoP P p c X = rhoP P p c Y) ∧
      (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
        rhoP P p c (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * rhoP P p c X + (1 - l) * rhoP P p c Y) ∧
      (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → rhoP P p c X ≤ rhoP P p c Y) ∧
      (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, rhoP P p c (fun ω => X ω + m) = rhoP P p c X + m) ∧
      (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3 P X Y → rhoP P p c X ≤ rhoP P p c Y)) ∧
    (∀ p c : ℝ, 1 ≤ p → p < 2 → 0 < c →
      ∃ X Y : Ω → ℝ, Bdd X ∧ Bdd Y ∧ (Set.range X).Finite ∧ (Set.range Y).Finite ∧
        Le3 P X Y ∧ rhoP P p c Y < rhoP P p c X) :=
  ⟨fun _ _ hp hc0 hc1 => rhoP_S_consistent hp hc0 hc1,
   fun _ _ hp1 hp2 hc => rhoP_not_consistent ha hp1 hp2 hc⟩

/-- **Proposition rm:prud:ex (iii)** with `rho_{2,1}` written as `rhoP P 2 1`. -/
theorem rm_prud_ex_iii (ha : EqAtomless.Atomless P) :
    let ρ : (Ω → ℝ) → ℝ := fun X => min (rho1 P X) (rhoP P 2 1 X)
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → ρ X = ρ Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → ρ X ≤ ρ Y) ∧
    (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, ρ (fun ω => X ω + m) = ρ X + m) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3 P X Y → ρ X ≤ ρ Y) ∧
    ∃ X : Ω → ℝ, Bdd X ∧ (Set.range X).Finite ∧
      ¬ ∃ W : Ω → ℝ, Integrable W P ∧
        ∀ Y : Ω → ℝ, Bdd Y → ρ X + ∫ ω, W ω * (Y ω - X ω) ∂P ≤ ρ Y := by
  intro ρ
  have e : ∀ X, ρ X = rhoMin P X := fun X => by
    simp only [ρ, rhoMin, rho2_eq_rhoP]
  simp only [e]
  exact ⟨rhoMin_props.1, rhoMin_props.2.1, rhoMin_props.2.2.1, rhoMin_props.2.2.2,
    rhoMin_empty_subdifferential ha⟩

end RmPrudP
end

#print axioms RmPrudP.rhoP_S
#print axioms RmPrudP.rhoP_S_consistent
#print axioms RmPrudP.rhoP_not_consistent
#print axioms RmPrudP.stoploss_p_le
#print axioms RmPrudP.rho2_eq_rhoP
#print axioms RmPrudP.rm_prud_ex_i
#print axioms RmPrudP.rm_prud_ex_iii
