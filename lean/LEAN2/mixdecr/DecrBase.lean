/-
DecrBase (mixdecr, 11 Dec 2026): the setting of Theorem dep:mix:decr (APPROACH/claims/dep.tex,
"non-increasing density") and the elementary facts of Lemma depP:mix:decr-lem-basic
(APPROACH/proofs/dep.tex, subsubsection "Non-increasing densities").

(a) Statement (of the claim served by this file, dep:mix:decr): "Let G have a non-increasing density
  and essential infimum 0. (i) If the support is unbounded, Delta_n/b_n -> 1. (ii) If K_inf < inf,
  then Delta_n = b_n + o(1), so limsup_n Delta_n <= K_inf/mu, and the constant 1 in front of K_inf/mu
  cannot be improved. (iii) If Gbar is regularly varying with index -beta, with beta > 2, or beta = 2
  and K_inf < inf, then Delta_n ~ (n mu)^2 Gbar(n mu)/((beta-1) mu)."
  This file proves only the elementary facts below; the parts are in DecrRatio and DecrMain.

(b) Lean definitions against the document.
  * `DecrDensity G f`: G = Lebesgue.withDensity (ofReal ∘ f) with f >= 0 measurable, f = 0 on
    (-inf, 0], and f non-increasing on (0, inf). Document: "G has a non-increasing density" on a law on
    [0, inf) (Assumption (D) of the proof with atom p_0 = 0, which is the claim's case: a law with a
    density has no atom). The value of f at 0 and on (-inf,0) is a choice of version.
  * `Q G` (from MixQuant) is the document's lower quantile function on (0,1), set to 0 outside (0,1);
    in particular Q(0) = 0, which is the document's Q(0+) = 0.
  * `surv G x = G((x, inf))` (MixWeakA) is the document's Gbar(x).
  Facts proved (document's Lemma depP:mix:decr-lem-basic): cdf G x = ∫_0^x f (all x); cdf G is
  continuous and concave on [0,inf) (i); cdf G (Q v) = v on (0,1) and Q is convex on [0,1) and
  continuous on (0,1) (iii); under unbounded support f > 0 on (0,inf), cdf G is strictly increasing
  on [0,inf) (ii) and Q (cdf G z) = z for z > 0.

(c) Differences: none in content (Q is convex on [0,1) with Q(0) = 0, which packages the document's
  "Q convex on (0,1) and Q(0+) = 0").
-/
import MixQuant

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace MixDecr
open MixWeak MixEng

/-- `G` has a density `f` that vanishes on `(-∞,0]` and is non-increasing on `(0,∞)` -/
structure DecrDensity (G : Measure ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  meas : Measurable f
  zero : ∀ x, x ≤ 0 → f x = 0
  anti : AntitoneOn f (Ioi 0)
  eq : G = volume.withDensity (fun x => ENNReal.ofReal (f x))

variable {G : Measure ℝ} {f : ℝ → ℝ}

theorem lintegral_f (hf : DecrDensity G f) {s : Set ℝ} (hs : MeasurableSet s) :
    G s = ∫⁻ x in s, ENNReal.ofReal (f x) := by
  rw [hf.eq, withDensity_apply _ hs]

theorem f_integrable (hG : LossLaw G) (hf : DecrDensity G f) : Integrable f := by
  have := hG.prob
  refine ⟨hf.meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf.nonneg), ← setLIntegral_univ,
    ← lintegral_f hf MeasurableSet.univ]
  exact measure_lt_top _ _

theorem real_eq (hG : LossLaw G) (hf : DecrDensity G f) {s : Set ℝ} (hs : MeasurableSet s) :
    G.real s = ∫ x in s, f x := by
  rw [measureReal_def, lintegral_f hf hs, ← ofReal_integral_eq_lintegral_ofReal
    (f_integrable hG hf).integrableOn (Eventually.of_forall hf.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs (fun x _ => hf.nonneg x))]

theorem cdf_eq (hG : LossLaw G) (hf : DecrDensity G f) (x : ℝ) :
    cdf G x = ∫ t in (0 : ℝ)..x, f t := by
  have := hG.prob
  have hi := f_integrable hG hf
  rcases le_or_gt 0 x with hx | hx
  · rw [cdf_eq_real, real_eq hG hf measurableSet_Iic, intervalIntegral.integral_of_le hx,
      ← Iic_union_Ioc_eq_Iic hx, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hi.integrableOn hi.integrableOn]
    have : ∫ t in Iic (0 : ℝ), f t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ => (0 : ℝ))
        (fun t ht => hf.zero t ht)]
      simp
    rw [this, zero_add]
  · rw [cdf_neg hG hx, intervalIntegral.integral_symm,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_)]
    · simp
    · rw [uIcc_of_le hx.le] at ht
      exact hf.zero t ht.2

theorem cdf_cont (hG : LossLaw G) (hf : DecrDensity G f) : Continuous (fun x => cdf G x) := by
  have : (fun x => cdf G x) = fun x => ∫ t in (0 : ℝ)..x, f t := funext (cdf_eq hG hf)
  rw [this]
  exact intervalIntegral.continuous_primitive
    (fun a b => (f_integrable hG hf).intervalIntegrable) 0

theorem cdf_zero (hG : LossLaw G) (hf : DecrDensity G f) : cdf G 0 = 0 := by
  rw [cdf_eq hG hf]; simp

/-- `G(Q(v)) = v` on `(0,1)` (no atoms) -/
theorem cdf_Q (hG : LossLaw G) (hf : DecrDensity G f) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    cdf G (Q G v) = v := by
  apply le_antisymm
  · have hc := (cdf_cont hG hf).continuousAt (x := Q G v)
    refine le_of_tendsto (x := 𝓝[<] (Q G v)) (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    refine eventually_nhdsWithin_of_forall fun y (hy : y < Q G v) => ?_
    have : ¬ Q G v ≤ y := not_le.2 hy
    rw [Q_le_iff hv] at this
    exact (not_le.1 this).le
  · exact (Q_le_iff hv).1 le_rfl

theorem int_le (hG : LossLaw G) (hf : DecrDensity G f) {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    ∫ t in y..z, f t ≤ (z - y) * f y := by
  have h : ∫ t in y..z, f t ≤ ∫ _ in y..z, f y :=
    intervalIntegral.integral_mono_on_of_le_Ioo hyz (f_integrable hG hf).intervalIntegrable
      intervalIntegrable_const
      (fun t ht => hf.anti (mem_Ioi.2 hy) (mem_Ioi.2 (hy.trans ht.1)) ht.1.le)
  simpa [intervalIntegral.integral_const] using h

theorem int_ge (hG : LossLaw G) (hf : DecrDensity G f) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * f y ≤ ∫ t in x..y, f t := by
  have h : ∫ _ in x..y, f y ≤ ∫ t in x..y, f t :=
    intervalIntegral.integral_mono_on_of_le_Ioo hxy intervalIntegrable_const
      (f_integrable hG hf).intervalIntegrable
      (fun t ht => hf.anti (mem_Ioi.2 (lt_of_le_of_lt hx ht.1))
        (mem_Ioi.2 (lt_of_le_of_lt hx (ht.1.trans ht.2))) ht.2.le)
  simpa [intervalIntegral.integral_const] using h

theorem cdf_sub (hG : LossLaw G) (hf : DecrDensity G f) (y z : ℝ) :
    cdf G z - cdf G y = ∫ t in y..z, f t := by
  have hi := fun a b => (f_integrable hG hf).intervalIntegrable (a := a) (b := b)
  rw [cdf_eq hG hf, cdf_eq hG hf, intervalIntegral.integral_interval_sub_left (hi 0 z) (hi 0 y)]

/-- Lemma basic (i): `G` is concave on `[0,∞)` -/
theorem cdf_concave (hG : LossLaw G) (hf : DecrDensity G f) :
    ConcaveOn ℝ (Ici 0) (fun x => cdf G x) := by
  refine concaveOn_of_slope_anti_adjacent (convex_Ici 0) fun {x y z} hx _ hxy hyz => ?_
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
  have e1 := cdf_sub hG hf y z
  have e2 := cdf_sub hG hf x y
  have h1 := int_le hG hf hy0 hyz.le
  have h2 := int_ge hG hf hx0 hxy.le
  have hzy : 0 < z - y := sub_pos.2 hyz
  have hyx : 0 < y - x := sub_pos.2 hxy
  calc (cdf G z - cdf G y) / (z - y) ≤ f y := by
        rw [div_le_iff₀ hzy, e1]; linarith
    _ ≤ (cdf G y - cdf G x) / (y - x) := by
        rw [le_div_iff₀ hyx, e2]; linarith

theorem cdf_ge_of_Q (hG : LossLaw G) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : u ≤ cdf G (Q G u) := by
  rcases eq_or_lt_of_le hu.1 with h | h
  · rw [← h]; exact cdf_nonneg _ _
  · exact (Q_le_iff ⟨h, hu.2⟩).1 le_rfl

theorem Q_zero : Q G 0 = 0 := Q_out (by simp)

/-- Lemma basic (iii): `Q` is convex on `[0,1)` (with `Q(0) = 0`) -/
theorem Q_convex (hG : LossLaw G) (hf : DecrDensity G f) : ConvexOn ℝ (Ico 0 1) (Q G) := by
  refine ⟨convex_Ico 0 1, fun u hu v hv a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  by_cases hw : a * u + b * v ∈ Ioo (0 : ℝ) 1
  · rw [Q_le_iff hw]
    have hc := (cdf_concave hG hf).2 (mem_Ici.2 (Q_nonneg hG u)) (mem_Ici.2 (Q_nonneg hG v))
      ha hb hab
    simp only [smul_eq_mul] at hc
    have h1 := mul_le_mul_of_nonneg_left (cdf_ge_of_Q (G := G) hG hu) ha
    have h2 := mul_le_mul_of_nonneg_left (cdf_ge_of_Q (G := G) hG hv) hb
    linarith
  · rw [Q_out hw]
    exact add_nonneg (mul_nonneg ha (Q_nonneg hG u)) (mul_nonneg hb (Q_nonneg hG v))

theorem Q_contOn (hG : LossLaw G) (hf : DecrDensity G f) : ContinuousOn (Q G) (Ioo 0 1) := by
  have := (Q_convex hG hf).continuousOn_interior
  rwa [interior_Ico] at this

/-- `Q(m) ≤ (m/v) Q(v)` for `0 ≤ m ≤ v < 1` (convexity and `Q(0) = 0`) -/
theorem Q_le_lin (hG : LossLaw G) (hf : DecrDensity G f) {m v : ℝ} (hm : 0 ≤ m) (hmv : m ≤ v)
    (hv : v < 1) (hv0 : 0 < v) : Q G m ≤ m / v * Q G v := by
  have h := (Q_convex hG hf).2 (show (0 : ℝ) ∈ Ico 0 1 by simp) (show v ∈ Ico 0 1 from ⟨hv0.le, hv⟩)
    (show 0 ≤ 1 - m / v by rw [sub_nonneg, div_le_one hv0]; exact hmv)
    (div_nonneg hm hv0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Q_zero] at h
  rwa [div_mul_cancel₀ m hv0.ne'] at h

theorem Q_pos (hG : LossLaw G) (hf : DecrDensity G f) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 < Q G v := by
  by_contra h
  have : Q G v ≤ 0 := not_lt.1 h
  rw [Q_le_iff hv, cdf_zero hG hf] at this
  linarith [hv.1]

theorem lt_Q (hG : LossLaw G) {v M : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (h : cdf G M < v) :
    M < Q G v := by
  by_contra h'
  rw [not_lt, Q_le_iff hv] at h'
  linarith

theorem surv_eq (hG : LossLaw G) (x : ℝ) : surv G x = 1 - cdf G x := by
  have := hG.prob
  rw [surv, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

/-! ### Unbounded support -/

/-- unbounded support: `Ḡ(x) > 0` for every `x` -/
def Unbdd (G : Measure ℝ) : Prop := ∀ x, 0 < surv G x

theorem f_pos (hf : DecrDensity G f) {z : ℝ} (hz : 0 < z) (hs : 0 < surv G z) : 0 < f z := by
  by_contra h
  have h0 : f z = 0 := le_antisymm (not_lt.1 h) (hf.nonneg z)
  have hG0 : G (Ioi z) = 0 := by
    rw [lintegral_f hf measurableSet_Ioi,
      setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ≥0∞)) (fun t ht => ?_)]
    · simp
    · have : f t ≤ f z := hf.anti (mem_Ioi.2 hz) (mem_Ioi.2 (hz.trans ht)) (le_of_lt ht)
      have : f t = 0 := le_antisymm (h0 ▸ this) (hf.nonneg t)
      simp [this]
  have : surv G z = 0 := by simp [surv, measureReal_def, hG0]
  linarith

/-- Lemma basic (ii): `G` is strictly increasing on `[0,∞)` under unbounded support -/
theorem cdf_strict (hG : LossLaw G) (hf : DecrDensity G f) (hu : Unbdd G) {y z : ℝ} (hy : 0 ≤ y)
    (hyz : y < z) : cdf G y < cdf G z := by
  have hz : 0 < z := lt_of_le_of_lt hy hyz
  have h1 := int_ge hG hf hy hyz.le
  have h2 := f_pos hf hz (hu z)
  have := cdf_sub hG hf y z
  have : 0 < (z - y) * f z := mul_pos (sub_pos.2 hyz) h2
  linarith

theorem cdf_mem (hG : LossLaw G) (hf : DecrDensity G f) (hu : Unbdd G) {z : ℝ} (hz : 0 < z) :
    cdf G z ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have := cdf_strict hG hf hu le_rfl hz; rwa [cdf_zero hG hf] at this
  · have := hu z; rw [surv_eq hG] at this; linarith

/-- `Q(G(z)) = z` for `z > 0` under unbounded support -/
theorem Q_cdf (hG : LossLaw G) (hf : DecrDensity G f) (hu : Unbdd G) {z : ℝ} (hz : 0 < z) :
    Q G (cdf G z) = z := by
  have hm := cdf_mem hG hf hu hz
  apply le_antisymm
  · exact (Q_le_iff hm).2 le_rfl
  · by_contra h
    push Not at h
    have h1 := (Q_le_iff hm).1 (le_refl (Q G (cdf G z)))
    have h2 := cdf_strict hG hf hu (Q_nonneg hG _) h
    linarith

end MixDecr

#print axioms MixDecr.cdf_Q
#print axioms MixDecr.Q_convex
#print axioms MixDecr.Q_contOn
#print axioms MixDecr.Q_cdf
