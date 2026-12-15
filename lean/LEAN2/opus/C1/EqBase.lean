/-
EqBase: shared definitions and lemmas for the eq (risk sharing) examples, LEAN2 wave (10 Dec 2026).
Compiled to eq/lib/EqBase.olean and imported by the claim files of this folder.

Document objects (APPROACH/claims/eq.tex, Section "Setting and notation"):
* survival function S_Y(t) = P(Y > t)                         -> `surv μ Y t := μ.real {ω | t < Y ω}`
* distortion functional ρ_w(Y) = ∫_0^∞ w(S_Y(t)) dt           -> `rho μ w Y := ∫ t in Ioi 0, w (surv μ Y t)`
* weighting function: nondecreasing w on [0,1], w(0)=0, w(1)=1 -> `IsWeight w` (w : ℝ → ℝ, only its
  values on [0,1] matter, since a probability lies in [0,1])
* allocation of X: X_i ≥ 0, Σ X_i = X, random variables       -> `IsAlloc μ X Y` : every `Y i` measurable,
  `0 ≤ Y i ω` and `Σ i, Y i ω = X ω` for every ω (pointwise; an a.s. allocation can be changed on a null
  set without changing any law, so nothing is lost)
* UPS(X) = {(U_1(X_1),...,U_n(X_n))}, K(X) = UPS(X) - R^n_+     -> `UPS`, `Kset` (distortion agents: U_i = ρ_w)
* Pareto optimal, λ-optimal, jackpot allocation                -> `IsPO`, `IsLamOpt`, `IsJackpot`

Proved here (no hypothesis beyond those displayed):
* `rho_eq_interval`   : for 0 ≤ Y ≤ M, ρ_w(Y) = ∫_0^M w(S_Y)
* `integral_eq_surv`  : layer-cake, E Y = ∫_0^M S_Y for 0 ≤ Y ≤ M (from Mathlib's layer-cake formula)
* `rho_two_level`     : Lemma "affine and nested payoffs" (b) for two nested levels:
                        Y = d1 on E1\E2, d1+d2 on E2, 0 off E1  ⇒  ρ_w(Y) = d1 w(P E1) + d2 w(P E2)
* `rho_le_affine`     : if w(s) ≤ a + b s on [0,1] then ρ_w(Y) ≤ a + b E Y for 0 ≤ Y ≤ 1
* `rho_congr_ae`      : ρ_w depends only on Y up to a.e. equality
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Function

open MeasureTheory Set

namespace EqBase

variable {Ω : Type*} [MeasurableSpace Ω]

/-- survival function `S_Y(t) = P(Y > t)` -/
noncomputable def surv (μ : Measure Ω) (Y : Ω → ℝ) (t : ℝ) : ℝ := μ.real {ω | t < Y ω}

/-- distortion functional `ρ_w(Y) = ∫_0^∞ w(S_Y(t)) dt` -/
noncomputable def rho (μ : Measure Ω) (w : ℝ → ℝ) (Y : Ω → ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), w (surv μ Y t)

/-- weighting function: nondecreasing on `[0,1]`, `w 0 = 0`, `w 1 = 1` -/
structure IsWeight (w : ℝ → ℝ) : Prop where
  mono : MonotoneOn w (Icc 0 1)
  zero : w 0 = 0
  one : w 1 = 1

/-- allocation of `X` among `n` agents -/
def IsAlloc {n : ℕ} (X : Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  (∀ i, Measurable (Y i)) ∧ (∀ i ω, 0 ≤ Y i ω) ∧ ∀ ω, ∑ i, Y i ω = X ω

/-- utility possibility set for distortion agents with common weighting `w` -/
def UPS {n : ℕ} (μ : Measure Ω) (w : ℝ → ℝ) (X : Ω → ℝ) : Set (Fin n → ℝ) :=
  {u | ∃ Y, IsAlloc X Y ∧ ∀ i, u i = rho μ w (Y i)}

/-- `K(X) = UPS(X) - R^n_+` -/
def Kset {n : ℕ} (μ : Measure Ω) (w : ℝ → ℝ) (X : Ω → ℝ) : Set (Fin n → ℝ) :=
  {v | ∃ u ∈ UPS μ w X, v ≤ u}

/-- Pareto optimal allocation -/
def IsPO {n : ℕ} (μ : Measure Ω) (w : ℝ → ℝ) (X : Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc X Y ∧ ¬ ∃ Z, IsAlloc X Z ∧ (∀ i, rho μ w (Y i) ≤ rho μ w (Z i)) ∧
    ∃ i, rho μ w (Y i) < rho μ w (Z i)

/-- λ-optimal allocation -/
def IsLamOpt {n : ℕ} (μ : Measure Ω) (w : ℝ → ℝ) (X : Ω → ℝ) (lam : Fin n → ℝ)
    (Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc X Y ∧ ∀ Z, IsAlloc X Z → ∑ i, lam i * rho μ w (Z i) ≤ ∑ i, lam i * rho μ w (Y i)

/-- jackpot allocation: `Y_i = X 1_{A_i}` a.s. for a measurable partition `(A_i)` -/
def IsJackpot {n : ℕ} (μ : Measure Ω) (X : Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  ∃ A : Fin n → Set Ω, (∀ i, MeasurableSet (A i)) ∧ (Pairwise fun i j => Disjoint (A i) (A j)) ∧
    (⋃ i, A i) = univ ∧ ∀ i, Y i =ᵐ[μ] (A i).indicator X

/-! Shape notions (claims file, "Concave envelope; γ; β; cavex"). -/

/-- `w` is cavex: continuous on `[0,1]`, concave on `[0,p0]`, convex on `[p0,1]` for some `p0 ∈ [0,1]` -/
def IsCavex (w : ℝ → ℝ) : Prop :=
  ContinuousOn w (Icc 0 1) ∧ ∃ p0 ∈ Icc (0:ℝ) 1, ConcaveOn ℝ (Icc 0 p0) w ∧ ConvexOn ℝ (Icc p0 1) w

/-- `wb` is the concave envelope of `w` on `[0,1]`: concave, above `w`, below every concave majorant -/
def IsConcEnv (w wb : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Icc 0 1) wb ∧ (∀ s ∈ Icc (0:ℝ) 1, w s ≤ wb s) ∧
    ∀ h : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) h → (∀ s ∈ Icc (0:ℝ) 1, w s ≤ h s) →
      ∀ s ∈ Icc (0:ℝ) 1, wb s ≤ h s

/-- `γ(w) = max {p : w = wb on [0,p]}` is the greatest element of this set -/
def gammaSet (w wb : ℝ → ℝ) : Set ℝ := {p ∈ Icc (0:ℝ) 1 | ∀ s ∈ Icc 0 p, w s = wb s}

/-- `β(w) = inf {p : wb affine on [p,1]}` is the infimum of this set -/
def betaSet (wb : ℝ → ℝ) : Set ℝ := {p ∈ Icc (0:ℝ) 1 | ∃ a b : ℝ, ∀ s ∈ Icc p 1, wb s = a + b * s}

lemma concaveOn_affine (S : Set ℝ) (hS : Convex ℝ S) (c d : ℝ) : ConcaveOn ℝ S (fun s => c + d * s) :=
  ⟨hS, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring_nf; exact le_refl _⟩

lemma convexOn_affine (S : Set ℝ) (hS : Convex ℝ S) (c d : ℝ) : ConvexOn ℝ S (fun s => c + d * s) :=
  ⟨hS, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring_nf; exact le_refl _⟩

/-- chord inequality for a function concave on `[0,1]` -/
lemma concave_chord {h : ℝ → ℝ} (hh : ConcaveOn ℝ (Icc 0 1) h) {x y s : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hy : y ≤ 1) (hs1 : x ≤ s) (hs2 : s ≤ y) :
    (y - s) * h x + (s - x) * h y ≤ (y - x) * h s := by
  have hyx : 0 < y - x := by linarith
  have hxm : x ∈ Icc (0:ℝ) 1 := ⟨hx, by linarith⟩
  have hym : y ∈ Icc (0:ℝ) 1 := ⟨by linarith, hy⟩
  have key := hh.2 hxm hym (div_nonneg (by linarith : (0:ℝ) ≤ y - s) hyx.le)
    (div_nonneg (by linarith : (0:ℝ) ≤ s - x) hyx.le) (by field_simp; ring)
  simp only [smul_eq_mul] at key
  have e : (y - s) / (y - x) * x + (s - x) / (y - x) * y = s := by field_simp; ring
  rw [e] at key
  have := mul_le_mul_of_nonneg_left key hyx.le
  have e2 : (y - x) * ((y - s) / (y - x) * h x + (s - x) / (y - x) * h y) =
      (y - s) * h x + (s - x) * h y := by field_simp
  linarith

section lemmas
variable {μ : Measure Ω} {w : ℝ → ℝ} {Y : Ω → ℝ}

lemma surv_antitone [IsFiniteMeasure μ] (Y : Ω → ℝ) : Antitone (surv μ Y) := by
  intro s t hst
  unfold surv
  exact measureReal_mono (fun ω (hω : t < Y ω) => lt_of_le_of_lt hst hω)

lemma surv_nonneg (t : ℝ) : 0 ≤ surv μ Y t := measureReal_nonneg

lemma surv_le_one [IsProbabilityMeasure μ] (t : ℝ) : surv μ Y t ≤ 1 := measureReal_le_one

lemma surv_mem [IsProbabilityMeasure μ] (t : ℝ) : surv μ Y t ∈ Icc (0:ℝ) 1 :=
  ⟨surv_nonneg t, surv_le_one t⟩

lemma wsurv_antitone' [IsProbabilityMeasure μ] (hm : MonotoneOn w (Icc 0 1)) (Y : Ω → ℝ) :
    Antitone (fun t => w (surv μ Y t)) :=
  fun _ _ hst => hm (surv_mem _) (surv_mem _) (surv_antitone Y hst)

lemma wsurv_antitone [IsProbabilityMeasure μ] (hw : IsWeight w) (Y : Ω → ℝ) :
    Antitone (fun t => w (surv μ Y t)) := wsurv_antitone' hw.mono Y

lemma surv_eq_zero_of_ge {M t : ℝ} (hY : ∀ ω, Y ω ≤ M) (ht : M ≤ t) : surv μ Y t = 0 := by
  unfold surv
  have : {ω | t < Y ω} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; linarith [hY ω]
  simp [this]

theorem rho_eq_interval {M : ℝ} (hw0 : w 0 = 0) (hM : 0 ≤ M) (hY : ∀ ω, Y ω ≤ M) :
    rho μ w Y = ∫ t in (0:ℝ)..M, w (surv μ Y t) := by
  rw [intervalIntegral.integral_of_le hM, rho,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self]
  refine Filter.Eventually.of_forall (fun t ht => ?_)
  have htM : M < t := by
    simp only [mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
    exact ht.2 ht.1
  rw [surv_eq_zero_of_ge hY htM.le, hw0]

theorem integral_eq_const_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = c) : ∫ t in a..b, f t = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h, setIntegral_const, Real.volume_real_Ioo_of_le hab,
    smul_eq_mul]

lemma integrable_of_bounded [IsFiniteMeasure μ] {M : ℝ} (hYm : Measurable Y)
    (h0 : ∀ ω, 0 ≤ Y ω) (hY : ∀ ω, Y ω ≤ M) : Integrable Y μ :=
  Integrable.of_bound hYm.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact hY ω)

/-- layer-cake: `E Y = ∫_0^M S_Y` for `0 ≤ Y ≤ M` -/
theorem integral_eq_surv [IsFiniteMeasure μ] {M : ℝ} (hYm : Measurable Y) (h0 : ∀ ω, 0 ≤ Y ω)
    (hM : 0 ≤ M) (hY : ∀ ω, Y ω ≤ M) :
    ∫ ω, Y ω ∂μ = ∫ t in (0:ℝ)..M, surv μ Y t := by
  rw [(integrable_of_bounded hYm h0 hY).integral_eq_integral_meas_lt
      (Filter.Eventually.of_forall h0), intervalIntegral.integral_of_le hM,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self]
  · rfl
  refine Filter.Eventually.of_forall (fun t ht => ?_)
  have htM : M < t := by
    simp only [mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
    exact ht.2 ht.1
  exact surv_eq_zero_of_ge hY htM.le

/-- nested two-level payoff (only monotonicity on `[0,1]` and `w 0 = 0` used): `Y = d1+d2` on `E2`, `d1` on `E1 \ E2`, `0` off `E1` -/
theorem rho_two_level' [IsProbabilityMeasure μ] (hmono : MonotoneOn w (Icc 0 1)) (hzero : w 0 = 0) {E1 E2 : Set Ω} {d1 d2 : ℝ}
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hY2 : ∀ ω ∈ E2, Y ω = d1 + d2) (hY1 : ∀ ω ∈ E1, ω ∉ E2 → Y ω = d1)
    (hY0 : ∀ ω, ω ∉ E1 → Y ω = 0) (h21 : E2 ⊆ E1) :
    rho μ w Y = d1 * w (μ.real E1) + d2 * w (μ.real E2) := by
  have hbd : ∀ ω, Y ω ≤ d1 + d2 := by
    intro ω
    by_cases h2 : ω ∈ E2
    · rw [hY2 ω h2]
    · by_cases h1 : ω ∈ E1
      · rw [hY1 ω h1 h2]; linarith
      · rw [hY0 ω h1]; linarith
  rw [rho_eq_interval hzero (by linarith) hbd]
  have hint := fun a b => (wsurv_antitone' (μ := μ) hmono Y).intervalIntegrable (μ := volume) (a := a) (b := b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 d1) (hint d1 (d1 + d2))]
  have e1 : ∫ t in (0:ℝ)..d1, w (surv μ Y t) = (d1 - 0) * w (μ.real E1) := by
    refine integral_eq_const_on_Ioo hd1 (fun t ht => ?_)
    unfold surv
    congr 2
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      by_contra h1
      rw [hY0 ω h1] at h; linarith [ht.1]
    · intro h1
      by_cases h2 : ω ∈ E2
      · rw [hY2 ω h2]; linarith [ht.2]
      · rw [hY1 ω h1 h2]; exact ht.2
  have e2 : ∫ t in d1..(d1 + d2), w (surv μ Y t) = (d1 + d2 - d1) * w (μ.real E2) := by
    refine integral_eq_const_on_Ioo (by linarith) (fun t ht => ?_)
    unfold surv
    congr 2
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      by_contra h2
      by_cases h1 : ω ∈ E1
      · rw [hY1 ω h1 h2] at h; linarith [ht.1]
      · rw [hY0 ω h1] at h; linarith [ht.1]
    · intro h2
      rw [hY2 ω h2]; exact ht.2
  rw [e1, e2]; ring

/-- nested two-level payoff: `Y = d1+d2` on `E2`, `d1` on `E1 \ E2`, `0` off `E1` -/
theorem rho_two_level [IsProbabilityMeasure μ] (hw : IsWeight w) {E1 E2 : Set Ω} {d1 d2 : ℝ}
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hY2 : ∀ ω ∈ E2, Y ω = d1 + d2) (hY1 : ∀ ω ∈ E1, ω ∉ E2 → Y ω = d1)
    (hY0 : ∀ ω, ω ∉ E1 → Y ω = 0) (h21 : E2 ⊆ E1) :
    rho μ w Y = d1 * w (μ.real E1) + d2 * w (μ.real E2) :=
  rho_two_level' hw.mono hw.zero hd1 hd2 hY2 hY1 hY0 h21

/-- a constant payoff `c ≥ 0` has value `c` -/
theorem rho_const [IsProbabilityMeasure μ] (hw : IsWeight w) {c : ℝ} (hc : 0 ≤ c) :
    rho μ w (fun _ => c) = c := by
  have := rho_two_level (μ := μ) (Y := fun _ => c) hw (E1 := univ) (E2 := ∅) hc le_rfl
    (by simp) (by simp) (by simp) (empty_subset _)
  rw [this]; simp [hw.one]

/-- an indicator payoff `d 1_E` -/
theorem rho_indicator [IsProbabilityMeasure μ] (hw : IsWeight w) {E : Set Ω} {d : ℝ} (hd : 0 ≤ d)
    (hY1 : ∀ ω ∈ E, Y ω = d) (hY0 : ∀ ω, ω ∉ E → Y ω = 0) :
    rho μ w Y = d * w (μ.real E) := by
  have := rho_two_level (μ := μ) (Y := Y) hw (E1 := E) (E2 := ∅) hd le_rfl
    (by simp) (fun ω h _ => by rw [hY1 ω h]) hY0 (empty_subset _)
  rw [this]; simp

/-- `ρ_w(d 1_E) = d w(P E)` -/
theorem rho_ind [IsProbabilityMeasure μ] (hw : IsWeight w) (E : Set Ω) {d : ℝ} (hd : 0 ≤ d) :
    rho μ w (E.indicator fun _ => d) = d * w (μ.real E) :=
  rho_indicator (E := E) hw hd (fun ω h => by simp [h]) (fun ω h => by simp [h])

/-- `ρ_w(Y) ≤ a + b E Y` when `w(s) ≤ a + b s` on `[0,1]` and `0 ≤ Y ≤ 1` -/
theorem rho_le_affine [IsProbabilityMeasure μ] (hw : IsWeight w) {a b : ℝ}
    (hab : ∀ s ∈ Icc (0:ℝ) 1, w s ≤ a + b * s) (hYm : Measurable Y) (h0 : ∀ ω, 0 ≤ Y ω)
    (h1 : ∀ ω, Y ω ≤ 1) : rho μ w Y ≤ a + b * ∫ ω, Y ω ∂μ := by
  rw [rho_eq_interval hw.zero zero_le_one h1, integral_eq_surv hYm h0 zero_le_one h1]
  have hS : IntervalIntegrable (surv μ Y) volume 0 1 := (surv_antitone Y).intervalIntegrable
  calc ∫ t in (0:ℝ)..1, w (surv μ Y t)
      ≤ ∫ t in (0:ℝ)..1, (a + b * surv μ Y t) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (wsurv_antitone hw Y).intervalIntegrable
          (intervalIntegrable_const.add (hS.const_mul b)) (fun t _ => hab _ (surv_mem t))
    _ = a + b * ∫ t in (0:ℝ)..1, surv μ Y t := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hS.const_mul b),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp

/-- `ρ_w` only depends on the a.e. class of `Y` -/
theorem rho_congr_ae {Y' : Ω → ℝ} (h : Y =ᵐ[μ] Y') : rho μ w Y = rho μ w Y' := by
  have hs : ∀ t, surv μ Y t = surv μ Y' t := by
    intro t
    show (μ {ω | t < Y ω}).toReal = (μ {ω | t < Y' ω}).toReal
    rw [measure_congr (show {ω | t < Y ω} =ᵐ[μ] {ω | t < Y' ω} by
      filter_upwards [h] with ω hω
      show (t < Y ω) = (t < Y' ω)
      rw [hω])]
  unfold rho
  simp only [hs]

/-- utility of a jackpot allocation of the constant `1`: `ρ_w(Y_i) = w(P(A_i))` -/
theorem rho_jackpot [IsProbabilityMeasure μ] (hw : IsWeight w) {A : Set Ω}
    (h : Y =ᵐ[μ] A.indicator (fun _ => (1:ℝ))) : rho μ w Y = w (μ.real A) := by
  rw [rho_congr_ae h, rho_indicator (E := A) hw zero_le_one (fun ω hω => by simp [hω])
    (fun ω hω => by simp [hω]), one_mul]

/-- λ-optimal with all weights positive implies Pareto optimal -/
theorem isPO_of_lamOpt {n : ℕ} {μ : Measure Ω} {w : ℝ → ℝ} {X : Ω → ℝ} {lam : Fin n → ℝ}
    {Y : Fin n → Ω → ℝ} (hl : ∀ i, 0 < lam i) (h : IsLamOpt μ w X lam Y) : IsPO μ w X Y := by
  refine ⟨h.1, ?_⟩
  rintro ⟨Z, hZ, hge, i, hi⟩
  have h1 := h.2 Z hZ
  have h2 : ∑ j, lam j * rho μ w (Y j) < ∑ j, lam j * rho μ w (Z j) :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hge j) (hl j).le)
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (hl i)⟩
  linarith

/-- in a jackpot allocation of the constant 1, every payoff is a.s. 0 or 1 -/
lemma jackpot_ae_01 {n : ℕ} {μ : Measure Ω} {Y : Fin n → Ω → ℝ}
    (h : IsJackpot μ (fun _ => (1:ℝ)) Y) (i : Fin n) : ∀ᵐ ω ∂μ, Y i ω = 0 ∨ Y i ω = 1 := by
  obtain ⟨A, -, -, -, hY⟩ := h
  filter_upwards [hY i] with ω hω
  rw [hω]; by_cases hA : ω ∈ A i <;> simp [hA]

/-- a payoff taking a value other than 0 and 1 with positive probability is not part of a jackpot
allocation of 1 -/
lemma not_jackpot_of_value {n : ℕ} {μ : Measure Ω} {Y : Fin n → Ω → ℝ} (i : Fin n) {c : ℝ}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) {B : Set Ω} (hB : μ B ≠ 0) (hYB : ∀ ω ∈ B, Y i ω = c) :
    ¬ IsJackpot μ (fun _ => (1:ℝ)) Y := by
  intro h
  have h01 := jackpot_ae_01 h i
  rw [Filter.Eventually, mem_ae_iff] at h01
  apply hB
  apply measure_mono_null _ h01
  intro ω hω
  simp only [mem_compl_iff, mem_setOf_eq, not_or]
  rw [hYB ω hω]; exact ⟨hc0, hc1⟩

/-- utility vector of a jackpot allocation of 1: `ŵ(p)` with `p_i = P(A_i)`, `p ∈ Δ_n` -/
theorem jackpot_util {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℝ → ℝ} (hw : IsWeight w)
    {Y : Fin n → Ω → ℝ} (h : IsJackpot μ (fun _ => (1:ℝ)) Y) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ i, rho μ w (Y i) = w (p i) := by
  obtain ⟨A, hm, hd, hu, hY⟩ := h
  refine ⟨fun i => μ.real (A i), fun i => measureReal_nonneg, ?_, fun i => rho_jackpot hw (hY i)⟩
  have := measureReal_iUnion_fintype (μ := μ) (f := A) hd hm
  rw [hu, probReal_univ] at this
  exact this.symm

section cells
/-! Finite cell partitions: a measurable partition `C : Fin m → Set Ω` and payoffs constant on cells. -/

/-- measurable partition of `Ω` into `m` cells -/
structure IsCellPartition {m : ℕ} (C : Fin m → Set Ω) : Prop where
  meas : ∀ k, MeasurableSet (C k)
  disj : Pairwise fun k l => Disjoint (C k) (C l)
  cover : ∀ ω, ∃ k, ω ∈ C k

/-- the payoff equal to `a k` on cell `C k` -/
noncomputable def cellFun {m : ℕ} (C : Fin m → Set Ω) (a : Fin m → ℝ) : Ω → ℝ :=
  fun ω => ∑ k, (C k).indicator (fun _ => a k) ω

variable {m : ℕ} {C : Fin m → Set Ω}

lemma cellFun_of_mem (hC : IsCellPartition C) (a : Fin m → ℝ) {k : Fin m} {ω : Ω}
    (hω : ω ∈ C k) : cellFun C a ω = a k := by
  unfold cellFun
  rw [Finset.sum_eq_single k]
  · simp [hω]
  · intro l _ hl
    have : ω ∉ C l := Set.disjoint_left.1 (hC.disj (Ne.symm hl)) hω
    simp [this]
  · simp

lemma cellFun_measurable (hC : IsCellPartition C) (a : Fin m → ℝ) : Measurable (cellFun C a) :=
  Finset.measurable_sum _ (fun k _ => measurable_const.indicator (hC.meas k))

lemma measureReal_cellUnion {μ : Measure Ω} [IsFiniteMeasure μ] (hC : IsCellPartition C)
    (S : Finset (Fin m)) : μ.real (⋃ k ∈ S, C k) = ∑ k ∈ S, μ.real (C k) :=
  measureReal_biUnion_finset (fun k _ l _ hkl => hC.disj hkl) (fun k _ => hC.meas k)

/-- two-level payoff on cells: values in `{0, d1, d1+d2}` -/
theorem rho_cell_two_level' {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℝ → ℝ}
    (hmono : MonotoneOn w (Icc 0 1)) (hzero : w 0 = 0)
    (hC : IsCellPartition C) {a : Fin m → ℝ} {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 ≤ d2)
    (ha : ∀ k, a k = 0 ∨ a k = d1 ∨ a k = d1 + d2) :
    rho μ w (cellFun C a) =
      d1 * w (∑ k, if a k ≠ 0 then μ.real (C k) else 0) +
      d2 * w (∑ k, if a k = d1 + d2 then μ.real (C k) else 0) := by
  classical
  set S1 := Finset.univ.filter (fun k => a k ≠ 0)
  set S2 := Finset.univ.filter (fun k => a k = d1 + d2)
  have h1 : (∑ k, if a k ≠ 0 then μ.real (C k) else 0) = μ.real (⋃ k ∈ S1, C k) := by
    rw [measureReal_cellUnion hC, Finset.sum_filter]
  have h2 : (∑ k, if a k = d1 + d2 then μ.real (C k) else 0) = μ.real (⋃ k ∈ S2, C k) := by
    rw [measureReal_cellUnion hC, Finset.sum_filter]
  rw [h1, h2]
  apply rho_two_level' hmono hzero hd1.le hd2
  · intro ω hω
    simp only [Set.mem_iUnion] at hω
    obtain ⟨k, hk, hωk⟩ := hω
    rw [cellFun_of_mem hC a hωk]
    exact (Finset.mem_filter.1 hk).2
  · intro ω hω hn
    simp only [Set.mem_iUnion] at hω hn
    obtain ⟨k, hk, hωk⟩ := hω
    rw [cellFun_of_mem hC a hωk]
    have hk0 : a k ≠ 0 := (Finset.mem_filter.1 hk).2
    have hk2 : a k ≠ d1 + d2 := fun h => hn ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hωk⟩
    rcases ha k with h | h | h
    · exact absurd h hk0
    · exact h
    · exact absurd h hk2
  · intro ω hω
    obtain ⟨k, hωk⟩ := hC.cover ω
    rw [cellFun_of_mem hC a hωk]
    by_contra hne
    exact hω (Set.mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, hωk⟩)
  · intro ω hω
    simp only [Set.mem_iUnion] at hω ⊢
    obtain ⟨k, hk, hωk⟩ := hω
    refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hωk⟩
    rw [(Finset.mem_filter.1 hk).2]; linarith

theorem rho_cell_two_level {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℝ → ℝ} (hw : IsWeight w)
    (hC : IsCellPartition C) {a : Fin m → ℝ} {d1 d2 : ℝ} (hd1 : 0 < d1) (hd2 : 0 ≤ d2)
    (ha : ∀ k, a k = 0 ∨ a k = d1 ∨ a k = d1 + d2) :
    rho μ w (cellFun C a) =
      d1 * w (∑ k, if a k ≠ 0 then μ.real (C k) else 0) +
      d2 * w (∑ k, if a k = d1 + d2 then μ.real (C k) else 0) :=
  rho_cell_two_level' hw.mono hw.zero hC hd1 hd2 ha

/-- an allocation given by a table `a k i` (payoff of agent `i` on cell `k`) -/
lemma cell_isAlloc {n : ℕ} (hC : IsCellPartition C) {X : Ω → ℝ} (a : Fin m → Fin n → ℝ)
    (hnn : ∀ k i, 0 ≤ a k i) (hX : ∀ k ω, ω ∈ C k → ∑ i, a k i = X ω) :
    IsAlloc X (fun i => cellFun C (fun k => a k i)) := by
  refine ⟨fun i => cellFun_measurable hC _, fun i ω => ?_, fun ω => ?_⟩
  · obtain ⟨k, hk⟩ := hC.cover ω
    show 0 ≤ cellFun C (fun k => a k i) ω
    rw [cellFun_of_mem hC _ hk]; exact hnn k i
  · obtain ⟨k, hk⟩ := hC.cover ω
    simp only [cellFun_of_mem hC _ hk]
    exact hX k ω hk

end cells

end lemmas

end EqBase
