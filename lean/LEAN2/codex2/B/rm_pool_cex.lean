/-
rm:pool:cex (Proposition, APPROACH/claims/rm.tex l.145-151; proof APPROACH/proofs/rm.tex, "Proof of
Proposition rm:pool:cex").

Statement in words. For s = 2, g(x) = max(1{x_1 > 0}, x_2) is an S-distortion function, ρ_g satisfies
[S-PE] and [S-PM], and g is not of the form g~ + φ∘π with g~ continuous on [0,1]² and φ : {0,*,1}² → ℝ.
So the conjectured characterisation of [S-PE] and [S-PM] by such forms is false.

Lean (coordinates Fin 2 = {0,1} for the document's x_1, x_2):
  * `cube` = [0,1]²; `g x = max (if 0 < x 0 then 1 else 0) (x 1)`.
  * `SDist g`: componentwise non-decreasing on the cube (x ≤ y coordinatewise ⇒ g x ≤ g y), g(0) = 0,
    g(1) = 1 (the document's definition of an S-distortion function).
  * `Cstar g`: condition (C*) of the document verbatim: for every coordinate k, all x, y in the cube with
    y ≤ x, all t > 0 with y_k > 0 and x_k + t < 1: g(x + t e_k) - g(x) ≤ g(y + t e_k) - g(y).
  * `pat x` = the face pattern π(x) ∈ {0,*,1}² (`Pat.zero`, `Pat.star`, `Pat.one`).
  * `Representable g`: ∃ g~ continuous on the cube and φ : (Fin 2 → Pat) → ℝ with g = g~ + φ∘pat on the
    cube.
  Theorems: `g_sdist`, `g_cstar`, `g_concave_x1`, `g_concave_x2`, `g_submodular` (componentwise concave and
  submodular on the cube: the known sufficient condition for [S-PE]), `g_not_representable`, and
  `pool_cex` (all together).
  * scenarioRisk is the document's Choquet integral with the two scenario
    probabilities as measures, on Ioc 0 1 (endpoints are Lebesgue null).
  * seniorTranche and prefixPool are the document's normalized tranche and
    first-n average. ScenarioCIID uses the equivalent conditional-law
    formulation: the conditional law of every finite prefix is the product
    of copies of the conditional first marginal, almost everywhere under
    the mixing variable's law.
  * scenarioRisk_pooling_ciid proves both pooling properties using the
    identity ρ_g(X) = E₂[max(ess sup₁ X, X)]. The proof holds for arbitrary
    scenario probability measures, without disjointness or atomlessness.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

open Filter Topology

noncomputable section
namespace RmPoolCex

def cube : Set (Fin 2 → ℝ) := {x | ∀ k, 0 ≤ x k ∧ x k ≤ 1}

def g (x : Fin 2 → ℝ) : ℝ := max (if 0 < x 0 then 1 else 0) (x 1)

def SDist (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  (∀ x ∈ cube, ∀ y ∈ cube, x ≤ y → f x ≤ f y) ∧ f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1

/-- the unit vector `e_k` -/
def ev (k : Fin 2) : Fin 2 → ℝ := fun w => if w = k then 1 else 0

def Cstar (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ (k : Fin 2) (x y : Fin 2 → ℝ), x ∈ cube → y ∈ cube → y ≤ x → ∀ t : ℝ, 0 < t → 0 < y k →
    x k + t < 1 → f (x + t • ev k) - f x ≤ f (y + t • ev k) - f y

inductive Pat | zero | star | one

def pat (x : Fin 2 → ℝ) : Fin 2 → Pat := fun k =>
  if x k = 0 then Pat.zero else if x k = 1 then Pat.one else Pat.star

def Representable (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ gt : (Fin 2 → ℝ) → ℝ, ContinuousOn gt cube ∧ ∃ φ : (Fin 2 → Pat) → ℝ,
    ∀ x ∈ cube, f x = gt x + φ (pat x)

lemma g_pos {x : Fin 2 → ℝ} (hx : x ∈ cube) (h : 0 < x 0) : g x = 1 := by
  simp only [g, if_pos h]; exact max_eq_left (hx 1).2

lemma g_zero {x : Fin 2 → ℝ} (hx : x ∈ cube) (h : ¬ 0 < x 0) : g x = x 1 := by
  simp only [g, if_neg h]; exact max_eq_right (hx 1).1

theorem g_sdist : SDist g := by
  refine ⟨fun x hx y hy hxy => ?_, ?_, ?_⟩
  · by_cases hx0 : 0 < x 0
    · have hy0 : 0 < y 0 := lt_of_lt_of_le hx0 (hxy 0)
      rw [g_pos hx hx0, g_pos hy hy0]
    · rw [g_zero hx hx0]
      by_cases hy0 : 0 < y 0
      · rw [g_pos hy hy0]; exact (hx 1).2
      · rw [g_zero hy hy0]; exact hxy 1
  · simp [g]
  · simp [g]

theorem g_cstar : Cstar g := by
  intro k x y hx hy hyx t ht hyk hxk
  have hxt : x + t • ev k ∈ cube := by
    intro w
    simp only [Pi.add_apply, Pi.smul_apply, ev, smul_eq_mul]
    split_ifs with hw
    · subst hw; exact ⟨by linarith [(hx w).1], by linarith⟩
    · simp [hx w]
  have hyt : y + t • ev k ∈ cube := by
    intro w
    simp only [Pi.add_apply, Pi.smul_apply, ev, smul_eq_mul]
    split_ifs with hw
    · subst hw; exact ⟨by linarith [(hy w).1], by linarith [hyx w]⟩
    · simp [hy w]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · -- k = 1 (Lean 0): all four values are 1
    have hx0 : 0 < x 0 := lt_of_lt_of_le hyk (hyx 0)
    have h1 : 0 < (x + t • ev 0) 0 := by simp [ev]; linarith
    have h2 : 0 < (y + t • ev 0) 0 := by simp [ev]; linarith
    rw [g_pos hxt h1, g_pos hx hx0, g_pos hyt h2, g_pos hy hyk]
  · -- k = 2 (Lean 1)
    have e0 : ∀ z : Fin 2 → ℝ, (z + t • ev 1) 0 = z 0 := fun z => by simp [ev]
    have e1 : ∀ z : Fin 2 → ℝ, (z + t • ev 1) 1 = z 1 + t := fun z => by simp [ev]
    by_cases hx0 : 0 < x 0
    · rw [g_pos hxt (by rw [e0]; exact hx0), g_pos hx hx0, sub_self]
      by_cases hy0 : 0 < y 0
      · rw [g_pos hyt (by rw [e0]; exact hy0), g_pos hy hy0]; norm_num
      · rw [g_zero hyt (by rw [e0]; exact hy0), g_zero hy hy0, e1]; linarith
    · have hy0 : ¬ 0 < y 0 := fun h => hx0 (lt_of_lt_of_le h (hyx 0))
      rw [g_zero hxt (by rw [e0]; exact hx0), g_zero hx hx0, g_zero hyt (by rw [e0]; exact hy0),
        g_zero hy hy0, e1, e1]
      linarith

/-- concavity in `x_1` (Lean coordinate 0) for fixed `x_2 ∈ [0,1]` -/
theorem g_concave_x1 (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun a => g ![a, b]) := by
  refine ⟨convex_Icc 0 1, fun a ha a' ha' p q hp hq hpq => ?_⟩
  have hv : ∀ c ∈ Set.Icc (0:ℝ) 1, g ![c, b] = if 0 < c then 1 else b := by
    intro c hc
    have hm : (![c, b] : Fin 2 → ℝ) ∈ cube := by
      intro w; fin_cases w
      · exact hc
      · exact hb
    by_cases h : 0 < c
    · rw [if_pos h]; exact g_pos hm (by simpa using h)
    · rw [if_neg h]; exact g_zero hm (by simpa using h)
  have hm : p • a + q • a' ∈ Set.Icc (0:ℝ) 1 := convex_Icc 0 1 ha ha' hp hq hpq
  simp only [smul_eq_mul] at hm ⊢
  rw [hv a ha, hv a' ha', hv _ hm]
  have hb1 := hb.2
  have hle : ∀ c : ℝ, (if 0 < c then (1:ℝ) else b) ≤ 1 := fun c => by split_ifs <;> linarith
  by_cases hpos : 0 < p * a + q * a'
  · rw [if_pos hpos]
    have := mul_le_mul_of_nonneg_left (hle a) hp
    have := mul_le_mul_of_nonneg_left (hle a') hq
    linarith
  · rw [if_neg hpos]
    have h1 : 0 ≤ p * a := mul_nonneg hp ha.1
    have h2 : 0 ≤ q * a' := mul_nonneg hq ha'.1
    have hpa : p * a = 0 := by linarith
    have hqa : q * a' = 0 := by linarith
    have t1 : p * (if 0 < a then (1:ℝ) else b) = p * b := by
      split_ifs with h
      · rcases mul_eq_zero.mp hpa with h' | h'
        · rw [h']; ring
        · linarith
      · rfl
    have t2 : q * (if 0 < a' then (1:ℝ) else b) = q * b := by
      split_ifs with h
      · rcases mul_eq_zero.mp hqa with h' | h'
        · rw [h']; ring
        · linarith
      · rfl
    rw [t1, t2]
    have : p * b + q * b = (p + q) * b := by ring
    rw [this, hpq, one_mul]

/-- concavity in `x_2` (Lean coordinate 1) for fixed `x_1 ∈ [0,1]` -/
theorem g_concave_x2 (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun b => g ![a, b]) := by
  refine ⟨convex_Icc 0 1, fun b hb b' hb' p q hp hq hpq => ?_⟩
  have hv : ∀ c ∈ Set.Icc (0:ℝ) 1, g ![a, c] = if 0 < a then 1 else c := by
    intro c hc
    have hm : (![a, c] : Fin 2 → ℝ) ∈ cube := by
      intro w; fin_cases w
      · exact ha
      · exact hc
    by_cases h : 0 < a
    · rw [if_pos h]; exact g_pos hm (by simpa using h)
    · rw [if_neg h]; exact g_zero hm (by simpa using h)
  have hm : p • b + q • b' ∈ Set.Icc (0:ℝ) 1 := convex_Icc 0 1 hb hb' hp hq hpq
  simp only [smul_eq_mul] at hm ⊢
  rw [hv b hb, hv b' hb', hv _ hm]
  split_ifs
  · linarith
  · exact le_refl _

/-- submodularity on the cube -/
theorem g_submodular (x y : Fin 2 → ℝ) (hx : x ∈ cube) (hy : y ∈ cube) :
    g (x ⊔ y) + g (x ⊓ y) ≤ g x + g y := by
  have hsup : x ⊔ y ∈ cube := fun w => ⟨le_trans (hx w).1 (le_sup_left (a := x w) (b := y w)),
    sup_le (hx w).2 (hy w).2⟩
  have hinf : x ⊓ y ∈ cube := fun w => ⟨le_inf (hx w).1 (hy w).1,
    le_trans (inf_le_left (a := x w) (b := y w)) (hx w).2⟩
  have s0 : (x ⊔ y) 0 = max (x 0) (y 0) := rfl
  have s1 : (x ⊔ y) 1 = max (x 1) (y 1) := rfl
  have i0 : (x ⊓ y) 0 = min (x 0) (y 0) := rfl
  have i1 : (x ⊓ y) 1 = min (x 1) (y 1) := rfl
  by_cases hx0 : 0 < x 0 <;> by_cases hy0 : 0 < y 0
  · rw [g_pos hsup (by rw [s0]; exact lt_max_of_lt_left hx0), g_pos hinf (by rw [i0]; exact lt_min hx0 hy0),
      g_pos hx hx0, g_pos hy hy0]
  · rw [g_pos hsup (by rw [s0]; exact lt_max_of_lt_left hx0),
      g_zero hinf (by rw [i0]; intro h; exact hy0 (lt_of_lt_of_le h (min_le_right _ _))),
      g_pos hx hx0, g_zero hy hy0, i1]
    linarith [min_le_right (x 1) (y 1)]
  · rw [g_pos hsup (by rw [s0]; exact lt_max_of_lt_right hy0),
      g_zero hinf (by rw [i0]; intro h; exact hx0 (lt_of_lt_of_le h (min_le_left _ _))),
      g_zero hx hx0, g_pos hy hy0, i1]
    linarith [min_le_left (x 1) (y 1)]
  · have h1 : ¬ 0 < (x ⊔ y) 0 := by rw [s0]; intro h; rcases lt_max_iff.mp h with h | h <;> contradiction
    have h2 : ¬ 0 < (x ⊓ y) 0 := by
      rw [i0]; intro h; exact hx0 (lt_of_lt_of_le h (min_le_left _ _))
    rw [g_zero hsup h1, g_zero hinf h2, g_zero hx hx0, g_zero hy hy0, s1, i1]
    rcases le_total (x 1) (y 1) with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]

/-- **Non-representability**: `g` is not `g~ + φ ∘ π` with `g~` continuous on the cube. -/
theorem g_not_representable : ¬ Representable g := by
  rintro ⟨gt, hgt, φ, hrep⟩
  have key : ∀ b ∈ Set.Ioo (0:ℝ) 1, b - φ ![Pat.zero, Pat.star] = 1 - φ ![Pat.star, Pat.star] := by
    intro b hb
    have hp : (![0, b] : Fin 2 → ℝ) ∈ cube := by
      intro w; fin_cases w
      · simp
      · exact ⟨hb.1.le, hb.2.le⟩
    have hpat0 : pat ![0, b] = ![Pat.zero, Pat.star] := by
      funext w; fin_cases w
      · simp [pat]
      · simp [pat, hb.1.ne', hb.2.ne]
    have h0 := hrep _ hp
    rw [g_zero hp (by simp), hpat0] at h0
    -- along `(t, b)`, `t ↓ 0`
    have hpath : Tendsto (fun t : ℝ => (![t, b] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝[cube] ![0, b]) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => (![t, b] : Fin 2 → ℝ)) := by
          refine continuous_pi (fun w => ?_)
          fin_cases w
          · exact continuous_id
          · exact continuous_const
        exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
        intro w; fin_cases w
        · exact ⟨by simpa using ht.1.le, by simpa using ht.2.le⟩
        · exact ⟨hb.1.le, hb.2.le⟩
    have hlim := (hgt _ hp).tendsto.comp hpath
    have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), (gt ∘ fun t : ℝ => (![t, b] : Fin 2 → ℝ)) t =
        1 - φ ![Pat.star, Pat.star] := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      have hq : (![t, b] : Fin 2 → ℝ) ∈ cube := by
        intro w; fin_cases w
        · exact ⟨by simpa using ht.1.le, by simpa using ht.2.le⟩
        · exact ⟨hb.1.le, hb.2.le⟩
      have hpat : pat ![t, b] = ![Pat.star, Pat.star] := by
        funext w; fin_cases w
        · simp [pat, ht.1.ne', ht.2.ne]
        · simp [pat, hb.1.ne', hb.2.ne]
      have h1 := hrep _ hq
      rw [g_pos hq (by simpa using ht.1), hpat] at h1
      simp only [Function.comp]
      linarith
    have hlim2 : Tendsto (gt ∘ fun t : ℝ => (![t, b] : Fin 2 → ℝ)) (𝓝[>] 0)
        (𝓝 (1 - φ ![Pat.star, Pat.star])) := tendsto_const_nhds.congr' (hev.mono fun t h => h.symm)
    have := tendsto_nhds_unique hlim hlim2
    have hb1 : (![0, b] : Fin 2 → ℝ) 1 = b := rfl
    rw [hb1] at h0
    linarith
  have e1 := key (1/4) ⟨by norm_num, by norm_num⟩
  have e2 := key (1/2) ⟨by norm_num, by norm_num⟩
  linarith

/-- **Proposition rm:pool:cex**, the parts checked here. -/
theorem pool_cex : SDist g ∧ Cstar g ∧
    (∀ b ∈ Set.Icc (0:ℝ) 1, ConcaveOn ℝ (Set.Icc 0 1) (fun a => g ![a, b])) ∧
    (∀ a ∈ Set.Icc (0:ℝ) 1, ConcaveOn ℝ (Set.Icc 0 1) (fun b => g ![a, b])) ∧
    (∀ x ∈ cube, ∀ y ∈ cube, g (x ⊔ y) + g (x ⊓ y) ≤ g x + g y) ∧ ¬ Representable g :=
  ⟨g_sdist, g_cstar, g_concave_x1, g_concave_x2, fun x hx y hy => g_submodular x y hx hy,
   g_not_representable⟩

end RmPoolCex

#print axioms RmPoolCex.pool_cex
#print axioms RmPoolCex.g_not_representable
#print axioms RmPoolCex.g_cstar

namespace RmPoolCex

open MeasureTheory Set

/-- The Choquet integral in the claim with the two scenario probabilities. -/
noncomputable def scenarioRisk {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ z in Ioc (0 : ℝ) 1, g ![P.real {ω | z < X ω}, Q.real {ω | z < X ω}]

/-- For this distortion the Choquet integral is the second scenario's
expectation after flooring the loss at the first scenario's essential supremum. -/
theorem scenarioRisk_eq_integral_max {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} (hX : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1) :
    scenarioRisk P Q X = ∫ ω, max (essSup X P) (X ω) ∂Q := by
  let s := essSup X P
  have hb : ∃ c : ℝ, X ≤ᵐ[P] fun _ => c := ⟨1, ae_of_all _ hX1⟩
  have hs : X ≤ᵐ[P] fun _ => s := ae_le_essSup hb
  have hcb := Filter.isCoboundedUnder_le_of_le (ae P) hX0
  have hs1 : s ≤ 1 := essSup_le_of_ae_le 1 (ae_of_all _ hX1) hcb
  have hf : Integrable (fun ω => max s (X ω)) Q := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_const.max hX).aestronglyMeasurable ?_
    exact ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hX0 ω).trans (le_max_right _ _))]
      exact max_le hs1 (hX1 ω))
  rw [hf.integral_eq_integral_meas_lt (ae_of_all _ fun ω => (hX0 ω).trans (le_max_right _ _))]
  have hrestrict :
      (∫ z in Ioi (0 : ℝ), Q.real {ω | z < max s (X ω)}) =
      ∫ z in Ioc (0 : ℝ) 1, Q.real {ω | z < max s (X ω)} :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi Ioc_subset_Ioi_self (by
      apply Eventually.of_forall
      intro z hz
      have hz1 : 1 < z := lt_of_not_ge (fun h => hz.2 ⟨hz.1, h⟩)
      have he : {ω | z < max s (X ω)} = ∅ := by
        ext ω
        simp [not_lt.mpr (hs1.trans hz1.le), not_lt.mpr ((hX1 ω).trans hz1.le)]
      rw [he, measureReal_empty])
  rw [hrestrict]
  unfold scenarioRisk
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z _
  change g ![P.real {ω | z < X ω}, Q.real {ω | z < X ω}] =
    Q.real {ω | z < max s (X ω)}
  by_cases hz : z < s
  · have hpos : 0 < P.real {ω | z < X ω} := by
      by_contra! h
      have hzero : P {ω | z < X ω} = 0 := (measureReal_eq_zero_iff).mp (le_antisymm h (by positivity))
      have hle : X ≤ᵐ[P] fun _ => z := by
        rw [measure_eq_zero_iff_ae_notMem] at hzero
        exact hzero.mono fun ω hω => le_of_not_gt hω
      exact (not_le_of_gt hz) (essSup_le_of_ae_le z hle hcb)
    have he : {ω | z < max s (X ω)} = univ := by
      ext ω
      simp [hz]
    rw [he, probReal_univ]
    simp [g, hpos, max_eq_left measureReal_le_one]
  · have hzero : P.real {ω | z < X ω} = 0 := by
      apply (measureReal_eq_zero_iff (μ := P) (s := {ω | z < X ω})).mpr
      rw [measure_eq_zero_iff_ae_notMem]
      exact hs.mono fun ω hω => not_lt_of_ge (hω.trans (le_of_not_gt hz))
    have he : {ω | z < max s (X ω)} = {ω | z < X ω} := by
      ext ω
      simp [lt_max_iff, hz]
    rw [he]
    simp [g, hzero, max_eq_right (measureReal_nonneg : 0 ≤ Q.real {ω | z < X ω})]

end RmPoolCex

#print axioms RmPoolCex.scenarioRisk_eq_integral_max

namespace RmPoolCex

open MeasureTheory Set
open scoped BigOperators

/-- Jensen comparison for the specific distortion under a family of
leave-one-out upper bounds with common first-scenario essential supremum
and common second-scenario floored mean. -/
theorem scenarioRisk_le_of_average {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 0 < n) (X : Ω → ℝ) (Y : Fin n → Ω → ℝ)
    (hX : Measurable X) (hY : ∀ i, Measurable (Y i))
    (hXb : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 1) (hYb : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1)
    (havg : ∀ ω, (n : ℝ) * X ω ≤ ∑ i, Y i ω)
    (s R : ℝ) (hs : ∀ i, essSup (Y i) P = s)
    (hR : ∀ i, ∫ ω, max s (Y i ω) ∂Q = R) :
    scenarioRisk P Q X ≤ R := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hYle : ∀ᵐ ω ∂P, ∀ i, Y i ω ≤ s := by
    rw [ae_all_iff]
    intro i
    rw [← hs i]
    exact ae_le_essSup ⟨1, ae_of_all _ fun ω => (hYb i ω).2⟩
  have hXs : essSup X P ≤ s := by
    apply essSup_le_of_ae_le s _ (Filter.isCoboundedUnder_le_of_le (ae P) fun ω => (hXb ω).1)
    filter_upwards [hYle] with ω hω
    apply le_of_mul_le_mul_left _ hnR
    exact (havg ω).trans (by simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hω i))
  have hs1 : s ≤ 1 := by
    let i : Fin n := ⟨0, hn⟩
    rw [← hs i]
    exact essSup_le_of_ae_le 1 (ae_of_all _ fun ω => (hYb i ω).2)
      (Filter.isCoboundedUnder_le_of_le (ae P) fun ω => (hYb i ω).1)
  have hInt (c : ℝ) (Z : Ω → ℝ) (hZ : Measurable Z)
      (hZb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) (hc : c ≤ 1) :
      Integrable (fun ω => max c (Z ω)) Q := by
    refine (integrable_const (1 : ℝ)).mono' (measurable_const.max hZ).aestronglyMeasurable ?_
    exact ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hZb ω).1.trans (le_max_right _ _))]
      exact max_le hc (hZb ω).2)
  have hp (ω : Ω) : (n : ℝ) * max (essSup X P) (X ω) ≤ ∑ i, max s (Y i ω) := by
    rw [mul_max_of_nonneg _ _ hnR.le, max_le_iff]
    constructor
    · calc
        _ ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_left hXs hnR.le
        _ = ∑ _ : Fin n, s := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => le_max_left s (Y i ω)
    · exact (havg ω).trans (Finset.sum_le_sum fun i _ => le_max_right s (Y i ω))
  rw [scenarioRisk_eq_integral_max P Q hX (fun ω => (hXb ω).1) (fun ω => (hXb ω).2)]
  apply le_of_mul_le_mul_left _ hnR
  have hi := integral_mono
    ((hInt _ X hX hXb (hXs.trans hs1)).const_mul (n : ℝ))
    (integrable_finsetSum _ (fun i _ => hInt s (Y i) (hY i) (hYb i) hs1)) hp
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hInt s (Y i) (hY i) (hYb i) hs1)] at hi
  simpa [hR, nsmul_eq_mul] using hi

end RmPoolCex

#print axioms RmPoolCex.scenarioRisk_le_of_average

namespace RmPoolCex

open MeasureTheory Set
open scoped BigOperators

private theorem essSup_eq_of_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 1) (hy : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 1)
    (hl : P.map X = P.map Y) : essSup X P = essSup Y P := by
  have he (c : ℝ) : (∀ᵐ ω ∂P, X ω ≤ c) ↔ ∀ᵐ ω ∂P, Y ω ≤ c := by
    have h₁ := ae_map_iff (μ := P) hX.aemeasurable (measurableSet_Iic (a := c))
    have h₂ := ae_map_iff (μ := P) hY.aemeasurable (measurableSet_Iic (a := c))
    rw [hl] at h₁
    exact h₁.symm.trans h₂
  apply le_antisymm
  · exact essSup_le_of_ae_le _ ((he _).mpr (ae_le_essSup ⟨1, ae_of_all _ fun ω => (hy ω).2⟩))
      (Filter.isCoboundedUnder_le_of_le (ae P) fun ω => (hx ω).1)
  · exact essSup_le_of_ae_le _ ((he _).mp (ae_le_essSup ⟨1, ae_of_all _ fun ω => (hx ω).2⟩))
      (Filter.isCoboundedUnder_le_of_le (ae P) fun ω => (hy ω).1)

noncomputable def seniorTranche (K x : ℝ) := max (x-K) 0 / (1-K)
noncomputable def pooled {n : ℕ} (a : Fin n → ℝ) := (∑ i, a i) / n
noncomputable def omitted {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :=
  ((∑ j, a j) - a i) / ((n : ℝ)-1)

/-- The pooling/tranche comparison under equality in law of all
leave-one-out pools in both scenarios. -/
theorem scenarioRisk_leave_one_out {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 1 < n) (L : Ω → Fin n → ℝ)
    (hL : ∀ i, Measurable (fun ω => L ω i))
    (hLb : ∀ ω i, 0 ≤ L ω i ∧ L ω i ≤ 1) (i₀ : Fin n)
    (hlP : ∀ i, P.map (fun ω => omitted (L ω) i) = P.map (fun ω => omitted (L ω) i₀))
    (hlQ : ∀ i, Q.map (fun ω => omitted (L ω) i) = Q.map (fun ω => omitted (L ω) i₀))
    {K : ℝ} (_hK : 0 ≤ K) (hK' : K < 1) :
    scenarioRisk P Q (fun ω => seniorTranche K (pooled (L ω))) ≤
      scenarioRisk P Q (fun ω => seniorTranche K (omitted (L ω) i₀)) := by
  classical
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hnR : 0 < (n : ℝ) := by linarith
  have hden : 0 < (n : ℝ)-1 := by linarith
  have hKD := sub_pos.mpr hK'
  let X := fun ω => seniorTranche K (pooled (L ω))
  let Y := fun i ω => seniorTranche K (omitted (L ω) i)
  have hSm := Finset.measurable_sum (s := Finset.univ) (fun i _ => hL i)
  have hX : Measurable X := by
    exact ((hSm.div_const _).sub_const K |>.max measurable_const).div_const _
  have hY (i : Fin n) : Measurable (Y i) := by
    exact ((((hSm.sub (hL i)).div_const _).sub_const K).max measurable_const).div_const _
  have hb (x : ℝ) (h : 0 ≤ x ∧ x ≤ 1) : 0 ≤ seniorTranche K x ∧ seniorTranche K x ≤ 1 := by
    refine ⟨div_nonneg (le_max_right _ _) hKD.le, (div_le_one hKD).mpr ?_⟩
    exact max_le (sub_le_sub_right h.2 _) hKD.le
  have hXb ω : 0 ≤ X ω ∧ X ω ≤ 1 := by
    apply hb
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hLb ω i).1) hnR.le,
      (div_le_one hnR).mpr ?_⟩
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hLb ω i).2)
  have hYb i ω : 0 ≤ Y i ω ∧ Y i ω ≤ 1 := by
    apply hb
    unfold omitted
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (hLb ω j).1) hden.le,
      (div_le_one hden).mpr ?_⟩
    simpa [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hn.le] using
      Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => (hLb ω j).2)
  have havg ω : (n : ℝ) * X ω ≤ ∑ i, Y i ω := by
    have hsum : ∑ i, omitted (L ω) i = (n : ℝ) * pooled (L ω) := by
      unfold omitted pooled
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnR.ne', hden.ne']
    dsimp [X, Y, seniorTranche]
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hKD,
      mul_max_of_nonneg _ _ hnR.le, mul_zero, max_le_iff]
    refine ⟨?_, Finset.sum_nonneg fun i _ => le_max_right _ _⟩
    calc
      _ = ∑ i, (omitted (L ω) i - K) := by
        rw [Finset.sum_sub_distrib, hsum]
        simp [mul_sub, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => le_max_left _ _
  let s := essSup (Y i₀) P
  let R := ∫ ω, max s (Y i₀ ω) ∂Q
  have hT : Measurable (seniorTranche K) :=
    ((measurable_id.sub_const K).max measurable_const).div_const _
  have hmap (μ : Measure Ω) (hl : ∀ i, μ.map (fun ω => omitted (L ω) i) =
      μ.map (fun ω => omitted (L ω) i₀)) (i : Fin n) : μ.map (Y i) = μ.map (Y i₀) := by
    have ho j : Measurable (fun ω => omitted (L ω) j) := (hSm.sub (hL j)).div_const _
    change μ.map (seniorTranche K ∘ fun ω => omitted (L ω) i) =
      μ.map (seniorTranche K ∘ fun ω => omitted (L ω) i₀)
    rw [← Measure.map_map hT (ho i), ← Measure.map_map hT (ho i₀), hl i]
  have hs i : essSup (Y i) P = s := essSup_eq_of_map P (hY i) (hY i₀) (hYb i) (hYb i₀) (hmap P hlP i)
  have hR i : (∫ ω, max s (Y i ω) ∂Q) = R := by
    have hf : Measurable (fun y : ℝ => max s y) := measurable_const.max measurable_id
    dsimp [R]
    rw [← integral_map (hY i).aemeasurable hf.aestronglyMeasurable,
      ← integral_map (hY i₀).aemeasurable hf.aestronglyMeasurable, hmap Q hlQ i]
  exact (scenarioRisk_le_of_average P Q (by omega) X Y hX hY hXb hYb havg s R hs hR).trans_eq
    (by rw [scenarioRisk_eq_integral_max P Q (hY i₀) (fun ω => (hYb i₀ ω).1) (fun ω => (hYb i₀ ω).2)])

end RmPoolCex

#print axioms RmPoolCex.scenarioRisk_leave_one_out

namespace RmPoolCex

open MeasureTheory Set
open scoped BigOperators

/-- Finite exchangeability under a scenario probability. -/
def FiniteExchangeable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (L : Ω → Fin n → ℝ) : Prop :=
  ∀ e : Equiv.Perm (Fin n), P.map (fun ω i => L ω (e i)) = P.map L

private theorem omitted_map_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} {L : Ω → Fin n → ℝ} (hm : Measurable L) (hx : FiniteExchangeable P L)
    (i j : Fin n) : P.map (fun ω => omitted (L ω) i) = P.map (fun ω => omitted (L ω) j) := by
  let e := Equiv.swap j i
  have he : e j = i := Equiv.swap_apply_left _ _
  have hom : Measurable (fun a : Fin n → ℝ => omitted a j) := by
    exact ((Finset.measurable_sum (s := Finset.univ) fun k _ => measurable_pi_apply k).sub
      (measurable_pi_apply j)).div_const _
  have hperm : Measurable (fun ω k => L ω (e k)) :=
    measurable_pi_iff.mpr (fun k => (measurable_pi_apply (e k)).comp hm)
  have heq : (fun ω => omitted (L ω) i) = (fun ω => omitted (fun k => L ω (e k)) j) := by
    funext ω
    dsimp [omitted]
    rw [he, e.sum_comp]
    simp
  rw [heq]
  change P.map ((fun a => omitted a j) ∘ fun ω k => L ω (e k)) =
    P.map ((fun a => omitted a j) ∘ L)
  rw [← Measure.map_map hom hperm, hx e, Measure.map_map hom hm]

/-- A mixture of i.i.d. product laws is exchangeable. The measurable
family of marginal laws is conditional on the mixing variable. -/
theorem finiteExchangeable_of_product_mixture {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) (M : Measure E) {n : ℕ}
    (L : Ω → Fin n → ℝ) (hL : Measurable L)
    (ν : E → Measure ℝ) (hν : ∀ z, IsProbabilityMeasure (ν z))
    (hm : Measurable (fun z => Measure.pi (fun _ : Fin n => ν z)))
    (hlaw : P.map L = M.bind (fun z => Measure.pi (fun _ : Fin n => ν z))) :
    FiniteExchangeable P L := by
  intro e
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun a k => a (e k)
  have hT : Measurable T := measurable_pi_iff.mpr (fun k => measurable_pi_apply (e k))
  have hPres (z : E) : (Measure.pi (fun _ : Fin n => ν z)).map T =
      Measure.pi (fun _ : Fin n => ν z) := by
    letI := hν z
    have hh := (measurePreserving_piCongrLeft (fun _ : Fin n => ν z) e.symm).map_eq
    convert hh using 2
    funext a k
    change a (e k) = MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm a k
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e.symm a (e k)).symm
  change P.map (T ∘ L) = P.map L
  rw [← Measure.map_map hT hL, hlaw, Measure.map_bind (m := M) hm.aemeasurable hT.aemeasurable]
  congr 1
  funext z
  exact hPres z

/-- Average of the first n observations of an infinite sequence. -/
noncomputable def prefixPool {Ω : Type*} (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  pooled (fun i : Fin n => L i ω)

theorem scenarioRisk_pooling_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (L : ℕ → Ω → ℝ) (hL : ∀ i, Measurable (L i))
    (hLb : ∀ i ω, 0 ≤ L i ω ∧ L i ω ≤ 1)
    (hxP : ∀ n : ℕ, FiniteExchangeable P (fun ω (i : Fin n) => L i ω))
    (hxQ : ∀ n : ℕ, FiniteExchangeable Q (fun ω (i : Fin n) => L i ω))
    {K : ℝ} (hK : 0 ≤ K) (hK' : K < 1)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    scenarioRisk P Q (fun ω => seniorTranche K (prefixPool L m ω)) ≤
      scenarioRisk P Q (fun ω => seniorTranche K (prefixPool L n ω)) := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ j hnj ih =>
    refine le_trans ?_ ih
    let Z := fun ω (i : Fin (j+1)) => L i ω
    have hm : Measurable Z := measurable_pi_iff.mpr (fun i => hL i)
    have hstep := scenarioRisk_leave_one_out P Q (show 1 < j+1 by omega) Z (fun i => hL i)
      (fun ω i => hLb i ω) (Fin.last j)
      (fun i => omitted_map_eq P hm (hxP _) i _) (fun i => omitted_map_eq Q hm (hxQ _) i _)
      hK hK'
    have hlast (ω : Ω) : omitted (Z ω) (Fin.last j) = prefixPool L j ω := by
      unfold omitted prefixPool pooled
      rw [Fin.sum_univ_castSucc]
      simp [Z]
    simpa only [hlast, prefixPool, Z] using hstep

end RmPoolCex

#print axioms RmPoolCex.finiteExchangeable_of_product_mixture
#print axioms RmPoolCex.scenarioRisk_pooling_exchangeable

namespace RmPoolCex

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ProbabilityTheory

/-- Conditional independence and identical distributions: given the mixing
variable, each finite initial vector has the product law of copies of
the conditional first marginal. -/
def ScenarioCIID {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℕ → Ω → ℝ) (Z : Ω → E) : Prop :=
  Measurable Z ∧ ∀ n : ℕ, ∀ᵐ z ∂P.map Z,
    condDistrib (fun ω (i : Fin n) => L i ω) Z P z =
      Measure.pi (fun _ : Fin n => condDistrib (L 0) Z P z)

theorem ciid_finiteExchangeable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℕ → Ω → ℝ)
    (hL : ∀ i, Measurable (L i)) {Z : Ω → E} (h : ScenarioCIID P L Z)
    (n : ℕ) : FiniteExchangeable P (fun ω (i : Fin n) => L i ω) := by
  let V := fun ω (i : Fin n) => L i ω
  let κ := condDistrib V Z P
  let ν := condDistrib (L 0) Z P
  have hV : Measurable V := measurable_pi_iff.mpr (fun i => hL i)
  have hlaw : (P.map Z).bind κ = P.map V := condDistrib_comp_map h.1.aemeasurable hV.aemeasurable
  intro e
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun a k => a (e k)
  have hT : Measurable T := measurable_pi_iff.mpr (fun k => measurable_pi_apply (e k))
  change P.map (T ∘ V) = P.map V
  rw [← Measure.map_map hT hV, ← hlaw, Measure.map_bind (m := P.map Z)
    κ.measurable.aemeasurable hT.aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [h.2 n] with z hz
  change κ z = Measure.pi (fun _ : Fin n => ν z) at hz
  rw [hz]
  letI : IsProbabilityMeasure (ν z) := inferInstanceAs (IsProbabilityMeasure (condDistrib (L 0) Z P z))
  have hh := (measurePreserving_piCongrLeft (fun _ : Fin n => ν z) e.symm).map_eq
  convert hh using 2
  funext a k
  change a (e k) = MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm a k
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e.symm a (e k)).symm

/-- Both pooling comparisons of the proposition, under arbitrary scenario
probability measures and arbitrary conditional i.i.d. mixing variables. -/
theorem scenarioRisk_pooling_ciid {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (L : ℕ → Ω → ℝ) (hL : ∀ i, Measurable (L i))
    (hLb : ∀ i ω, 0 ≤ L i ω ∧ L i ω ≤ 1) {Z₁ : Ω → E₁} {Z₂ : Ω → E₂}
    (hP : ScenarioCIID P L Z₁) (hQ : ScenarioCIID Q L Z₂)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    (∀ K : ℝ, 0 ≤ K → K < 1 →
      scenarioRisk P Q (fun ω => seniorTranche K (prefixPool L m ω)) ≤
        scenarioRisk P Q (fun ω => seniorTranche K (prefixPool L n ω))) ∧
    scenarioRisk P Q (prefixPool L m) ≤ scenarioRisk P Q (prefixPool L n) := by
  have he (K : ℝ) (hK : 0 ≤ K) (hK' : K < 1) := scenarioRisk_pooling_exchangeable P Q L hL hLb
    (ciid_finiteExchangeable P L hL hP) (ciid_finiteExchangeable Q L hL hQ) (K := K) hK hK' hn hnm
  refine ⟨he, ?_⟩
  have hzero (j : ℕ) (ω : Ω) : seniorTranche 0 (prefixPool L j ω) = prefixPool L j ω := by
    have hp : 0 ≤ prefixPool L j ω :=
      div_nonneg (Finset.sum_nonneg fun i _ => (hLb i ω).1) (Nat.cast_nonneg _)
    simp [seniorTranche, max_eq_left hp]
  simpa only [hzero] using he 0 le_rfl zero_lt_one

end RmPoolCex

#print axioms RmPoolCex.ciid_finiteExchangeable
#print axioms RmPoolCex.scenarioRisk_pooling_ciid
