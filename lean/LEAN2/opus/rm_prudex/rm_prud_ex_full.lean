import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

/- Base: copies (unchanged apart from imports and section wrappers) of wave5/B/EqAtomless.lean,
 wave5/B/AtomlessFinite.lean, wave5/B/rm_prud_ex.lean (= codex2/B/rm_prud_ex.lean), wave5/B/rm_prud_ex_p2.lean,
 codex/rm/rm_prud_deg.lean. -/
section EqAtomless
-- copied from wave5/B/EqAtomless.lean
/- Exact division of a measurable event for the document's atomless measures. -/

open MeasureTheory Set Filter
open scoped Topology

namespace EqAtomless
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def Atomless : Prop :=
  ∀ s : Set Ω, MeasurableSet s → 0 < μ.real s →
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.real t ∧ μ.real t < μ.real s

theorem small (ha : Atomless μ) {s : Set Ω} (hs : MeasurableSet s)
    (hp : 0 < μ.real s) {ε : ℝ} (he : 0 < ε) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.real t ∧ μ.real t ≤ ε := by
  have halve {s : Set Ω} (hs : MeasurableSet s) (hp : 0 < μ.real s) :
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.real t ∧ μ.real t ≤ μ.real s / 2 := by
    obtain ⟨t, hsub, hm, ht, hlt⟩ := ha s hs hp
    by_cases h : μ.real t ≤ μ.real s / 2
    · exact ⟨t, hsub, hm, ht, h⟩
    · refine ⟨s \ t, sdiff_subset, hs.diff hm, ?_, ?_⟩ <;>
        rw [measureReal_sdiff (μ := μ) hsub hm] <;> linarith
  have aux (n : ℕ) : ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ.real t ∧
      μ.real t ≤ μ.real s * (1/2)^n := by
    induction n with
    | zero => exact ⟨s, Subset.rfl, hs, hp, by simp⟩
    | succ n ih =>
      obtain ⟨t, hts, htm, htp, htn⟩ := ih
      obtain ⟨v, hvt, hvm, hvp, hvn⟩ := halve htm htp
      refine ⟨v, hvt.trans hts, hvm, hvp, ?_⟩
      rw [pow_succ, ← mul_assoc]
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hp) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨t, hts, htm, htp, htn⟩ := aux n
  exact ⟨t, hts, htm, htp, htn.trans (by
    rw [mul_comm]; exact (lt_div_iff₀ hp).mp hn |>.le)⟩

theorem divide (ha : Atomless μ) {s : Set Ω} (hs : MeasurableSet s)
    {r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ μ.real s) :
    ∃ t ⊆ s, MeasurableSet t ∧ μ.real t = r := by
  classical
  let eligible (t : Set Ω) := {u : Set Ω | u ⊆ s ∧ MeasurableSet u ∧ μ.real u ≤ r ∧ t ⊆ u}
  let mass (t : Set Ω) := sSup (μ.real '' eligible t)
  have extend (t : Set Ω) (ht : t ∈ eligible t) :
      ∃ u ∈ eligible t, (mass t - μ.real t) / 2 ≤ μ.real u - μ.real t := by
    have hub : BddAbove (μ.real '' eligible t) := ⟨r, by rintro _ ⟨u, hu, rfl⟩; exact hu.2.2.1⟩
    have ht' : μ.real t ∈ μ.real '' eligible t := ⟨t, ht, rfl⟩
    by_cases h : mass t ≤ μ.real t
    · exact ⟨t, ht, by linarith⟩
    · have hlt : (mass t + μ.real t) / 2 < mass t := by linarith
      obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := exists_lt_of_lt_csSup ⟨_, ht'⟩ hlt
      exact ⟨u, hu, by linarith⟩
  let T : ℕ → {t : Set Ω // t ∈ eligible t} := Nat.rec
    ⟨∅, empty_subset _, MeasurableSet.empty, by simpa using hr, Subset.rfl⟩
    (fun _ t => ⟨(extend t t.property).choose, by
      obtain ⟨hs, hm, hle, _⟩ := (extend t t.property).choose_spec.1
      exact ⟨hs, hm, hle, Subset.rfl⟩⟩)
  let A (n : ℕ) := (T n).val
  have hstep (n : ℕ) : A (n+1) ∈ eligible (A n) ∧
      (mass (A n) - μ.real (A n)) / 2 ≤ μ.real (A (n+1)) - μ.real (A n) :=
    (extend (A n) (T n).property).choose_spec
  have hmono : Monotone A := monotone_nat_of_le_succ fun n => (hstep n).1.2.2.2
  let B := ⋃ n, A n
  have hBs : B ⊆ s := iUnion_subset fun n => (T n).property.1
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => (T n).property.2.1
  have hlim : Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real B)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ B)).tendsto.comp
      (tendsto_measure_iUnion_atTop hmono)
  have hBr : μ.real B ≤ r :=
    le_of_tendsto hlim (Eventually.of_forall fun n => (T n).property.2.2.1)
  refine ⟨B, hBs, hBm, le_antisymm hBr (le_of_not_gt fun hlt => ?_)⟩
  have hd : 0 < μ.real (s \ B) := by
    rw [measureReal_sdiff (μ := μ) hBs hBm]
    linarith
  obtain ⟨C, hCs, hCm, hCp, hCr⟩ := small μ ha (hs.diff hBm) hd (sub_pos.mpr hlt)
  have hdis : Disjoint B C := disjoint_left.2 fun ω hb hc => (hCs hc).2 hb
  have hsum : μ.real (B ∪ C) = μ.real B + μ.real C := measureReal_union hdis hCm
  have hel (n : ℕ) : B ∪ C ∈ eligible (A n) :=
    ⟨union_subset hBs (hCs.trans sdiff_subset), hBm.union hCm, by rw [hsum]; linarith,
      (subset_iUnion A n).trans subset_union_left⟩
  have hg (n : ℕ) : μ.real C / 2 ≤ μ.real (A (n+1)) - μ.real (A n) := by
    have hmass : μ.real (B ∪ C) ≤ mass (A n) :=
      le_csSup ⟨r, by rintro _ ⟨u, hu, rfl⟩; exact hu.2.2.1⟩ ⟨_, hel n, rfl⟩
    have hle : μ.real (A n) ≤ μ.real B := measureReal_mono (subset_iUnion A n)
    linarith [(hstep n).2]
  have hzero : Tendsto (fun n => μ.real (A (n+1)) - μ.real (A n)) atTop (𝓝 0) := by
    simpa using (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  have := le_of_tendsto_of_tendsto' tendsto_const_nhds hzero hg
  linarith

theorem partition (ha : Atomless μ) {n : ℕ} {s : Set Ω} (hs : MeasurableSet s)
    (p : Fin (n+1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = μ.real s) :
    ∃ C : Fin (n+1) → Set Ω, (∀ i, MeasurableSet (C i)) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ (⋃ i, C i) = s ∧
      ∀ i, μ.real (C i) = p i := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun _ => s, fun _ => hs, ?_, ?_, ?_⟩
    · intro i j h
      exfalso
      apply h
      apply Fin.ext
      omega
    · exact iUnion_const (ι := Fin (0+1)) s
    · intro i
      fin_cases i
      simpa using hsum.symm
  | succ n ih =>
    have hbound : p 0 ≤ μ.real s := by
      rw [← hsum, Fin.sum_univ_succ]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hp i.succ)
    obtain ⟨t, hts, htm, htr⟩ := divide μ ha hs (hp 0) hbound
    have hr : ∑ i : Fin (n+1), p i.succ = μ.real (s \ t) := by
      rw [Fin.sum_univ_succ] at hsum
      rw [measureReal_sdiff (μ := μ) hts htm, htr]
      linarith
    obtain ⟨C, hCm, hCd, hCu, hCr⟩ := ih (hs.diff htm) _ (fun i => hp i.succ) hr
    have hCs (i) : C i ⊆ s \ t := hCu ▸ subset_iUnion C i
    refine ⟨Fin.cons t C, Fin.cases htm hCm, ?_, ?_, Fin.cases htr hCr⟩
    · intro i j
      refine Fin.cases ?_ (fun k => ?_) i
      · refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
        exact disjoint_left.2 fun ω ht hc => (hCs k hc).2 ht
      · refine Fin.cases (fun _ => ?_) (fun l hij => ?_) j
        · exact disjoint_left.2 fun ω hc ht => (hCs k hc).2 ht
        · exact hCd (fun e => hij (congrArg Fin.succ e))
    · have he : (⋃ i : Fin (n+1+1), Fin.cons (α := fun _ => Set Ω) t C i) = t ∪ ⋃ i, C i := by
        ext ω
        simp only [mem_iUnion, mem_union]
        constructor
        · rintro ⟨i, hi⟩
          exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) i hi
        · rintro (ht | ⟨i, hi⟩)
          · exact ⟨0, ht⟩
          · exact ⟨i.succ, hi⟩
      rw [he, hCu, union_sdiff_self, union_eq_self_of_subset_left hts]

#print axioms small
#print axioms divide
#print axioms partition
end EqAtomless

end EqAtomless

section AtomlessFinite
-- copied from wave5/B/AtomlessFinite.lean
/-
AtomlessFinite (wave 5 infrastructure, group B, 11 Dec 2026).

Statement in words: on an atomless probability space every finitely supported law is the law
of a random label. Precisely: for weights `q : Fin (n+1) → ℝ`, `q ≥ 0`, `∑ q = 1`, there is a
measurable `Z : Ω → Fin (n+1)` with `P(Z = m) = q m` for every `m`; and then
`E F(Z) = ∑_m F m q m` for every `F`. Composing `Z` with a finite table of values realises any
finitely supported joint law (couplings with finitely many atoms) on any atomless space.

Definitions: `EqAtomless.Atomless` as in AtomlessUniform.lean (positive-mass sets have subsets of
strictly smaller positive mass). `Fin (n+1)` carries its discrete (top) measurable structure.
No difference from the standard statement.
-/

open MeasureTheory Set

namespace AtomlessFinite

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem exists_label (ha : EqAtomless.Atomless μ) {n : ℕ} (q : Fin (n+1) → ℝ)
    (hq : ∀ m, 0 ≤ q m) (hsum : ∑ m, q m = 1) :
    ∃ Z : Ω → Fin (n+1), Measurable Z ∧ ∀ m, μ.real (Z ⁻¹' {m}) = q m := by
  classical
  obtain ⟨C, hCm, hCd, hCu, hCr⟩ :=
    EqAtomless.partition μ ha MeasurableSet.univ q hq (by rw [hsum, probReal_univ])
  have hex : ∀ ω, ∃ m, ω ∈ C m := by
    intro ω
    have : ω ∈ ⋃ m, C m := by rw [hCu]; trivial
    simpa using this
  let Z : Ω → Fin (n+1) := fun ω => (hex ω).choose
  have hpre : ∀ m, Z ⁻¹' {m} = C m := by
    intro m
    ext ω
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h; rw [← h]; exact (hex ω).choose_spec
    · intro h
      by_contra hne
      exact Set.disjoint_left.mp (hCd hne) (hex ω).choose_spec h
  refine ⟨Z, measurable_to_countable' (fun m => by rw [hpre m]; exact hCm m), fun m => ?_⟩
  rw [hpre m, hCr m]

theorem integral_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) (F : Fin (n+1) → ℝ) :
    ∫ ω, F (Z ω) ∂μ = ∑ m, F m * μ.real (Z ⁻¹' {m}) := by
  classical
  have he : (fun ω => F (Z ω)) = fun ω => ∑ m, F m * (Z ⁻¹' {m}).indicator 1 ω := by
    funext ω
    rw [Finset.sum_eq_single (Z ω)]
    · simp [Set.indicator]
    · intro b _ hb
      simp [Set.indicator, Ne.symm hb]
    · simp
  rw [he, integral_finset_sum]
  · congr 1
    funext m
    rw [integral_const_mul, integral_indicator_one (hZ (measurableSet_singleton m))]
  · intro m _
    exact ((integrable_const (1:ℝ)).indicator (hZ (measurableSet_singleton m))).const_mul _

theorem measureReal_label {n : ℕ} {Z : Ω → Fin (n+1)} (hZ : Measurable Z) (T : Set (Fin (n+1))) :
    μ.real (Z ⁻¹' T) = ∑ m, T.indicator 1 m * μ.real (Z ⁻¹' {m}) := by
  rw [← integral_label hZ, ← integral_indicator_one (hZ (MeasurableSet.of_discrete))]
  rfl

end AtomlessFinite

#print axioms AtomlessFinite.exists_label
#print axioms AtomlessFinite.integral_label
#print axioms AtomlessFinite.measureReal_label

end AtomlessFinite

section PrudEx
-- copied from wave5/B/rm_prud_ex.lean
/-
rm:prud:ex (Proposition, APPROACH/claims/rm.tex l.38-49; proof APPROACH/proofs/rm.tex l.196-245).

Statement in words. (i) If p ≥ 2 and 0 ≤ c ≤ 1, ρ_{p,c}(X) = E X + c ‖(X - E X)_+‖_p satisfies (S) and is
≤_3-consistent; if 1 ≤ p < 2 and c > 0, it is not ≤_3-consistent. (ii) ES_α (α ∈ (0,1)) and every expectile
e_α (α ∈ (1/2,1)) are not ≤_3-consistent. (iii) min{(E + ess sup)/2, ρ_{2,1}} is law-invariant, monotone,
cash-additive and ≤_3-consistent but has an empty subdifferential at some simple X.

What is checked here (pieces only; verdict PARTIAL). All statements are about simple laws, modelled on a
finite probability space Fin N with weights (the laws of simple random variables; ρ_{p,c}, E, ess sup and the
order ≤_3 depend only on laws, and on an atomless space every such finite law is the law of a simple random
variable; the passage to the atomless space is not formalised).
  * ≤_3 for bounded variables is used in its stop-loss form (stated in the document's definitions):
    E X ≤ E Y and E(X - t)_+^2 ≤ E(Y - t)_+^2 for all t.
  * (i), the case c > 1 of the negative statement, for EVERY p ≥ 1 (`rho_pc_not_consistent_c_gt_one`): on
    two states with weights (q, 1-q), q = (1 - c^{-p})/2, X = (-1, 0) satisfies X ≤_3 0 (indeed X ≤ 0) and
    ρ_{p,c}(X) > 0 = ρ_{p,c}(0). (The document's argument; it does not use p < 2.)
  * (iii), the empty subdifferential (`iii_empty_subdifferential`): on five equally likely states, with
    X1 = (1/2, 9/4, 3, 3, 1/4), X2 = (1, 1/4, 7/4, 3, 7/4), X = (X1+X2)/2, the exact values
    ρ(X) = 187/80, ρ(X1) = 12/5, ρ(X2) = 31/20 + sqrt(873/2000) hold and ρ(X) > (ρ(X1)+ρ(X2))/2, so no
    Z (a random variable on the five states) satisfies ρ(Y) ≥ ρ(X) + E[Z(Y - X)] for all Y. Here
    ρ1 = (E + max)/2 (ess sup = max on a finite uniform space), ρ2 = E + sqrt(E (X - E X)_+^2).
  * (ii), all ES levels: esAtCut is the weighted upper-tail sum divided by 1−α when
    the ordered upper block has mass exactly 1−α. A four-atom witness is padded
    with common low and high atoms, yielding an explicit violation for every α.
    The finite formula is used directly, with no general quantile integral development.
  * (ii), all upper expectile levels: expectileBalance is the finite expectation
    of the document's asymmetric hinge. The equal-mean stop-loss witness is
    padded with a common atom to set the first expectile at two. Both roots
    are unique, and the second is below two.
NOT checked: (S) and ≤_3-consistency of ρ_{p,c} for p ≥ 2; the negative statement for 0 < c ≤ 1, 1 ≤ p < 2
(rests on Theorem rm:prud:deg); (S) and
≤_3-consistency of the minimum in (iii). These need the subgradient characterisation (Theorem rm:prud:main),
which is not formalised.
-/

open Finset

noncomputable section
namespace RmPrudEx

/-! ### (i), c > 1: non-monotonicity, hence not ≤₃-consistent, for every p ≥ 1 -/

/-- expectation on a finite weighted space -/
def Ew {N : ℕ} (w : Fin N → ℝ) (x : Fin N → ℝ) : ℝ := ∑ i, w i * x i

/-- `ρ_{p,c}(X) = E X + c (E (X - E X)_+^p)^{1/p}` -/
def rhoPC {N : ℕ} (p c : ℝ) (w : Fin N → ℝ) (x : Fin N → ℝ) : ℝ :=
  Ew w x + c * (∑ i, w i * (max (x i - Ew w x) 0) ^ p) ^ (1 / p)

/-- the stop-loss form of `X ≤₃ Y` -/
def Le3 {N : ℕ} (w : Fin N → ℝ) (x y : Fin N → ℝ) : Prop :=
  Ew w x ≤ Ew w y ∧ ∀ t : ℝ, ∑ i, w i * (max (x i - t) 0) ^ 2 ≤ ∑ i, w i * (max (y i - t) 0) ^ 2

theorem rho_pc_not_consistent_c_gt_one {p c : ℝ} (hp : 1 ≤ p) (hc : 1 < c) :
    ∃ w x : Fin 2 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, x i ≤ 0) ∧
      Le3 w x (fun _ => 0) ∧ rhoPC p c w (fun _ => 0) < rhoPC p c w x := by
  have hp0 : 0 < p := by linarith
  set k := c ^ (-p) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos (by linarith) _
  have hk1 : k < 1 := Real.rpow_lt_one_of_one_lt_of_neg hc (by linarith)
  set q := (1 - k) / 2 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  refine ⟨![q, 1 - q], ![-1, 0], fun i => ?_, by simp [Fin.sum_univ_two], fun i => ?_, ⟨?_, fun t => ?_⟩, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp
  · simp [Ew, Fin.sum_univ_two]; linarith
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : max (-1 - t) 0 ≤ max (0 - t) 0 := max_le_max (by linarith) le_rfl
    have h2 : (max (-1 - t) 0) ^ 2 ≤ (max (0 - t) 0) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) h1 2
    have := mul_le_mul_of_nonneg_left h2 hq0.le
    try simp only [Matrix.head_cons]
    nlinarith [sq_nonneg (max (0 - t) 0)]
  · -- ρ(0) = 0 and ρ(X) = q (c (1-q)^{1/p} - 1) > 0
    have hE0 : Ew ![q, 1 - q] (fun _ : Fin 2 => (0:ℝ)) = 0 := by simp [Ew]
    have hr0 : rhoPC p c ![q, 1 - q] (fun _ => 0) = 0 := by
      simp only [rhoPC, hE0, sub_zero, max_self, Real.zero_rpow hp0.ne', mul_zero, Finset.sum_const_zero,
        Real.zero_rpow (one_div_pos.mpr hp0).ne', add_zero]
    have hEx : Ew ![q, 1 - q] ![-1, 0] = -q := by simp [Ew, Fin.sum_univ_two]
    have hsum : ∑ i, ![q, 1 - q] i * (max (![(-1:ℝ), 0] i - Ew ![q, 1 - q] ![-1, 0]) 0) ^ p =
        (1 - q) * q ^ p := by
      rw [hEx]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [max_eq_right (by linarith : -1 - -q ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ 0 - -q),
        Real.zero_rpow hp0.ne']
      ring_nf
    rw [hr0]
    simp only [rhoPC]
    rw [hsum, hEx, Real.mul_rpow (by linarith) (Real.rpow_nonneg hq0.le _), ← Real.rpow_mul hq0.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    -- need c (1-q)^{1/p} > 1
    have h1q : k < 1 - q := by rw [hq]; linarith
    have hroot : c⁻¹ < (1 - q) ^ (1 / p) := by
      have e : c⁻¹ = k ^ (1 / p) := by
        rw [hk, ← Real.rpow_mul (by linarith), show -p * (1 / p) = -1 by field_simp, Real.rpow_neg_one]
      rw [e]
      exact Real.rpow_lt_rpow hk0.le h1q (one_div_pos.mpr hp0)
    have hc0 : 0 < c := by linarith
    have : 1 < c * (1 - q) ^ (1 / p) := by
      have := mul_lt_mul_of_pos_left hroot hc0
      rwa [mul_inv_cancel₀ hc0.ne'] at this
    nlinarith

/-! ### (iii): the empty subdifferential -/

def E5 (x : Fin 5 → ℝ) : ℝ := (∑ i, x i) / 5
def max5 (x : Fin 5 → ℝ) : ℝ := max (max (max (max (x 0) (x 1)) (x 2)) (x 3)) (x 4)
def rho1 (x : Fin 5 → ℝ) : ℝ := (E5 x + max5 x) / 2
def sd2 (x : Fin 5 → ℝ) : ℝ := (∑ i, (max (x i - E5 x) 0) ^ 2) / 5
def rho2 (x : Fin 5 → ℝ) : ℝ := E5 x + Real.sqrt (sd2 x)
def rhoM (x : Fin 5 → ℝ) : ℝ := min (rho1 x) (rho2 x)

def X1 : Fin 5 → ℝ := ![1/2, 9/4, 3, 3, 1/4]
def X2 : Fin 5 → ℝ := ![1, 1/4, 7/4, 3, 7/4]
def X0 : Fin 5 → ℝ := fun i => (X1 i + X2 i) / 2

lemma X0_eq : X0 = ![3/4, 5/4, 19/8, 3, 1] := by
  funext i; fin_cases i <;> simp [X0, X1, X2] <;> norm_num

lemma rho1_X0 : rho1 X0 = 187/80 := by
  rw [X0_eq]; simp [rho1, E5, max5, Fin.sum_univ_five]; norm_num
lemma sd2_X0 : sd2 X0 = 3593/8000 := by
  rw [X0_eq]; simp [sd2, E5, Fin.sum_univ_five]; norm_num
lemma E5_X0 : E5 X0 = 67/40 := by rw [X0_eq]; simp [E5, Fin.sum_univ_five]; norm_num
lemma rho1_X1 : rho1 X1 = 12/5 := by simp [rho1, E5, max5, X1, Fin.sum_univ_five]; norm_num
lemma sd2_X1 : sd2 X1 = 1233/2000 := by simp [sd2, E5, X1, Fin.sum_univ_five]; norm_num
lemma E5_X1 : E5 X1 = 9/5 := by simp [E5, X1, Fin.sum_univ_five]; norm_num
lemma rho1_X2 : rho1 X2 = 91/40 := by simp [rho1, E5, max5, X2, Fin.sum_univ_five]; norm_num
lemma sd2_X2 : sd2 X2 = 873/2000 := by simp [sd2, E5, X2, Fin.sum_univ_five]; norm_num
lemma E5_X2 : E5 X2 = 31/20 := by simp [E5, X2, Fin.sum_univ_five]; norm_num

theorem rhoM_X0 : rhoM X0 = 187/80 := by
  unfold rhoM rho2
  rw [rho1_X0, E5_X0, sd2_X0]
  apply min_eq_left
  have : (53/80 : ℝ) ≤ Real.sqrt (3593/8000) := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

theorem rhoM_X1 : rhoM X1 = 12/5 := by
  unfold rhoM rho2
  rw [rho1_X1, E5_X1, sd2_X1]
  apply min_eq_left
  have : (3/5 : ℝ) ≤ Real.sqrt (1233/2000) := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

theorem rhoM_X2 : rhoM X2 = 31/20 + Real.sqrt (873/2000) := by
  unfold rhoM rho2
  rw [rho1_X2, E5_X2, sd2_X2]
  apply min_eq_right
  have : Real.sqrt (873/2000) ≤ 29/40 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  linarith

theorem rhoM_strict : (rhoM X1 + rhoM X2) / 2 < rhoM X0 := by
  rw [rhoM_X0, rhoM_X1, rhoM_X2]
  have : Real.sqrt (873/2000) < 29/40 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **(iii)**: the subdifferential of `ρ = min{(E + max)/2, ρ_{2,1}}` at the simple `X0` is empty. -/
theorem iii_empty_subdifferential :
    ¬ ∃ Z : Fin 5 → ℝ, ∀ Y : Fin 5 → ℝ, rhoM X0 + (∑ i, Z i * (Y i - X0 i)) / 5 ≤ rhoM Y := by
  rintro ⟨Z, hZ⟩
  have h1 := hZ X1
  have h2 := hZ X2
  have hsum : (∑ i, Z i * (X1 i - X0 i)) + (∑ i, Z i * (X2 i - X0 i)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp only [X0]; ring
  have := rhoM_strict
  linarith

end RmPrudEx

#print axioms RmPrudEx.rho_pc_not_consistent_c_gt_one
#print axioms RmPrudEx.iii_empty_subdifferential
#print axioms RmPrudEx.rhoM_strict

namespace RmPrudEx

/-- Expected shortfall on an ordered finite law when the cutoff is exactly
between atom blocks. The tail mass must equal 1 − α. -/
def esAtCut {N : ℕ} (α : ℝ) (w x : Fin N → ℝ) (cut : ℕ) : ℝ :=
  (∑ i, if cut ≤ i.val then w i * x i else 0) / (1 - α)

private theorem squared_hinge_witness (t : ℝ) :
    max (0-t) 0 ^ 2 + max (1-t) 0 ^ 2 + max (3-t) 0 ^ 2 + max (4-t) 0 ^ 2 ≤
    max (1-t) 0 ^ 2 + max (2-t) 0 ^ 2 + max (29/10-t) 0 ^ 2 + max (163/40-t) 0 ^ 2 := by
  simp only [max_def]
  split_ifs <;> first
    | linarith
    | nlinarith [sq_nonneg (t-3), sq_nonneg (t-4)]
    | nlinarith [mul_nonneg (show 0 ≤ t-29/10 by linarith) (show 0 ≤ 31/10-t by linarith)]

/-- A common bottom and top atom pad the witness so that the tail cutoff
is exactly at the middle of the four perturbed atoms for every α. -/
theorem es_finite_violation {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ w x y : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      Monotone x ∧ Monotone y ∧
      (∑ i, if 3 ≤ i.val then w i else 0) = 1 - α ∧
      Le3 w x y ∧ esAtCut α w y 3 < esAtCut α w x 3 := by
  let m := min α (1-α)
  have hm : 0 < m := lt_min hα (sub_pos.mpr hα')
  have hm₁ : m ≤ α := min_le_left _ _
  have hm₂ : m ≤ 1-α := min_le_right _ _
  let w : Fin 6 → ℝ := ![α-m, m/2, m/2, m/2, m/2, 1-α-m]
  let x : Fin 6 → ℝ := ![-1, 0, 1, 3, 4, 5]
  let y : Fin 6 → ℝ := ![-1, 1, 2, 29/10, 163/40, 5]
  refine ⟨w, x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [w] <;> linarith
  · norm_num [Fin.sum_univ_succ, w]
    ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | norm_num [x]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | norm_num [y]
  · norm_num [Fin.sum_univ_succ, w]
    ring
  · constructor
    · norm_num [Ew, Fin.sum_univ_succ, w, x, y]
      linarith
    · intro t
      have hh := mul_le_mul_of_nonneg_left (squared_hinge_witness t) (show 0 ≤ m/2 by positivity)
      norm_num [Fin.sum_univ_succ, w, x, y]
      simp only [zero_sub] at hh
      linarith only [hh]
  · unfold esAtCut
    apply div_lt_div_of_pos_right _ (sub_pos.mpr hα')
    norm_num [Fin.sum_univ_succ, w, x, y]
    linarith

end RmPrudEx

#print axioms RmPrudEx.es_finite_violation

namespace RmPrudEx

/-- The expected asymmetric hinge whose unique zero is the expectile. -/
def expectileBalance {N : ℕ} (a : ℝ) (w x : Fin N → ℝ) (e : ℝ) : ℝ :=
  ∑ i, w i * (a * max (x i-e) 0 - (1-a) * max (e-x i) 0)

private theorem expectileBalance_strictAnti {N : ℕ} (hN : 0 < N)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (w x : Fin N → ℝ) (hw : ∀ i, 0 < w i) :
    StrictAnti (expectileBalance a w x) := by
  intro u v huv
  unfold expectileBalance
  apply Finset.sum_lt_sum
  · intro i _
    apply le_of_lt
    apply mul_lt_mul_of_pos_left _ (hw i)
    simp only [max_def]
    split_ifs <;> first | linarith | nlinarith
  · let i : Fin N := ⟨0, hN⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ (hw i)
    simp only [max_def]
    split_ifs <;> first | linarith | nlinarith

private theorem expectileFour_stop (t : ℝ) :
    max (1-t) 0 ^ 2 + max (3-t) 0 ^ 2 + max (4-t) 0 ^ 2 ≤
    max (7/6-t) 0 ^ 2 + max (5/2-t) 0 ^ 2 + max (13/3-t) 0 ^ 2 := by
  simp only [max_def]
  split_ifs <;> first | linarith | nlinarith [sq_nonneg (t-1), sq_nonneg (t-13/3)]

/-- The equal-mean prudence witness, padded with a common lower atom to
make the first expectile exactly two, works at every upper expectile level. -/
theorem expectile_finite_violation {a : ℝ} (ha : 1/2 < a) (ha' : a < 1) :
    ∃ w x y : Fin 5 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ Le3 w x y ∧
      (∃! e, expectileBalance a w x e = 0) ∧
      (∃! e, expectileBalance a w y e = 0) ∧
      ∃ e < (2 : ℝ), expectileBalance a w x 2 = 0 ∧ expectileBalance a w y e = 0 := by
  let z := 2 - 3*(2*a-1)/(4*(1-a))
  have hz : z < 2 := sub_lt_self _ (div_pos (by linarith) (by linarith))
  have hzEq : (1-a)*(2-z) = 3*(2*a-1)/4 := by
    dsimp [z]
    field_simp [show 1-a ≠ 0 by linarith]
    <;> ring
  let w : Fin 5 → ℝ := ![1/2, 1/8, 1/8, 1/8, 1/8]
  let x : Fin 5 → ℝ := ![z, 0, 1, 3, 4]
  let y : Fin 5 → ℝ := ![z, 0, 7/6, 5/2, 13/3]
  have hw (i : Fin 5) : 0 < w i := by fin_cases i <;> norm_num [w]
  have hX : expectileBalance a w x 2 = 0 := by
    norm_num [expectileBalance, Fin.sum_univ_succ, w, x, max_eq_right (sub_nonpos.mpr hz.le),
      max_eq_left (sub_nonneg.mpr hz.le)]
    linarith only [hzEq]
  have hY : expectileBalance a w y 2 < 0 := by
    norm_num [expectileBalance, Fin.sum_univ_succ, w, y, max_eq_right (sub_nonpos.mpr hz.le),
      max_eq_left (sub_nonneg.mpr hz.le)]
    linarith only [hzEq, ha]
  let lo := min z 0 - 1
  have hlo : lo < 2 := by
    have := min_le_right z 0
    dsimp [lo]
    linarith
  have hloy (i : Fin 5) : lo < y i := by
    have hz' := min_le_left z 0
    have h0 := min_le_right z 0
    fin_cases i <;> norm_num [lo, y] <;> linarith
  have hYlo : 0 < expectileBalance a w y lo := by
    apply Finset.sum_pos
    · intro i _
      have h := hloy i
      rw [max_eq_left (sub_nonneg.mpr h.le), max_eq_right (sub_nonpos.mpr h.le), mul_zero, sub_zero]
      exact mul_pos (hw i) (mul_pos (by linarith) (sub_pos.mpr h))
    · exact Finset.univ_nonempty
  have hc : Continuous (expectileBalance a w y) := by
    unfold expectileBalance
    apply continuous_finset_sum
    intro i _
    fun_prop
  obtain ⟨e, he, he0⟩ := intermediate_value_Icc' hlo.le hc.continuousOn ⟨hY.le, hYlo.le⟩
  have he2 : e < 2 := lt_of_le_of_ne he.2 (fun h => (ne_of_lt hY) (h ▸ he0))
  refine ⟨w, x, y, hw, by norm_num [Fin.sum_univ_succ, w], ?_, ?_, ?_, e, he2, hX, he0⟩
  · constructor
    · norm_num [Ew, Fin.sum_univ_succ, w, x, y]
    · intro t
      have hh := expectileFour_stop t
      norm_num [Fin.sum_univ_succ, w, x, y]
      linarith only [hh]
  · exact ⟨2, hX, fun e he => (expectileBalance_strictAnti (by decide) (by linarith) ha' w x hw).injective (he.trans hX.symm)⟩
  · exact ⟨e, he0, fun r hr => (expectileBalance_strictAnti (by decide) (by linarith) ha' w y hw).injective (hr.trans he0.symm)⟩

end RmPrudEx

#print axioms RmPrudEx.expectile_finite_violation

end
end PrudEx

section PrudP2
-- copied from wave5/B/rm_prud_ex_p2.lean
/-
rm:prud:ex, parts (i) for p = 2 and (iii), on a general (for (iii): atomless) probability space
(wave 5, group B, 11 Dec 2026).

Claim (rm.tex, current text): "(i) If p >= 2 and 0 <= c <= 1, rho_{p,c} satisfies (S) and is <=_3-consistent;
if 1 <= p < 2 and c > 0, it is not <=_3-consistent. (ii) ... (iii) min{(E + ess sup)/2, rho_{2,1}} is
law-invariant, monotone, cash-additive and <=_3-consistent but has an empty subdifferential at some simple X."
rho_{p,c}(X) = E X + c ||(X - E X)_+||_p; (S) = law-invariant, convex, monotone, cash-additive on L^infty of an
atomless space; the subdifferential is {Z in L^1 : rho(Y) >= rho(X) + E[Z(Y-X)] for all Y in L^infty}.

Lean definitions against the document:
* L^infty: `Bdd P X` = X measurable and |X| <= K everywhere for some K (an everywhere bounded representative;
  every functional here is unchanged under a.e. modification, so this is no restriction).
* `rho2 P c X = ∫X + c * sqrt(∫ ((X - ∫X)_+)^2)` = rho_{2,c}. `rho1 P X = (∫X + essSup X P)/2`.
  `rhoMin P X = min (rho1 P X) (rho2 P 1 X)`.
* <=_3: `Le3 P X Y` = E X <= E Y and E(X-t)_+^2 <= E(Y-t)_+^2 for every t. This is the stop-loss form that the
  document states as equivalent, for bounded variables, to its utility definition (u''' etc. >= 0); the
  document notes the second part already implies the first. Difference: the utility definition itself and
  this equivalence are not formalised (the same convention as rm_prud_ex.lean).
Results:
* `rho2_S_consistent` (any probability space, 0 <= c <= 1): rho_{2,c} is law-invariant (equal laws => equal
  values), convex, monotone, cash-additive and <=_3-consistent: part (i) for p = 2 in full (stop-loss form).
* `rhoMin_props` (any probability space): the minimum in (iii) is law-invariant, monotone, cash-additive and
  <=_3-consistent (both pieces are; ess sup is <=_3-monotone because E(Y - ess sup Y)_+^2 = 0).
* `rhoMin_empty_subdifferential` (atomless space): there is a simple X (five equally likely values) with
  empty subdifferential, via `RmPrudEx.rhoM_strict` (rm_prud_ex.lean, copied unchanged) transferred to the
  atomless space by AtomlessFinite.exists_label.
Together: part (iii) in full (stop-loss form of <=_3). Not covered: (i) for p > 2, and the negative part of (i)
for 0 < c <= 1, 1 < p < 2.
-/

open MeasureTheory Set Filter

noncomputable section
namespace RmPrudP2

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def Bdd (X : Ω → ℝ) : Prop := Measurable X ∧ ∃ K, ∀ ω, |X ω| ≤ K

def Le3 (X Y : Ω → ℝ) : Prop :=
  ∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂P ∧
    ∀ t : ℝ, ∫ ω, (max (X ω - t) 0) ^ 2 ∂P ≤ ∫ ω, (max (Y ω - t) 0) ^ 2 ∂P

def SD2 (X : Ω → ℝ) : ℝ := ∫ ω, (max (X ω - ∫ ω', X ω' ∂P) 0) ^ 2 ∂P

def rho2 (c : ℝ) (X : Ω → ℝ) : ℝ := ∫ ω, X ω ∂P + c * Real.sqrt (SD2 P X)

def rho1 (X : Ω → ℝ) : ℝ := (∫ ω, X ω ∂P + essSup X P) / 2

def rhoMin (X : Ω → ℝ) : ℝ := min (rho1 P X) (rho2 P 1 X)

variable {P}

/-- continuous functions of two bounded variables are integrable -/
theorem intg2 {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Integrable (fun ω => F (X ω) (Y ω)) P := by
  obtain ⟨hXm, K, hK⟩ := hX
  obtain ⟨hYm, L, hL⟩ := hY
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := -L) (b := L)) :
    IsCompact (Icc (-K) K ×ˢ Icc (-L) L)).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound ?_ C (Eventually.of_forall fun ω => ?_)
  · exact (hF.measurable.comp (hXm.prodMk hYm)).aestronglyMeasurable
  · apply hC (X ω, Y ω)
    exact ⟨abs_le.mp (hK ω), abs_le.mp (hL ω)⟩

theorem intg1 {X : Ω → ℝ} (hX : Bdd X) (F : ℝ → ℝ) (hF : Continuous F) :
    Integrable (fun ω => F (X ω)) P :=
  intg2 (Y := X) hX hX (fun a _ => F a) (hF.comp continuous_fst)

theorem bdd_const (m : ℝ) : Bdd (fun _ : Ω => m) := ⟨measurable_const, |m|, fun _ => le_rfl⟩

theorem bdd_add {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) : Bdd (fun ω => X ω + Y ω) := by
  obtain ⟨hXm, K, hK⟩ := hX
  obtain ⟨hYm, L, hL⟩ := hY
  exact ⟨hXm.add hYm, K + L, fun ω => (abs_add_le _ _).trans (add_le_add (hK ω) (hL ω))⟩

theorem bdd_smul {X : Ω → ℝ} (hX : Bdd X) (a : ℝ) : Bdd (fun ω => a * X ω) := by
  obtain ⟨hXm, K, hK⟩ := hX
  exact ⟨hXm.const_mul a, |a| * K, fun ω => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK ω) (abs_nonneg a)⟩

theorem bdd_pos {W : Ω → ℝ} (hW : Bdd W) (m : ℝ) : Bdd (fun ω => max (W ω - m) 0) := by
  obtain ⟨hWm, K, hK⟩ := hW
  refine ⟨(hWm.sub_const m).max measurable_const, K + |m|, fun ω => ?_⟩
  have h1 := hK ω
  rw [abs_le] at h1 ⊢
  constructor
  · linarith [le_max_right (W ω - m) 0, abs_nonneg m, abs_nonneg (W ω)]
  · apply max_le
    · linarith [neg_abs_le m]
    · linarith [abs_nonneg m, abs_nonneg (W ω)]

theorem int_lin2 {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (α β : ℝ) :
    ∫ ω, (α * f ω + β * g ω) ∂P = α * ∫ ω, f ω ∂P + β * ∫ ω, g ω ∂P := by
  have h1 : Integrable (fun ω => α * f ω) P := hf.const_mul α
  have h2 : Integrable (fun ω => β * g ω) P := hg.const_mul β
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

theorem int_lin3 {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P)
    (α β γ : ℝ) :
    ∫ ω, (α * f ω + β * g ω + γ * h ω) ∂P =
      α * ∫ ω, f ω ∂P + β * ∫ ω, g ω ∂P + γ * ∫ ω, h ω ∂P := by
  have h1 : Integrable (fun ω => α * f ω + β * g ω) P := (hf.const_mul α).add (hg.const_mul β)
  have h3 : Integrable (fun ω => γ * h ω) P := hh.const_mul γ
  rw [integral_add h1 h3, int_lin2 hf hg, integral_const_mul]

/-- Jensen: (E A)^2 <= E A^2 -/
theorem sq_integral_le {A : Ω → ℝ} (hA : Bdd A) : (∫ ω, A ω ∂P) ^ 2 ≤ ∫ ω, A ω ^ 2 ∂P := by
  set m := ∫ ω, A ω ∂P
  have h0 : 0 ≤ ∫ ω, (A ω - m) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have e : ∫ ω, (A ω - m) ^ 2 ∂P = ∫ ω, A ω ^ 2 ∂P - m ^ 2 := by
    have i1 : Integrable (fun ω => A ω ^ 2) P := intg1 hA (fun x => x ^ 2) (by fun_prop)
    have i2 : Integrable (fun ω => A ω) P := intg1 hA id continuous_id
    have i3 : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const 1
    have : (fun ω => (A ω - m) ^ 2) = fun ω => 1 * A ω ^ 2 + (-2 * m) * A ω + m ^ 2 * 1 := by
      funext ω; ring
    rw [this, int_lin3 i1 i2 i3]
    simp [m]; ring
  linarith

/-- the shift bound: sqrt E((Y - m + d)_+^2) <= sqrt E((Y - m)_+^2) + d for d >= 0 -/
theorem shift_bound {Y : Ω → ℝ} (hY : Bdd Y) (m d : ℝ) (hd : 0 ≤ d) :
    Real.sqrt (∫ ω, (max (Y ω - (m - d)) 0) ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, (max (Y ω - m) 0) ^ 2 ∂P) + d := by
  set A : Ω → ℝ := fun ω => max (Y ω - m) 0
  have hA : Bdd A := bdd_pos hY m
  set s := Real.sqrt (∫ ω, A ω ^ 2 ∂P)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hA2 : 0 ≤ ∫ ω, A ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hEA : ∫ ω, A ω ∂P ≤ s := by
    apply Real.le_sqrt_of_sq_le
    exact sq_integral_le hA
  have hpt : ∀ ω, (max (Y ω - (m - d)) 0) ^ 2 ≤ (A ω + d) ^ 2 := by
    intro ω
    have h1 : 0 ≤ max (Y ω - (m - d)) 0 := le_max_right _ _
    have h2 : max (Y ω - (m - d)) 0 ≤ A ω + d := by
      simp only [A]; apply max_le
      · linarith [le_max_left (Y ω - m) 0]
      · linarith [le_max_right (Y ω - m) 0]
    exact pow_le_pow_left₀ h1 h2 2
  have hint : ∫ ω, (max (Y ω - (m - d)) 0) ^ 2 ∂P ≤ ∫ ω, (A ω + d) ^ 2 ∂P :=
    integral_mono (intg1 hY (fun y => (max (y - (m - d)) 0) ^ 2) (by fun_prop))
      (intg1 hA (fun a => (a + d) ^ 2) (by fun_prop)) hpt
  have e : ∫ ω, (A ω + d) ^ 2 ∂P = ∫ ω, A ω ^ 2 ∂P + 2 * d * ∫ ω, A ω ∂P + d ^ 2 := by
    have i1 : Integrable (fun ω => A ω ^ 2) P := intg1 hA (fun x => x ^ 2) (by fun_prop)
    have i2 : Integrable (fun ω => A ω) P := intg1 hA id continuous_id
    have i3 : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const 1
    have : (fun ω => (A ω + d) ^ 2) = fun ω => 1 * A ω ^ 2 + (2 * d) * A ω + d ^ 2 * 1 := by
      funext ω; ring
    rw [this, int_lin3 i1 i2 i3]
    simp
  have hss : s ^ 2 = ∫ ω, A ω ^ 2 ∂P := Real.sq_sqrt hA2
  have hfin : ∫ ω, (max (Y ω - (m - d)) 0) ^ 2 ∂P ≤ (s + d) ^ 2 := by
    rw [e] at hint; nlinarith
  calc Real.sqrt _ ≤ Real.sqrt ((s + d) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = s + d := Real.sqrt_sq (by linarith)

theorem le3_of_le {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : ∀ ω, X ω ≤ Y ω) : Le3 P X Y := by
  refine ⟨integral_mono (intg1 hX id continuous_id) (intg1 hY id continuous_id) h, fun t => ?_⟩
  apply integral_mono (intg1 hX (fun x => (max (x - t) 0) ^ 2) (by fun_prop))
    (intg1 hY (fun x => (max (x - t) 0) ^ 2) (by fun_prop))
  intro ω
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith [h ω]) le_rfl) 2

/-- **rho_{2,c} is <=_3-consistent for 0 <= c <= 1.** -/
theorem rho2_consistent {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {X Y : Ω → ℝ} (hY : Bdd Y)
    (h : Le3 P X Y) : rho2 P c X ≤ rho2 P c Y := by
  set μ := ∫ ω, X ω ∂P
  set ν := ∫ ω, Y ω ∂P
  have hμν : μ ≤ ν := h.1
  have h1 : SD2 P X ≤ ∫ ω, (max (Y ω - μ) 0) ^ 2 ∂P := h.2 μ
  have h2 := shift_bound (P := P) hY ν (ν - μ) (by linarith)
  rw [show ν - (ν - μ) = μ by ring] at h2
  have h3 : Real.sqrt (SD2 P X) ≤ Real.sqrt (SD2 P Y) + (ν - μ) :=
    (Real.sqrt_le_sqrt h1).trans h2
  unfold rho2
  change μ + c * Real.sqrt (SD2 P X) ≤ ν + c * Real.sqrt (SD2 P Y)
  nlinarith [mul_le_mul_of_nonneg_left h3 hc0, Real.sqrt_nonneg (SD2 P Y)]

theorem rho2_monotone {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    (h : ∀ ω, X ω ≤ Y ω) : rho2 P c X ≤ rho2 P c Y :=
  rho2_consistent hc0 hc1 hY (le3_of_le hX hY h)

theorem rho2_cash {c : ℝ} {X : Ω → ℝ} (hX : Bdd X) (m : ℝ) :
    rho2 P c (fun ω => X ω + m) = rho2 P c X + m := by
  have hm : ∫ ω, (X ω + m) ∂P = ∫ ω, X ω ∂P + m := by
    have i1 : Integrable (fun ω => X ω) P := intg1 hX id continuous_id
    have i3 : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const 1
    have : (fun ω => X ω + m) = fun ω => 1 * X ω + m * 1 := by funext ω; ring
    rw [this, int_lin2 i1 i3]; simp
  unfold rho2 SD2
  rw [hm]
  have : (fun ω => (max (X ω + m - (∫ ω', X ω' ∂P + m)) 0) ^ 2) =
      fun ω => (max (X ω - ∫ ω', X ω' ∂P) 0) ^ 2 := by funext ω; ring_nf
  rw [this]; ring

theorem rho2_lawinv {c : ℝ} {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    (h : P.map X = P.map Y) : rho2 P c X = rho2 P c Y := by
  have key : ∀ g : ℝ → ℝ, Continuous g → ∫ ω, g (X ω) ∂P = ∫ ω, g (Y ω) ∂P := by
    intro g hg
    rw [← integral_map hX.1.aemeasurable hg.aestronglyMeasurable,
      ← integral_map hY.1.aemeasurable hg.aestronglyMeasurable, h]
  have hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P := key id continuous_id
  unfold rho2 SD2
  rw [hm, key (fun x => (max (x - ∫ ω', Y ω' ∂P) 0) ^ 2) (by fun_prop)]

/-- Cauchy-Schwarz via the discriminant -/
theorem cs_disc (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ s, 0 ≤ A - 2 * s * C + s ^ 2 * B) :
    C ≤ Real.sqrt A * Real.sqrt B := by
  have hC2 : C ^ 2 ≤ A * B := by
    rcases hB.lt_or_eq with hB | hB
    · have := h (C / B)
      have e : A - 2 * (C / B) * C + (C / B) ^ 2 * B = A - C ^ 2 / B := by field_simp; ring
      rw [e] at this
      have : C ^ 2 / B ≤ A := by linarith
      rwa [div_le_iff₀ hB] at this
    · subst hB
      by_contra hne
      have hC : C ≠ 0 := by intro h0; apply hne; simp [h0]
      have := h ((A + 1) / (2 * C))
      have e : A - 2 * ((A + 1) / (2 * C)) * C + ((A + 1) / (2 * C)) ^ 2 * 0 = -1 := by
        field_simp; ring
      linarith
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self C).trans (Real.abs_le_sqrt hC2)

/-- Minkowski for convex combinations of non-negative bounded variables -/
theorem minkowski {a b : Ω → ℝ} (ha : Bdd a) (hb : Bdd b) (ha0 : ∀ ω, 0 ≤ a ω) (hb0 : ∀ ω, 0 ≤ b ω)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Real.sqrt (∫ ω, (l * a ω + (1 - l) * b ω) ^ 2 ∂P) ≤
      l * Real.sqrt (∫ ω, a ω ^ 2 ∂P) + (1 - l) * Real.sqrt (∫ ω, b ω ^ 2 ∂P) := by
  set A := ∫ ω, a ω ^ 2 ∂P
  set B := ∫ ω, b ω ^ 2 ∂P
  set C := ∫ ω, a ω * b ω ∂P
  have iA : Integrable (fun ω => a ω ^ 2) P := intg1 ha (fun x => x ^ 2) (by fun_prop)
  have iB : Integrable (fun ω => b ω ^ 2) P := intg1 hb (fun x => x ^ 2) (by fun_prop)
  have iC : Integrable (fun ω => a ω * b ω) P := intg2 ha hb (fun x y => x * y) (by fun_prop)
  have hA : 0 ≤ A := integral_nonneg fun ω => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun ω => sq_nonneg _
  have hCS : C ≤ Real.sqrt A * Real.sqrt B := by
    apply cs_disc A B C hA hB
    intro s
    have h0 : 0 ≤ ∫ ω, (a ω - s * b ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have e : (fun ω => (a ω - s * b ω) ^ 2) =
        fun ω => a ω ^ 2 - 2 * s * (a ω * b ω) + s ^ 2 * b ω ^ 2 := by funext ω; ring
    have e' : (fun ω => a ω ^ 2 - 2 * s * (a ω * b ω) + s ^ 2 * b ω ^ 2) =
        fun ω => 1 * a ω ^ 2 + (-2 * s) * (a ω * b ω) + s ^ 2 * b ω ^ 2 := by funext ω; ring
    rw [e, e', int_lin3 iA iC iB] at h0
    linarith
  have e : ∫ ω, (l * a ω + (1 - l) * b ω) ^ 2 ∂P =
      l ^ 2 * A + 2 * l * (1 - l) * C + (1 - l) ^ 2 * B := by
    have : (fun ω => (l * a ω + (1 - l) * b ω) ^ 2) =
        fun ω => l ^ 2 * a ω ^ 2 + 2 * l * (1 - l) * (a ω * b ω) + (1 - l) ^ 2 * b ω ^ 2 := by
      funext ω; ring
    rw [this, int_lin3 iA iC iB]
  have sA := Real.sq_sqrt hA
  have sB := Real.sq_sqrt hB
  have hsA := Real.sqrt_nonneg A
  have hsB := Real.sqrt_nonneg B
  have hrhs : 0 ≤ l * Real.sqrt A + (1 - l) * Real.sqrt B := by
    have : 0 ≤ 1 - l := by linarith
    positivity
  rw [e]
  apply Real.sqrt_le_iff.mpr
  refine ⟨hrhs, ?_⟩
  have hl' : 0 ≤ 2 * l * (1 - l) := by
    have : 0 ≤ 1 - l := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hCS hl', sA, sB]

theorem rho2_convex {c : ℝ} (hc0 : 0 ≤ c) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    rho2 P c (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * rho2 P c X + (1 - l) * rho2 P c Y := by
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
  have hpt : ∀ ω, (max (l * X ω + (1 - l) * Y ω - (l * μ + (1 - l) * ν)) 0) ^ 2 ≤
      (l * a ω + (1 - l) * b ω) ^ 2 := by
    intro ω
    apply pow_le_pow_left₀ (le_max_right _ _)
    have h1l : 0 ≤ 1 - l := by linarith
    apply max_le
    · have := mul_le_mul_of_nonneg_left (le_max_left (X ω - μ) 0) hl0
      have := mul_le_mul_of_nonneg_left (le_max_left (Y ω - ν) 0) h1l
      simp only [a, b]; nlinarith
    · have := mul_nonneg hl0 (le_max_right (X ω - μ) 0)
      have := mul_nonneg h1l (le_max_right (Y ω - ν) 0)
      simp only [a, b]; linarith
  have hZb : Bdd (fun ω => l * X ω + (1 - l) * Y ω) := bdd_add (bdd_smul hX l) (bdd_smul hY (1 - l))
  have hsd : SD2 P (fun ω => l * X ω + (1 - l) * Y ω) ≤ ∫ ω, (l * a ω + (1 - l) * b ω) ^ 2 ∂P := by
    unfold SD2
    rw [hZm]
    exact integral_mono (intg1 hZb (fun z => (max (z - (l * μ + (1 - l) * ν)) 0) ^ 2) (by fun_prop))
      (intg2 ha hb (fun x y => (l * x + (1 - l) * y) ^ 2) (by fun_prop)) hpt
  have hmk := minkowski (P := P) ha hb (fun ω => le_max_right _ _) (fun ω => le_max_right _ _) hl0 hl1
  have hfin := (Real.sqrt_le_sqrt hsd).trans hmk
  unfold rho2
  rw [hZm]
  change l * μ + (1 - l) * ν + c * Real.sqrt (SD2 P _) ≤
    l * (μ + c * Real.sqrt (SD2 P X)) + (1 - l) * (ν + c * Real.sqrt (SD2 P Y))
  have e1 : SD2 P X = ∫ ω, a ω ^ 2 ∂P := rfl
  have e2 : SD2 P Y = ∫ ω, b ω ^ 2 ∂P := rfl
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hfin hc0]

/-- **Part (i) for p = 2: rho_{2,c}, 0 <= c <= 1, satisfies (S) and is <=_3-consistent.** -/
theorem rho2_S_consistent {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → rho2 P c X = rho2 P c Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      rho2 P c (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * rho2 P c X + (1 - l) * rho2 P c Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → rho2 P c X ≤ rho2 P c Y) ∧
    (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, rho2 P c (fun ω => X ω + m) = rho2 P c X + m) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3 P X Y → rho2 P c X ≤ rho2 P c Y) :=
  ⟨fun _ _ hX hY h => rho2_lawinv hX hY h,
   fun _ _ hX hY _ hl0 hl1 => rho2_convex hc0 hX hY hl0 hl1,
   fun _ _ hX hY h => rho2_monotone hc0 hc1 hX hY h,
   fun _ hX m => rho2_cash hX m,
   fun _ _ _ hY h => rho2_consistent hc0 hc1 hY h⟩

end RmPrudP2

#print axioms RmPrudP2.rho2_S_consistent

/-! ## Part (iii): the minimum `min{(E + ess sup)/2, rho_{2,1}}` -/
namespace RmPrudP2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem bu {X : Ω → ℝ} (hX : Bdd X) : IsBoundedUnder (· ≤ ·) (ae P) X := by
  obtain ⟨_, K, hK⟩ := hX
  exact isBoundedUnder_of ⟨K, fun ω => (abs_le.mp (hK ω)).2⟩

theorem cbu {X : Ω → ℝ} (hX : Bdd X) : IsCoboundedUnder (· ≤ ·) (ae P) X := by
  obtain ⟨_, K, hK⟩ := hX
  exact (isBoundedUnder_of ⟨-K, fun ω => (abs_le.mp (hK ω)).1⟩ :
    IsBoundedUnder (· ≥ ·) (ae P) X).isCoboundedUnder_le

theorem ess_le_iff {X : Ω → ℝ} (hX : Bdd X) (c : ℝ) : essSup X P ≤ c ↔ ∀ᵐ ω ∂P, X ω ≤ c := by
  constructor
  · intro h
    filter_upwards [ae_le_essSup (bu hX)] with ω hω
    exact hω.trans h
  · intro h
    exact essSup_le_of_ae_le c h (cbu hX)

theorem ess_mono_le3 {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : Le3 P X Y) :
    essSup X P ≤ essSup Y P := by
  set t := essSup Y P
  have hYt : ∀ᵐ ω ∂P, Y ω ≤ t := (ess_le_iff hY t).1 le_rfl
  have h0 : ∫ ω, (max (Y ω - t) 0) ^ 2 ∂P = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hYt] with ω hω
    simp [max_eq_right (show Y ω - t ≤ 0 by linarith)]
  have h1 : ∫ ω, (max (X ω - t) 0) ^ 2 ∂P = 0 := by
    have := h.2 t
    rw [h0] at this
    exact le_antisymm this (integral_nonneg fun ω => sq_nonneg _)
  have hi : Integrable (fun ω => (max (X ω - t) 0) ^ 2) P :=
    intg1 hX (fun x => (max (x - t) 0) ^ 2) (by fun_prop)
  rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hi] at h1
  apply (ess_le_iff hX t).2
  filter_upwards [h1] with ω hω
  simp only [Pi.zero_apply, pow_eq_zero_iff (two_ne_zero), max_eq_right_iff] at hω
  · linarith

theorem rho1_consistent {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : Le3 P X Y) :
    rho1 P X ≤ rho1 P Y := by
  unfold rho1
  have := ess_mono_le3 hX hY h
  linarith [h.1]

theorem ess_add_const {X : Ω → ℝ} (hX : Bdd X) (m : ℝ) :
    essSup (fun ω => X ω + m) P = essSup X P + m := by
  have hXm : Bdd (fun ω => X ω + m) := bdd_add hX (bdd_const m)
  apply le_antisymm
  · apply (ess_le_iff hXm _).2
    filter_upwards [(ess_le_iff hX _).1 le_rfl] with ω hω
    linarith
  · have : essSup X P ≤ essSup (fun ω => X ω + m) P - m := by
      apply (ess_le_iff hX _).2
      filter_upwards [(ess_le_iff hXm _).1 le_rfl] with ω hω
      linarith
    linarith

theorem rho1_cash {X : Ω → ℝ} (hX : Bdd X) (m : ℝ) :
    rho1 P (fun ω => X ω + m) = rho1 P X + m := by
  unfold rho1
  have hm : ∫ ω, (X ω + m) ∂P = ∫ ω, X ω ∂P + m := by
    have i1 : Integrable (fun ω => X ω) P := intg1 hX id continuous_id
    have i3 : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const 1
    have : (fun ω => X ω + m) = fun ω => 1 * X ω + m * 1 := by funext ω; ring
    rw [this, int_lin2 i1 i3]; simp
  rw [hm, ess_add_const hX]; ring

theorem rho1_lawinv {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : P.map X = P.map Y) :
    rho1 P X = rho1 P Y := by
  have hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P := by
    have a := integral_map (μ := P) hX.1.aemeasurable (f := fun x : ℝ => x)
      continuous_id.aestronglyMeasurable
    have b := integral_map (μ := P) hY.1.aemeasurable (f := fun x : ℝ => x)
      continuous_id.aestronglyMeasurable
    rw [h] at a
    exact a.symm.trans b
  have hnull : ∀ c : ℝ, (∀ᵐ ω ∂P, X ω ≤ c) ↔ (∀ᵐ ω ∂P, Y ω ≤ c) := by
    intro c
    have eX : (∀ᵐ ω ∂P, X ω ≤ c) ↔ (P.map X) (Ioi c) = 0 := by
      rw [Measure.map_apply hX.1 measurableSet_Ioi, ae_iff]
      simp only [not_le]; rfl
    have eY : (∀ᵐ ω ∂P, Y ω ≤ c) ↔ (P.map Y) (Ioi c) = 0 := by
      rw [Measure.map_apply hY.1 measurableSet_Ioi, ae_iff]
      simp only [not_le]; rfl
    rw [eX, eY, h]
  have he : essSup X P = essSup Y P := by
    apply le_antisymm
    · exact (ess_le_iff hX _).2 ((hnull _).2 ((ess_le_iff hY _).1 le_rfl))
    · exact (ess_le_iff hY _).2 ((hnull _).1 ((ess_le_iff hX _).1 le_rfl))
  unfold rho1; rw [hm, he]

/-- **(iii), first half: the minimum is law-invariant, monotone, cash-additive, <=_3-consistent.** -/
theorem rhoMin_props :
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → rhoMin P X = rhoMin P Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → rhoMin P X ≤ rhoMin P Y) ∧
    (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, rhoMin P (fun ω => X ω + m) = rhoMin P X + m) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3 P X Y → rhoMin P X ≤ rhoMin P Y) := by
  have cons : ∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3 P X Y → rhoMin P X ≤ rhoMin P Y :=
    fun X Y hX hY h => min_le_min (rho1_consistent hX hY h)
      (rho2_consistent zero_le_one le_rfl hY h)
  refine ⟨fun X Y hX hY h => ?_, fun X Y hX hY h => cons X Y hX hY (le3_of_le hX hY h),
    fun X hX m => ?_, cons⟩
  · unfold rhoMin; rw [rho1_lawinv hX hY h, rho2_lawinv hX hY h]
  · unfold rhoMin; rw [rho1_cash hX m, rho2_cash hX m, min_add_add_right]

/-! ### transfer of the five-state example to an atomless space -/

theorem label_facts {Z : Ω → Fin 5} (hZ : Measurable Z) (hZq : ∀ m, P.real (Z ⁻¹' {m}) = 1/5)
    (f : Fin 5 → ℝ) :
    Bdd (fun ω => f (Z ω)) ∧ rhoMin P (fun ω => f (Z ω)) = RmPrudEx.rhoM f := by
  have hb : Bdd (fun ω => f (Z ω)) := by
    refine ⟨(measurable_from_top (f := f)).comp hZ, ∑ m, |f m|, fun ω => ?_⟩
    exact Finset.single_le_sum (f := fun m => |f m|) (fun m _ => abs_nonneg _) (Finset.mem_univ _)
  have intF : ∀ F : Fin 5 → ℝ, ∫ ω, F (Z ω) ∂P = (∑ m, F m) / 5 := by
    intro F
    rw [AtomlessFinite.integral_label hZ, Finset.sum_div]
    congr 1; funext m; rw [hZq m]; ring
  have hE : ∫ ω, f (Z ω) ∂P = RmPrudEx.E5 f := intF f
  have hSD : SD2 P (fun ω => f (Z ω)) = RmPrudEx.sd2 f := by
    unfold SD2; rw [hE]
    exact intF (fun m => (max (f m - RmPrudEx.E5 f) 0) ^ 2)
  have hmax : ∀ k, f k ≤ RmPrudEx.max5 f := by
    intro k; fin_cases k <;> simp [RmPrudEx.max5]
  have hess : essSup (fun ω => f (Z ω)) P = RmPrudEx.max5 f := by
    apply le_antisymm
    · exact (ess_le_iff hb _).2 (Eventually.of_forall fun ω => hmax (Z ω))
    · have hk : ∀ k, f k ≤ essSup (fun ω => f (Z ω)) P := by
        intro k
        by_contra hlt
        push_neg at hlt
        have hae : ∀ᵐ ω ∂P, f (Z ω) ≤ essSup (fun ω => f (Z ω)) P := (ess_le_iff hb _).1 le_rfl
        have hnull : P (Z ⁻¹' {k}) = 0 := by
          apply measure_mono_null _ (ae_iff.mp hae)
          intro ω hω
          simp only [mem_preimage, mem_singleton_iff] at hω
          simp only [mem_setOf_eq, not_le, hω]
          exact hlt
        have := hZq k
        rw [measureReal_def, hnull] at this
        norm_num at this
      unfold RmPrudEx.max5
      exact max_le (max_le (max_le (max_le (hk 0) (hk 1)) (hk 2)) (hk 3)) (hk 4)
  refine ⟨hb, ?_⟩
  unfold rhoMin rho1 rho2 RmPrudEx.rhoM RmPrudEx.rho1 RmPrudEx.rho2
  rw [hE, hess, hSD, one_mul]

/-- **(iii), second half: on any atomless space some simple X has empty subdifferential.** -/
theorem rhoMin_empty_subdifferential (ha : EqAtomless.Atomless P) :
    ∃ X : Ω → ℝ, Bdd X ∧ (Set.range X).Finite ∧
      ¬ ∃ W : Ω → ℝ, Integrable W P ∧
        ∀ Y : Ω → ℝ, Bdd Y → rhoMin P X + ∫ ω, W ω * (Y ω - X ω) ∂P ≤ rhoMin P Y := by
  obtain ⟨Z, hZ, hZq⟩ := AtomlessFinite.exists_label (n := 4) ha (fun _ => 1/5)
    (fun _ => by norm_num) (by simp)
  obtain ⟨b0, r0⟩ := label_facts hZ hZq RmPrudEx.X0
  obtain ⟨b1, r1⟩ := label_facts hZ hZq RmPrudEx.X1
  obtain ⟨b2, r2⟩ := label_facts hZ hZq RmPrudEx.X2
  refine ⟨fun ω => RmPrudEx.X0 (Z ω), b0, (Set.finite_range RmPrudEx.X0).subset ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩
  rintro ⟨W, -, hW⟩
  have h1 := hW _ b1
  have h2 := hW _ b2
  have hneg : ∫ ω, W ω * (RmPrudEx.X2 (Z ω) - RmPrudEx.X0 (Z ω)) ∂P =
      -∫ ω, W ω * (RmPrudEx.X1 (Z ω) - RmPrudEx.X0 (Z ω)) ∂P := by
    rw [← integral_neg]
    congr 1; funext ω
    simp only [RmPrudEx.X0]; ring
  rw [r0, r1] at h1
  rw [r0, r2, hneg] at h2
  have := RmPrudEx.rhoM_strict
  linarith

end RmPrudP2

#print axioms RmPrudP2.rhoMin_props
#print axioms RmPrudP2.rhoMin_empty_subdifferential

end
end PrudP2

section PrudDeg
-- copied from codex/rm/rm_prud_deg.lean
/-
# rm:prud:deg
Degree-n dominance consistency is characterized by simple subgradient divided
differences through order n-1, and mean–upper-semideviation is consistent
exactly for p≥n-1 when 0<c≤1. This checks nonconsistency for p=1 on the
document's two four-point equally weighted laws. stopLossSq is the sum of
squared positive parts (four times the expectation); riskOne is the
mean plus c times the mean positive deviation. This uses the stop-loss
form of third-order dominance. The profile characterization and other exponents
are outside this check.
-/

namespace RMPrudDeg

def positivePart (x : ℝ) : ℝ := max x 0

def stopLossSq (a b d e t : ℝ) : ℝ :=
  positivePart (a-t)^2 + positivePart (b-t)^2 +
    positivePart (d-t)^2 + positivePart (e-t)^2

noncomputable def riskOne (c a b d e : ℝ) : ℝ :=
  let m := (a+b+d+e)/4
  m + c * (positivePart (a-m) + positivePart (b-m) +
    positivePart (d-m) + positivePart (e-m))/4

theorem p_one_witness (c : ℝ) (hc : 0 < c) :
    (∀ t, stopLossSq 0 1 3 4 t ≤ stopLossSq 0 (7/6) (5/2) (13/3) t) ∧
    riskOne c 0 (7/6) (5/2) (13/3) < riskOne c 0 1 3 4 := by
  constructor
  · intro t
    simp only [stopLossSq, positivePart]
    rw [add_assoc, add_assoc, add_assoc, add_assoc, add_le_add_iff_left]
    simp only [max_def]
    split_ifs <;> first
      | linarith
      | nlinarith [sq_nonneg (t-1), sq_nonneg (t-13/3)]
  · have hm : (0 + 7/6 + 5/2 + 13/3 : ℝ)/4 = 2 := by norm_num
    have hm' : (0 + 1 + 3 + 4 : ℝ)/4 = 2 := by norm_num
    simp only [riskOne, hm, hm', positivePart]
    norm_num [max_def]
    linarith

#print axioms p_one_witness
end RMPrudDeg

end PrudDeg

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
