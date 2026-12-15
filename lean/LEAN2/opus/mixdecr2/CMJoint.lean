/-
CMJoint (opus/mixdecr2, 12 Dec 2026): from the cone of CMDiscrete to joint laws (the easy direction
of the 2011 complete-mixability paper, Lemma 2.5).

`jl_of_cone`: if A is in `Cone n K` (a nonnegative combination of multiplicity functions of
multisets of n integers with sum K) and f(x) = c + h x, then there is a finite measure π on R^n
such that, for every coordinate i and measurable t,
  π {z | z_i ∈ t} = Σ_x A(x) 1_t(f x)     (the i-th marginal is the lattice measure Σ_x A(x) δ_{f x})
and Σ_i z_i = n c + h K  π-a.e.
For one multiset the measure is the sum of the Dirac masses at the n cyclic rotations of an
enumeration of the multiset.
-/
import CMDiscrete

open MeasureTheory Set
open scoped ENNReal

namespace MixDecr2

theorem Cone.nonneg {n : ℕ} {K : ℤ} {A : ℤ → ℝ} (h : Cone n K A) : ∀ x, 0 ≤ A x := by
  induction h with
  | zero => intro x; simp
  | add _ _ h1 h2 => intro x; exact add_nonneg (h1 x) (h2 x)
  | smul c hc _ h1 => intro x; exact mul_nonneg hc (h1 x)
  | simple s _ _ => exact mult_nonneg s

/-- joint-law form of membership in the cone, for the lattice map `f` and the sum `S` -/
def JL (n : ℕ) (f : ℤ → ℝ) (S : ℝ) (A : ℤ → ℝ) : Prop :=
  ∃ π : Measure (Fin n → ℝ), IsFiniteMeasure π ∧
    (∀ (i : Fin n) (t : Set ℝ), MeasurableSet t →
      π ((fun z => z i) ⁻¹' t) = ∑' x : ℤ, ENNReal.ofReal (A x) * t.indicator 1 (f x)) ∧
    ∀ᵐ z ∂π, ∑ i, z i = S

theorem sum_get {M : Type*} [AddCommMonoid M] (l : List ℤ) (G : ℤ → M) :
    ∑ i : Fin l.length, G (l.get i) = ((l : Multiset ℤ).map G).sum := by
  rw [Multiset.map_coe, Multiset.sum_coe, ← List.sum_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]; rfl

theorem jl_simple {n : ℕ} [NeZero n] (s : Multiset ℤ) (hs : Multiset.card s = n) (c h : ℝ) :
    JL n (fun x => c + h * x) (n * c + h * (s.sum : ℤ)) (mult s) := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℤ, s = (l : Multiset ℤ) := ⟨s.toList, (Multiset.coe_toList s).symm⟩
  have hl : l.length = n := by simpa using hs
  subst hl
  set f : ℤ → ℝ := fun x => c + h * x
  set zr : Fin l.length → Fin l.length → ℝ := fun r i => f (l.get (i + r))
  have hreindex : ∀ {M : Type} [AddCommMonoid M] (G : ℤ → M) (r : Fin l.length),
      ∑ i : Fin l.length, G (l.get (i + r)) = ((l : Multiset ℤ).map G).sum := by
    intro M _ G r
    rw [← sum_get l G]
    exact Fintype.sum_equiv (Equiv.addRight r) _ _ (fun i => rfl)
  refine ⟨∑ r : Fin l.length, Measure.dirac (zr r), inferInstance, fun i t ht => ?_, ?_⟩
  · have hmeas : MeasurableSet ((fun z : Fin l.length → ℝ => z i) ⁻¹' t) :=
      measurable_pi_apply i ht
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    simp_rw [Measure.dirac_apply' _ hmeas]
    have e1 : ∀ r : Fin l.length, ((fun z : Fin l.length → ℝ => z i) ⁻¹' t).indicator
        (1 : (Fin l.length → ℝ) → ℝ≥0∞) (zr r) = t.indicator (1 : ℝ → ℝ≥0∞) (f (l.get (i + r))) :=
      fun r => by
        have hiff : zr r ∈ (fun z : Fin l.length → ℝ => z i) ⁻¹' t ↔ f (l.get (i + r)) ∈ t :=
          Iff.rfl
        by_cases h : f (l.get (i + r)) ∈ t
        · rw [indicator_of_mem (hiff.2 h), indicator_of_mem h]; rfl
        · rw [indicator_of_notMem (fun h' => h (hiff.1 h')), indicator_of_notMem h]
    simp_rw [e1]
    have e2 : ∑ r : Fin l.length, t.indicator (1 : ℝ → ℝ≥0∞) (f (l.get (i + r))) =
        ∑ r : Fin l.length, t.indicator (1 : ℝ → ℝ≥0∞) (f (l.get r)) :=
      Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun r => rfl)
    rw [e2, sum_get l (fun x => t.indicator (1 : ℝ → ℝ≥0∞) (f x)), Finset.sum_multiset_map_count,
      tsum_eq_sum (s := (l : Multiset ℤ).toFinset) (fun x hx => by
        have : x ∉ (l : Multiset ℤ) := fun h => hx (Multiset.mem_toFinset.2 h)
        simp [mult_eq_zero this])]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mult]
  · rw [ae_iff, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hS : MeasurableSet {z : Fin l.length → ℝ | ¬ ∑ i, z i = l.length * c + h * ((l : Multiset ℤ).sum : ℤ)} :=
      (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
        measurable_const).compl
    rw [Measure.dirac_apply' _ hS, indicator_of_notMem]
    simp only [mem_ofPred_eq, not_not, zr, f]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hreindex (fun x : ℤ => (x : ℝ)) r]
    congr 2
    rw [Multiset.map_coe, Multiset.sum_coe, Multiset.sum_coe]
    induction l with
    | nil => simp
    | cons a l ih => simp

/-- **Lemma 2.5** (the direction used): membership in the cone gives a joint law -/
theorem jl_of_cone {n : ℕ} [NeZero n] {K : ℤ} {A : ℤ → ℝ} (hA : Cone n K A) (c h : ℝ) :
    JL n (fun x => c + h * x) (n * c + h * K) A := by
  induction hA with
  | zero =>
    exact ⟨0, inferInstance, fun i t _ => by simp, by simp⟩
  | add hA hB ih1 ih2 =>
    obtain ⟨π1, hf1, hm1, hs1⟩ := ih1
    obtain ⟨π2, hf2, hm2, hs2⟩ := ih2
    refine ⟨π1 + π2, inferInstance, fun i t ht => ?_, ?_⟩
    · rw [Measure.add_apply, hm1 i t ht, hm2 i t ht, ← ENNReal.tsum_add]
      refine tsum_congr fun x => ?_
      rw [Pi.add_apply, ENNReal.ofReal_add (hA.nonneg x) (hB.nonneg x), add_mul]
    · rw [ae_add_measure_iff]; exact ⟨hs1, hs2⟩
  | smul a ha hA ih =>
    obtain ⟨π1, hf1, hm1, hs1⟩ := ih
    refine ⟨ENNReal.ofReal a • π1, Measure.smul_finite π1 ENNReal.ofReal_ne_top,
      fun i t ht => ?_, Measure.ae_smul_measure hs1 _⟩
    rw [Measure.smul_apply, smul_eq_mul, hm1 i t ht, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul ha, mul_assoc]
  | simple s hs hsum =>
    have := jl_simple s hs c h
    rwa [hsum] at this

end MixDecr2

#print axioms MixDecr2.jl_of_cone
