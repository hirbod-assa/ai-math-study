/-
dep:mix:weak. The mixability deficit bounds the total expected excess at
n times the marginal mean. The claim also gives limsup bounds and a
boundedness equivalence.

The almost-sure lower bound c represents any coupling's lower bound on
the sum. The integral of max (X i - m) 0 is its stop-loss expectation
at m = n μ. The theorem proves the expectation inequality before
taking the supremum over couplings and then passes to that supremum
for a family of couplings on a common probability space. It omits the limsup and
boundedness claims.
-/
import Mathlib

open MeasureTheory Filter
open scoped BigOperators

theorem dep_mix_pointwise {n : ℕ} (x : Fin n → ℝ) (c m : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hm : 0 ≤ m) (hcm : c ≤ m) (hc : c ≤ ∑ i, x i) :
    c + ∑ i, max (x i - m) 0 ≤ ∑ i, x i := by
  classical
  by_cases h : ∀ i, x i ≤ m
  · have he : ∑ i, max (x i - m) 0 = 0 := by
      exact Finset.sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr (h i))
    simpa [he] using hc
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have he : ∀ i, max (x i - m) 0 ≤ x i :=
      fun i => max_le (sub_le_self _ hm) (hx i)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j), max_eq_left (sub_nonneg.mpr hj.le)]
    have hh := Finset.sum_le_sum (s := Finset.univ.erase j) (fun i _ => he i)
    linarith

theorem dep_mix_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (c μ b : ℝ)
    (hX : ∀ i, Integrable (X i) P)
    (hB : ∀ i, Integrable (fun ω => max (X i ω - n * μ) 0) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ)
    (hstop : ∀ i, ∫ ω, max (X i ω - n * μ) 0 ∂P = b)
    (hnonneg : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω)
    (hc : ∀ᵐ ω ∂P, c ≤ ∑ i, X i ω)
    (hμ : 0 ≤ μ) (hcm : c ≤ n * μ) :
    n * b ≤ n * μ - c := by
  have h := integral_mono_ae (integrable_const c |>.add (integrable_finsetSum _ (fun i _ => hB i)))
    (integrable_finsetSum _ (fun i _ => hX i))
    (show (fun ω => c + ∑ i, max (X i ω - n * μ) 0) ≤ᵐ[P] (fun ω => ∑ i, X i ω) from
      (hnonneg.and hc).mono (fun ω hw => dep_mix_pointwise (fun i => X i ω) c (n * μ) hw.1 (mul_nonneg (Nat.cast_nonneg _) hμ) hcm hw.2))
  change (∫ ω, c + ∑ i, max (X i ω - n * μ) 0 ∂P) ≤ (∫ ω, ∑ i, X i ω ∂P) at h
  rw [integral_add (integrable_const c) (integrable_finsetSum _ (fun i _ => hB i)),
    integral_finsetSum _ (fun i _ => hB i), integral_finsetSum _ (fun i _ => hX i)] at h
  simp [hmean, hstop] at h
  linarith

theorem dep_mix_supremum {Ω I : Type*} [MeasurableSpace Ω] [Nonempty I]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (X : I → Fin n → Ω → ℝ)
    (μ b : ℝ) (hμ : 0 ≤ μ)
    (hX : ∀ j i, Integrable (X j i) P)
    (hB : ∀ j i, Integrable (fun ω => max (X j i ω - n * μ) 0) P)
    (hmean : ∀ j i, ∫ ω, X j i ω ∂P = μ)
    (hstop : ∀ j i, ∫ ω, max (X j i ω - n * μ) 0 ∂P = b)
    (hnonneg : ∀ j, ∀ᵐ ω ∂P, ∀ i, 0 ≤ X j i ω) :
    n * b ≤ n * μ - sSup {c : ℝ | ∃ j, ∀ᵐ ω ∂P, c ≤ ∑ i, X j i ω} := by
  have hn : Set.Nonempty {c : ℝ | ∃ j, ∀ᵐ ω ∂P, c ≤ ∑ i, X j i ω} := by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨0, j, (hnonneg j).mono (fun ω h => Finset.sum_nonneg (fun i _ => h i))⟩
  have hw : sSup {c : ℝ | ∃ j, ∀ᵐ ω ∂P, c ≤ ∑ i, X j i ω} ≤ n * μ - n * b := by
    apply csSup_le hn
    rintro c ⟨j, hc⟩
    have hc' := integral_mono_ae (integrable_const c)
      (integrable_finsetSum _ (fun i _ => hX j i)) hc
    rw [integral_finsetSum _ (fun i _ => hX j i)] at hc'
    have hcm : c ≤ n * μ := by simpa [hmean] using hc'
    have he := dep_mix_expectation P (X j) c μ b (hX j) (hB j)
      (hmean j) (hstop j) (hnonneg j) hc hμ hcm
    linarith
  linarith

#print axioms dep_mix_pointwise
#print axioms dep_mix_expectation
#print axioms dep_mix_supremum
