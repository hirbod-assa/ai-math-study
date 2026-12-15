/-
dep:mix:weak. The mixability deficit bounds the total expected excess at
n times the marginal mean. The claim also gives limsup bounds and a
boundedness equivalence.

The almost-sure lower bound c represents any coupling's lower bound on
the sum. The integral of max (X i - m) 0 is its stop-loss expectation
at m = n μ. The theorem proves the expectation inequality before
taking the supremum over couplings and then passes to that supremum
for a family of couplings on a common probability space. It also identifies stop-loss with the integral of the survival curve. It omits the limsup and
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

open Set

/-- Stop-loss is the integral of the survival curve over the upper ray.
This verifies the two elementary integral bounds used in the limsup proof. -/
theorem dep_mix_tail_sandwich (F : ℝ → ℝ) {y K : ℝ} (hy : 0 < y)
    (hF : Antitone F) (hn : ∀ x, 0 ≤ F x) (hi : IntegrableOn F (Ioi y))
    (hK : ∀ x ∈ Ioi y, x^2 * F x ≤ K) :
    y * F (2*y) ≤ (∫ x in Ioi y, F x) ∧ (∫ x in Ioi y, F x) ≤ K/y := by
  have hsub : Ioc y (2*y) ⊆ Ioi y := Ioc_subset_Ioi_self
  constructor
  · calc
      _ = ∫ x in Ioc y (2*y), F (2*y) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring
      _ ≤ ∫ x in Ioc y (2*y), F x := by
        apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
          (hi.mono_set hsub) measurableSet_Ioc
        exact fun x hx => hF hx.2
      _ ≤ _ := setIntegral_mono_set hi (ae_of_all _ hn) (Filter.Eventually.of_forall hsub)
  · let f := fun x : ℝ => K * x ^ (-2 : ℝ)
    have hf : IntegrableOn f (Ioi y) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hy).const_mul K
    calc
      _ ≤ ∫ x in Ioi y, f x := by
        apply setIntegral_mono_on hi hf measurableSet_Ioi
        intro x hx
        have hx0 : 0 < x := hy.trans hx
        dsimp [f]
        rw [Real.rpow_neg hx0.le, Real.rpow_two, ← div_eq_mul_inv]
        exact (le_div_iff₀ (sq_pos_of_pos hx0)).mpr (by simpa [mul_comm] using hK x hx)
      _ = K/y := by
        rw [show (fun x => f x) = fun x => K * x ^ (-2 : ℝ) from rfl, integral_const_mul,
          integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hy]
        norm_num [Real.rpow_neg_one, div_eq_mul_inv]

#print axioms dep_mix_tail_sandwich

/-- The survival curve of a real random variable. -/
def mixSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (t : ℝ) : ℝ :=
  P.real {ω | t < X ω}

theorem mixSurvival_antitone {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℝ) : Antitone (mixSurvival P X) :=
  fun _ _ hab => measureReal_mono (fun _ hw => hab.trans_lt hw)

theorem dep_mix_stopLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (hX : Integrable X P) [IsFiniteMeasure P] (y : ℝ) :
    (∫ ω, max (X ω - y) 0 ∂P) = ∫ t in Ioi y, mixSurvival P X t := by
  have h : Integrable (fun ω => max (X ω - y) 0) P :=
    (hX.sub (integrable_const y)).pos_part
  rw [h.integral_eq_integral_meas_lt (ae_of_all _ fun _ => le_max_right _ _)]
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight y
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume y
  have hpre : e ⁻¹' Ioi y = Ioi 0 := by
    ext t
    change (y < t + y) ↔ 0 < t
    constructor <;> intro h <;> linarith
  conv_rhs => rw [← he.map_eq, e.restrict_map, integral_map_equiv]
  rw [← hpre]
  apply setIntegral_congr_fun (e.measurable measurableSet_Ioi)
  intro t ht
  change P.real {ω | t < max (X ω - y) 0} = P.real {ω | t + y < X ω}
  have ht' : 0 < t := by rw [hpre] at ht; exact ht
  congr 1
  ext ω
  simp only [mem_setOf_eq, lt_max_iff, not_lt.mpr ht'.le, or_false]
  constructor <;> intro h <;> linarith

#print axioms mixSurvival_antitone
#print axioms dep_mix_stopLoss
