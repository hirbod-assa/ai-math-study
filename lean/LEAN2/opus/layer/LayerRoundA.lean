/-
eq:layer:main, helper file A (elementary facts for the rounding and limit steps).

Claim (APPROACH/claims/eq.tex, eq:layer:main (i)): for h in H (nondecreasing on [0,1], h(0)=0, S-shaped)
and g = box^2 h, every allocation (X1,X2) of X >= 0 satisfies rho_h(X1)+rho_h(X2) >= rho_g(X).
Definitions used here are those of EqBase (checked against the document, Section "Setting and notation"):
  * S_Y(t) = P(Y>t)                      -> `surv mu Y t = mu.real {t < Y}`
  * rho_w(Y) = int_0^infty w(S_Y(t)) dt  -> `rho mu w Y = int t in Ioi 0, w (surv mu Y t)`
This file proves only elementary facts used by the rounding/limit steps:
  * `rho_step`  : integer-valued Y in {0..L}:  rho_h(Y) = sum_{k<L} h(P(Y>k))
                  (document: for integer Z, rho_h(Z) = sum_{k>=1} h(P(Z>=k)); same sum, since
                  P(Y>k) = P(Y>=k+1) for integer Y);
  * `rho_scale` : rho_h(cY) = c rho_h(Y) for c>0 (change of variables t = c s);
  * `ae_atom`   : u -> P(X>=u) and u -> P(X>u) agree for Lebesgue-a.e. u (they differ only at atoms).
Differences from the document: the lemmas are stated for bounded Y (values in {0..L} or bounded
above), where the Bochner integral is the true integral; the document's rho is for all Y >= 0.
No change of definitions. The hypothesis MonotoneOn h (Icc 0 1) is the document's "nondecreasing on [0,1]".
-/
import EqBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set EqBase intervalIntegral

namespace EqLayerRoundA

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Y` takes values in `{0,1,...,L}`. -/
def IntBdd (L : ℕ) (Y : Ω → ℝ) : Prop := ∀ ω, ∃ n : ℕ, n ≤ L ∧ Y ω = n

lemma intBdd_le {L : ℕ} {Y : Ω → ℝ} (hY : IntBdd L Y) (ω : Ω) : Y ω ≤ L := by
  obtain ⟨n, hn, e⟩ := hY ω
  rw [e]; exact_mod_cast hn

/-- surv of an integer-valued variable is constant on the open interval (k, k+1). -/
lemma surv_int_const {μ : Measure Ω} {L : ℕ} {Y : Ω → ℝ} (hY : IntBdd L Y) {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) : surv μ Y x = surv μ Y k := by
  unfold surv
  congr 1
  ext ω
  obtain ⟨n, -, e⟩ := hY ω
  simp only [mem_setOf_eq, e]
  obtain ⟨hx1, hx2⟩ := hx
  constructor
  · intro h1
    have h2 : (k : ℝ) < n := lt_of_le_of_lt hx1.le h1
    exact h2
  · intro h1
    have h1' : k < n := by exact_mod_cast h1
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1'
    push_cast at h3
    linarith

/-- `rho_h(Y) = sum_{k<L} h(P(Y>k))` for `Y` integer-valued in `{0..L}`. -/
theorem rho_step {μ : Measure Ω} [IsProbabilityMeasure μ] {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Icc 0 1)) (h0 : h 0 = 0) {L : ℕ} {Y : Ω → ℝ} (hY : IntBdd L Y) :
    rho μ h Y = ∑ k ∈ Finset.range L, h (surv μ Y k) := by
  have hM : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  rw [rho_eq_interval h0 hM (fun ω => intBdd_le hY ω)]
  have hanti : Antitone (fun t => h (surv μ Y t)) := wsurv_antitone' hmono Y
  have hint : ∀ k ∈ Finset.range L, IntervalIntegrable (fun t => h (surv μ Y t)) volume
      ((fun k : ℕ => (k : ℝ)) k) ((fun k : ℕ => (k : ℝ)) (k + 1)) :=
    fun _ _ => hanti.intervalIntegrable
  have hsum := sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
    (f := fun t => h (surv μ Y t)) (μ := volume) (n := L) (fun k hk => hint k (Finset.mem_range.2 hk))
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Nat.cast_add, Nat.cast_one]
  have hk : ((k : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) + 1 := by linarith
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ ((k : ℝ) + 1) :=
    (Set.countable_singleton ((k : ℝ) + 1)).ae_notMem volume
  have hcongr : ∫ x in (k : ℝ)..((k : ℝ) + 1), h (surv μ Y x) =
      ∫ x in (k : ℝ)..((k : ℝ) + 1), h (surv μ Y (k : ℝ)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with x hx hxm
    rw [uIoc_of_le hk] at hxm
    have hxo : x ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := ⟨hxm.1, lt_of_le_of_ne hxm.2 hx⟩
    simp only [surv_int_const hY hxo]
  rw [hcongr, intervalIntegral.integral_const]
  simp

/-- scaling: `rho_h(cY) = c rho_h(Y)` for `c > 0`. -/
theorem rho_scale {μ : Measure Ω} {h : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (Y : Ω → ℝ) :
    rho μ h (fun ω => c * Y ω) = c * rho μ h Y := by
  have hs : ∀ t, surv μ (fun ω => c * Y ω) t = surv μ Y (c⁻¹ * t) := by
    intro t
    unfold surv
    congr 1
    ext ω
    simp only [mem_setOf_eq]
    rw [inv_mul_lt_iff₀ hc]
  unfold rho
  simp only [hs]
  rw [integral_comp_mul_left_Ioi (fun s => h (surv μ Y s)) 0 (inv_pos.2 hc)]
  simp [smul_eq_mul, mul_zero, hc.ne']

/-- For a real random variable, `P(X >= u)` and `P(X > u)` agree for almost every `u`. -/
theorem ae_atom {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) :
    ∀ᵐ u ∂(volume : Measure ℝ), μ.real {ω | u ≤ X ω} = μ.real {ω | u < X ω} := by
  have hcount : Set.Countable {u : ℝ | 0 < μ {ω | X ω = u}} :=
    Measure.countable_meas_level_set_pos₀ hX.nullMeasurable
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ {u : ℝ | 0 < μ {ω | X ω = u}} :=
    hcount.ae_notMem volume
  filter_upwards [hae] with u hu
  have hz : μ {ω | X ω = u} = 0 := by
    exact le_antisymm (not_lt.1 hu) zero_le
  have hsplit : {ω | u ≤ X ω} = {ω | u < X ω} ∪ {ω | X ω = u} := by
    ext ω; simp only [mem_setOf_eq, mem_union]
    constructor
    · intro h; rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact h.le
      · exact h.symm.le
  have hmeas : MeasurableSet {ω | X ω = u} := hX (measurableSet_singleton u)
  have hdisj : Disjoint {ω | u < X ω} {ω | X ω = u} := by
    rw [Set.disjoint_left]; intro ω h1 h2; simp only [mem_setOf_eq] at h1 h2; linarith
  rw [hsplit, measureReal_union hdisj hmeas]
  have h0 : μ.real {ω | X ω = u} = 0 := by
    unfold Measure.real; rw [hz]; simp
  rw [h0, add_zero]

end EqLayerRoundA
