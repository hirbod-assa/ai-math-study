/-
ins:cor:W — wealth-range comparison and exclusion of partial coinsurance.

A is absolute risk aversion, W is wealth after the full expected-loss
premium, WΔ is wealth after the actual premium, Q is the loss quantile, m
is its slope, and AT is the distortion's local index. Condition W bounds
m times the supremum of A on the interval [WΔ-Q,WΔ]. The pointwise DARA
comparison is lifted to an almost-everywhere result on (0,a). A second
theorem derives exclusion of partial coinsurance on (0,a) from W and the
necessary strict inequality from the structure theorem. The optimality and
shape decomposition of ins:thm:S are not established here.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Set MeasureTheory
namespace InsCorW

theorem upper_wealth_range {A : ℝ → ℝ} (hA : Antitone A)
    {W WΔ Q : ℝ} (hW : W ≤ WΔ) (hQ : 0 ≤ Q) :
    sSup (A '' Icc (WΔ-Q) WΔ) ≤ A (W-Q) := by
  apply csSup_le
  · exact ⟨A WΔ, WΔ, ⟨by linarith, le_rfl⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hA (by have := hw.1; linarith)

theorem dara_implies_W (μ : Measure ℝ) {a W WΔ : ℝ}
    {A Q m AT : ℝ → ℝ} (hA : Antitone A) (hW : W ≤ WΔ)
    (hQ : ∀ᵐ z ∂μ.restrict (Ioo 0 a), 0 ≤ Q z)
    (hm : ∀ᵐ z ∂μ.restrict (Ioo 0 a), 0 ≤ m z)
    (hR : ∀ᵐ z ∂μ.restrict (Ioo 0 a), A (W-Q z) * m z ≤ AT z) :
    ∀ᵐ z ∂μ.restrict (Ioo 0 a), m z * sSup (A '' Icc (WΔ-Q z) WΔ) ≤ AT z := by
  filter_upwards [hQ, hm, hR] with z hq hmz hr
  calc
    m z * sSup (A '' Icc (WΔ-Q z) WΔ) ≤ m z * A (W-Q z) :=
      mul_le_mul_of_nonneg_left (upper_wealth_range hA hW hq) hmz
    _ ≤ AT z := by simpa [mul_comm] using hr

theorem W_excludes_coinsurance (μ : Measure ℝ) {a WΔ : ℝ}
    {A Q G m AT : ℝ → ℝ} {PartialCover : ℝ → Prop}
    (hG : ∀ᵐ z ∂μ.restrict (Ioo 0 a), 0 ≤ G z ∧ G z ≤ Q z)
    (hm : ∀ᵐ z ∂μ.restrict (Ioo 0 a), 0 ≤ m z)
    (hW : ∀ᵐ z ∂μ.restrict (Ioo 0 a), m z * sSup (A '' Icc (WΔ-Q z) WΔ) ≤ AT z)
    (bounded : ∀ᵐ z ∂μ.restrict (Ioo 0 a), BddAbove (A '' Icc (WΔ-Q z) WΔ))
    (shape : ∀ᵐ z ∂μ.restrict (Ioo 0 a), PartialCover z → AT z < m z * A (WΔ-G z)) :
    ∀ᵐ z ∂μ.restrict (Ioo 0 a), ¬ PartialCover z := by
  filter_upwards [hG, hm, hW, bounded, shape] with z hg hmz hw hb hs hcover
  have hmem : A (WΔ-G z) ∈ A '' Icc (WΔ-Q z) WΔ :=
    ⟨_, ⟨sub_le_sub_left hg.2 _, sub_le_self _ hg.1⟩, rfl⟩
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (le_csSup hb hmem) hmz).trans hw))
    (hs hcover)

end InsCorW

#print axioms InsCorW.dara_implies_W
#print axioms InsCorW.W_excludes_coinsurance
