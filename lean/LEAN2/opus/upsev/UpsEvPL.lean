/-
UpsEvPL (opus/upsev, 12 Dec 2026): small helpers for piecewise-linear weighting functions written as
sums of ramps, `w(s) = Σ_k m_k · ramp(x_k, L_k, s)`, `ramp(a, L, s) = min (max (s - a) 0) L`
(slope `m_k` on `[x_k, x_k + L_k]`). Used by the generated instance modules UpsEvInst*.
-/
import UpsEvCor

open Set

namespace UpsEvPL

/-- `ramp a L s = min (max (s - a) 0) L` -/
noncomputable def ramp (a L s : ℝ) : ℝ := min (max (s - a) 0) L

lemma ramp_mono {m : ℝ} (hm : 0 ≤ m) (a L : ℝ) : Monotone fun s => m * ramp a L s :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (min_le_min (max_le_max (by linarith) le_rfl) le_rfl) hm

lemma ramp_full {a L s : ℝ} (h : a + L ≤ s) (hL : 0 ≤ L) : ramp a L s = L := by
  unfold ramp
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

lemma ramp_mid {a L s : ℝ} (h1 : a ≤ s) (h2 : s ≤ a + L) : ramp a L s = s - a := by
  unfold ramp
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

lemma ramp_zero {a L s : ℝ} (h : s ≤ a) (hL : 0 ≤ L) : ramp a L s = 0 := by
  unfold ramp
  rw [max_eq_right (by linarith), min_eq_left hL]

/-- gluing a pointwise property along adjacent closed intervals -/
lemma glue {P : ℝ → Prop} {a b c : ℝ} (h1 : ∀ s ∈ Icc a b, P s) (h2 : ∀ s ∈ Icc b c, P s) :
    ∀ s ∈ Icc a c, P s := fun s hs =>
  if h : s ≤ b then h1 s ⟨hs.1, h⟩ else h2 s ⟨le_of_lt (not_le.1 h), hs.2⟩

end UpsEvPL
