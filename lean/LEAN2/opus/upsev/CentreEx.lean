/-
CentreEx: the "sometimes strictly sharper" instance of the centre bound (proof of eq:ups:centre,
APPROACH/proofs/eq.tex): `w` piecewise linear with values
`0, 11/56, 31/84, 43/84, 97/168, 13/21, 55/84, 45/56, 1` at `k/8`, `λ = (1/12, 5/12, 1/2)`.

* `L k` is the line through the nodes `k-1` and `k`; `w8 = max(min(L1..L6), max(L7, L8))` (concave on
  `[0,6/8]`, convex on `[6/8,1]`); `w8_node` checks the nine node values and `w8_piece` that `w8`
  coincides with `L k` on `[(k-1)/8, k/8]` (so `w8` is exactly the piecewise-linear function of the
  document);
* `wb8 = min(L1, L2, L3, E)`, `E` the line through `(3/8, 43/84)` and `(1, 1)`; `wb8_env`:
  `IsConcEnv w8 wb8` (EqBase definition: concave, above `w8`, below every concave majorant);
* `objective` values: the `h_c` objective for `c = 3` (Lean index 2) is `≤ 185/336` on `Δ_3` and
  attains it; `Σ λ_i wb8(p_i) ≤ 2857/5040` on `Δ_3` and attains it.
-/
import EqBase
import Mathlib

open Set EqBase

namespace CentreEx

noncomputable def L1 (x : ℝ) : ℝ := 11/7 * x
noncomputable def L2 (x : ℝ) : ℝ := 11/56 + 29/21 * (x - 1/8)
noncomputable def L3 (x : ℝ) : ℝ := 31/84 + 8/7 * (x - 1/4)
noncomputable def L4 (x : ℝ) : ℝ := 43/84 + 11/21 * (x - 3/8)
noncomputable def L5 (x : ℝ) : ℝ := 97/168 + 1/3 * (x - 1/2)
noncomputable def L6 (x : ℝ) : ℝ := 13/21 + 2/7 * (x - 5/8)
noncomputable def L7 (x : ℝ) : ℝ := 55/84 + 25/21 * (x - 3/4)
noncomputable def L8 (x : ℝ) : ℝ := 45/56 + 11/7 * (x - 7/8)
noncomputable def E (x : ℝ) : ℝ := 43/84 + 82/105 * (x - 3/8)

/-- concave part -/
noncomputable def C (x : ℝ) : ℝ := min (min (min (min (min (L1 x) (L2 x)) (L3 x)) (L4 x)) (L5 x)) (L6 x)
/-- convex part -/
noncomputable def D (x : ℝ) : ℝ := max (L7 x) (L8 x)
/-- the weighting function of the example -/
noncomputable def w8 (x : ℝ) : ℝ := max (C x) (D x)
/-- its concave envelope -/
noncomputable def wb8 (x : ℝ) : ℝ := min (min (min (L1 x) (L2 x)) (L3 x)) (E x)

lemma C_le (x : ℝ) : C x ≤ L1 x ∧ C x ≤ L2 x ∧ C x ≤ L3 x ∧ C x ≤ L4 x ∧ C x ≤ L5 x ∧ C x ≤ L6 x := by
  simp only [C, min_le_iff, le_refl, true_or, or_true, and_self]

lemma le_C {x y : ℝ} (h1 : y ≤ L1 x) (h2 : y ≤ L2 x) (h3 : y ≤ L3 x) (h4 : y ≤ L4 x)
    (h5 : y ≤ L5 x) (h6 : y ≤ L6 x) : y ≤ C x := by
  simp only [C, le_min_iff]; exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

lemma wb8_le (x : ℝ) : wb8 x ≤ L1 x ∧ wb8 x ≤ L2 x ∧ wb8 x ≤ L3 x ∧ wb8 x ≤ E x := by
  simp only [wb8, min_le_iff, le_refl, true_or, or_true, and_self]

lemma le_wb8 {x y : ℝ} (h1 : y ≤ L1 x) (h2 : y ≤ L2 x) (h3 : y ≤ L3 x) (h4 : y ≤ E x) :
    y ≤ wb8 x := by
  simp only [wb8, le_min_iff]; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

lemma w8_le {x y : ℝ} (hC : C x ≤ y) (h7 : L7 x ≤ y) (h8 : L8 x ≤ y) : w8 x ≤ y := by
  simp only [w8, D, max_le_iff]; exact ⟨hC, h7, h8⟩

set_option maxHeartbeats 1000000 in
lemma w8_piece (x : ℝ) :
    (0 ≤ x → x ≤ 1/8 → w8 x = L1 x) ∧ (1/8 ≤ x → x ≤ 2/8 → w8 x = L2 x) ∧
    (2/8 ≤ x → x ≤ 3/8 → w8 x = L3 x) ∧ (3/8 ≤ x → x ≤ 4/8 → w8 x = L4 x) ∧
    (4/8 ≤ x → x ≤ 5/8 → w8 x = L5 x) ∧ (5/8 ≤ x → x ≤ 6/8 → w8 x = L6 x) ∧
    (6/8 ≤ x → x ≤ 7/8 → w8 x = L7 x) ∧ (7/8 ≤ x → x ≤ 1 → w8 x = L8 x) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := C_le x
  have hC : ∀ y, y ≤ L1 x → y ≤ L2 x → y ≤ L3 x → y ≤ L4 x → y ≤ L5 x → y ≤ L6 x →
      C x ≤ y → L7 x ≤ y → L8 x ≤ y → w8 x = y := fun y h1 h2 h3 h4 h5 h6 hc h7 h8 =>
    le_antisymm (w8_le hc h7 h8) ((le_C h1 h2 h3 h4 h5 h6).trans (le_max_left _ _))
  have hD : ∀ y, y = L7 x ∨ y = L8 x → C x ≤ y → L7 x ≤ y → L8 x ≤ y → w8 x = y :=
    fun y hy hc h7 h8 => le_antisymm (w8_le hc h7 h8) (by
      rcases hy with h | h
      · rw [h]; exact (le_max_left _ _).trans (le_max_right _ _)
      · rw [h]; exact (le_max_right _ _).trans (le_max_right _ _))
  simp only [L1, L2, L3, L4, L5, L6, L7, L8] at c1 c2 c3 c4 c5 c6 hC hD ⊢
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_,
    fun a b => ?_, fun a b => ?_⟩
  · exact hC _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact hC _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact hC _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact hC _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact hC _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact hC _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact hD _ (Or.inl rfl) (by linarith) (by linarith) (by linarith)
  · exact hD _ (Or.inr rfl) (by linarith) (by linarith) (by linarith)

lemma w8_node : w8 0 = 0 ∧ w8 (1/8) = 11/56 ∧ w8 (2/8) = 31/84 ∧ w8 (3/8) = 43/84 ∧
    w8 (4/8) = 97/168 ∧ w8 (5/8) = 13/21 ∧ w8 (6/8) = 55/84 ∧ w8 (7/8) = 45/56 ∧ w8 1 = 1 := by
  have p := fun x => w8_piece x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(p 0).1 (by norm_num) (by norm_num)]; norm_num [L1]
  · rw [(p (1/8)).1 (by norm_num) (by norm_num)]; norm_num [L1]
  · rw [(p (2/8)).2.1 (by norm_num) (by norm_num)]; norm_num [L2]
  · rw [(p (3/8)).2.2.1 (by norm_num) (by norm_num)]; norm_num [L3]
  · rw [(p (4/8)).2.2.2.1 (by norm_num) (by norm_num)]; norm_num [L4]
  · rw [(p (5/8)).2.2.2.2.1 (by norm_num) (by norm_num)]; norm_num [L5]
  · rw [(p (6/8)).2.2.2.2.2.1 (by norm_num) (by norm_num)]; norm_num [L6]
  · rw [(p (7/8)).2.2.2.2.2.2.1 (by norm_num) (by norm_num)]; norm_num [L7]
  · rw [(p 1).2.2.2.2.2.2.2 (by norm_num) (by norm_num)]; norm_num [L8]

lemma w8_mono : Monotone w8 := by
  intro a b h
  unfold w8 C D L1 L2 L3 L4 L5 L6 L7 L8
  refine max_le_max (min_le_min (min_le_min (min_le_min (min_le_min (min_le_min ?_ ?_) ?_) ?_) ?_) ?_)
    (max_le_max ?_ ?_) <;> linarith

lemma w8_continuous : Continuous w8 := by
  unfold w8 C D L1 L2 L3 L4 L5 L6 L7 L8
  fun_prop

lemma w8_weight : IsWeight w8 :=
  ⟨w8_mono.monotoneOn _, w8_node.1, w8_node.2.2.2.2.2.2.2.2⟩

lemma line_concave (a b : ℝ) (f : ℝ → ℝ) (hf : ∀ x, f x = a + b * x) :
    ConcaveOn ℝ (Icc 0 1) f :=
  (concaveOn_affine _ (convex_Icc 0 1) a b).congr fun x _ => (hf x).symm

lemma wb8_concave : ConcaveOn ℝ (Icc 0 1) wb8 := by
  have h1 := line_concave 0 (11/7) L1 (fun x => by unfold L1; ring)
  have h2 := line_concave (11/56 - 29/168) (29/21) L2 (fun x => by unfold L2; ring)
  have h3 := line_concave (31/84 - 2/7) (8/7) L3 (fun x => by unfold L3; ring)
  have h4 := line_concave (43/84 - 41/140) (82/105) E (fun x => by unfold E; ring)
  exact ((h1.inf h2).inf h3).inf h4

lemma w8_le_wb8 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : w8 x ≤ wb8 x := by
  obtain ⟨c1, c2, c3, c4, -, -⟩ := C_le x
  obtain ⟨h0, h1⟩ := hx
  apply le_wb8 <;> apply w8_le
  all_goals first
    | assumption
    | (simp only [L1, L2, L3, L4, L7, L8, E] at *; linarith)
    | (rcases le_total x (3/8) with h | h <;> simp only [L1, L2, L3, L4, L7, L8, E] at * <;> linarith)

lemma wb8_le_w8 {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 3/8) : wb8 x ≤ w8 x := by
  obtain ⟨b1, b2, b3, -⟩ := wb8_le x
  refine (le_C b1 b2 b3 ?_ ?_ ?_).trans (le_max_left _ _) <;>
    simp only [L1, L2, L3, L4, L5, L6] at * <;> linarith

lemma wb8_env : IsConcEnv w8 wb8 := by
  refine ⟨wb8_concave, fun s hs => w8_le_wb8 hs, fun h hh hle s hs => ?_⟩
  rcases le_total s (3/8) with h1 | h1
  · exact (wb8_le_w8 hs.1 h1).trans (hle s hs)
  · have hc := concave_chord hh (x := 3/8) (y := 1) (s := s) (by norm_num) (by norm_num) le_rfl h1 hs.2
    have a1 := hle (3/8) ⟨by norm_num, by norm_num⟩
    have a2 := hle 1 ⟨by norm_num, le_rfl⟩
    rw [w8_node.2.2.2.1] at a1
    rw [w8_node.2.2.2.2.2.2.2.2] at a2
    have m1 := mul_le_mul_of_nonneg_left a1 (by linarith [hs.2] : (0:ℝ) ≤ 1 - s)
    have m2 := mul_le_mul_of_nonneg_left a2 (by linarith : (0:ℝ) ≤ s - 3/8)
    have e := (wb8_le s).2.2.2
    simp only [E] at e
    linarith

/-! Bounds used for the objectives. -/

lemma w8_T {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 3/4) : w8 x ≤ 43/84 + 41/63 * (x - 3/8) := by
  obtain ⟨-, -, c3, c4, -, -⟩ := C_le x
  apply w8_le
  · rcases le_total x (3/8) with h | h <;> simp only [L3, L4] at * <;> linarith
  · simp only [L7]; linarith
  · simp only [L8]; linarith

lemma w8_Q {x : ℝ} (hx : 3/4 ≤ x) (hx1 : x ≤ 1) : w8 x ≤ 55/84 + 29/21 * (x - 3/4) := by
  obtain ⟨-, -, -, -, -, c6⟩ := C_le x
  apply w8_le
  · simp only [L6] at *; linarith
  · simp only [L7]; linarith
  · simp only [L8]; linarith

lemma wb8_tan {x : ℝ} : wb8 x ≤ 43/84 + 164/175 * (x - 3/8) := by
  obtain ⟨-, -, b3, b4⟩ := wb8_le x
  rcases le_total x (3/8) with h | h <;> simp only [L3, E] at * <;> linarith

lemma wb8_lin (x : ℝ) : wb8 x ≤ 11/7 * x := (wb8_le x).1

lemma wb8_E (x : ℝ) : wb8 x ≤ 43/84 + 82/105 * (x - 3/8) := (wb8_le x).2.2.2

lemma wb8_zero : wb8 0 = 0 := by
  apply le_antisymm
  · have := wb8_lin 0; linarith
  · apply le_wb8 <;> norm_num [L1, L2, L3, E]

lemma wb8_at {x : ℝ} (h : 3/8 ≤ x) : wb8 x = 43/84 + 82/105 * (x - 3/8) := by
  apply le_antisymm (wb8_E x)
  apply le_wb8 <;> simp only [L1, L2, L3, E] <;> linarith

/-- the `h_3` objective (Lean index 2) is at most `185/336` on `Δ_3` -/
theorem hc_le {p0 p1 p2 : ℝ} (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (hs : p0 + p1 + p2 = 1) :
    1/12 * wb8 p0 + 5/12 * wb8 p1 + 1/2 * w8 p2 ≤ 185/336 := by
  have a0 := wb8_lin p0
  have a1 := wb8_E p1
  have a1' := wb8_lin p1
  rcases le_total p2 (3/4) with h | h
  · have := w8_T h2 h; linarith
  · have := w8_Q h (by linarith); linarith

theorem hc_attained : 1/12 * wb8 0 + 5/12 * wb8 (5/8) + 1/2 * w8 (3/8) = 185/336 := by
  rw [wb8_zero, wb8_at (by norm_num), w8_node.2.2.2.1]; norm_num

/-- `Σ λ_i wb8(p_i) ≤ 2857/5040` on `Δ_3` -/
theorem hbar_le {p0 p1 p2 : ℝ} (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2) (hs : p0 + p1 + p2 = 1) :
    1/12 * wb8 p0 + 5/12 * wb8 p1 + 1/2 * wb8 p2 ≤ 2857/5040 := by
  have a0 := wb8_lin p0
  have a1 := @wb8_tan p1
  have a2 := wb8_E p2
  linarith

theorem hbar_attained : 1/12 * wb8 0 + 5/12 * wb8 (3/8) + 1/2 * wb8 (5/8) = 2857/5040 := by
  rw [wb8_zero, wb8_at (le_refl _), wb8_at (by norm_num)]; norm_num

end CentreEx

#print axioms CentreEx.wb8_env
#print axioms CentreEx.hc_le
#print axioms CentreEx.w8_piece
