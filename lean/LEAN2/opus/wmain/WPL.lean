/-
rdu:wmain: piecewise-quadratic C¹ functions in the truncated-power form.
`gT y = v₀ y + Σ_{i ≤ N} κ_i/2 · (max (y - i h) 0)²` has derivative
`gdT y = v₀ + Σ_{i ≤ N} κ_i · max (y - i h) 0` everywhere, `gdT` is the piecewise-linear
interpolant of the node values `v_0, …, v_N` on `[0, N h]` (constant outside), and on each piece
`gT` is the explicit quadratic `G_j + v_j (y - jh) + σ_j/2 (y - jh)²`.
-/
import Mathlib

open Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain

lemma hasDerivAt_posSq (c y : ℝ) :
    HasDerivAt (fun t => (max (t - c) 0) ^ 2) (2 * max (y - c) 0) y := by
  have h1 : HasDerivWithinAt (fun t => (max (t - c) 0) ^ 2) (2 * max (y - c) 0) (Set.Iic c) y := by
    by_cases hy : y ≤ c
    · have e : (2 * max (y - c) 0) = 0 := by rw [max_eq_right (by linarith)]; ring
      rw [e]
      apply (hasDerivWithinAt_const y (Set.Iic c) (0:ℝ)).congr
      · intro t ht
        have : t - c ≤ 0 := by linarith [Set.mem_Iic.1 ht]
        simp [max_eq_right this]
      · simp [max_eq_right (by linarith : y - c ≤ 0)]
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [closure_Iic]; simpa using hy
  have h2 : HasDerivWithinAt (fun t => (max (t - c) 0) ^ 2) (2 * max (y - c) 0) (Set.Ici c) y := by
    by_cases hy : c ≤ y
    · have e : (2 * max (y - c) 0) = 2 * (y - c) := by rw [max_eq_left (by linarith)]
      rw [e]
      have : HasDerivAt (fun t => (t - c) ^ 2) (2 * (y - c)) y := by
        have h3 : HasDerivAt (fun t => (t - c) * (t - c)) (1 * (y - c) + (y - c) * 1) y :=
          ((hasDerivAt_id y).sub_const c).mul ((hasDerivAt_id y).sub_const c)
        have e : (fun t : ℝ => (t - c) ^ 2) = (fun t => (t - c) * (t - c)) := by funext t; ring
        rw [e]; exact h3.congr_deriv (by ring)
      apply this.hasDerivWithinAt.congr
      · intro t ht
        have : 0 ≤ t - c := by linarith [Set.mem_Ici.1 ht]
        simp [max_eq_left this]
      · simp [max_eq_left (by linarith : 0 ≤ y - c)]
    · apply HasFDerivWithinAt.of_notMem_closure
      rw [closure_Ici]; simpa using hy
  have := h1.union h2
  rw [Set.Iic_union_Ici] at this
  exact hasDerivWithinAt_univ.mp this

section PL
variable (N : ℕ) (h : ℝ) (v : ℕ → ℝ)

/-- slope on piece `j` -/
noncomputable def slp (j : ℕ) : ℝ := (v (j+1) - v j) / h
/-- slope, `0` from `N` on -/
noncomputable def slp' (j : ℕ) : ℝ := if j < N then slp h v j else 0
/-- jump of the slope at node `j` -/
noncomputable def kap (j : ℕ) : ℝ := slp' N h v j - (if j = 0 then 0 else slp' N h v (j-1))
/-- the derivative: piecewise-linear interpolant -/
noncomputable def gdT (y : ℝ) : ℝ := v 0 + ∑ i ∈ Finset.range (N+1), kap N h v i * max (y - i * h) 0
/-- the function: piecewise quadratic -/
noncomputable def gT (y : ℝ) : ℝ :=
  v 0 * y + ∑ i ∈ Finset.range (N+1), kap N h v i / 2 * (max (y - i * h) 0) ^ 2
/-- integral of the interpolant up to node `j` -/
noncomputable def Gs : ℕ → ℝ
  | 0 => 0
  | j+1 => Gs j + h * (v j + v (j+1)) / 2

lemma gT_hasDerivAt (y : ℝ) : HasDerivAt (gT N h v) (gdT N h v y) y := by
  unfold gT gdT
  have hs : HasDerivAt (fun t => ∑ i ∈ Finset.range (N+1), kap N h v i / 2 * (max (t - i * h) 0) ^ 2)
      (∑ i ∈ Finset.range (N+1), kap N h v i / 2 * (2 * max (y - i * h) 0)) y := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_posSq (i * h) y).const_mul _
  have := ((hasDerivAt_id y).const_mul (v 0)).add hs
  refine this.congr_deriv ?_
  rw [mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma gdT_continuous : Continuous (gdT N h v) := by
  unfold gdT
  apply continuous_const.add
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)

lemma gT_contDiff : ContDiff ℝ 1 (gT N h v) := by
  rw [contDiff_one_iff_deriv]
  have hd : ∀ y, deriv (gT N h v) y = gdT N h v y := fun y => (gT_hasDerivAt N h v y).deriv
  refine ⟨fun y => (gT_hasDerivAt N h v y).differentiableAt, ?_⟩
  rw [show deriv (gT N h v) = gdT N h v from funext hd]
  exact gdT_continuous N h v

variable {N h v}

/-- truncation: on piece `j` only the nodes `i ≤ j` contribute -/
lemma sum_trunc (hh : 0 < h) (f : ℕ → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) {j : ℕ} (hj : j < N) {y : ℝ}
    (hy1 : j * h ≤ y) (hy2 : y ≤ (j+1) * h) :
    ∑ i ∈ Finset.range (N+1), f i (max (y - i * h) 0) = ∑ i ∈ Finset.range (j+1), f i (y - i * h) := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ N + 1)]
  have h2 : ∑ i ∈ Finset.Ico (j+1) (N+1), f i (max (y - i * h) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    have : (j + 1 : ℝ) ≤ i := by exact_mod_cast hi'.1
    have : y - i * h ≤ 0 := by nlinarith
    rw [max_eq_right this, hf]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.1 hi
  have : (i : ℝ) ≤ j := by exact_mod_cast (by omega : i ≤ j)
  have : 0 ≤ y - i * h := by nlinarith
  rw [max_eq_left this]

lemma kap_lt (j : ℕ) (hj : j < N) : kap N h v j =
    slp h v j - (if j = 0 then 0 else slp h v (j-1)) := by
  unfold kap slp'
  rw [if_pos hj]
  by_cases h0 : j = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0, if_pos (by omega)]

lemma gdT_poly (hh : 0 < h) : ∀ j, j < N → ∀ y : ℝ,
    v 0 + ∑ i ∈ Finset.range (j+1), kap N h v i * (y - i * h) = v j + slp h v j * (y - j * h) := by
  intro j
  induction j with
  | zero =>
    intro hN y
    simp [kap_lt 0 hN]
  | succ j ih =>
    intro hN y
    rw [Finset.sum_range_succ, ← add_assoc, ih (by omega) y, kap_lt (j+1) hN]
    simp only [Nat.add_sub_cancel, show j + 1 ≠ 0 by omega, if_false]
    have e : slp h v j * h = v (j+1) - v j := by unfold slp; field_simp
    push_cast
    nlinarith [e]

lemma gT_poly (hh : 0 < h) : ∀ j, j < N → ∀ y : ℝ,
    v 0 * y + ∑ i ∈ Finset.range (j+1), kap N h v i / 2 * (y - i * h) ^ 2 =
      Gs h v j + v j * (y - j * h) + slp h v j / 2 * (y - j * h) ^ 2 := by
  intro j
  induction j with
  | zero =>
    intro hN y
    simp [kap_lt 0 hN, Gs]
  | succ j ih =>
    intro hN y
    rw [Finset.sum_range_succ, ← add_assoc, ih (by omega) y, kap_lt (j+1) hN]
    simp only [Nat.add_sub_cancel, show j + 1 ≠ 0 by omega, if_false, Gs]
    have e : slp h v j * h = v (j+1) - v j := by unfold slp; field_simp
    push_cast
    have e2 : slp h v j * h ^ 2 = (v (j+1) - v j) * h := by rw [← e]; ring
    nlinarith [e, e2]

lemma gdT_piece (hh : 0 < h) {j : ℕ} (hj : j < N) {y : ℝ} (hy1 : j * h ≤ y) (hy2 : y ≤ (j+1) * h) :
    gdT N h v y = v j + slp h v j * (y - j * h) := by
  unfold gdT
  rw [sum_trunc hh (fun i t => kap N h v i * t) (fun i => by simp) hj hy1 hy2]
  exact gdT_poly hh j hj y

lemma gT_piece (hh : 0 < h) {j : ℕ} (hj : j < N) {y : ℝ} (hy1 : j * h ≤ y) (hy2 : y ≤ (j+1) * h) :
    gT N h v y = Gs h v j + v j * (y - j * h) + slp h v j / 2 * (y - j * h) ^ 2 := by
  unfold gT
  rw [sum_trunc hh (fun i t => kap N h v i / 2 * t ^ 2) (fun i => by simp) hj hy1 hy2]
  exact gT_poly hh j hj y

/-- every point of `[0, N h]` lies in a piece -/
lemma exists_piece (hh : 0 < h) (hN : 1 ≤ N) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ N * h) :
    ∃ j, j < N ∧ j * h ≤ y ∧ y ≤ (j+1) * h := by
  set k := min (⌊y / h⌋₊) (N-1) with hk
  refine ⟨k, by omega, ?_, ?_⟩
  · have h1 : (k : ℝ) ≤ ⌊y / h⌋₊ := by exact_mod_cast min_le_left _ _
    have h2 : (⌊y / h⌋₊ : ℝ) ≤ y / h := Nat.floor_le (by positivity)
    have := (le_div_iff₀ hh).1 (le_trans h1 h2)
    linarith
  · rcases le_total (⌊y / h⌋₊) (N-1) with h3 | h3
    · rw [hk, min_eq_left h3]
      have := Nat.lt_floor_add_one (y / h)
      have := (div_lt_iff₀ hh).1 this
      push_cast; linarith
    · rw [hk, min_eq_right h3]
      have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
        rw [Nat.cast_sub hN]; push_cast; ring
      rw [this]; exact hy1

/-- Lipschitz bound of the interpolant on `[0, N h]` -/
lemma gdT_lip (hh : 0 < h) (hN : 1 ≤ N) {L : ℝ} (hL : ∀ j < N, |slp h v j| ≤ L) :
    ∀ x ∈ Set.Icc (0:ℝ) (N * h), ∀ y ∈ Set.Icc (0:ℝ) (N * h),
      |gdT N h v x - gdT N h v y| ≤ L * |x - y| := by
  have mono_union : ∀ (f : ℝ → ℝ) (a b c : ℝ), MonotoneOn f (Set.Icc a b) →
      MonotoneOn f (Set.Icc b c) → a ≤ b → b ≤ c → MonotoneOn f (Set.Icc a c) := by
    intro f a b c h1 h2 hab hbc x hx y hy hxy
    by_cases hyb : y ≤ b
    · exact h1 ⟨hx.1, le_trans hxy hyb⟩ ⟨hy.1, hyb⟩ hxy
    · by_cases hxb : b ≤ x
      · exact h2 ⟨hxb, hx.2⟩ ⟨le_trans hxb hxy, hy.2⟩ hxy
      · exact le_trans (h1 ⟨hx.1, le_of_lt (not_le.1 hxb)⟩ ⟨hab, le_rfl⟩ (le_of_lt (not_le.1 hxb)))
          (h2 ⟨le_rfl, hbc⟩ ⟨le_of_lt (not_le.1 hyb), hy.2⟩ (le_of_lt (not_le.1 hyb)))
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → MonotoneOn (fun t => L * t - σ * gdT N h v t)
      (Set.Icc (0:ℝ) (N * h)) := by
    intro σ hσ
    have : ∀ j, j ≤ N → MonotoneOn (fun t => L * t - σ * gdT N h v t) (Set.Icc (0:ℝ) (j * h)) := by
      intro j
      induction j with
      | zero =>
        intro _ x hx y hy _
        simp only [Nat.cast_zero, zero_mul, Set.mem_Icc] at hx hy
        rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1]
      | succ j ih =>
        intro hj
        apply mono_union _ 0 (j * h) ((j+1 : ℕ) * h) (ih (by omega)) _ (by positivity)
          (by push_cast; nlinarith)
        intro x hx y hy hxy
        push_cast at hx hy
        show L * x - σ * gdT N h v x ≤ L * y - σ * gdT N h v y
        rw [gdT_piece hh (by omega) hx.1 hx.2, gdT_piece hh (by omega) hy.1 hy.2]
        have hs := hL j (by omega)
        have : σ * slp h v j ≤ L := by
          rcases hσ with rfl | rfl
          · linarith [le_abs_self (slp h v j)]
          · linarith [neg_abs_le (slp h v j)]
        nlinarith
    exact this N le_rfl
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · have h1 := key 1 (Or.inl rfl) hx hy hxy
    have h2 := key (-1) (Or.inr rfl) hx hy hxy
    simp only at h1 h2
    rw [abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x)]
    rw [abs_le]; constructor <;> linarith
  · have h1 := key 1 (Or.inl rfl) hy hx hxy
    have h2 := key (-1) (Or.inr rfl) hy hx hxy
    simp only at h1 h2
    rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
    rw [abs_le]; constructor <;> linarith

/-- bound of the interpolant by the node values -/
lemma gdT_bound (hh : 0 < h) (hN : 1 ≤ N) {M : ℝ} (hM : ∀ j ≤ N, |v j| ≤ M) :
    ∀ y ∈ Set.Icc (0:ℝ) (N * h), |gdT N h v y| ≤ M := by
  intro y hy
  obtain ⟨j, hj, h1, h2⟩ := exists_piece hh hN hy.1 hy.2
  rw [gdT_piece hh hj h1 h2]
  have hv1 := hM j (by omega)
  have hv2 := hM (j+1) (by omega)
  set t := (y - j * h) / h with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hh.le
  have ht1 : t ≤ 1 := by rw [div_le_one hh]; linarith
  have e : v j + slp h v j * (y - j * h) = (1 - t) * v j + t * v (j+1) := by
    unfold slp; rw [ht]; field_simp; ring
  rw [e, abs_le]
  rw [abs_le] at hv1 hv2
  constructor <;> nlinarith

end PL

end WMain
