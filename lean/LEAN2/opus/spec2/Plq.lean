/-
# rm:spec:thm -- generic piecewise-linear quantile builder.

`plQ x y n` is the piecewise-linear function with FIXED breakpoints
`x 0 < x 1 < ... < x n` (a strictly increasing `ℕ → ℝ`) and VARIABLE node values
`y 0, ..., y n`, written in the hinge ("ramp") basis, so that it is manifestly
jointly continuous in `(y, u)`:

  plQ x y n u = y 0 + ∑_{i<n} slope_i * ramp (x i) (x (i+1)) u.
-/

import Mathlib

open Set Finset

namespace RMC

noncomputable def ramp (a b u : ℝ) : ℝ := max 0 (min (u - a) (b - a))

lemma ramp_monotone (a b : ℝ) : Monotone (ramp a b) := by
  intro u v huv
  exact max_le_max (le_refl 0) (min_le_min (by linarith) (le_refl _))

lemma ramp_continuous (a b : ℝ) : Continuous (ramp a b) := by
  show Continuous (fun u : ℝ => max 0 (min (u - a) (b - a)))
  exact continuous_const.max ((continuous_id.sub continuous_const).min continuous_const)

lemma ramp_eq_zero_of_le (a b u : ℝ) (hu : u ≤ a) : ramp a b u = 0 := by
  have h2 : min (u - a) (b - a) ≤ 0 := le_trans (min_le_left _ _) (by linarith)
  show max 0 (min (u - a) (b - a)) = 0
  exact max_eq_left h2

lemma ramp_eq_sub_of_mem (a b u : ℝ) (ha : a ≤ u) (hb : u ≤ b) : ramp a b u = u - a := by
  have h1 : (0:ℝ) ≤ u - a := by linarith
  have h2 : u - a ≤ b - a := by linarith
  show max 0 (min (u - a) (b - a)) = u - a
  rw [min_eq_left h2, max_eq_right h1]

lemma ramp_eq_sub_of_ge (a b u : ℝ) (hab : a ≤ b) (hu : b ≤ u) : ramp a b u = b - a := by
  have h1 : b - a ≤ u - a := by linarith
  have h2 : (0:ℝ) ≤ b - a := by linarith
  show max 0 (min (u - a) (b - a)) = b - a
  rw [min_eq_right h1, max_eq_right h2]

/-- Slope of the `i`-th segment. -/
noncomputable def sl (x y : ℕ → ℝ) (i : ℕ) : ℝ := (y (i+1) - y i) / (x (i+1) - x i)

noncomputable def plQ (x y : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  y 0 + ∑ i ∈ Finset.range n, sl x y i * ramp (x i) (x (i+1)) u

lemma plQ_zero (x y : ℕ → ℝ) (u : ℝ) : plQ x y 0 u = y 0 := by simp [plQ]

lemma plQ_succ (x y : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    plQ x y (n+1) u = plQ x y n u + sl x y n * ramp (x n) (x (n+1)) u := by
  unfold plQ
  rw [Finset.sum_range_succ]
  ring

lemma sl_mul (x y : ℕ → ℝ) (hx : StrictMono x) (i : ℕ) :
    sl x y i * (x (i+1) - x i) = y (i+1) - y i := by
  have hne : x (i+1) - x i ≠ 0 := sub_ne_zero.mpr (hx (Nat.lt_succ_self i)).ne'
  unfold sl
  field_simp

lemma plQ_saturate (x y : ℕ → ℝ) (hx : StrictMono x) (n : ℕ) :
    ∀ u, x n ≤ u → plQ x y n u = y n := by
  induction n with
  | zero => intro u _; simp [plQ]
  | succ n ih =>
    intro u hu
    have hxn : x n ≤ x (n+1) := (hx (Nat.lt_succ_self n)).le
    rw [plQ_succ, ih u (le_trans hxn hu), ramp_eq_sub_of_ge (x n) (x (n+1)) u hxn hu]
    have := sl_mul x y hx n
    linarith

lemma plQ_node (x y : ℕ → ℝ) (hx : StrictMono x) (n : ℕ) :
    ∀ i ≤ n, plQ x y n (x i) = y i := by
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [plQ]
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i (n+1) with hlt | hge
    · have hin : i ≤ n := by omega
      rw [plQ_succ, ih i hin, ramp_eq_zero_of_le _ _ _ (hx.monotone hin)]
      ring
    · have hi' : i = n + 1 := by omega
      subst hi'
      have hxn : x n ≤ x (n+1) := (hx (Nat.lt_succ_self n)).le
      rw [plQ_succ, plQ_saturate x y hx n (x (n+1)) hxn,
        ramp_eq_sub_of_mem (x n) (x (n+1)) (x (n+1)) hxn le_rfl]
      have := sl_mul x y hx n
      linarith

lemma strictMonoOn_glue {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn f (Icc a b)) (h2 : StrictMonoOn f (Icc b c)) :
    StrictMonoOn f (Icc a c) := by
  intro u hu v hv huv
  rcases le_or_gt v b with hvb | hvb
  · exact h1 ⟨hu.1, le_trans huv.le hvb⟩ ⟨hv.1, hvb⟩ huv
  · rcases le_or_gt b u with hbu | hbu
    · exact h2 ⟨hbu, hu.2⟩ ⟨hvb.le, hv.2⟩ huv
    · calc f u < f b := h1 ⟨hu.1, hbu.le⟩ ⟨hab, le_refl b⟩ hbu
        _ < f v := h2 ⟨le_refl b, hbc⟩ ⟨hvb.le, hv.2⟩ hvb

lemma plQ_strictMono (x y : ℕ → ℝ) (hx : StrictMono x) (n : ℕ) (hy : ∀ i < n, 0 < sl x y i) :
    StrictMonoOn (plQ x y n) (Icc (x 0) (x n)) := by
  induction n with
  | zero =>
    intro u hu v hv huv
    simp only [Set.Icc_self, Set.mem_singleton_iff] at hu hv
    subst hu; subst hv
    exact absurd huv (lt_irrefl _)
  | succ n ih =>
    have hxn : x n ≤ x (n+1) := (hx (Nat.lt_succ_self n)).le
    have hseg : StrictMonoOn (plQ x y (n+1)) (Icc (x n) (x (n+1))) := by
      intro u hu v hv huv
      rw [plQ_succ, plQ_succ, plQ_saturate x y hx n u hu.1, plQ_saturate x y hx n v hv.1,
        ramp_eq_sub_of_mem _ _ u hu.1 hu.2, ramp_eq_sub_of_mem _ _ v hv.1 hv.2]
      have := mul_pos (hy n (Nat.lt_succ_self n)) (sub_pos.mpr huv)
      nlinarith [this]
    have hlo : StrictMonoOn (plQ x y (n+1)) (Icc (x 0) (x n)) := by
      intro u hu v hv huv
      rw [plQ_succ, plQ_succ, ramp_eq_zero_of_le _ _ _ hu.2, ramp_eq_zero_of_le _ _ _ hv.2,
        mul_zero, add_zero, add_zero]
      exact ih (fun i hi => hy i (by omega)) hu hv huv
    exact strictMonoOn_glue (hx.monotone (Nat.zero_le n)) hxn hlo hseg

lemma ramp_nonneg (a b u : ℝ) : 0 ≤ ramp a b u := le_max_left _ _

lemma plQ_congr (x y y' : ℕ → ℝ) (n : ℕ) (h : ∀ i ≤ n, y i = y' i) (u : ℝ) :
    plQ x y n u = plQ x y' n u := by
  unfold plQ sl
  rw [h 0 (Nat.zero_le _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  rw [h i hi'.le, h (i+1) hi']

lemma plQ_continuous (x : ℕ → ℝ) (n : ℕ) :
    Continuous (fun p : (ℕ → ℝ) × ℝ => plQ x p.1 n p.2) := by
  show Continuous (fun p : (ℕ → ℝ) × ℝ =>
    p.1 0 + ∑ i ∈ Finset.range n, ((p.1 (i+1) - p.1 i) / (x (i+1) - x i)) *
      ramp (x i) (x (i+1)) p.2)
  refine Continuous.add ((continuous_apply 0).comp continuous_fst) ?_
  refine continuous_finsetSum _ (fun i _ => ?_)
  refine Continuous.mul ?_ ((ramp_continuous _ _).comp continuous_snd)
  exact (((continuous_apply (i+1)).comp continuous_fst).sub
    ((continuous_apply i).comp continuous_fst)).div_const _

end RMC

#print axioms RMC.plQ_node
#print axioms RMC.plQ_strictMono
#print axioms RMC.plQ_continuous
