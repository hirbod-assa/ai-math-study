import Mathlib

/-!
# L1, target A: real-variable core of the regularisation lemma
(refD Lemma L3 / P3 Lemma 3.1 (ii), "quadratic terms" and "mean" parts).

Notation (as in the papers): `M` = top atom of G, `a` = lowest atom of F and G,
`D = M - a`, `g` = mass of G at `M`, `eps` = mass moved, `delta` = cash shift,
`s = M - t`.  `pp x = max x 0` is the positive part.
-/

namespace L1A

/-- positive part -/
noncomputable def pp (x : ℝ) : ℝ := max x 0

/-- A1 (case a ≤ t ≤ M, written with s = M - t ∈ [0, D]). -/
theorem reg_core_below (g eps delta D s : ℝ) (hδ : 0 < delta) (hs0 : 0 ≤ s) (hsD : s ≤ D)
    (hg : 0 ≤ g) (hcond : 2 * eps * (D + delta) ≤ g * delta) :
    g * ((s + delta) ^ 2 - s ^ 2) ≥ 2 * eps * (s + delta) ^ 2 := by
  have hDd : 0 < D + delta := by linarith
  have key : (s + delta) ^ 2 ≤ (2 * s + delta) * (D + delta) := by nlinarith
  have hA : 2 * eps * (D + delta) * (s + delta) ^ 2 ≤ g * delta * (s + delta) ^ 2 :=
    mul_le_mul_of_nonneg_right hcond (sq_nonneg _)
  have hB : g * delta * (s + delta) ^ 2 ≤ g * delta * ((2 * s + delta) * (D + delta)) :=
    mul_le_mul_of_nonneg_left key (by positivity)
  have h1 : 2 * eps * (s + delta) ^ 2 * (D + delta)
      ≤ g * ((s + delta) ^ 2 - s ^ 2) * (D + delta) := by
    have e : g * ((s + delta) ^ 2 - s ^ 2) * (D + delta)
        = g * delta * ((2 * s + delta) * (D + delta)) := by ring
    rw [e]; nlinarith
  exact le_of_mul_le_mul_right h1 hDd

/-- A2 (case M ≤ t < M + delta): (g - 2 eps) h ≥ 0 for h ≥ 0 when 2 eps ≤ g. -/
theorem reg_core_top (g eps h : ℝ) (hh : 0 ≤ h) (hge : 2 * eps ≤ g) :
    (g - 2 * eps) * h ≥ 0 :=
  mul_nonneg (by linarith) hh

/-- The hypothesis `2 eps (D+delta) ≤ g delta` with `D ≥ 0` gives `2 eps ≤ g`. -/
theorem two_eps_le_g (g eps delta D : ℝ) (hδ : 0 < delta) (hD : 0 ≤ D)
    (hg : 0 ≤ g) (hcond : 2 * eps * (D + delta) ≤ g * delta) : 2 * eps ≤ g := by
  by_contra hc
  rw [not_le] at hc
  have : g * delta < 2 * eps * delta := mul_lt_mul_of_pos_right hc hδ
  nlinarith

/-- A3 (mean gap): delta - 2 eps (D + delta) ≥ delta (1 - g) ≥ 0. -/
theorem mean_gap (g eps delta D : ℝ) (hδ : 0 < delta) (hg1 : g ≤ 1)
    (hcond : 2 * eps * (D + delta) ≤ g * delta) :
    delta - 2 * eps * (D + delta) ≥ delta * (1 - g) ∧ delta * (1 - g) ≥ 0 := by
  constructor
  · nlinarith
  · exact mul_nonneg hδ.le (by linarith)

/-- A1+A2 assembled, in the variable t, for every t ≥ a:
`g [ (M+δ-t)_+^2 - (M-t)_+^2 ] ≥ 2 eps (M+δ-t)_+^2`
(this is display (eq:need) of P3 after keeping only the atom M). -/
theorem reg_core_all_t (g eps delta M a t : ℝ) (hδ : 0 < delta) (haM : a ≤ M) (hat : a ≤ t)
    (hg : 0 ≤ g) (hcond : 2 * eps * ((M - a) + delta) ≤ g * delta) :
    g * (pp (M + delta - t) ^ 2 - pp (M - t) ^ 2) ≥ 2 * eps * pp (M + delta - t) ^ 2 := by
  have h2 : 2 * eps ≤ g := two_eps_le_g g eps delta (M - a) hδ (by linarith) hg hcond
  unfold pp
  rcases le_or_gt t M with htM | htM
  · -- a ≤ t ≤ M : s = M - t
    rw [max_eq_left (by linarith : (0:ℝ) ≤ M + delta - t), max_eq_left (by linarith : (0:ℝ) ≤ M - t)]
    have := reg_core_below g eps delta (M - a) (M - t) hδ (by linarith) (by linarith) hg hcond
    have e : M + delta - t = (M - t) + delta := by ring
    rw [e]; exact this
  · rw [max_eq_right (by linarith : M - t ≤ 0)]
    rcases le_or_gt t (M + delta) with ht2 | ht2
    · rw [max_eq_left (by linarith : (0:ℝ) ≤ M + delta - t)]
      have := reg_core_top g eps ((M + delta - t) ^ 2) (sq_nonneg _) h2
      nlinarith
    · rw [max_eq_right (by linarith : M + delta - t ≤ 0)]
      simp

/-- Raising a point by delta ≥ 0 can only increase (x - t)_+^2. -/
theorem pp_sq_mono (x delta t : ℝ) (hδ : 0 ≤ delta) :
    pp (x - t) ^ 2 ≤ pp (x + delta - t) ^ 2 := by
  unfold pp
  have h1 : max (x - t) 0 ≤ max (x + delta - t) 0 := max_le_max (by linarith) le_rfl
  have h0 : 0 ≤ max (x - t) 0 := le_max_right _ _
  nlinarith

/-- A4 (finite-law form of "keep only the atom M"): for a finite law with atoms `y i`,
weights `p i ≥ 0`, and a distinguished atom `k ∈ s` with `y k = M`, `p k = g`,
`Σ p_i [(y_i+δ-t)_+^2 - (y_i-t)_+^2] ≥ g [(M+δ-t)_+^2 - (M-t)_+^2]`. -/
theorem shift_gain_ge_top {ι : Type*} (s : Finset ι) (p y : ι → ℝ) (k : ι) (hk : k ∈ s)
    (hp : ∀ i ∈ s, 0 ≤ p i) (delta t : ℝ) (hδ : 0 ≤ delta) :
    ∑ i ∈ s, p i * (pp (y i + delta - t) ^ 2 - pp (y i - t) ^ 2)
      ≥ p k * (pp (y k + delta - t) ^ 2 - pp (y k - t) ^ 2) := by
  have hnn : ∀ i ∈ s, 0 ≤ p i * (pp (y i + delta - t) ^ 2 - pp (y i - t) ^ 2) := by
    intro i hi
    exact mul_nonneg (hp i hi) (by linarith [pp_sq_mono (y i) delta t hδ])
  exact Finset.single_le_sum hnn hk

/-- A5 (case t < a, affine argument, finite laws): two finite laws with equal total mass,
all atoms ≥ a, mean gap ≥ 0 and nonneg gap at t = a: then the gap is ≥ 0 at every t ≤ a. -/
theorem below_a {ι κ : Type*} (s : Finset ι) (r : Finset κ) (p x : ι → ℝ) (q y : κ → ℝ)
    (a t : ℝ) (hta : t ≤ a) (hx : ∀ i ∈ s, a ≤ x i) (hy : ∀ j ∈ r, a ≤ y j)
    (hmass : ∑ i ∈ s, p i = ∑ j ∈ r, q j)
    (hmean : ∑ i ∈ s, p i * x i ≤ ∑ j ∈ r, q j * y j)
    (hata : ∑ i ∈ s, p i * pp (x i - a) ^ 2 ≤ ∑ j ∈ r, q j * pp (y j - a) ^ 2) :
    ∑ i ∈ s, p i * pp (x i - t) ^ 2 ≤ ∑ j ∈ r, q j * pp (y j - t) ^ 2 := by
  have ex : ∀ c, c ≤ a → ∑ i ∈ s, p i * pp (x i - c) ^ 2
      = ∑ i ∈ s, p i * x i ^ 2 - 2 * c * ∑ i ∈ s, p i * x i + c ^ 2 * ∑ i ∈ s, p i := by
    intro c hc
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold pp
    rw [max_eq_left (by linarith [hx i hi])]
    ring
  have ey : ∀ c, c ≤ a → ∑ j ∈ r, q j * pp (y j - c) ^ 2
      = ∑ j ∈ r, q j * y j ^ 2 - 2 * c * ∑ j ∈ r, q j * y j + c ^ 2 * ∑ j ∈ r, q j := by
    intro c hc
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold pp
    rw [max_eq_left (by linarith [hy j hj])]
    ring
  rw [ex t hta, ey t hta]
  rw [ex a le_rfl, ey a le_rfl] at hata
  rw [hmass] at hata ⊢
  nlinarith

end L1A

#print axioms L1A.reg_core_below
#print axioms L1A.reg_core_top
#print axioms L1A.two_eps_le_g
#print axioms L1A.mean_gap
#print axioms L1A.reg_core_all_t
#print axioms L1A.pp_sq_mono
#print axioms L1A.shift_gain_ge_top
#print axioms L1A.below_a
