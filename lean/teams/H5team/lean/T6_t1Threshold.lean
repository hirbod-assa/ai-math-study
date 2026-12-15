/-
J05-H1, role L1 (Lean checker): the t₁ (Cauchy) threshold in the corollary of P2 Theorem 2
(H5team/P2/P2-note.tex), 5 Dec 2026.

H(s) = 1/2 + arctan(s)/π is the Cauchy cdf, k(s) = 1/(1 − H(s)) = π/(π/2 − arctan s)
(= π/arctan(1/s) for s > 0).  s₀ = 1821/1000.

Lean-checked here:
* `k_eq_cdf`       : k(s) = 1/(1 − H(s)) for every real s;  `one_lt_k` : k > 1 on ℝ;
* `hasDerivAt_k`   : k'(s) = π/((1+s²)(π/2 − arctan s)²);
* `k_convex`       : k is convex on [0,∞) (second derivative 2π(1 − s g)/((1+s²)² g³) ≥ 0 with
                     g = π/2 − arctan s, using arctan(1/s) ≤ 1/s);
* `k_strictMono`   : k strictly increasing;
* `arctan_bounds`  : 0.5021894776587 < arctan(1000/1821) < 0.5021894786329, from the
                     Mathlib power series `Real.hasSum_arctan` and the alternating-series
                     bounds (14 and 15 terms), exact rational arithmetic by `norm_num`;
* `k_s0_bounds`    : 6.2557914 < k(s₀) < 6.2557915 (π bounds `Real.pi_gt_d20`, `pi_lt_d20`);
* `intercept_s0`   : I(s₀) = k(s₀) − s₀k'(s₀) < 0.99999;
* `intercept_antitone` : I is nonincreasing on (0,∞) (from convexity);
* `intercept_le`   : I(s) < 1 for every s ≥ s₀, with I written with the right derivative
                     `derivWithin k (Set.Ioi s) s` exactly as in P2 Theorem 2;
* `t1_det_step`    : for every s with k(s) ≥ k(s₀) (in particular every level t = k(s) ≥ 6.2557915),
                     weights θ ≥ 0, Σθ = 1, and y ∈ ℝⁿ:  Σθᵢ max(yᵢ,0) > s ⇒ Σθᵢ k(yᵢ) > k(s).
By hand (not Lean-checked): the frailty representation of the t₁ copula (X = −Z, W = |G|),
the concave-F_W step with independence, and existence of s = k⁻¹(t).
-/
import Mathlib

open Real Set Finset Filter Topology

noncomputable section

namespace J05t1

/-- g(s) = π/2 − arctan s = π(1 − H(s)). -/
def g (s : ℝ) : ℝ := π / 2 - arctan s
/-- k(s) = 1/(1 − H(s)). -/
def k (s : ℝ) : ℝ := π / g s
/-- The derivative of k. -/
def k' (s : ℝ) : ℝ := π / ((1 + s ^ 2) * g s ^ 2)
/-- The second derivative of k. -/
def k'' (s : ℝ) : ℝ := 2 * π * (1 - s * g s) / ((1 + s ^ 2) ^ 2 * g s ^ 3)

lemma g_pos (s : ℝ) : 0 < g s := by unfold g; linarith [arctan_lt_pi_div_two s]
lemma g_lt_pi (s : ℝ) : g s < π := by unfold g; linarith [neg_pi_div_two_lt_arctan s]

theorem k_eq_cdf (s : ℝ) : k s = 1 / (1 - (1/2 + arctan s / π)) := by
  unfold k g
  have hπ : π ≠ 0 := pi_ne_zero
  rw [show (1:ℝ) - (1/2 + arctan s / π) = (π/2 - arctan s) / π by field_simp; ring]
  rw [one_div_div]

theorem one_lt_k (s : ℝ) : 1 < k s := by
  unfold k; rw [lt_div_iff₀ (g_pos s)]; linarith [g_lt_pi s]

lemma g_eq_arctan_inv {s : ℝ} (hs : 0 < s) : g s = arctan (1 / s) := by
  rw [one_div, arctan_inv_of_pos hs]; rfl

lemma hasDerivAt_g (s : ℝ) : HasDerivAt g (-(1 / (1 + s ^ 2))) s := by
  show HasDerivAt (fun x => π / 2 - arctan x) _ s
  exact ((hasDerivAt_const s (π / 2)).sub (hasDerivAt_arctan s)).congr_deriv (by ring)

theorem hasDerivAt_k (s : ℝ) : HasDerivAt k (k' s) s := by
  have h := (hasDerivAt_const s π).div (hasDerivAt_g s) (g_pos s).ne'
  have h1 : (1 + s ^ 2) ≠ 0 := by positivity
  have h2 := (g_pos s).ne'
  refine h.congr_deriv ?_
  unfold k'
  field_simp
  ring

lemma hasDerivAt_k' (s : ℝ) : HasDerivAt k' (k'' s) s := by
  have a : HasDerivAt (fun x : ℝ => 1 + x * x) (1 * s + s * 1) s :=
    ((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_add 1
  have b := (hasDerivAt_g s).mul (hasDerivAt_g s)
  have hfun : (fun x => (1 + x ^ 2) * g x ^ 2) = (fun x => (1 + x * x) * (g x * g x)) := by
    funext x; ring
  have hd : HasDerivAt (fun x => (1 + x ^ 2) * g x ^ 2)
      (2 * s * g s ^ 2 + (1 + s ^ 2) * (2 * g s * (-(1 / (1 + s ^ 2))))) s := by
    rw [hfun]
    exact (a.mul b).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hne : (1 + s ^ 2) * g s ^ 2 ≠ 0 := by have := g_pos s; positivity
  have h := (hasDerivAt_const s π).div hd hne
  have h1 : (1 + s ^ 2) ≠ 0 := by positivity
  have h2 := (g_pos s).ne'
  refine h.congr_deriv ?_
  unfold k''
  field_simp
  ring

lemma k''_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ k'' s := by
  unfold k''
  have hg := g_pos s
  have h1 : s * g s ≤ 1 := by
    rw [g_eq_arctan_inv hs]
    have := arctan_le_self (show 0 ≤ 1 / s by positivity)
    calc s * arctan (1 / s) ≤ s * (1 / s) := mul_le_mul_of_nonneg_left this hs.le
      _ = 1 := by field_simp
  apply div_nonneg
  · have := pi_pos; nlinarith
  · positivity

theorem k_convex : ConvexOn ℝ (Ici 0) k := by
  have hint : interior (Ici (0:ℝ)) = Set.Ioi 0 := interior_Ici
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) (f' := k') (f'' := k'') ?_ ?_ ?_ ?_
  · exact fun x _ => (hasDerivAt_k x).continuousAt.continuousWithinAt
  · exact fun x _ => (hasDerivAt_k x).hasDerivWithinAt
  · exact fun x _ => (hasDerivAt_k' x).hasDerivWithinAt
  · intro x hx; rw [hint] at hx; exact k''_nonneg hx

theorem k_strictMono : StrictMono k := by
  intro a b hab
  unfold k
  have hga : g b < g a := by unfold g; linarith [arctan_strictMono hab]
  exact div_lt_div_of_pos_left pi_pos (g_pos b) hga

/-! ### Rational bounds for arctan(1000/1821) -/

lemma arctan_series_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ i ∈ range (2 * m), (-1) ^ i * (x ^ (2 * i + 1) / (2 * i + 1)) ≤ arctan x ∧
    arctan x ≤ ∑ i ∈ range (2 * m + 1), (-1) ^ i * (x ^ (2 * i + 1) / (2 * i + 1)) := by
  have hs := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
  have ht : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * (x ^ (2 * i + 1) / (2 * i + 1))) atTop
      (𝓝 (arctan x)) := by
    have := hs.tendsto_sum_nat
    refine this.congr fun n => sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hanti : Antitone (fun i : ℕ => x ^ (2 * i + 1) / (2 * i + 1)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hp : x ^ (2 * (n + 1) + 1) ≤ x ^ (2 * n + 1) :=
      pow_le_pow_of_le_one hx0 hx1.le (by omega)
    push_cast
    apply div_le_div₀ (pow_nonneg hx0 _) hp (by positivity) (by linarith)
  exact ⟨Antitone.alternating_series_le_tendsto ht hanti m,
    Antitone.tendsto_le_alternating_series ht hanti m⟩

theorem arctan_bounds :
    (5021894776587 / 10000000000000 : ℝ) < arctan (1000 / 1821) ∧
    arctan (1000 / 1821) < 5021894786329 / 10000000000000 := by
  obtain ⟨hlo, hhi⟩ := arctan_series_bounds (1000 / 1821) (by norm_num) (by norm_num) 7
  simp only [show 2 * 7 = 14 from rfl, show 2 * 7 + 1 = 15 from rfl, sum_range_succ,
    sum_range_zero] at hlo hhi
  norm_num at hlo hhi
  constructor <;> linarith

def s₀ : ℝ := 1821 / 1000

lemma g_s0 : g s₀ = arctan (1000 / 1821) := by
  rw [g_eq_arctan_inv (by norm_num [s₀])]; norm_num [s₀]

theorem k_s0_bounds : (6.2557914 : ℝ) < k s₀ ∧ k s₀ < 6.2557915 := by
  obtain ⟨hlo, hhi⟩ := arctan_bounds
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  unfold k; rw [g_s0]
  set A := arctan (1000 / 1821)
  have hA : 0 < A := by linarith
  constructor
  · rw [lt_div_iff₀ hA]; nlinarith
  · rw [div_lt_iff₀ hA]; nlinarith

theorem intercept_s0 : k s₀ - s₀ * k' s₀ < 99999 / 100000 := by
  obtain ⟨hlo, hhi⟩ := arctan_bounds
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  unfold k k'; rw [g_s0]
  set A := arctan (1000 / 1821)
  have hA : 0 < A := by linarith
  have hL : (1 + s₀ ^ 2) = 4316041 / 1000000 := by norm_num [s₀]
  rw [hL]
  have e : π / A - s₀ * (π / (4316041 / 1000000 * A ^ 2))
      = π * (A * (4316041 / 1000000) - 1821 / 1000) / ((4316041 / 1000000) * A ^ 2) := by
    unfold s₀; field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  have hpos : 0 ≤ A * (4316041 / 1000000) - 1821 / 1000 := by nlinarith
  have hq : 0 ≤ (5021894786329 / 10000000000000 - A) *
      (3.14159265358979323847 - 99999 / 100000 * (A + 5021894786329 / 10000000000000)) := by
    apply mul_nonneg <;> nlinarith
  have hπ : π * (A * (4316041 / 1000000) - 1821 / 1000)
      ≤ 3.14159265358979323847 * (A * (4316041 / 1000000) - 1821 / 1000) :=
    mul_le_mul_of_nonneg_right p2.le hpos
  nlinarith

/-! ### Monotonicity of the intercept and the deterministic step -/

theorem derivWithin_k (s : ℝ) : derivWithin k (Set.Ioi s) s = k' s :=
  (hasDerivAt_k s).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi s)

/-- Tangent lines of a convex differentiable function on [0,∞) lie below it. -/
lemma tangent_le (s x : ℝ) (hs : 0 < s) (hx : 0 ≤ x) : k s + k' s * (x - s) ≤ k x := by
  have hsi : s ∈ interior (Ici (0:ℝ)) := by rw [interior_Ici]; exact hs
  rcases lt_trichotomy x s with h | h | h
  · have h1 := (hasDerivAt_k s)
    have h3 : slope k x s ≤ k' s :=
      k_convex.slope_le_of_hasDerivAt (show x ∈ Ici (0:ℝ) from hx)
        (interior_subset hsi) h h1
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h3
    nlinarith
  · subst h; simp
  · have h1 := k_convex.le_slope_of_hasDerivAt (interior_subset hsi)
      (show x ∈ Ici (0:ℝ) from hx) h (hasDerivAt_k s)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    nlinarith

theorem intercept_antitone (s₁ s₂ : ℝ) (h1 : 0 < s₁) (h12 : s₁ ≤ s₂) :
    k s₂ - s₂ * k' s₂ ≤ k s₁ - s₁ * k' s₁ := by
  have h2 : 0 < s₂ := lt_of_lt_of_le h1 h12
  have a := tangent_le s₁ s₂ h1 h2.le
  have b := tangent_le s₂ s₁ h2 h1.le
  have hm : (k' s₁ - k' s₂) * (s₂ - s₁) ≤ 0 := by nlinarith
  rcases eq_or_lt_of_le h12 with h | h
  · subst h; rfl
  · have : k' s₁ ≤ k' s₂ := by
      by_contra hc; push Not at hc
      have : 0 < (k' s₁ - k' s₂) * (s₂ - s₁) := mul_pos (by linarith) (by linarith)
      linarith
    nlinarith

theorem intercept_le (s : ℝ) (hs : s₀ ≤ s) : k s - s * derivWithin k (Set.Ioi s) s < 1 := by
  rw [derivWithin_k]
  have := intercept_antitone s₀ s (by norm_num [s₀]) hs
  have := intercept_s0
  linarith

/-- Deterministic step (supporting-line form), copied from T6_FrailtyDeterministic.lean so that
this file is self-contained. -/
theorem det_step_line {ι : Type*} (S : Finset ι) (θ y : ι → ℝ) (k : ℝ → ℝ) (s m : ℝ)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1)
    (hs : 0 < s)
    (hk1 : ∀ x, x ≤ 0 → 1 ≤ k x)
    (hsupp : ∀ x, 0 ≤ x → k s + m * (x - s) ≤ k x)
    (hint : k s - s * m ≤ 1) (hks : 1 < k s)
    (hy : s < ∑ i ∈ S, θ i * max (y i) 0) :
    k s < ∑ i ∈ S, θ i * k (y i) := by
  have hm : 0 < m := by
    by_contra h
    have h' : m ≤ 0 := le_of_not_gt h
    nlinarith
  have hterm : ∀ i ∈ S, θ i * ((k s - s * m) + m * max (y i) 0) ≤ θ i * k (y i) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hθ i hi)
    rcases le_or_gt (y i) 0 with h | h
    · rw [max_eq_right h]; have := hk1 _ h; linarith
    · rw [max_eq_left h.le]; have := hsupp _ h.le; linarith
  have hsum2 : ∑ i ∈ S, θ i * ((k s - s * m) + m * max (y i) 0)
      = (k s - s * m) + m * ∑ i ∈ S, θ i * max (y i) 0 := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => by ring
  have := sum_le_sum hterm
  rw [hsum2] at this
  nlinarith

/-- t₁ copula, deterministic step at every level t = k(s) ≥ k(s₀). -/
theorem t1_det_step {ι : Type*} (S : Finset ι) (θ y : ι → ℝ) (s : ℝ)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1)
    (hlev : k s₀ ≤ k s)
    (hy : s < ∑ i ∈ S, θ i * max (y i) 0) :
    k s < ∑ i ∈ S, θ i * k (y i) := by
  have hs0 : s₀ ≤ s := k_strictMono.le_iff_le.mp hlev
  have hs : 0 < s := lt_of_lt_of_le (by norm_num [s₀]) hs0
  have hint := intercept_le s hs0
  rw [derivWithin_k] at hint
  exact det_step_line S θ y k s (k' s) hθ hsum hs (fun x _ => (one_lt_k x).le)
    (fun x hx => tangent_le s x hs hx) hint.le (one_lt_k s) hy

/-- Corollary form: every level t ≥ 6.2557915 that is a value k(s) is covered. -/
theorem t1_det_step_level {ι : Type*} (S : Finset ι) (θ y : ι → ℝ) (s : ℝ)
    (hθ : ∀ i ∈ S, 0 ≤ θ i) (hsum : ∑ i ∈ S, θ i = 1)
    (hlev : (6.2557915 : ℝ) ≤ k s)
    (hy : s < ∑ i ∈ S, θ i * max (y i) 0) :
    k s < ∑ i ∈ S, θ i * k (y i) :=
  t1_det_step S θ y s hθ hsum (le_trans k_s0_bounds.2.le hlev) hy

end J05t1

#print axioms J05t1.k_eq_cdf
#print axioms J05t1.one_lt_k
#print axioms J05t1.hasDerivAt_k
#print axioms J05t1.k_convex
#print axioms J05t1.k_strictMono
#print axioms J05t1.arctan_bounds
#print axioms J05t1.k_s0_bounds
#print axioms J05t1.intercept_s0
#print axioms J05t1.intercept_antitone
#print axioms J05t1.intercept_le
#print axioms J05t1.t1_det_step
#print axioms J05t1.t1_det_step_level
