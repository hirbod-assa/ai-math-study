import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set

noncomputable def wTK (p : ℝ) : ℝ :=
  p ^ (71/100 : ℝ) / (p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ)) ^ (100/71 : ℝ)

noncomputable def G (p : ℝ) : ℝ :=
  71/100 * Real.log p - 100/71 * Real.log (p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ))

lemma S_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ) := by
  have := Real.rpow_pos_of_pos hp0 (71/100 : ℝ)
  have := Real.rpow_nonneg (show (0:ℝ) ≤ 1 - p by linarith) (71/100 : ℝ)
  linarith

lemma wTK_eq_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : wTK p = Real.exp (G p) := by
  unfold wTK G
  rw [Real.rpow_def_of_pos (S_pos hp0 hp1) (100/71 : ℝ)]
  rw [Real.rpow_def_of_pos hp0 (71/100 : ℝ), ← Real.exp_sub]
  congr 1; ring

lemma key_ineq {p q A B : ℝ} (hp : 0 < p) (hq : 0 < q) (hA0 : 0 < A) (hA1 : A ≤ 1) (hB : q ≤ B)
    (hpq : p + q = 1) : (A / p - B / q) / (A + B) < (71/100) / p := by
  have hAB : 0 < A + B := by linarith
  rw [div_lt_div_iff₀ hAB hp]
  have h1 : p ≤ B * p / q := by rw [le_div_iff₀ hq]; nlinarith
  have e : (A / p - B / q) * p = A - B * p / q := by field_simp
  rw [e]
  nlinarith

lemma G_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt G (71/100 * p⁻¹ - 100/71 * ((71/100 * p ^ ((71/100 : ℝ) - 1) +
      -1 * (71/100) * (1 - p) ^ ((71/100 : ℝ) - 1)) / (p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ)))) p := by
  have hq : (1 - p) ≠ 0 := by linarith
  have h1 := (Real.hasDerivAt_log hp0.ne').const_mul (71/100 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => x ^ (71/100 : ℝ)) (71/100 * p ^ ((71/100 : ℝ) - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
  have h3 : HasDerivAt (fun x : ℝ => (1 - x) ^ (71/100 : ℝ)) (-1 * (71/100) * (1 - p) ^ ((71/100 : ℝ) - 1)) p := by
    have := ((hasDerivAt_id p).const_sub 1).rpow_const (p := (71/100 : ℝ)) (Or.inl hq)
    simpa using this
  have h4 := ((h2.add h3).log (S_pos hp0 hp1).ne').const_mul (100/71 : ℝ)
  exact h1.sub h4

lemma G_deriv_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < 71/100 * p⁻¹ - 100/71 * ((71/100 * p ^ ((71/100 : ℝ) - 1) +
      -1 * (71/100) * (1 - p) ^ ((71/100 : ℝ) - 1)) / (p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ))) := by
  have hq : 0 < 1 - p := by linarith
  rw [Real.rpow_sub_one hp0.ne', Real.rpow_sub_one hq.ne']
  set A := p ^ (71/100 : ℝ)
  set B := (1 - p) ^ (71/100 : ℝ)
  have hA0 : 0 < A := Real.rpow_pos_of_pos hp0 _
  have hA1 : A ≤ 1 := Real.rpow_le_one hp0.le hp1.le (by norm_num)
  have hB : 1 - p ≤ B := by
    have := Real.rpow_le_rpow_of_exponent_ge hq (by linarith) (show (71/100 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have k := key_ineq hp0 hq hA0 hA1 hB (by ring)
  have e : 100/71 * ((71/100 * (A / p) + -1 * (71/100) * (B / (1 - p))) / (A + B)) =
      (A / p - B / (1 - p)) / (A + B) := by ring
  rw [e]
  have e2 : (71/100 : ℝ) * p⁻¹ = 71/100 / p := by ring
  rw [e2]; linarith

lemma G_strictMono : StrictMonoOn G (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro x hx; exact (G_hasDeriv hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(G_hasDeriv hx.1 hx.2).deriv]
    exact G_deriv_pos hx.1 hx.2

lemma wTK_zero : wTK 0 = 0 := by
  unfold wTK; rw [Real.zero_rpow (by norm_num)]; simp

lemma wTK_one : wTK 1 = 1 := by
  unfold wTK
  rw [sub_self, Real.one_rpow, Real.zero_rpow (by norm_num), add_zero, Real.one_rpow, div_one]

lemma wTK_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < wTK p := by
  rw [wTK_eq_exp hp0 hp1]; exact Real.exp_pos _

lemma wTK_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : wTK p < 1 := by
  unfold wTK
  have hS := S_pos hp0 hp1
  have hq : 0 < 1 - p := by linarith
  have hB := Real.rpow_pos_of_pos hq (71/100 : ℝ)
  have hpA : p ≤ p ^ (71/100 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (show (71/100 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have hqB : 1 - p ≤ (1 - p) ^ (71/100 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hq (by linarith) (show (71/100 : ℝ) ≤ 1 by norm_num)
    simpa using this
  set S := p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ)
  have hS1 : 1 ≤ S := by linarith
  have hSS : S ≤ S ^ (100/71 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1:ℝ) ≤ 100/71 by norm_num)
    simpa using this
  rw [div_lt_one (by linarith)]
  linarith

theorem wTK_strictMono : StrictMonoOn wTK (Icc 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha.1 with h0 | h0
  · subst h0
    rw [wTK_zero]
    rcases eq_or_lt_of_le hb.2 with h1 | h1
    · rw [h1, wTK_one]; norm_num
    · exact wTK_pos hab h1
  · rcases eq_or_lt_of_le hb.2 with h1 | h1
    · rw [h1, wTK_one]; exact wTK_lt_one h0 (by linarith)
    · rw [wTK_eq_exp h0 (by linarith), wTK_eq_exp (by linarith) h1]
      exact Real.exp_lt_exp.2 (G_strictMono ⟨h0, by linarith⟩ ⟨by linarith, h1⟩ hab)

#print axioms wTK_strictMono
