import DegDD
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# rm:prud:deg — the order `≤_n` (rm.tex, section rm:prud, "Orders")

* `UN n u` : `u` is `n` times differentiable on `ℝ` (`iteratedDeriv k u` differentiable for `k < n`)
  with `u^{(k)} ≥ 0` on `ℝ` for `k = 1,…,n`.
* `LeNU P n X Y` : `E u(X) ≤ E u(Y)` for every `u` with `UN n u` (the claim's `X ≤_n Y`).
* `ConsN P n ρ` : `ρ` is `≤_n`-consistent (on bounded variables).
* `UN_three_iff` : `UN 3 = U3` (so `ConsN P 3 = Cons3 P` of rm_main).
* `un_tangent`, `un_dd_deriv` : `u` is convex; `u'` has non-negative divided differences of every
  order `2,…,n-1` (`dd_nonneg_of_convex`).
* `leN_stoploss` : `X ≤_n Y` (bounded) implies `E (X-t)_+^{n-1} ≤ E (Y-t)_+^{n-1}` for all `t`
  (smooth approximation: `(n-1)!` times the `(n-1)`-fold primitive of a smooth step, which lies in
  `U_n` and is squeezed between `(x-t-ε)_+^{n-1}` and `(x-t)_+^{n-1}`).
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ RmMain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

/-- the utility class `U_n` of rm.tex -/
def UN (n : ℕ) (u : ℝ → ℝ) : Prop :=
  (∀ k < n, Differentiable ℝ (iteratedDeriv k u)) ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ x, 0 ≤ iteratedDeriv k u x

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- `X ≤_n Y` -/
def LeNU (n : ℕ) (X Y : Ω → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, UN n u → ∫ ω, u (X ω) ∂P ≤ ∫ ω, u (Y ω) ∂P

/-- `ρ` is `≤_n`-consistent -/
def ConsN (n : ℕ) (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X Y : Ω → ℝ, Bdd X → Bdd Y → LeNU P n X Y → ρ X ≤ ρ Y

variable {P}

theorem UN_three_iff (u : ℝ → ℝ) : UN 3 u ↔ U3 u := by
  have e1 : iteratedDeriv 1 u = deriv u := iteratedDeriv_one
  have e2 : iteratedDeriv 2 u = deriv (deriv u) := by rw [iteratedDeriv_succ, e1]
  have e3 : iteratedDeriv 3 u = deriv (deriv (deriv u)) := by rw [iteratedDeriv_succ, e2]
  constructor
  · rintro ⟨hd, hp⟩
    refine ⟨?_, ?_, ?_, fun x => ⟨?_, ?_, ?_⟩⟩
    · simpa using hd 0 (by norm_num)
    · simpa [e1] using hd 1 (by norm_num)
    · simpa [e2] using hd 2 (by norm_num)
    · simpa [e1] using hp 1 le_rfl (by norm_num) x
    · simpa [e2] using hp 2 (by norm_num) (by norm_num) x
    · simpa [e3] using hp 3 (by norm_num) le_rfl x
  · rintro ⟨h0, h1, h2, hp⟩
    refine ⟨fun k hk => ?_, fun k hk1 hk3 x => ?_⟩
    · interval_cases k
      · simpa using h0
      · simpa [e1] using h1
      · simpa [e2] using h2
    · interval_cases k
      · simpa [e1] using (hp x).1
      · simpa [e2] using (hp x).2.1
      · simpa [e3] using (hp x).2.2

theorem consN_three_iff {ρ : (Ω → ℝ) → ℝ} : ConsN P 3 ρ ↔ Cons3 P ρ := by
  have : ∀ X Y : Ω → ℝ, LeNU P 3 X Y ↔ Le3U P X Y := fun X Y =>
    ⟨fun h u hu => h u ((UN_three_iff u).2 hu), fun h u hu => h u ((UN_three_iff u).1 hu)⟩
  simp only [ConsN, Cons3, this]

/-! ### first facts on `U_n` -/

section un
variable {n : ℕ} {u : ℝ → ℝ}

theorem un_hasDeriv (hu : UN n u) {k : ℕ} (hk : k < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k+1) u x) x := by
  rw [iteratedDeriv_succ]; exact ((hu.1 k hk) x).hasDerivAt

theorem un_differentiable (hn : 1 ≤ n) (hu : UN n u) : Differentiable ℝ u := by
  simpa using hu.1 0 (by omega)

theorem un_deriv_mono (hn : 2 ≤ n) (hu : UN n u) : Monotone (deriv u) := by
  have h1 : Differentiable ℝ (deriv u) := by
    have := hu.1 1 (by omega); rwa [iteratedDeriv_one] at this
  refine monotone_of_deriv_nonneg h1 fun x => ?_
  have := hu.2 2 (by norm_num) hn x
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at this

theorem un_deriv_nonneg (hn : 1 ≤ n) (hu : UN n u) (x : ℝ) : 0 ≤ deriv u x := by
  have := hu.2 1 le_rfl hn x; rwa [iteratedDeriv_one] at this

theorem un_tangent (hn : 2 ≤ n) (hu : UN n u) (x y : ℝ) : u x + deriv u x * (y - x) ≤ u y := by
  have hd := un_differentiable (by omega) hu
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope u h hd.continuous.continuousOn
      hd.differentiableOn
    have hm := un_deriv_mono hn hu hc.1.le
    rw [hdc, le_div_iff₀ (sub_pos.mpr h)] at hm
    linarith
  · simp
  · obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope u h hd.continuous.continuousOn
      hd.differentiableOn
    have hm := un_deriv_mono hn hu hc.2.le
    rw [hdc, div_le_iff₀ (sub_pos.mpr h)] at hm
    have e : deriv u x * (y - x) = -(deriv u x * (x - y)) := by ring
    linarith

/-- `u'` has non-negative divided differences of every order `k = 2,…,n-1` -/
theorem un_dd_deriv (hu : UN n u) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (y : Fin (k+1) → ℝ) (hy : StrictMono y) : 0 ≤ dd k y (deriv u) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 + m := ⟨k - 2, by omega⟩
  have e0 : (fun j : ℕ => iteratedDeriv (j+1) u) 0 = deriv u := by simp [iteratedDeriv_one]
  rw [← e0]
  refine dd_nonneg_of_convex m (fun j => iteratedDeriv (j+1) u) y hy
    (fun j hj x _ => un_hasDeriv hu (by omega) x) ?_
  refine (convexOn_univ_of_deriv2_nonneg (hu.1 (m+1) (by omega)) ?_ ?_).subset
    (subset_univ _) (convex_Icc _ _)
  · rw [← iteratedDeriv_succ]; exact hu.1 (m+2) (by omega)
  · intro x
    have := hu.2 (m+3) (by omega) (by omega) x
    rwa [iteratedDeriv_succ, iteratedDeriv_succ] at this

end un

/-! ### the smooth approximation of `(x - t)_+^k` -/

/-- smooth step: `0` on `(-∞, t]`, `1` on `[t+ε, ∞)` -/
def Hs (t ε : ℝ) (x : ℝ) : ℝ := Real.smoothTransition ((x - t) / ε)

/-- iterated primitives of the smooth step, from `t` -/
def Wf (t ε : ℝ) : ℕ → ℝ → ℝ
  | 0 => Hs t ε
  | k+1 => fun x => ∫ y in t..x, Wf t ε k y

section wf
variable {t ε : ℝ}

theorem hs_diff : Differentiable ℝ (Hs t ε) := by
  have : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  exact this.comp ((differentiable_id.sub_const t).div_const ε)

theorem hs_mono (hε : 0 < ε) : Monotone (Hs t ε) := fun x y h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)

theorem hs_nonneg (x : ℝ) : 0 ≤ Hs t ε x := Real.smoothTransition.nonneg _
theorem hs_le_one (x : ℝ) : Hs t ε x ≤ 1 := Real.smoothTransition.le_one _

theorem hs_zero (hε : 0 < ε) {x : ℝ} (hx : x ≤ t) : Hs t ε x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem hs_one (hε : 0 < ε) {x : ℝ} (hx : t + ε ≤ x) : Hs t ε x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith)

theorem wf_cont : ∀ k, Continuous (Wf t ε k)
  | 0 => hs_diff.continuous
  | k+1 => by
    show Continuous (fun x => ∫ y in t..x, Wf t ε k y)
    exact continuous_iff_continuousAt.2 fun x =>
      ((wf_cont k).integral_hasStrictDerivAt t x).hasDerivAt.continuousAt

theorem wf_hasDeriv (k : ℕ) (x : ℝ) : HasDerivAt (Wf t ε (k+1)) (Wf t ε k x) x :=
  ((wf_cont k).integral_hasStrictDerivAt t x).hasDerivAt

theorem wf_diff : ∀ k, Differentiable ℝ (Wf t ε k)
  | 0 => hs_diff
  | k+1 => fun x => (wf_hasDeriv k x).differentiableAt

theorem wf_zero (hε : 0 < ε) : ∀ k, ∀ x ≤ t, Wf t ε k x = 0
  | 0, x, hx => hs_zero hε hx
  | k+1, x, hx => by
    show ∫ y in t..x, Wf t ε k y = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun y hy => by
      have : y ≤ t := by
        rcases le_total t x with h | h
        · rw [uIcc_of_le h] at hy; linarith [hy.2]
        · rw [uIcc_of_ge h] at hy; exact hy.2
      exact wf_zero hε k y this)]
    simp

theorem wf_nonneg (hε : 0 < ε) : ∀ k x, 0 ≤ Wf t ε k x
  | 0, x => hs_nonneg x
  | k+1, x => by
    rcases le_total x t with h | h
    · rw [wf_zero hε (k+1) x h]
    · exact intervalIntegral.integral_nonneg h fun y _ => wf_nonneg hε k y

theorem int_pow_shift (c x : ℝ) (k : ℕ) :
    ∫ y in c..x, (y - c) ^ k / (k.factorial : ℝ) = (x - c) ^ (k+1) / ((k+1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun y => y ^ k) c,
    integral_pow]
  simp only [sub_self]
  rw [Nat.factorial_succ]; push_cast
  rw [zero_pow (Nat.succ_ne_zero k)]
  have : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp
  simp

theorem wf_le (hε : 0 < ε) : ∀ k, ∀ x, t ≤ x → Wf t ε k x ≤ (x - t) ^ k / (k.factorial : ℝ)
  | 0, x, hx => by simpa [Wf] using (hs_le_one (t := t) (ε := ε) x)
  | k+1, x, hx => by
    show ∫ y in t..x, Wf t ε k y ≤ _
    rw [← int_pow_shift t x k]
    exact intervalIntegral.integral_mono_on hx ((wf_cont k).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ => (y - t) ^ k / (k.factorial : ℝ)).intervalIntegrable _ _)
      fun y hy => wf_le hε k y hy.1

theorem wf_ge (hε : 0 < ε) : ∀ k, ∀ x, t + ε ≤ x → (x - (t + ε)) ^ k / (k.factorial : ℝ) ≤ Wf t ε k x
  | 0, x, hx => by simp [Wf, hs_one hε hx]
  | k+1, x, hx => by
    show _ ≤ ∫ y in t..x, Wf t ε k y
    rw [← intervalIntegral.integral_add_adjacent_intervals ((wf_cont k).intervalIntegrable t (t+ε))
      ((wf_cont k).intervalIntegrable (t+ε) x), ← int_pow_shift (t + ε) x k]
    have h1 : 0 ≤ ∫ y in t..t+ε, Wf t ε k y :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ => wf_nonneg hε k y
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hx
      ((by fun_prop : Continuous fun y : ℝ => (y - (t + ε)) ^ k / (k.factorial : ℝ)).intervalIntegrable _ _)
      ((wf_cont k).intervalIntegrable _ _) fun y hy => wf_ge hε k y hy.1
    linarith

/-- two-sided bound: `(x-t-ε)_+^k / k! ≤ W_k(x) ≤ (x-t)_+^k / k!` for `k ≥ 1` -/
theorem wf_bounds (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    (max (x - (t + ε)) 0) ^ k / (k.factorial : ℝ) ≤ Wf t ε k x ∧
      Wf t ε k x ≤ (max (x - t) 0) ^ k / (k.factorial : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  constructor
  · rcases le_total (t + ε) x with h | h
    · rw [max_eq_left (by linarith)]; exact wf_ge hε k x h
    · rw [max_eq_right (by linarith), zero_pow hk0, zero_div]; exact wf_nonneg hε k x
  · rcases le_total t x with h | h
    · rw [max_eq_left (by linarith)]; exact wf_le hε k x h
    · rw [max_eq_right (by linarith), zero_pow hk0, zero_div, wf_zero hε k x h]

end wf

/-- the approximant `u = (n-1)! W_{n-1}` -/
def uApprox (n : ℕ) (t ε : ℝ) (x : ℝ) : ℝ := ((n-1).factorial : ℝ) * Wf t ε (n-1) x

theorem uApprox_iter {n : ℕ} {t ε : ℝ} : ∀ j, j ≤ n - 1 →
    iteratedDeriv j (uApprox n t ε) = fun x => ((n-1).factorial : ℝ) * Wf t ε (n - 1 - j) x
  | 0, _ => by rw [iteratedDeriv_zero]; rfl
  | j+1, hj => by
    rw [iteratedDeriv_succ, uApprox_iter j (by omega)]
    funext x
    have e : n - 1 - j = (n - 1 - (j+1)) + 1 := by omega
    rw [e]
    exact ((wf_hasDeriv (n - 1 - (j+1)) x).const_mul _).deriv

theorem uApprox_UN {n : ℕ} (hn : 1 ≤ n) {t ε : ℝ} (hε : 0 < ε) : UN n (uApprox n t ε) := by
  have hc : (0:ℝ) ≤ ((n-1).factorial : ℝ) := by positivity
  have hlast : iteratedDeriv n (uApprox n t ε) = fun x => ((n-1).factorial : ℝ) * deriv (Hs t ε) x := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [iteratedDeriv_succ, uApprox_iter m (by omega)]
    funext x
    simp only [Nat.add_sub_cancel, Nat.sub_self]
    exact ((hs_diff x).hasDerivAt.const_mul _).deriv
  refine ⟨fun k hk => ?_, fun k hk1 hkn x => ?_⟩
  · rw [uApprox_iter k (by omega)]
    exact (wf_diff _).const_mul _
  · rcases lt_or_eq_of_le hkn with h | rfl
    · rw [uApprox_iter k (by omega)]; exact mul_nonneg hc (wf_nonneg hε _ x)
    · rw [hlast]; exact mul_nonneg hc ((hs_mono hε).deriv_nonneg)

theorem uApprox_bounds {n : ℕ} (hn : 2 ≤ n) {t ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (max (x - (t + ε)) 0) ^ (n-1) ≤ uApprox n t ε x ∧ uApprox n t ε x ≤ (max (x - t) 0) ^ (n-1) := by
  obtain ⟨h1, h2⟩ := wf_bounds (t := t) hε (k := n - 1) (by omega) x
  have hf : (0:ℝ) < ((n-1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  simp only [uApprox]
  constructor
  · rw [div_le_iff₀ hf] at h1; linarith
  · rw [le_div_iff₀ hf] at h2; linarith

/-! ### `≤_n` implies the stop-loss inequalities of order `n-1` -/

theorem pow_sub_pow_le' {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) : ∀ m : ℕ,
    a ^ (m+1) - b ^ (m+1) ≤ (m+1) * a ^ m * (a - b)
  | 0 => by simp
  | m+1 => by
    have ih := pow_sub_pow_le' hb hab m
    have ha : 0 ≤ a := hb.trans hab
    have h1 : b ^ (m+1) ≤ a ^ (m+1) := pow_le_pow_left₀ hb hab _
    have e : a ^ (m+2) - b ^ (m+2) = a * (a ^ (m+1) - b ^ (m+1)) + b ^ (m+1) * (a - b) := by ring
    rw [e]
    have h2 : a * (a ^ (m+1) - b ^ (m+1)) ≤ a * ((m+1) * a ^ m * (a - b)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h3 : b ^ (m+1) * (a - b) ≤ a ^ (m+1) * (a - b) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    push_cast
    calc
      _ ≤ a * ((↑m + 1) * a ^ m * (a - b)) + a ^ (m+1) * (a - b) := add_le_add h2 h3
      _ = _ := by rw [pow_succ a m]; ring

theorem leN_stoploss {n : ℕ} (hn : 2 ≤ n) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    (h : LeNU P n X Y) (t : ℝ) :
    ∫ ω, (max (X ω - t) 0) ^ (n-1) ∂P ≤ ∫ ω, (max (Y ω - t) 0) ^ (n-1) ∂P := by
  have hc : ∀ s : ℝ, Continuous fun x : ℝ => (max (x - s) 0) ^ (n-1) := fun s => by fun_prop
  -- step 1: shifted comparison
  have step : ∀ ε > 0, ∫ ω, (max (X ω - t) 0) ^ (n-1) ∂P ≤
      ∫ ω, (max (Y ω - (t - ε)) 0) ^ (n-1) ∂P := by
    intro ε hε
    have hu := uApprox_UN (n := n) (t := t - ε) (by omega) hε
    have huc : Continuous (uApprox n (t - ε) ε) := (un_differentiable (by omega) hu).continuous
    have h1 : ∫ ω, (max (X ω - t) 0) ^ (n-1) ∂P ≤ ∫ ω, uApprox n (t - ε) ε (X ω) ∂P :=
      integral_mono (intg1 hX _ (hc t)) (intg1 hX _ huc) fun ω => by
        have := (uApprox_bounds hn (t := t - ε) hε (X ω)).1
        simp only [sub_add_cancel] at this; exact this
    have h2 : ∫ ω, uApprox n (t - ε) ε (Y ω) ∂P ≤ ∫ ω, (max (Y ω - (t - ε)) 0) ^ (n-1) ∂P :=
      integral_mono (intg1 hY _ huc) (intg1 hY _ (hc _)) fun ω => (uApprox_bounds hn hε (Y ω)).2
    exact h1.trans ((h _ hu).trans h2)
  -- step 2: continuity in the shift
  obtain ⟨hYm, B, hB⟩ := hY
  set M : ℝ := |B| + |t| + 1
  set C : ℝ := (n - 1 : ℕ) * M ^ (n - 2)
  have hM : 0 ≤ M := by positivity
  have hC : 0 ≤ C := by positivity
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (C + 1))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεC : C * ε ≤ e := by
    have : ε ≤ e / (C + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have hpt : ∀ ω, (max (Y ω - (t - ε)) 0) ^ (n-1) ≤ (max (Y ω - t) 0) ^ (n-1) + C * ε := by
    intro ω
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    have hm2 : n - 2 = m := by omega
    rw [hm]
    set a := max (Y ω - (t - ε)) 0
    set b := max (Y ω - t) 0
    have hb0 : 0 ≤ b := le_max_right _ _
    have hba : b ≤ a := max_le_max (by linarith) le_rfl
    have hab : a - b ≤ ε := by
      simp only [a, b]
      rcases le_total (Y ω - t) 0 with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total (Y ω - (t - ε)) 0 with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith
      · rw [max_eq_left h1, max_eq_left (by linarith)]; linarith
    have haM : a ≤ M := by
      have := abs_le.mp (hB ω)
      simp only [a, M]
      apply max_le _ (by positivity)
      linarith [le_abs_self B, le_abs_self t, neg_abs_le t]
    have key := pow_sub_pow_le' hb0 hba m
    have hpow : a ^ m ≤ M ^ m := pow_le_pow_left₀ (hb0.trans hba) haM m
    have : (m + 1 : ℝ) * a ^ m * (a - b) ≤ C * ε := by
      simp only [C]; rw [hm2, hm]; push_cast
      have := sub_nonneg.2 hba
      have hm0 : (0:ℝ) ≤ m + 1 := by positivity
      calc (m + 1 : ℝ) * a ^ m * (a - b) ≤ (m + 1) * M ^ m * (a - b) := by gcongr
        _ ≤ (m + 1) * M ^ m * ε := by gcongr
    linarith
  have hYb : Bdd Y := ⟨hYm, B, hB⟩
  have h3 : ∫ ω, (max (Y ω - (t - ε)) 0) ^ (n-1) ∂P ≤ ∫ ω, (max (Y ω - t) 0) ^ (n-1) ∂P + C * ε := by
    have i1 := intg1 (P := P) hYb _ (hc (t - ε))
    have i2 := intg1 (P := P) hYb _ (hc t)
    have hg : Integrable (fun ω => (max (Y ω - t) 0) ^ (n-1) + C * ε) P :=
      i2.add (integrable_const (C * ε))
    have := integral_mono i1 hg hpt
    rwa [integral_add i2 (integrable_const _), integral_const, probReal_univ, one_smul] at this
  linarith [step ε hε]

end RmDeg
end

#print axioms RmDeg.UN_three_iff
#print axioms RmDeg.consN_three_iff
#print axioms RmDeg.un_tangent
#print axioms RmDeg.un_dd_deriv
#print axioms RmDeg.uApprox_UN
#print axioms RmDeg.leN_stoploss
