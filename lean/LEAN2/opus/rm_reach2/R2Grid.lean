/-
# rm:prud:reach, first sentence: grid algebra (remainder estimate and `Q ≥ 0`)

Pure finite-sum facts about laws on a grid `g 0 < g 1 < ... < g K` (proof text, Lemmas
`rmP:prud:Qbound` and `rmP:prud:Q`).  A law on the grid is a mass vector `a : ℕ → ℝ`
(entries `0..K`).  `cum a j = a 0 + ... + a j` is its distribution function at `g j`,
`piG g a K c = Σ_k a k ((g k - c)_+)^2` its squared stop-loss transform and
`Qf` the upwind function `Q` of the proof text.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace RMReach2

open Finset

noncomputable section

/-- distribution function of a grid law at `g j` -/
def cum (a : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ range (j + 1), a k

/-- squared stop-loss transform of a grid law -/
def piG (g a : ℕ → ℝ) (K : ℕ) (c : ℝ) : ℝ := ∑ k ∈ range (K + 1), a k * (max (g k - c) 0) ^ 2

/-- `e_j(c) = ((g_{j+1}-c)_+)^2 - ((g_j-c)_+)^2` -/
def ee (g : ℕ → ℝ) (c : ℝ) (j : ℕ) : ℝ := (max (g (j + 1) - c) 0) ^ 2 - (max (g j - c) 0) ^ 2

/-- `φ_j = F_A(g_j) - F_T(g_j)` -/
def phi (a τ : ℕ → ℝ) (j : ℕ) : ℝ := cum a j - cum τ j

/-- the upwind function `Q(c) = Σ_j h_j [φ_j^+ (g_j-c)_+ - φ_j^- (g_{j+1}-c)_+]` -/
def Qf (g a τ : ℕ → ℝ) (K : ℕ) (c : ℝ) : ℝ :=
  ∑ j ∈ range K, (g (j + 1) - g j) *
    (max (phi a τ j) 0 * max (g j - c) 0 - max (-phi a τ j) 0 * max (g (j + 1) - c) 0)

/-- Abel summation on `0..n`. -/
theorem abel_sum (L f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), L k * f k = f 0 * ∑ k ∈ range (n + 1), L k +
      ∑ j ∈ range n, (f (j + 1) - f j) *
        (∑ k ∈ range (n + 1), L k - ∑ k ∈ range (j + 1), L k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have e1 : ∀ j ∈ range (n + 1), (f (j + 1) - f j) *
        (∑ k ∈ range (n + 1 + 1), L k - ∑ k ∈ range (j + 1), L k)
        = (f (j + 1) - f j) * (∑ k ∈ range (n + 1), L k - ∑ k ∈ range (j + 1), L k) +
          (f (j + 1) - f j) * L (n + 1) := by
      intro j _
      rw [sum_range_succ L (n + 1)]; ring
    rw [sum_congr rfl e1, sum_add_distrib, ← sum_mul, sum_range_sub f (n + 1),
      sum_range_succ (fun j => (f (j + 1) - f j) *
        (∑ k ∈ range (n + 1), L k - ∑ k ∈ range (j + 1), L k)) n,
      sum_range_succ (fun k => L k * f k) (n + 1), ih, sum_range_succ L (n + 1)]
    ring

/-- summation by parts for the stop-loss transform of a grid law of total mass one -/
theorem piG_abel (g a : ℕ → ℝ) (K : ℕ) (c : ℝ) (ha : ∑ k ∈ range (K + 1), a k = 1) :
    piG g a K c = (max (g 0 - c) 0) ^ 2 + ∑ j ∈ range K, ee g c j * (1 - cum a j) := by
  unfold piG ee cum
  rw [abel_sum a (fun k => (max (g k - c) 0) ^ 2) K, ha]
  simp

/-- `D_AT = π_T - π_A = Σ_j φ_j e_j` -/
theorem piG_diff (g a τ : ℕ → ℝ) (K : ℕ) (c : ℝ) (ha : ∑ k ∈ range (K + 1), a k = 1)
    (hτ : ∑ k ∈ range (K + 1), τ k = 1) :
    piG g τ K c - piG g a K c = ∑ j ∈ range K, phi a τ j * ee g c j := by
  rw [piG_abel g a K c ha, piG_abel g τ K c hτ, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold phi; ring

/-- termwise bounds (proof of Lemma `rmP:prud:Qbound`) -/
theorem ee_bounds {x y c : ℝ} (hxy : x < y) :
    0 ≤ ((max (y - c) 0) ^ 2 - (max (x - c) 0) ^ 2) - 2 * (y - x) * max (x - c) 0 ∧
    ((max (y - c) 0) ^ 2 - (max (x - c) 0) ^ 2) - 2 * (y - x) * max (x - c) 0 ≤
      (y - x) ^ 2 * (if c < y then 1 else 0) ∧
    0 ≤ 2 * (y - x) * max (y - c) 0 - ((max (y - c) 0) ^ 2 - (max (x - c) 0) ^ 2) ∧
    2 * (y - x) * max (y - c) 0 - ((max (y - c) 0) ^ 2 - (max (x - c) 0) ^ 2) ≤
      (y - x) ^ 2 * (if c < y then 1 else 0) := by
  rcases le_or_gt c x with h1 | h1
  · have hcy : c < y := by linarith
    rw [if_pos hcy, max_eq_left (by linarith), max_eq_left (by linarith)]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rcases lt_or_ge c y with h2 | h2
    · rw [if_pos h2, max_eq_left (by linarith : (0:ℝ) ≤ y - c), max_eq_right (by linarith : x - c ≤ 0)]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rw [if_neg (not_lt.mpr h2), max_eq_right (by linarith : y - c ≤ 0),
        max_eq_right (by linarith : x - c ≤ 0)]
      norm_num

theorem cum_bounds {a : ℕ → ℝ} {K : ℕ} (ha0 : ∀ k, 0 ≤ a k)
    (ha : ∑ k ∈ range (K + 1), a k = 1) {j : ℕ} (hj : j ≤ K) : 0 ≤ cum a j ∧ cum a j ≤ 1 := by
  refine ⟨sum_nonneg fun k _ => ha0 k, ?_⟩
  rw [← ha]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun k _ _ => ha0 k)

theorem abs_phi_le {a τ : ℕ → ℝ} {K : ℕ} (ha0 : ∀ k, 0 ≤ a k) (hτ0 : ∀ k, 0 ≤ τ k)
    (ha : ∑ k ∈ range (K + 1), a k = 1) (hτ : ∑ k ∈ range (K + 1), τ k = 1) {j : ℕ}
    (hj : j ≤ K) : |phi a τ j| ≤ 1 := by
  have h1 := cum_bounds ha0 ha hj
  have h2 := cum_bounds hτ0 hτ hj
  unfold phi
  rw [abs_le]; constructor <;> linarith

/-- per-edge telescoping bound `h_j 1{c < g_{j+1}} ≤ (g_{j+1}-c+hh)_+ - (g_j-c+hh)_+` -/
theorem edge_tele {x y c hh : ℝ} (hxy : x < y) (hh' : y - x ≤ hh) :
    (y - x) * (if c < y then 1 else 0) ≤ max (y - c + hh) 0 - max (x - c + hh) 0 := by
  split_ifs with hc
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  · simp only [mul_zero, sub_nonneg]
    exact max_le_max (by linarith) le_rfl

/-- **remainder estimate** (Lemma `rmP:prud:Qbound`, upper half, with the bound used in
Lemma `rmP:prud:Q`): `D_AT - 2Q ≤ hh * Σ_j h_j 1{c < g_{j+1}}`. -/
theorem remainder_le {g a τ : ℕ → ℝ} {K : ℕ} (hg : ∀ j, g j < g (j + 1)) {hh : ℝ}
    (hgap : ∀ j < K, g (j + 1) - g j ≤ hh) (ha0 : ∀ k, 0 ≤ a k) (hτ0 : ∀ k, 0 ≤ τ k)
    (ha : ∑ k ∈ range (K + 1), a k = 1) (hτ : ∑ k ∈ range (K + 1), τ k = 1) (c : ℝ) :
    (piG g τ K c - piG g a K c) - 2 * Qf g a τ K c ≤
      hh * ∑ j ∈ range K, (g (j + 1) - g j) * (if c < g (j + 1) then 1 else 0) := by
  rw [piG_diff g a τ K c ha hτ, Qf, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have hjK : j < K := mem_range.mp hj
  obtain ⟨b1, b2, b3, b4⟩ := ee_bounds (c := c) (hg j)
  have hφ := abs_phi_le ha0 hτ0 ha hτ hjK.le (a := a) (τ := τ) (j := j)
  set φ := phi a τ j
  set e := ee g c j
  have hp : 0 ≤ max φ 0 := le_max_right _ _
  have hm : 0 ≤ max (-φ) 0 := le_max_right _ _
  have hpm : max φ 0 + max (-φ) 0 ≤ 1 := by
    rcases le_total 0 φ with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; linarith [abs_le.mp hφ]
    · rw [max_eq_right h, max_eq_left (by linarith)]; linarith [abs_le.mp hφ]
  have hdec : φ = max φ 0 - max (-φ) 0 := by
    rcases le_total 0 φ with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have he : e = (max (g (j + 1) - c) 0) ^ 2 - (max (g j - c) 0) ^ 2 := rfl
  set hj' := g (j + 1) - g j
  have hpos : 0 < hj' := by simp only [hj']; linarith [hg j]
  have hle : hj' ≤ hh := hgap j hjK
  set I : ℝ := if c < g (j + 1) then 1 else 0
  have hI : 0 ≤ I := by simp only [I]; split_ifs <;> norm_num
  -- the term equals φ⁺ (e - 2h(g_j-c)_+) + φ⁻ (2h(g_{j+1}-c)_+ - e)
  have hterm : φ * e - 2 * (hj' * (max φ 0 * max (g j - c) 0 -
      max (-φ) 0 * max (g (j + 1) - c) 0)) =
      max φ 0 * (e - 2 * hj' * max (g j - c) 0) +
      max (-φ) 0 * (2 * hj' * max (g (j + 1) - c) 0 - e) := by
    have h' : φ * e = (max φ 0 - max (-φ) 0) * e := by rw [← hdec]
    rw [h']; ring
  rw [hterm]
  rw [← he] at b1 b2 b3 b4
  have k1 : max φ 0 * (e - 2 * hj' * max (g j - c) 0) ≤ max φ 0 * (hj' ^ 2 * I) :=
    mul_le_mul_of_nonneg_left b2 hp
  have k2 : max (-φ) 0 * (2 * hj' * max (g (j + 1) - c) 0 - e) ≤ max (-φ) 0 * (hj' ^ 2 * I) :=
    mul_le_mul_of_nonneg_left b4 hm
  have k3 : (max φ 0 + max (-φ) 0) * (hj' ^ 2 * I) ≤ 1 * (hj' ^ 2 * I) :=
    mul_le_mul_of_nonneg_right hpm (by positivity)
  have k4 : hj' ^ 2 * I ≤ hh * (hj' * I) := by
    have : hj' * hj' ≤ hh * hj' := mul_le_mul_of_nonneg_right hle hpos.le
    nlinarith
  nlinarith

/-- `Σ_j h_j 1{c < g_{j+1}} ≤ (g_K - c + hh)_+ - (g_0 - c + hh)_+` -/
theorem tele_sum {g : ℕ → ℝ} {K : ℕ} (hg : ∀ j, g j < g (j + 1)) {hh : ℝ}
    (hgap : ∀ j < K, g (j + 1) - g j ≤ hh) (c : ℝ) :
    ∑ j ∈ range K, (g (j + 1) - g j) * (if c < g (j + 1) then 1 else 0) ≤
      max (g K - c + hh) 0 - max (g 0 - c + hh) 0 := by
  rw [← sum_range_sub (fun j => max (g j - c + hh) 0) K]
  exact sum_le_sum fun j hj => edge_tele (hg j) (hgap j (mem_range.mp hj))

theorem tele_sum_total {g : ℕ → ℝ} {K : ℕ} (hg : ∀ j, g j < g (j + 1)) (c : ℝ) :
    ∑ j ∈ range K, (g (j + 1) - g j) * (if c < g (j + 1) then 1 else 0) ≤ g K - g 0 := by
  rw [← sum_range_sub g K]
  refine sum_le_sum fun j _ => ?_
  have := hg j
  split_ifs <;> nlinarith

/-- **Lemma `rmP:prud:Q` (`Q ≥ 0`), grid form.** The three lower bounds on `D_AT = π_T - π_A`
and the sign of `φ` near the top are the inputs; they are proved from the layer step and the
margin lemma elsewhere. -/
theorem Q_nonneg {g a τ : ℕ → ℝ} {K : ℕ} (hg : ∀ j, g j < g (j + 1)) {hh q xb mD : ℝ}
    (hh0 : 0 < hh) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hgap : ∀ j < K, g (j + 1) - g j ≤ hh) (ha0 : ∀ k, 0 ≤ a k) (hτ0 : ∀ k, 0 ≤ τ k)
    (ha : ∑ k ∈ range (K + 1), a k = 1) (hτ : ∑ k ∈ range (K + 1), τ k = 1)
    (hL : hh * (g K - g 0) ≤ mD)
    (hD1 : ∀ c ≤ xb, mD ≤ piG g τ K c - piG g a K c)
    (hD2 : ∀ c, xb ≤ c → c ≤ g K → q / 2 * (g K - c) ^ 2 ≤ piG g τ K c - piG g a K c)
    (hphi : ∀ j < K, g K - 4 * hh / q - hh < g j → 0 ≤ phi a τ j) (c : ℝ) :
    0 ≤ Qf g a τ K c := by
  have hrem := remainder_le hg hgap ha0 hτ0 ha hτ c
  have hS0 : 0 ≤ ∑ j ∈ range K, (g (j + 1) - g j) * (if c < g (j + 1) then 1 else 0) :=
    sum_nonneg fun j _ => mul_nonneg (by linarith [hg j]) (by split_ifs <;> norm_num)
  rcases le_or_gt c xb with h1 | h1
  · -- below the top of `X`
    have := hD1 c h1
    have ht := tele_sum_total hg c (K := K)
    have : hh * ∑ j ∈ range K, (g (j + 1) - g j) * (if c < g (j + 1) then 1 else 0) ≤
        hh * (g K - g 0) := mul_le_mul_of_nonneg_left ht hh0.le
    linarith
  · rcases le_or_gt c (g K - 4 * hh / q) with h2 | h2
    · -- middle range
      set y := g K - c
      have hy : 4 * hh / q ≤ y := by simp only [y]; linarith
      have hqy : 4 * hh ≤ q * y := by
        rw [div_le_iff₀ hq0] at hy; linarith
      have hyh : hh ≤ y := by
        have : 4 * hh / q ≥ 4 * hh := by
          rw [ge_iff_le, le_div_iff₀ hq0]; nlinarith
        linarith
      have hD := hD2 c h1.le (by linarith [hh0, div_pos (mul_pos four_pos hh0) hq0])
      have ht := tele_sum hg hgap c
      have hmax : max (g K - c + hh) 0 - max (g 0 - c + hh) 0 ≤ y + hh := by
        rw [max_eq_left (by simp only [y] at hyh; linarith)]
        have := le_max_right (g 0 - c + hh) 0
        simp only [y]; linarith
      have hb : hh * ∑ j ∈ range K, (g (j + 1) - g j) * (if c < g (j + 1) then 1 else 0) ≤
          hh * (y + hh) := mul_le_mul_of_nonneg_left (ht.trans hmax) hh0.le
      have : hh * (y + hh) ≤ q / 2 * y ^ 2 := by nlinarith
      linarith
    · -- near the top: every term is non-negative
      unfold Qf
      refine sum_nonneg fun j hj => ?_
      have hjK := mem_range.mp hj
      have hpos : 0 ≤ g (j + 1) - g j := by linarith [hg j]
      refine mul_nonneg hpos ?_
      rcases lt_or_ge c (g (j + 1)) with h3 | h3
      · have hphj : 0 ≤ phi a τ j := hphi j hjK (by linarith [hgap j hjK])
        rw [max_eq_right (by linarith : -phi a τ j ≤ 0)]
        simp only [zero_mul, sub_zero]
        exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
      · rw [max_eq_right (by linarith : g (j + 1) - c ≤ 0),
          max_eq_right (by linarith [hg j] : g j - c ≤ 0)]
        simp

end

end RMReach2
