import DegU

/-!
# rm:prud:deg — the degree-`n` discrete local-utility bound (rm.tex Lemmas rmP:prud:dt,
# rmP:prud:grid, rmP:prud:mach), in integer grid coordinates

Grid `0,…,K`, `d = n-2 ≥ 1`.  `φ : ℕ → ℝ` has non-negative forward differences of orders
`0,…,d+1` on the grid (on a uniform grid this is "non-negative divided differences of orders
`0,…,n-1`").  `D_i = ĝ_i - f̂_i` with `Σ D = 0`, the moment conditions `Σ D_i i^e ≥ 0`
(`e = 1,…,n-1`) and the stop-loss conditions `Σ D_i ((i-c)_+)^{n-1} ≥ 0` (`c < K`);
`κ_j = -Σ_{i ≤ j} D_i` (difference of the distribution functions), `|κ_j| ≤ 1`.

`disc_n` : `Σ_{j<K} (κ_j^+ φ_j - κ_j^- φ_{j+1}) ≥ -Cd d · φ_K`, `Cd d = 2 + d + d (2^d + (2d)^d)`.

Proof (rm.tex, written with sums only): discrete Taylor formula `dtaylor`; the comparison function
`U(i) = Σ_k c_k i^{k+1}/(k+1)! + Σ_l b_l ((i-l-1)_+)^{d+1}/(d+1)!` (`c_k = Δ^kφ(0)`,
`b_l = Δ^{d+1}φ(l)`, all `≥ 0`), so `Σ D_i U(i) ≥ 0`; Abel summation; the cell bounds
`φ_j ≤ U(j+1) - U(j) ≤ ψ(j+1)` with `ψ(x) = Σ_k c_k x^k/k! + Σ_l b_l ((x-l-1)_+)^d/d!`;
and `Σ_x (ψ(x) - φ(x)) ≤ (d + d(2^d+(2d)^d)) φ_K` (`ψ(x) ≤ φ(x+d)` in the bulk, telescoping,
and `ψ(K) ≤ (2^d + (2d)^d) φ(K)` at the top).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

/-! ### discrete Taylor formula -/

theorem dtaylor : ∀ (d : ℕ) (φ : ℕ → ℝ) (x : ℕ), φ x =
    ∑ k ∈ range (d+1), (x.choose k : ℝ) * (fd^[k] φ) 0 +
      ∑ l ∈ range x, ((x - 1 - l).choose d : ℝ) * (fd^[d+1] φ) l
  | 0, φ, x => by
    simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Function.iterate_zero, id, Function.iterate_one]
    simp only [fd]
    rw [sum_range_sub (fun l => φ l) x]; ring
  | d+1, φ, x => by
    induction x with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ x ih =>
      have hD := dtaylor d (fd φ) x
      have e1 : φ (x+1) = φ x + fd φ x := by simp only [fd]; ring
      rw [e1, ih, hD]
      -- first sums
      have s1 : ∑ k ∈ range (d+1+1), ((x+1).choose k : ℝ) * (fd^[k] φ) 0 =
          ∑ k ∈ range (d+1+1), (x.choose k : ℝ) * (fd^[k] φ) 0 +
            ∑ k ∈ range (d+1), (x.choose k : ℝ) * (fd^[k] (fd φ)) 0 := by
        rw [sum_range_succ' _ (d+1), sum_range_succ' _ (d+1)]
        have : ∀ k ∈ range (d+1), ((x+1).choose (k+1) : ℝ) * (fd^[k+1] φ) 0 =
            (x.choose (k+1) : ℝ) * (fd^[k+1] φ) 0 + (x.choose k : ℝ) * (fd^[k] (fd φ)) 0 := by
          intro k _
          rw [Nat.choose_succ_succ, Function.iterate_succ_apply]; push_cast; ring
        rw [sum_congr rfl this, sum_add_distrib]
        simp; ring
      -- second sums
      have s2 : ∑ l ∈ range (x+1), ((x + 1 - 1 - l).choose (d+1) : ℝ) * (fd^[d+1+1] φ) l =
          ∑ l ∈ range x, ((x - 1 - l).choose (d+1) : ℝ) * (fd^[d+1+1] φ) l +
            ∑ l ∈ range x, ((x - 1 - l).choose d : ℝ) * (fd^[d+1] (fd φ)) l := by
        rw [sum_range_succ]
        simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_succ, Nat.cast_zero,
          zero_mul, add_zero]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun l hl => ?_
        have hl' := mem_range.mp hl
        have e : x - l = (x - 1 - l) + 1 := by omega
        rw [e, Nat.choose_succ_succ, Function.iterate_succ_apply]; push_cast; ring
      rw [s1, s2]; ring

/-! ### elementary inequalities -/

theorem pow_sub_pow_ge {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) : ∀ m : ℕ,
    (m+1) * b ^ m * (a - b) ≤ a ^ (m+1) - b ^ (m+1)
  | 0 => by simp
  | m+1 => by
    have ih := pow_sub_pow_ge hb hab m
    have ha : 0 ≤ a := hb.trans hab
    have h1 : b ^ (m+1) ≤ a ^ (m+1) := pow_le_pow_left₀ hb hab _
    have e : a ^ (m+2) - b ^ (m+2) = a * (a ^ (m+1) - b ^ (m+1)) + b ^ (m+1) * (a - b) := by ring
    rw [e]
    have h2 : b * ((m+1) * b ^ m * (a - b)) ≤ a * (a ^ (m+1) - b ^ (m+1)) :=
      mul_le_mul hab ih (by have := sub_nonneg.2 hab; positivity) ha
    have e2 : b * (((m:ℝ)+1) * b ^ m * (a - b)) = ((m:ℝ)+1) * b ^ (m+1) * (a - b) := by
      rw [pow_succ]; ring
    rw [e2] at h2
    push_cast
    have e3 : ((m:ℝ)+1+1) * b^(m+1) * (a-b) = ((m:ℝ)+1) * b^(m+1) * (a-b) + b^(m+1)*(a-b) := by ring
    rw [e3]
    linarith [h2]

theorem step_lo (y : ℝ) (hy : 0 ≤ y) (k : ℕ) :
    y ^ k / (k.factorial : ℝ) ≤ ((y + 1) ^ (k+1) - y ^ (k+1)) / ((k+1).factorial : ℝ) := by
  have h := pow_sub_pow_ge hy (by linarith : y ≤ y + 1) k
  rw [Nat.factorial_succ]; push_cast
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ hf (by positivity)]
  nlinarith

theorem step_hi (y : ℝ) (hy : 0 ≤ y) (k : ℕ) :
    ((y + 1) ^ (k+1) - y ^ (k+1)) / ((k+1).factorial : ℝ) ≤ (y + 1) ^ k / (k.factorial : ℝ) := by
  have h := pow_sub_pow_le' hy (by linarith : y ≤ y + 1) k
  rw [Nat.factorial_succ]; push_cast
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (y + 1 - y) = 1 := by ring
  rw [this] at h
  nlinarith

theorem choose_le_pow (y k : ℕ) : (y.choose k : ℝ) ≤ (y : ℝ) ^ k / (k.factorial : ℝ) := by
  have := Nat.choose_le_pow_div (α := ℝ) k y
  simpa using this

theorem pow_le_choose_add (x k : ℕ) : (x : ℝ) ^ k / (k.factorial : ℝ) ≤ ((x + k).choose k : ℝ) := by
  have h1 := Nat.pow_sub_le_descFactorial (x + k) k
  rw [Nat.descFactorial_eq_factorial_mul_choose, show x + k + 1 - k = x + 1 by omega] at h1
  have h2 : ((x + 1 : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * ((x + k).choose k : ℝ) := by
    exact_mod_cast h1
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf]
  have : (x : ℝ) ^ k ≤ ((x + 1 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
  linarith

theorem pow_le_two_pow_choose {Y k : ℕ} (h : 2 * k ≤ Y) :
    (Y : ℝ) ^ k / (k.factorial : ℝ) ≤ 2 ^ k * (Y.choose k : ℝ) := by
  have h1 := Nat.pow_sub_le_descFactorial Y k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : ((Y + 1 - k : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * (Y.choose k : ℝ) := by exact_mod_cast h1
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf]
  have h3 : (Y : ℝ) ≤ 2 * ((Y + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (2 * k : ℝ) ≤ Y := by exact_mod_cast h
    linarith
  have h4 : (Y : ℝ) ^ k ≤ (2 * ((Y + 1 - k : ℕ) : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h3 k
  rw [mul_pow] at h4
  nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]

/-- telescoping of shifted differences -/
theorem sum_shift (g : ℕ → ℝ) (d : ℕ) : ∀ N : ℕ,
    ∑ x ∈ range N, (g (x + d) - g x) = ∑ i ∈ range d, (g (N + i) - g i)
  | 0 => by simp
  | N+1 => by
    rw [sum_range_succ, sum_shift g d N]
    have : ∑ i ∈ range d, (g (N + 1 + i) - g i) =
        ∑ i ∈ range d, (g (N + i) - g i) + ∑ i ∈ range d, (g (N + (i+1)) - g (N + i)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by
        rw [show N + 1 + i = N + (i + 1) by ring]; ring
    rw [this, sum_range_sub (fun i => g (N + i)) d]
    simp

/-! ### the main lemma -/

section main
variable (d K : ℕ) (φ : ℕ → ℝ)

/-- Taylor coefficients -/
def tc (k : ℕ) : ℝ := (fd^[k] φ) 0
/-- truncated-power coefficients (zero where undefined on the grid) -/
def tb (l : ℕ) : ℝ := if l + d + 1 ≤ K then (fd^[d+1] φ) l else 0

/-- the comparison utility on the grid -/
def Ug (i : ℕ) : ℝ :=
  ∑ k ∈ range (d+1), tc φ k * (i : ℝ) ^ (k+1) / ((k+1).factorial : ℝ) +
    ∑ l ∈ range K, tb d K φ l * (max ((i : ℝ) - (l + 1)) 0) ^ (d+1) / ((d+1).factorial : ℝ)

/-- its "derivative" -/
def psig (x : ℕ) : ℝ :=
  ∑ k ∈ range (d+1), tc φ k * (x : ℝ) ^ k / (k.factorial : ℝ) +
    ∑ l ∈ range K, tb d K φ l * (max ((x : ℝ) - (l + 1)) 0) ^ d / (d.factorial : ℝ)

variable {d K φ}
variable (hd : 1 ≤ d) (hφ : ∀ k ≤ d + 1, ∀ i, i + k ≤ K → 0 ≤ (fd^[k] φ) i)
include hd hφ

theorem tc_nonneg (hK : d + 1 ≤ K) {k : ℕ} (hk : k < d + 1) : 0 ≤ tc φ k :=
  hφ k hk.le 0 (by omega)

theorem tb_nonneg (l : ℕ) : 0 ≤ tb d K φ l := by
  simp only [tb]; split_ifs with h
  · exact hφ (d+1) le_rfl l (by omega)
  · exact le_rfl

theorem fd_le_phi : ∀ j ≤ d + 1, ∀ l, l + j ≤ K → (fd^[j] φ) l ≤ φ (l + j)
  | 0, _, l, _ => by simp
  | j+1, hj, l, hl => by
    rw [fd_iter_succ]
    have h1 := hφ j (by omega) l (by omega)
    have h2 := fd_le_phi j (by omega) (l+1) (by omega)
    rw [show l + 1 + j = l + (j+1) by ring] at h2
    linarith

theorem phi_nonneg {i : ℕ} (hi : i ≤ K) : 0 ≤ φ i := by
  simpa using hφ 0 (by omega) i (by omega)

theorem phi_mono {i i' : ℕ} (h : i ≤ i') (hi' : i' ≤ K) : φ i ≤ φ i' := by
  induction i' with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := hφ 1 (by omega) m (by omega)
      simp only [Function.iterate_one, fd] at h2
      linarith

/-- Taylor formula with the padded coefficients, on the grid -/
theorem taylor_grid {x : ℕ} (hx : x ≤ K) : φ x =
    ∑ k ∈ range (d+1), (x.choose k : ℝ) * tc φ k +
      ∑ l ∈ range x, ((x - 1 - l).choose d : ℝ) * tb d K φ l := by
  rw [dtaylor d φ x]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.mp hl
  simp only [tb]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem sum_tb_le (hK : d + 1 ≤ K) : ∑ l ∈ range K, tb d K φ l ≤ φ K := by
  have e : ∑ l ∈ range K, tb d K φ l = ∑ l ∈ range (K - d), (fd^[d+1] φ) l := by
    conv_lhs => rw [show K = (K - d) + d by omega]
    rw [sum_range_add]
    have : ∑ x ∈ range d, tb d (K - d + d) φ (K - d + x) = 0 :=
      sum_eq_zero fun x hx => by
        simp only [tb]; rw [if_neg (by have := mem_range.mp hx; omega)]
    rw [this, add_zero]
    refine sum_congr rfl fun l hl => ?_
    simp only [tb]; rw [if_pos (by have := mem_range.mp hl; omega)]
  rw [e]
  have e2 : ∑ l ∈ range (K - d), (fd^[d+1] φ) l =
      (fd^[d] φ) (K - d) - (fd^[d] φ) 0 := by
    rw [← sum_range_sub (fun l => (fd^[d] φ) l) (K - d)]
    exact sum_congr rfl fun l _ => fd_iter_succ d φ l
  rw [e2]
  have h1 := hφ d (by omega) 0 (by omega)
  have h2 := fd_le_phi hd hφ d (by omega) (K - d) (by omega)
  rw [show K - d + d = K by omega] at h2
  linarith

/-- `Σ D_i U(i) ≥ 0` -/
theorem IU {D : ℕ → ℝ} (hK : d + 1 ≤ K)
    (hM : ∀ e, 1 ≤ e → e ≤ d + 1 → 0 ≤ ∑ i ∈ range (K+1), D i * (i : ℝ) ^ e)
    (hT : ∀ c : ℕ, c < K → 0 ≤ ∑ i ∈ range (K+1), D i * (max ((i : ℝ) - c) 0) ^ (d+1)) :
    0 ≤ ∑ i ∈ range (K+1), D i * Ug d K φ i := by
  simp only [Ug, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm, sum_comm (s := range (K+1)) (t := range K)]
  refine add_nonneg (sum_nonneg fun k hk => ?_) (sum_nonneg fun l hl => ?_)
  · have e : ∑ i ∈ range (K+1), D i * (tc φ k * (i:ℝ) ^ (k+1) / ((k+1).factorial : ℝ)) =
        (tc φ k / ((k+1).factorial : ℝ)) * ∑ i ∈ range (K+1), D i * (i : ℝ) ^ (k+1) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e]
    exact mul_nonneg (div_nonneg (tc_nonneg hd hφ hK (mem_range.mp hk)) (by positivity))
      (hM (k+1) (by omega) (by have := mem_range.mp hk; omega))
  · have e : ∑ i ∈ range (K+1), D i * (tb d K φ l * (max ((i:ℝ) - (l + 1)) 0) ^ (d+1) /
        ((d+1).factorial : ℝ)) = (tb d K φ l / ((d+1).factorial : ℝ)) *
          ∑ i ∈ range (K+1), D i * (max ((i : ℝ) - ((l + 1 : ℕ) : ℝ)) 0) ^ (d+1) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by push_cast; ring
    rw [e]
    by_cases hlb : l + d + 1 ≤ K
    · exact mul_nonneg (div_nonneg (tb_nonneg hd hφ l) (by positivity)) (hT (l+1) (by omega))
    · simp only [tb, if_neg hlb, zero_div, zero_mul, le_refl]

omit hd hφ in
/-- the increments of `U` -/
theorem dU (j : ℕ) : Ug d K φ (j+1) - Ug d K φ j =
    ∑ k ∈ range (d+1), tc φ k * (((j:ℝ) + 1) ^ (k+1) - (j:ℝ) ^ (k+1)) / ((k+1).factorial : ℝ) +
      ∑ l ∈ range K, tb d K φ l * ((max ((j:ℝ) - l) 0) ^ (d+1) - (max ((j:ℝ) - (l + 1)) 0) ^ (d+1)) /
        ((d+1).factorial : ℝ) := by
  simp only [Ug]
  have e1 : ∀ l : ℕ, ((j + 1 : ℕ) : ℝ) - (l + 1) = (j:ℝ) - l := fun l => by push_cast; ring
  simp only [e1]
  rw [add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  push_cast
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

omit hd hφ in
/-- truncated increments: for `l < j` they are increments of powers of `y = j-1-l` -/
theorem trunc_eq {j l : ℕ} (h : l < j) :
    max ((j:ℝ) - l) 0 = ((j - 1 - l : ℕ) : ℝ) + 1 ∧ max ((j:ℝ) - (l + 1)) 0 = ((j - 1 - l : ℕ) : ℝ) := by
  have hc : ((j - 1 - l : ℕ) : ℝ) = (j:ℝ) - 1 - l := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have : (l:ℝ) + 1 ≤ j := by exact_mod_cast h
  constructor
  · rw [max_eq_left (by linarith), hc]; ring
  · rw [max_eq_left (by linarith), hc]; ring

omit hd hφ in
theorem trunc_zero {j l : ℕ} (h : j ≤ l) :
    max ((j:ℝ) - l) 0 = 0 ∧ max ((j:ℝ) - (l + 1)) 0 = 0 := by
  have : (j:ℝ) ≤ l := by exact_mod_cast h
  exact ⟨max_eq_right (by linarith), max_eq_right (by linarith)⟩

/-- lower cell bound `φ_j ≤ U(j+1) - U(j)` -/
theorem cell_lo (hK : d + 1 ≤ K) {j : ℕ} (hj : j ≤ K) : φ j ≤ Ug d K φ (j+1) - Ug d K φ j := by
  rw [dU, taylor_grid hd hφ hj]
  refine add_le_add (sum_le_sum fun k hk => ?_) ?_
  · have h1 := choose_le_pow j k
    have h2 := step_lo (j:ℝ) (by positivity) k
    have h3 := tc_nonneg hd hφ hK (mem_range.mp hk)
    rw [mul_div_assoc]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) h3
  · rw [← sum_range_add_sum_Ico _ (show j ≤ K from hj)]
    have hrest : 0 ≤ ∑ l ∈ Ico j K, tb d K φ l * ((max ((j:ℝ) - l) 0) ^ (d+1) -
        (max ((j:ℝ) - (l + 1)) 0) ^ (d+1)) / ((d+1).factorial : ℝ) := by
      refine sum_nonneg fun l hl => ?_
      obtain ⟨a, b⟩ := trunc_zero (show j ≤ l from (mem_Ico.mp hl).1)
      rw [a, b]; simp
    have hmain : ∑ l ∈ range j, ((j - 1 - l).choose d : ℝ) * tb d K φ l ≤
        ∑ l ∈ range j, tb d K φ l * ((max ((j:ℝ) - l) 0) ^ (d+1) -
          (max ((j:ℝ) - (l + 1)) 0) ^ (d+1)) / ((d+1).factorial : ℝ) := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨a, b⟩ := trunc_eq (mem_range.mp hl)
      rw [a, b]
      have h1 := choose_le_pow (j - 1 - l) d
      have h2 := step_lo ((j - 1 - l : ℕ) : ℝ) (by positivity) d
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (tb_nonneg hd hφ l)
    linarith

/-- upper cell bound `U(j+1) - U(j) ≤ ψ(j+1)` -/
theorem cell_hi (hK : d + 1 ≤ K) (j : ℕ) : Ug d K φ (j+1) - Ug d K φ j ≤ psig d K φ (j+1) := by
  rw [dU]
  simp only [psig]
  refine add_le_add (sum_le_sum fun k hk => ?_) (sum_le_sum fun l hl => ?_)
  · have h2 := step_hi (j:ℝ) (by positivity) k
    have h3 := tc_nonneg hd hφ hK (mem_range.mp hk)
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 h3
  · have e1 : ((j + 1 : ℕ) : ℝ) - (l + 1) = (j:ℝ) - l := by push_cast; ring
    rw [e1, mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (tb_nonneg hd hφ l)
    rcases Nat.lt_or_ge l j with h | h
    · obtain ⟨a, b⟩ := trunc_eq h
      rw [a, b]
      exact step_hi _ (by positivity) d
    · obtain ⟨a, b⟩ := trunc_zero h
      rw [a, b]; simp; positivity

/-- `ψ(x) ≤ φ(x+d)` in the bulk -/
theorem psi_bulk (hK : d + 1 ≤ K) {x : ℕ} (hx : x + d ≤ K) : psig d K φ x ≤ φ (x + d) := by
  rw [taylor_grid hd hφ hx]
  simp only [psig]
  refine add_le_add (sum_le_sum fun k hk => ?_) ?_
  · have hk' := mem_range.mp hk
    have h1 := pow_le_choose_add x k
    have h2 : ((x + k).choose k : ℝ) ≤ ((x + d).choose k : ℝ) := by
      exact_mod_cast Nat.choose_le_choose k (by omega)
    rw [mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (tc_nonneg hd hφ hK hk')
  · rw [← sum_range_add_sum_Ico _ (show x ≤ K by omega),
      ← sum_range_add_sum_Ico _ (show x ≤ x + d by omega)]
    have hrest1 : ∑ l ∈ Ico x K, tb d K φ l * (max ((x:ℝ) - (l + 1)) 0) ^ d /
        (d.factorial : ℝ) = 0 := by
      refine sum_eq_zero fun l hl => ?_
      have : (x:ℝ) ≤ l := by exact_mod_cast (mem_Ico.mp hl).1
      rw [max_eq_right (by linarith), zero_pow (by omega)]; simp
    have hrest2 : 0 ≤ ∑ l ∈ Ico x (x + d), ((x + d - 1 - l).choose d : ℝ) * tb d K φ l :=
      sum_nonneg fun l _ => mul_nonneg (by positivity) (tb_nonneg hd hφ l)
    have hmain : ∑ l ∈ range x, tb d K φ l * (max ((x:ℝ) - (l + 1)) 0) ^ d / (d.factorial : ℝ) ≤
        ∑ l ∈ range x, ((x + d - 1 - l).choose d : ℝ) * tb d K φ l := by
      refine sum_le_sum fun l hl => ?_
      have hl' := mem_range.mp hl
      obtain ⟨-, b⟩ := trunc_eq hl'
      rw [b]
      have h1 := pow_le_choose_add (x - 1 - l) d
      rw [show x - 1 - l + d = x + d - 1 - l by omega] at h1
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (tb_nonneg hd hφ l)
    linarith

theorem psi_mono {x y : ℕ} (hK : d + 1 ≤ K) (h : x ≤ y) : psig d K φ x ≤ psig d K φ y := by
  simp only [psig]
  have hxy : (x:ℝ) ≤ y := by exact_mod_cast h
  refine add_le_add (sum_le_sum fun k hk => ?_) (sum_le_sum fun l _ => ?_)
  · rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (tc_nonneg hd hφ hK (mem_range.mp hk))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxy k) (by positivity)
  · rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (tb_nonneg hd hφ l)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (by linarith) le_rfl) d) (by positivity)

/-- the top bound `ψ(K) ≤ (2^d + (2d)^d) φ(K)` -/
theorem psi_top (hK : 2 * d + 2 ≤ K) : psig d K φ K ≤ (2 ^ d + (2 * d : ℝ) ^ d) * φ K := by
  have hK1 : d + 1 ≤ K := by omega
  have hT := taylor_grid hd hφ (le_refl K)
  have hA : 0 ≤ ∑ k ∈ range (d+1), (K.choose k : ℝ) * tc φ k :=
    sum_nonneg fun k hk => mul_nonneg (by positivity) (tc_nonneg hd hφ hK1 (mem_range.mp hk))
  have hB : 0 ≤ ∑ l ∈ range K, ((K - 1 - l).choose d : ℝ) * tb d K φ l :=
    sum_nonneg fun l _ => mul_nonneg (by positivity) (tb_nonneg hd hφ l)
  have h1 : ∑ k ∈ range (d+1), tc φ k * (K : ℝ) ^ k / (k.factorial : ℝ) ≤
      2 ^ d * ∑ k ∈ range (d+1), (K.choose k : ℝ) * tc φ k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    have a := pow_le_two_pow_choose (Y := K) (k := k) (by omega)
    have b : (2:ℝ) ^ k ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    have c := tc_nonneg hd hφ hK1 hk'
    rw [mul_div_assoc]
    calc tc φ k * ((K:ℝ) ^ k / (k.factorial : ℝ)) ≤ tc φ k * (2 ^ k * (K.choose k : ℝ)) :=
          mul_le_mul_of_nonneg_left a c
      _ ≤ tc φ k * (2 ^ d * (K.choose k : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (by positivity)) c
      _ = 2 ^ d * ((K.choose k : ℝ) * tc φ k) := by ring
  have h2 : ∑ l ∈ range K, tb d K φ l * (max ((K:ℝ) - (l + 1)) 0) ^ d / (d.factorial : ℝ) ≤
      2 ^ d * ∑ l ∈ range K, ((K - 1 - l).choose d : ℝ) * tb d K φ l +
        (2 * d : ℝ) ^ d * ∑ l ∈ range K, tb d K φ l := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    have hl' := mem_range.mp hl
    obtain ⟨-, b⟩ := trunc_eq hl'
    rw [b]
    have t0 := tb_nonneg hd hφ l
    have hf : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero d)
    rcases le_total (2 * d) (K - 1 - l) with h | h
    · have a := pow_le_two_pow_choose (Y := K - 1 - l) (k := d) h
      have : 0 ≤ (2 * d : ℝ) ^ d * tb d K φ l := by positivity
      rw [mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_left a t0]
    · have a : ((K - 1 - l : ℕ) : ℝ) ^ d / (d.factorial : ℝ) ≤ (2 * d : ℝ) ^ d := by
        rw [div_le_iff₀ (by linarith)]
        have : ((K - 1 - l : ℕ) : ℝ) ≤ 2 * d := by exact_mod_cast h
        have := pow_le_pow_left₀ (by positivity) this d
        nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 * d by positivity) d]
      have : 0 ≤ 2 ^ d * (((K - 1 - l).choose d : ℝ) * tb d K φ l) := by positivity
      rw [mul_div_assoc]
      nlinarith [mul_le_mul_of_nonneg_left a t0]
  have h3 := sum_tb_le hd hφ hK1
  have hp : 0 ≤ (2 * d : ℝ) ^ d := by positivity
  have := mul_le_mul_of_nonneg_left h3 hp
  simp only [psig]
  rw [hT] at this ⊢
  nlinarith

omit hd hφ in
/-- per-cell inequality -/
theorem cell_ineq {κ a b u s : ℝ} (hκ : |κ| ≤ 1) (hab : a ≤ b) (hau : a ≤ u) (hus : u ≤ s) :
    κ * u - (s - a) - (b - a) ≤ max κ 0 * a - max (-κ) 0 * b := by
  have hk := abs_le.mp hκ
  rcases le_total 0 κ with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_right h, max_eq_left (by linarith)]; nlinarith

omit hd hφ in
/-- the constant -/
def Cd (d : ℕ) : ℝ := 2 + d + d * (2 ^ d + (2 * d : ℝ) ^ d)

omit hd hφ in
theorem Cd_nonneg (d : ℕ) : 0 ≤ Cd d := by simp only [Cd]; positivity

/-- **degree-`n` discrete local-utility bound** -/
theorem disc_n (hK : 2 * d + 2 ≤ K) {D κ : ℕ → ℝ}
    (hsum : ∑ i ∈ range (K+1), D i = 0)
    (hM : ∀ e, 1 ≤ e → e ≤ d + 1 → 0 ≤ ∑ i ∈ range (K+1), D i * (i : ℝ) ^ e)
    (hT : ∀ c : ℕ, c < K → 0 ≤ ∑ i ∈ range (K+1), D i * (max ((i : ℝ) - c) 0) ^ (d+1))
    (hκ : ∀ j, κ j = -∑ i ∈ range (j+1), D i) (hκ1 : ∀ j < K, |κ j| ≤ 1) :
    -(Cd d) * φ K ≤ ∑ j ∈ range K, (max (κ j) 0 * φ j - max (-κ j) 0 * φ (j+1)) := by
  have hK1 : d + 1 ≤ K := by omega
  set U := Ug d K φ
  set ψ := psig d K φ
  -- Abel summation
  have habel : ∑ j ∈ range K, κ j * (U (j+1) - U j) = ∑ i ∈ range (K+1), D i * U i := by
    have hA := RmMain.abel_swap D (fun j => U (j+1) - U j) K
    rw [hsum] at hA
    have e : ∀ i ∈ range (K+1), D i * ∑ j ∈ range i, (U (j+1) - U j) = D i * U i - D i * U 0 :=
      fun i _ => by rw [sum_range_sub (fun j => U j) i]; ring
    rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, hsum, zero_mul, sub_zero] at hA
    rw [hA]; exact sum_congr rfl fun j _ => by rw [hκ j]; ring
  have hI : 0 ≤ ∑ j ∈ range K, κ j * (U (j+1) - U j) := by
    rw [habel]; exact IU hd hφ hK1 hM hT
  -- per cell
  have hcell : ∀ j ∈ range K, κ j * (U (j+1) - U j) - (ψ (j+1) - φ j) - (φ (j+1) - φ j) ≤
      max (κ j) 0 * φ j - max (-κ j) 0 * φ (j+1) := by
    intro j hj
    have hj' := mem_range.mp hj
    exact cell_ineq (hκ1 j hj') (phi_mono hd hφ (Nat.le_succ j) hj')
      (cell_lo hd hφ hK1 hj'.le) (cell_hi hd hφ hK1 j)
  have hs := sum_le_sum hcell
  rw [sum_sub_distrib, sum_sub_distrib] at hs
  -- the error sum
  have hφ1 : ∑ j ∈ range K, (φ (j+1) - φ j) = φ K - φ 0 := sum_range_sub φ K
  have herr : ∑ j ∈ range K, (ψ (j+1) - φ j) ≤ (φ K - φ 0) + (d + d * (2 ^ d + (2 * d : ℝ) ^ d)) * φ K := by
    have e : ∑ j ∈ range K, (ψ (j+1) - φ j) =
        ∑ j ∈ range K, (ψ (j+1) - φ (j+1)) + ∑ j ∈ range K, (φ (j+1) - φ j) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [e, hφ1]
    have hsplit : ∑ j ∈ range K, (ψ (j+1) - φ (j+1)) =
        ∑ j ∈ range (K - d), (ψ (j+1) - φ (j+1)) +
          ∑ m ∈ range d, (ψ (K - d + m + 1) - φ (K - d + m + 1)) := by
      conv_lhs => rw [show K = (K - d) + d by omega]
      rw [sum_range_add]
    have hbulk : ∑ j ∈ range (K - d), (ψ (j+1) - φ (j+1)) ≤ d * φ K := by
      have h1 : ∑ j ∈ range (K - d), (ψ (j+1) - φ (j+1)) ≤
          ∑ j ∈ range (K - d), (φ (j + 1 + d) - φ (j+1)) :=
        sum_le_sum fun j hj => by
          have := psi_bulk hd hφ hK1 (x := j+1) (by have := mem_range.mp hj; omega)
          linarith
      have h2 := sum_shift (fun x => φ (x+1)) d (K - d)
      have h3 : ∑ i ∈ range d, (φ (K - d + i + 1) - φ (i + 1)) ≤ ∑ i ∈ range d, φ K :=
        sum_le_sum fun i hi => by
          have hi' := mem_range.mp hi
          have := phi_mono hd hφ (show K - d + i + 1 ≤ K by omega) le_rfl
          have := phi_nonneg hd hφ (show i + 1 ≤ K by omega)
          linarith
      rw [sum_const, card_range, nsmul_eq_mul] at h3
      have e4 : ∑ j ∈ range (K - d), (φ (j + 1 + d) - φ (j+1)) =
          ∑ x ∈ range (K - d), (φ (x + d + 1) - φ (x + 1)) :=
        sum_congr rfl fun j _ => by rw [show j + 1 + d = j + d + 1 by ring]
      rw [e4, h2] at h1
      linarith
    have htop : ∑ m ∈ range d, (ψ (K - d + m + 1) - φ (K - d + m + 1)) ≤
        d * ((2 ^ d + (2 * d : ℝ) ^ d) * φ K) := by
      have h1 : ∀ m ∈ range d, ψ (K - d + m + 1) - φ (K - d + m + 1) ≤
          (2 ^ d + (2 * d : ℝ) ^ d) * φ K := by
        intro m hm
        have hm' := mem_range.mp hm
        have a := psi_mono hd hφ hK1 (show K - d + m + 1 ≤ K by omega)
        have b := psi_top hd hφ hK
        have c := phi_nonneg hd hφ (show K - d + m + 1 ≤ K by omega)
        linarith
      have := sum_le_sum h1
      rw [sum_const, card_range, nsmul_eq_mul] at this
      exact this
    rw [hsplit]
    nlinarith
  have hφ0 := phi_nonneg hd hφ (Nat.zero_le K)
  have hφK := phi_nonneg hd hφ (le_refl K)
  rw [hφ1] at hs
  simp only [Cd]
  nlinarith

end main

end RmDeg
end

#print axioms RmDeg.dtaylor
#print axioms RmDeg.disc_n
