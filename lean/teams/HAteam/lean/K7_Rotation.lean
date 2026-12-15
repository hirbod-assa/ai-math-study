/-
K7. Lemma `limits:lem:rot` (Irrational increments), paper/sec_limits.tex lines 102-110.

Note's statement: "Let (a_n) be a real sequence with a_{n+1} - a_n -> alpha, where alpha is irrational.
Then limsup_n frac(a_n) = 1."

Lean: `rot_frequently` : for every delta > 0, frac(a_k) > 1 - delta for infinitely many k
(`∃ᶠ k in atTop`), and `rot_limsup` : `limsup (fun k => Int.fract (a k)) atTop = 1`, which is the
note's statement verbatim (sequence indexed by ℕ, frac = `Int.fract`).

The Lean proof does NOT follow the note's proof (which uses Kronecker's density theorem and a
covering of the circle by N arcs). It uses Dirichlet's approximation theorem (Mathlib
`Real.exists_int_int_abs_mul_sub_le`): pick integers q >= 1, p with 0 < |q alpha - p| = |gamma| < delta/2
(gamma != 0 because alpha is irrational); along the subsequence a_{s + j q} minus j p, the steps lie
between gamma/2 and 3 gamma/2 once the increments are within |gamma|/(2q) of alpha, so the walk
crosses the arc (1 - delta, 1) mod 1 without jumping over it. Only the statement is compared with
the note, not the proof.
-/
import Mathlib

open Filter Topology

namespace HAteam.K7

/-- A walk with steps in [e, d], e > 0, started at or below T, has a point in (T, T + d]. -/
theorem crossing (c : ℕ → ℝ) (d e : ℝ) (he : 0 < e)
    (hstep : ∀ j, e ≤ c (j + 1) - c j ∧ c (j + 1) - c j ≤ d) (T : ℝ) (hT : c 0 ≤ T) :
    ∃ j, T < c j ∧ c j ≤ T + d := by
  have hgrow : ∀ j : ℕ, c 0 + j * e ≤ c j := by
    intro j
    induction j with
    | zero => simp
    | succ k ih => push_cast; linarith [(hstep k).1]
  have hex : ∃ j, T < c j := by
    obtain ⟨j, hj⟩ := exists_nat_gt ((T - c 0) / e)
    refine ⟨j, ?_⟩
    have := hgrow j
    rw [div_lt_iff₀ he] at hj
    linarith
  classical
  set j0 := Nat.find hex with hj0
  have hspec : T < c j0 := Nat.find_spec hex
  have hj0pos : j0 ≠ 0 := by
    intro h
    rw [h] at hspec
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0pos
  have hmin : ¬ T < c k := Nat.find_min hex (by omega)
  refine ⟨j0, hspec, ?_⟩
  rw [hk] at hspec ⊢
  linarith [(hstep k).2, not_lt.mp hmin]

/-- If m + 1 - delta < x < m + 1 with delta <= 1, then frac x > 1 - delta. -/
theorem fract_gt (x δ : ℝ) (m : ℤ) (hδ : δ ≤ 1) (h1 : (m : ℝ) + 1 - δ < x) (h2 : x < m + 1) :
    1 - δ < Int.fract x := by
  have hfl : ⌊x⌋ = m := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  rw [Int.fract, hfl]; linarith

/-- |a_{s+q} - a_s - q alpha| <= q eps when every increment from s on is within eps of alpha. -/
theorem block_error (a : ℕ → ℝ) (α ε : ℝ) (s q : ℕ)
    (h : ∀ m, s ≤ m → |a (m + 1) - a m - α| ≤ ε) :
    |a (s + q) - a s - q * α| ≤ q * ε := by
  have hsum : a (s + q) - a s - q * α = ∑ i ∈ Finset.range q, (a (s + i + 1) - a (s + i) - α) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have := Finset.sum_range_sub (fun i => a (s + i)) q
    simp only [add_zero] at this
    rw [show (∑ i ∈ Finset.range q, (a (s + i + 1) - a (s + i)))
        = ∑ i ∈ Finset.range q, (a (s + (i + 1)) - a (s + i)) from rfl, this]
  rw [hsum]
  calc |∑ i ∈ Finset.range q, (a (s + i + 1) - a (s + i) - α)|
      ≤ ∑ i ∈ Finset.range q, |a (s + i + 1) - a (s + i) - α| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range q, ε := Finset.sum_le_sum (fun i _ => h _ (by omega))
    _ = q * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- `limits:lem:rot`, frequently form, for 0 < delta < 1. -/
theorem rot_frequently_aux (a : ℕ → ℝ) (α : ℝ) (hα : Irrational α)
    (ha : Tendsto (fun n => a (n + 1) - a n) atTop (𝓝 α)) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ᶠ k in atTop, 1 - δ < Int.fract (a k) := by
  -- Dirichlet
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  obtain ⟨p, k, hk0, -, hkp⟩ := Real.exists_int_int_abs_mul_sub_le α hnpos
  set γ := (k : ℝ) * α - p with hγ
  have hγne : γ ≠ 0 := ((hα.intCast_mul hk0.ne').sub_intCast p).ne_zero
  have hγpos : 0 < |γ| := abs_pos.mpr hγne
  have hγsmall : |γ| < δ / 2 := by
    have h1 : (1 : ℝ) / (n + 1) < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      rw [div_lt_iff₀ hδ0] at hn
      nlinarith
    linarith
  -- q = k as a natural number
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = q := ⟨k.toNat, (Int.toNat_of_nonneg hk0.le).symm⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast hk0
  push_cast at hγ
  -- closeness of increments
  set ε := |γ| / (2 * q) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp ha ε hεpos
  rw [Filter.frequently_atTop]
  intro N
  set s := max N N0 with hs
  have hclose : ∀ m, s ≤ m → |a (m + 1) - a m - α| ≤ ε := by
    intro m hm
    have := hN0 m (le_trans (le_max_right _ _) hm)
    rw [Real.dist_eq] at this
    exact this.le
  set c : ℕ → ℝ := fun j => a (s + j * q) - j * p with hc
  have hqε : (q : ℝ) * ε = |γ| / 2 := by rw [hε]; field_simp
  have hstep : ∀ j, |c (j + 1) - c j - γ| ≤ |γ| / 2 := by
    intro j
    have := block_error a α ε (s + j * q) q (fun m hm => hclose m (by omega))
    rw [hqε] at this
    have e : c (j + 1) - c j - γ = a (s + j * q + q) - a (s + j * q) - q * α := by
      simp only [hc, hγ]
      rw [show s + (j + 1) * q = s + j * q + q by ring]
      push_cast; ring
    rw [e]; exact this
  have hfr : ∀ j, Int.fract (a (s + j * q)) = Int.fract (c j) := by
    intro j
    have : a (s + j * q) = c j + ((j * p : ℤ) : ℝ) := by simp only [hc]; push_cast; ring
    rw [this, Int.fract_add_intCast]
  have hidx : ∀ j, N ≤ s + j * q := fun j => le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  rcases lt_or_gt_of_ne hγne with hneg | hpos
  · -- gamma < 0: the walk -c goes up
    have habs : |γ| = -γ := abs_of_neg hneg
    have hst : ∀ j, -γ / 2 ≤ (-c (j + 1)) - (-c j) ∧ (-c (j + 1)) - (-c j) ≤ 3 * (-γ) / 2 := by
      intro j
      have := abs_le.mp (hstep j)
      rw [habs] at this
      constructor <;> linarith [this.1, this.2]
    obtain ⟨j, hj1, hj2⟩ := crossing (fun j => -c j) (3 * (-γ) / 2) (-γ / 2) (by linarith) hst
      (-(⌊c 0⌋ : ℝ)) (by simp only [neg_le_neg_iff]; exact Int.floor_le _)
    refine ⟨s + j * q, hidx j, ?_⟩
    rw [hfr j]
    apply fract_gt (c j) δ (⌊c 0⌋ - 1) hδ1.le
    · push_cast; linarith
    · push_cast; linarith
  · -- gamma > 0
    have habs : |γ| = γ := abs_of_pos hpos
    have hst : ∀ j, γ / 2 ≤ c (j + 1) - c j ∧ c (j + 1) - c j ≤ 3 * γ / 2 := by
      intro j
      have := abs_le.mp (hstep j)
      rw [habs] at this
      constructor <;> linarith [this.1, this.2]
    obtain ⟨j, hj1, hj2⟩ := crossing c (3 * γ / 2) (γ / 2) (by linarith) hst
      ((⌊c 0⌋ : ℝ) + 2 - δ) (by linarith [Int.lt_floor_add_one (c 0)])
    refine ⟨s + j * q, hidx j, ?_⟩
    rw [hfr j]
    apply fract_gt (c j) δ (⌊c 0⌋ + 1) hδ1.le
    · push_cast; linarith
    · push_cast; linarith

/-- `limits:lem:rot`, frequently form: for every delta > 0, frac(a_k) > 1 - delta infinitely often. -/
theorem rot_frequently (a : ℕ → ℝ) (α : ℝ) (hα : Irrational α)
    (ha : Tendsto (fun n => a (n + 1) - a n) atTop (𝓝 α)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ᶠ k in atTop, 1 - δ < Int.fract (a k) := by
  have h := rot_frequently_aux a α hα ha (min δ (1 / 2)) (lt_min hδ (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  exact h.mono (fun k hk => lt_of_le_of_lt (by linarith [min_le_left δ (1 / 2)]) hk)

/-- `limits:lem:rot`: limsup_n frac(a_n) = 1. -/
theorem rot_limsup (a : ℕ → ℝ) (α : ℝ) (hα : Irrational α)
    (ha : Tendsto (fun n => a (n + 1) - a n) atTop (𝓝 α)) :
    limsup (fun k => Int.fract (a k)) atTop = 1 := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k => Int.fract (a k)) :=
    isBoundedUnder_of ⟨1, fun k => (Int.fract_lt_one _).le⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k => Int.fract (a k)) :=
    (isBoundedUnder_of ⟨0, fun k => Int.fract_nonneg _⟩).isCoboundedUnder_le
  apply le_antisymm
  · exact limsup_le_of_le hcobdd (Eventually.of_forall (fun k => (Int.fract_lt_one _).le))
  · apply le_of_forall_pos_lt_add
    intro δ hδ
    have h := rot_frequently a α hα ha (δ / 2) (by positivity)
    have := le_limsup_of_frequently_le (h.mono (fun k hk => hk.le)) hbdd
    linarith

end HAteam.K7
