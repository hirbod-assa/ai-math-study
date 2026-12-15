/-
dep:mid:thm. A geometric mixture of uniforms on dyadic intervals obeys
midpoint dominance but violates the weighted inequality at 48. A Pareto
tail replacement preserves those properties.

Part A (copied from earlier work, module DepMid in codex2/B/dep_mid_thm.lean):
`tau` is the document's half squared positive part, `cellCDF` is the
conditional uniform convolution formula, and `weightedTail48` evaluates
the resulting finite sum. `exact_at_48` gives the exact arithmetic of
the two probabilities at 48. The real-variable facts behind the midpoint
argument and the Pareto splice are proved as `xG_bounds`,
`Gcell_double`, `step1_low`, `step1_high`, `splice_join`,
`splice_dominates`, `pareto_increment`, `splice_tail_midpoint`,
`splice_regular_variation`, `splice_index_at_two`.

Part B (new, this file):
- the mixture law is modelled through its survival function
  `lawTail x = ∑' k, (1/2)^(k+1) * unifTail (x / 2^k - 1)`, where
  `unifTail` is the survival function of a (0,1)-uniform variable; this
  equals the conditional decomposition `P(X>x) = ∑_k P(K=k) P(U > x/2^k - 1)`.
- `lawTail_48` proves P(X > 48) = 3/128 by the geometric series over K.
- `weightedProb48` is the document's decomposition of
  P(X₁/4 + 3X₂/4 > 48) as the event {K₁≥8 or K₂≥8} plus the 64 cells
  with K₁,K₂ < 8; `weightedProb48_eq` proves it equals 8903/393216.
- `stairDensity` is the staircase density (1/2)·4^{-k} on [2^k, 2^{k+1});
  `stairDensity_noninc` proves it is non-increasing on [1, ∞), and
  `stairDensity_cell` checks it equals (1/2)·4^{-k} on each cell.

Differences from the document:
- The full random-variable/measure-theoretic construction (independent
  uniforms, coupling of two copies) is NOT formalised. The probabilities
  are modelled by their explicit survival/CDF formulas from the proof.
- The rectangle-overlap derivation of `cellCDF` (that the tau formula is
  the normalised area of {w₁u₁ + w₂u₂ ≤ z} in the unit square) is NOT
  formalised; `cellCDF` is taken as the defining formula for the cell
  conditional CDF, exactly as written in depP:mid.
- The midpoint condition (X₁+X₂)/2 ≤_st X as a stochastic-dominance
  statement about laws is NOT formalised; only the real-variable
  sublemmas (Step 1 identities, doubling recurrence step, splice
  midpoint) are proved.
- All exact rationals agree with the document.
-/
import Mathlib

open Filter Topology

open scoped BigOperators

namespace DepMid
set_option maxHeartbeats 1000000

/-- the document's `tau`: half the squared positive part -/
def tau (x : ℚ) := (max x 0)^2 / 2

/-- conditional CDF at 48 of `w₁U₁ + w₂U₂` for uniform `U₁,U₂`, one dyadic cell -/
def cellCDF (j k : ℕ) : ℚ :=
  let w₁ : ℚ := 2^j / 4
  let w₂ : ℚ := 3 * 2^k / 4
  let z := 48 - w₁ - w₂
  (tau z - tau (z - w₁) - tau (z - w₂) + tau (z - w₁ - w₂)) / (w₁ * w₂)

/-- the simplified finite sum for P(X₁/4 + 3X₂/4 > 48), after cancelling the
    geometric tail `(1 - 2⁻⁸)²` -/
def weightedTail48 : ℚ :=
  1 - ∑ j ∈ Finset.range 8, ∑ k ∈ Finset.range 8,
    cellCDF j k / 2^(j+k+2)

theorem exact_at_48 :
    weightedTail48 = 8903 / 393216 ∧
    1 / 2^(5+1) * (3 - 48 / 2^5 : ℚ) = 3 / 128 ∧
    weightedTail48 < 3 / 128 := by
  norm_num [weightedTail48, Finset.sum_range_succ, cellCDF, tau, max_def]

theorem deficit_at_48 : (3/128 : ℚ) - 8903/393216 = 313/393216 := by norm_num

theorem midpoint_step {d d' correction : ℝ} (hd : 0 ≤ d)
    (hc : 0 ≤ correction) (recurrence : d' = d / 4 + correction / 2) : 0 ≤ d' := by
  linarith

/-- the document's survival function on the cell `[2^k, 2^{k+1})` -/
noncomputable def Gcell (k : ℕ) (x : ℝ) : ℝ := (1/2 : ℝ)^(k+1) * (3 - x / 2^k)

theorem xG_eq (k : ℕ) (x : ℝ) : x * Gcell k x = (x / 2^k) * (3 - x / 2^k) / 2 := by
  unfold Gcell
  have h : (0:ℝ) < 2^k := by positivity
  rw [one_div_pow, pow_succ]
  field_simp

theorem xG_bounds (y : ℝ) (h1 : 1 ≤ y) (h2 : y ≤ 2) :
    1 ≤ y * (3 - y) / 2 ∧ y * (3 - y) / 2 ≤ 9/8 := by
  constructor <;> nlinarith [sq_nonneg (y - 3/2)]

theorem Gcell_double (k : ℕ) (x : ℝ) : Gcell (k+1) (2*x) = Gcell k x / 2 := by
  unfold Gcell
  have h : (0:ℝ) < 2^k := by positivity
  rw [pow_succ 2 k]
  field_simp
  ring

theorem step1_low (t : ℝ) (h1 : 1 ≤ t) (h2 : t ≤ 3/2) :
    1 - (2*t-2)^2/8 - (3-t)/2 = (t-1)*(2-t)/2 ∧ 0 ≤ (t-1)*(2-t)/2 := by
  constructor
  · ring
  · have : 0 ≤ (t-1)*(2-t) := mul_nonneg (by linarith) (by linarith)
    linarith

theorem step1_high (t : ℝ) :
    1 - ((2*t-2)^2/8 - 3/16*(2*t-3)^2) - (3-t)/2 = 1/8 + (t-3/2)^2/4 ∧
      0 < 1/8 + (t-3/2)^2/4 := by
  constructor
  · ring
  · positivity

theorem splice_join :
    Gcell 8 384 = (9/8) / 384 ∧ (1/2 : ℝ)^(8+1) / 2^8 = (9/8) / 384^2 ∧
      (1/2 : ℝ) * (1/4)^8 = (9/8) / 384^2 := by
  unfold Gcell; norm_num

theorem splice_dominates (k : ℕ) (x : ℝ) (hx0 : 0 < x) (h1 : 2^k ≤ x) (h2 : x ≤ 2^(k+1)) :
    Gcell k x ≤ (9/8) / x := by
  have hk : (0:ℝ) < 2^k := by positivity
  have hy1 : 1 ≤ x / 2^k := (one_le_div hk).mpr h1
  have hy2 : x / 2^k ≤ 2 := by
    rw [div_le_iff₀ hk]; rw [pow_succ] at h2; linarith
  have hb := (xG_bounds _ hy1 hy2).2
  rw [← xG_eq] at hb
  rw [le_div_iff₀ hx0]; linarith

theorem pareto_increment (c u x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxu : x < u) :
    c * x / u^2 ≤ c / (u - x) - c / u := by
  have hu : 0 < u := lt_of_le_of_lt hx hxu
  have hux : 0 < u - x := by linarith
  have : c / (u - x) - c / u = c * x / (u * (u - x)) := by field_simp; ring
  rw [this]
  apply div_le_div_of_nonneg_left (mul_nonneg hc hx) (mul_pos hu hux)
  nlinarith

theorem splice_tail_midpoint (t : ℝ) (ht : 384 ≤ t) :
    (9/8) / t < (1 - (1 - (9/8)/(2*t))^2) + 2 * ((9/8) / (2*t)^2 * (3/4)) := by
  have htp : 0 < t := by linarith
  have key : (1 - (1 - (9/8)/(2*t))^2) + 2 * ((9/8) / (2*t)^2 * (3/4)) - (9/8)/t
      = (9/8) * (3/2 - 9/8) / (2*t)^2 := by
    field_simp; ring
  have : 0 < (9/8 : ℝ) * (3/2 - 9/8) / (2*t)^2 := by positivity
  linarith

theorem splice_regular_variation (G : ℝ → ℝ)
    (tail : ∀ x : ℝ, 384 ≤ x → G x = (9 / 8) / x) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun x : ℝ => G (u * x) / G x) atTop (nhds (u ^ (-1 : ℝ))) := by
  rw [Real.rpow_neg_one]
  have he : (fun x : ℝ => G (u * x) / G x) =ᶠ[atTop] (fun _ => u⁻¹) := by
    filter_upwards [eventually_ge_atTop (max 384 (384 / u))] with x hx
    have hx₀ : 384 ≤ x := (le_max_left _ _).trans hx
    have hx₁ : 384 ≤ u * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hu).mp ((le_max_right _ _).trans hx)
    rw [tail x hx₀, tail (u * x) hx₁]
    have hn : x ≠ 0 := by linarith
    field_simp
  exact tendsto_const_nhds.congr' he.symm

theorem splice_index_at_two (G : ℝ → ℝ)
    (tail : ∀ x : ℝ, 384 ≤ x → G x = (9 / 8) / x) :
    ¬ Tendsto (fun x : ℝ => G (2 * x) / G x) atTop (nhds 2) := by
  intro h
  have ht := splice_regular_variation G tail 2 (by norm_num)
  rw [Real.rpow_neg_one] at ht
  have hh := tendsto_nhds_unique ht h
  norm_num at hh

end DepMid

/-! ## Part B: the mixture law, exact probabilities, and the staircase density -/

namespace DepMid

open scoped Interval

/-- the probability mass `P(K = k) = 2^{-(k+1)}` -/
noncomputable def pk (k : ℕ) : ℝ := (1/2 : ℝ)^(k+1)

/-- survival function `P(U > t)` of a random variable uniform on `(0,1)` -/
noncomputable def unifTail (t : ℝ) : ℝ := min 1 (max 0 (1 - t))

/-- the mixture survival function `P(X > x)` from the conditional decomposition -/
noncomputable def lawTail (x : ℝ) : ℝ :=
  ∑' k : ℕ, pk k * unifTail (x / (2:ℝ)^k - 1)

lemma unifTail_eq_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : unifTail t = 1 - t := by
  unfold unifTail
  rw [max_eq_right (by linarith : 0 ≤ 1 - t)]
  rw [min_eq_right (by linarith : 1 - t ≤ 1)]

lemma unifTail_of_nonpos {t : ℝ} (ht : t ≤ 0) : unifTail t = 1 := by
  unfold unifTail
  rw [max_eq_right (by linarith : 0 ≤ 1 - t)]
  rw [min_eq_left (by linarith : 1 ≤ 1 - t)]

lemma unifTail_of_one_le {t : ℝ} (ht : 1 ≤ t) : unifTail t = 0 := by
  unfold unifTail
  rw [max_eq_left (by linarith : 1 - t ≤ 0)]
  rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

lemma unifTail_nonneg (t : ℝ) : 0 ≤ unifTail t := by
  unfold unifTail
  exact le_min (by norm_num : (0:ℝ) ≤ 1) (le_max_left 0 (1 - t))

lemma unifTail_le_one (t : ℝ) : unifTail t ≤ 1 := by
  unfold unifTail
  exact min_le_left _ _

/-- the uniform tail agrees with the integral of the constant density `1` over `(t,1)` -/
lemma unifTail_eq_integral {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    unifTail t = ∫ x in t..(1:ℝ), (1:ℝ) := by
  rw [intervalIntegral.integral_const]
  rw [unifTail_eq_one_sub h0 h1]
  ring

lemma summable_pk : Summable pk := by
  unfold pk
  apply Summable.of_nonneg_of_le (fun k => by positivity) ?_ (summable_geometric_two.mul_left (1/2 : ℝ))
  intro k
  rw [pow_succ]
  nlinarith [sq_nonneg ((1/2 : ℝ)^k)]

lemma pk_tail_six : (∑' k : ℕ, pk (k + 6)) = (1/64 : ℝ) := by
  unfold pk
  have hfun : (fun k : ℕ => (1/2 : ℝ)^(k+7)) = fun k => ((1/2 : ℝ)^7 * (1/2 : ℝ)^k) := by
    funext k
    rw [pow_add, mul_comm]
  calc
    (∑' k : ℕ, (1/2 : ℝ)^(k+7)) = ∑' k : ℕ, ((1/2 : ℝ)^7 * (1/2 : ℝ)^k) := by rw [hfun]
    _ = (1/2 : ℝ)^7 * ∑' k : ℕ, (1/2 : ℝ)^k := by rw [summable_geometric_two.tsum_mul_left]
    _ = (1/64 : ℝ) := by rw [tsum_geometric_two]; norm_num

lemma unifTail_k6 : ∀ k : ℕ, unifTail (48 / (2:ℝ)^(k+6) - 1) = 1 := by
  intro k
  apply unifTail_of_nonpos
  have hpow : 48 ≤ (2:ℝ)^(k+6) := by
    rw [pow_add]
    have h6 : (2:ℝ)^6 = 64 := by norm_num
    have hk : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    nlinarith
  have hd : 0 < (2:ℝ)^(k+6) := by positivity
  rw [sub_nonpos]
  exact (div_le_one hd).2 hpow

/-- P(X > 48) = 3/128, by summing the geometric mixture over K -/
theorem lawTail_48 : lawTail 48 = (3/128 : ℝ) := by
  unfold lawTail
  let f : ℕ → ℝ := fun k => pk k * unifTail (48 / (2:ℝ)^k - 1)
  have hf_nonneg : ∀ k, 0 ≤ f k := by
    intro k
    dsimp [f]
    exact mul_nonneg (by dsimp [pk]; positivity) (unifTail_nonneg _)
  have hf_le : ∀ k, f k ≤ pk k := by
    intro k
    dsimp [f]
    have hp : 0 ≤ pk k := by dsimp [pk]; positivity
    simpa using mul_le_mul_of_nonneg_left (unifTail_le_one _) hp
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nonneg hf_le summable_pk
  have hdecomp := hf_sum.sum_add_tsum_nat_add 6
  have hf0 : (∑ k ∈ Finset.range 6, f k) = (1/128 : ℝ) := by
    dsimp [f, pk, unifTail]
    norm_num [Finset.sum_range_succ]
  have htail : (∑' k : ℕ, f (k + 6)) = (1/64 : ℝ) := by
    have hfun : (fun k : ℕ => f (k + 6)) = fun k => pk (k + 6) := by
      funext k
      dsimp [f]
      rw [unifTail_k6 k]
      simp
    rw [hfun]
    exact pk_tail_six
  rw [← hdecomp, hf0, htail]
  norm_num

/-- the document's decomposition of P(X₁/4 + 3X₂/4 > 48):
    the event {K₁ ≥ 8 or K₂ ≥ 8} plus the 64 cells with K₁,K₂ < 8 -/
noncomputable def weightedProb48 : ℝ :=
  1 - (255/256 : ℝ)^2 +
    ∑ j ∈ Finset.range 8, ∑ k ∈ Finset.range 8,
      (1/2 : ℝ)^(j+k+2) * (1 - cellCDF j k)

/-- the same value expressed as the simplified `weightedTail48` over `ℚ` -/
theorem weightedProb48_eq_tail :
    weightedProb48 = (weightedTail48 : ℝ) := by
  unfold weightedProb48 weightedTail48
  norm_num [Finset.sum_range_succ, cellCDF, tau, max_def]

/-- P(X₁/4 + 3X₂/4 > 48) = 8903/393216 -/
theorem weightedProb48_eq : weightedProb48 = (8903/393216 : ℝ) := by
  rw [weightedProb48_eq_tail]
  norm_num [weightedTail48, Finset.sum_range_succ, cellCDF, tau, max_def]

/-- P(X₁/4 + 3X₂/4 > 48) < P(X > 48) -/
theorem weightedProb48_lt_tail48 : weightedProb48 < (3/128 : ℝ) := by
  rw [weightedProb48_eq]
  norm_num

/-- the staircase density `(1/2)·4^{-k}` on `[2^k, 2^{k+1})`, coded as
    `(1/2)·(1/4)^{Nat.log 2 ⌊x⌋₊}` -/
noncomputable def stairDensity (x : ℝ) : ℝ :=
  (1/2) * ((1/4 : ℝ) ^ (Nat.log 2 (Nat.floor x)))

/-- the density is non-increasing on `[1, ∞)` -/
theorem stairDensity_noninc {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    stairDensity y ≤ stairDensity x := by
  unfold stairDensity
  have hf := Nat.floor_mono hxy
  have hl := Nat.log_mono_right (b := 2) hf
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1) hl
  nlinarith

/-- on `[2^k, 2^{k+1})` the staircase density equals `(1/2)·4^{-k}` -/
lemma stairDensity_cell (k : ℕ) {x : ℝ} (h1 : (2:ℝ)^k ≤ x) (h2 : x < (2:ℝ)^(k+1)) :
    stairDensity x = (1/2) * ((1/4 : ℝ)^k) := by
  unfold stairDensity
  have hx0 : 0 ≤ x := (by positivity : (0:ℝ) ≤ (2:ℝ)^k).trans h1
  have hfloor1 : 2^k ≤ Nat.floor x := by
    apply Nat.le_floor
    simpa [Nat.cast_pow] using h1
  have hfloor2 : Nat.floor x < 2^(k+1) := by
    rw [Nat.floor_lt hx0]
    simpa [Nat.cast_pow] using h2
  have hlog : Nat.log 2 (Nat.floor x) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow hfloor1 hfloor2
  rw [hlog]

end DepMid

#print axioms DepMid.lawTail_48
#print axioms DepMid.weightedProb48_eq
#print axioms DepMid.weightedProb48_lt_tail48
#print axioms DepMid.stairDensity_noninc
#print axioms DepMid.exact_at_48
#print axioms DepMid.splice_regular_variation
#print axioms DepMid.splice_index_at_two
