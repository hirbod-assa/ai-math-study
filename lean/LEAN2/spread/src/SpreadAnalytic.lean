/-
dep:spread:thm, analytic core (module `SpreadAnalytic`).

(a) Statement in words (APPROACH/claims/dep.tex, l. 102). If the law has a
non-increasing density on its support, then Sp^VaR_q ≥ C(q)·Sp^ES_q with
C(q) = (1+√(1−q+q²))/(2q), and C(q) is sharp for every q ∈ (0,1). Since
C(q) < 1/q, the bound 1/q fails at every level; qC(q) ≥ 0.933. Example:
q = 0.2, Q(u) = εu + (u−0.05)_+ gives q·Sp^VaR_q − Sp^ES_q = −0.006875.

This module proves everything that concerns the CLOSED FORMS of the two
spreads (Lemma depP:spread:L1 of APPROACH/proofs/dep.tex):
  Sp^VaR_q = 2Q(c) − Q(q) − Q(0),
  Sp^ES_q  = 2/(1−q) · ∫_0^m [Q(q+v) − Q(v)] dv,   c = (1+q)/2, m = (1−q)/2.
The identification of these closed forms with the sup/inf over couplings is
done (or taken as hypothesis) in the module `SpreadCoupling`/`dep_spread_thm`.

(b) Lean definitions against the document.
  * `Cq q`      = (1 + √(1−q+q²))/(2q)                         -- the document's C(q).
  * `kstar q`   = 1 − √(1−q+q²)                                -- the document's k*.
  * `spVaRf Q q`= 2Q((1+q)/2) − Q q − Q 0                      -- right side of L1, first formula.
  * `spESf Q q` = 2/(1−q) · ∫ v in 0..(1−q)/2, (Q(q+v) − Q v)  -- right side of L1, second formula.
  * Assumption (D) of the proof ("Q convex and strictly increasing on [0,1),
    Q(0) = Q(0+) finite") is used here only through: Q convex and monotone on
    [0, c]. This is WEAKER than (D), so `spread_closed_form_bound` is stronger
    than the corresponding step of the document.

(c) Differences. The document proves the bound through a Choquet (hinge)
mixture representation Q = Q(0) + βu + ∫(u−k)_+ ν(dk) and a one-variable
minimisation (Lemma L3). We do NOT use the mixture: we bound ∫_q^c Q from above
by the chord through (q,Q q),(c,Q c) and ∫_0^{min(q,m)} Q from below by
max(Q 0, tangent-type secant line); the resulting two-parameter inequality is
exactly the hinge inequality of Lemma L3, proved by explicit squares
(`key1`, `key2`). The minimiser k* and the value C(q) agree with the document.
Sharpness is proved for the family Q_ε(u) = εu + (u − k*)_+ named in the
document, with the closed forms evaluated by actual integration.
-/
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Set MeasureTheory intervalIntegral

namespace Spread

/-- The document's `C(q)`. -/
noncomputable def Cq (q : ℝ) : ℝ := (1 + Real.sqrt (1 - q + q ^ 2)) / (2 * q)

/-- The document's `k* = 1 − √(1−q+q²)`. -/
noncomputable def kstar (q : ℝ) : ℝ := 1 - Real.sqrt (1 - q + q ^ 2)

/-- Closed form of the VaR spread (Lemma L1). -/
noncomputable def spVaRf (Q : ℝ → ℝ) (q : ℝ) : ℝ := 2 * Q ((1 + q) / 2) - Q q - Q 0

/-- Closed form of the ES spread (Lemma L1). -/
noncomputable def spESf (Q : ℝ → ℝ) (q : ℝ) : ℝ :=
  2 / (1 - q) * ∫ v in (0 : ℝ)..((1 - q) / 2), (Q (q + v) - Q v)

/-- Facts on `r = √(1−q+q²)`. -/
lemma r_facts {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Real.sqrt (1 - q + q ^ 2) ^ 2 = 1 - q + q ^ 2 ∧ 0 < Real.sqrt (1 - q + q ^ 2) ∧
      Real.sqrt (1 - q + q ^ 2) < 1 ∧ (1 + q) / 2 ≤ Real.sqrt (1 - q + q ^ 2) := by
  have hp : 0 ≤ 1 - q + q ^ 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hs := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (1 - q + q ^ 2)
  refine ⟨hs, ?_, ?_, ?_⟩
  · apply Real.sqrt_pos.mpr; nlinarith [sq_nonneg (q - 1 / 2)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : (0:ℝ) ≤ Real.sqrt (1 - q + q ^ 2) + 1),
      mul_pos hq0 (sub_pos.mpr hq1)]
  · by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (by linarith :
      (0:ℝ) < (1 + q) / 2 + Real.sqrt (1 - q + q ^ 2)), sq_nonneg (1 - q)]

lemma Cq_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < Cq q := by
  obtain ⟨-, hr0, -, -⟩ := r_facts hq0 hq1
  unfold Cq; positivity

/-- Hinge inequality, branch `k ≤ m`: `C(mq − k²/2) ≤ m(1−k)` (holds for every real k). -/
lemma key1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℝ) :
    Cq q * ((1 - q) / 2 * q - k ^ 2 / 2) ≤ (1 - q) / 2 * (1 - k) := by
  obtain ⟨hr, hr0, hr1, hrm⟩ := r_facts hq0 hq1
  set r := Real.sqrt (1 - q + q ^ 2)
  have hid : 2 * q * ((1 - q) / 2 * (1 - k)) - (1 + r) * ((1 - q) / 2 * q - k ^ 2 / 2)
      = (1 + r) / 2 * (k - (1 - r)) ^ 2 := by
    linear_combination ((1 - r) / 2 - k) * hr
  have hsq : 0 ≤ (1 + r) / 2 * (k - (1 - r)) ^ 2 := by positivity
  unfold Cq
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Equality case of `key1` at `k = k*`. -/
lemma key1_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Cq q * ((1 - q) / 2 * q - kstar q ^ 2 / 2) = (1 - q) / 2 * (1 - kstar q) := by
  obtain ⟨hr, hr0, hr1, hrm⟩ := r_facts hq0 hq1
  unfold Cq kstar
  set r := Real.sqrt (1 - q + q ^ 2)
  have hid : 2 * q * ((1 - q) / 2 * (1 - (1 - r))) - (1 + r) * ((1 - q) / 2 * q - (1 - r) ^ 2 / 2)
      = (1 + r) / 2 * ((1 - r) - (1 - r)) ^ 2 := by
    linear_combination ((1 - r) / 2 - (1 - r)) * hr
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  nlinarith

/-- Hinge inequality, branch `k ≥ m`: `C(m(q−k) + m²/2) ≤ m(1−k)`. -/
lemma key2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℝ} (hk : (1 - q) / 2 ≤ k) :
    Cq q * ((1 - q) / 2 * (q - k) + ((1 - q) / 2) ^ 2 / 2) ≤ (1 - q) / 2 * (1 - k) := by
  obtain ⟨hr, hr0, hr1, hrm⟩ := r_facts hq0 hq1
  set r := Real.sqrt (1 - q + q ^ 2)
  have hid : 2 * q * ((1 - q) / 2 * (1 - k)) -
      (1 + r) * ((1 - q) / 2 * (q - k) + ((1 - q) / 2) ^ 2 / 2)
      = (1 + r) / 2 * (((1 - q) / 2 - (1 - r)) * (2 * k - (1 - r) - (1 - q) / 2)) := by
    linear_combination ((1 - r) / 2 - k) * hr
  have h1 : 0 ≤ (1 - q) / 2 - (1 - r) := by linarith
  have h2 : 0 ≤ 2 * k - (1 - r) - (1 - q) / 2 := by linarith
  have hsq : 0 ≤ (1 + r) / 2 * (((1 - q) / 2 - (1 - r)) * (2 * k - (1 - r) - (1 - q) / 2)) := by
    positivity
  unfold Cq
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Integral of an affine function. -/
lemma integral_affine (α β x y : ℝ) :
    ∫ u in x..y, (α + (u - x) * β) = α * (y - x) + β * (y - x) ^ 2 / 2 := by
  have : (fun u : ℝ => α + (u - x) * β) = fun u => (α - x * β) + β * u := by
    funext u; ring
  have h1 : IntervalIntegrable (fun _ : ℝ => α - x * β) volume x y := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun u : ℝ => β * u) volume x y :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [this, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]; ring

/-- Integral of the line `b + (u − q) s` over `[x, y]`. -/
lemma integral_line (b s q x y : ℝ) :
    ∫ u in x..y, (b + (u - q) * s) = (b + (x - q) * s) * (y - x) + s * (y - x) ^ 2 / 2 := by
  have : (fun u : ℝ => b + (u - q) * s) = fun u => (b + (x - q) * s) + (u - x) * s := by
    funext u; ring
  rw [this, integral_affine]

/-- Pure algebra, case "the secant line stays below `Q 0` on `[0,p]`". -/
lemma final_below {q m p a b s : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hm : m = (1 - q) / 2)
    (hp : p = m ∨ p = q) (hab : a ≤ b) (hts : b - a ≤ s * q) (hs0 : 0 ≤ s)
    (hcase : b + (p - q) * s ≤ a) :
    Cq q * ((b + (m - p) * s) * p + s * p ^ 2 / 2 - a * p) ≤ m * ((b - a) + 2 * s * m) := by
  have hq2m : q + 2 * m = 1 := by rw [hm]; ring
  rcases hp with h | h
  · subst h
    rcases eq_or_lt_of_le hs0 with hs' | hs'
    · subst hs'
      have hba : b = a := by linarith
      subst hba; simp
    · have hk : ∃ k, b - a = s * (q - k) := ⟨q - (b - a) / s, by field_simp; ring⟩
      obtain ⟨k, hbk⟩ := hk
      have hkm : p ≤ k := by nlinarith
      have := key2 hq0 hq1 (k := k) (by rw [← hm]; exact hkm)
      rw [← hm] at this
      have e : (b + (p - p) * s) * p + s * p ^ 2 / 2 - a * p =
          s * (p * (q - k) + p ^ 2 / 2) := by
        have hb' : b = a + s * (q - k) := by linarith
        rw [hb']; ring
      have e2 : p * ((b - a) + 2 * s * p) = s * (p * (1 - k)) := by
        rw [hbk]; linear_combination (s * p) * hq2m
      rw [e, e2]
      calc Cq q * (s * (p * (q - k) + p ^ 2 / 2)) = s * (Cq q * (p * (q - k) + p ^ 2 / 2)) := by
            ring
        _ ≤ s * (p * (1 - k)) := mul_le_mul_of_nonneg_left this hs0
  · subst h
    have hba : b = a := by
      have : b ≤ a := by simpa using hcase
      linarith
    subst hba
    have := key1 hq0 hq1 p
    rw [← hm] at this
    have e : (b + (m - p) * s) * p + s * p ^ 2 / 2 - b * p = s * (m * p - p ^ 2 / 2) := by ring
    have e2 : m * ((b - b) + 2 * s * m) = s * (m * (1 - p)) := by
      linear_combination (s * m) * hq2m
    rw [e, e2]
    calc Cq p * (s * (m * p - p ^ 2 / 2)) = s * (Cq p * (m * p - p ^ 2 / 2)) := by ring
      _ ≤ s * (m * (1 - p)) := mul_le_mul_of_nonneg_left this hs0

/-- Pure algebra, case "the secant line crosses `Q 0` at `k ∈ [0,p)`". -/
lemma final_cross {q m p a b s k : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hm : m = (1 - q) / 2)
    (hp : p = m ∨ p = q) (hs0 : 0 ≤ s) (hbk : b - a = s * (q - k)) :
    Cq q * ((b + (m - p) * s) * p + s * p ^ 2 / 2 -
      (a * k + ((b + (k - q) * s) * (p - k) + s * (p - k) ^ 2 / 2))) ≤
      m * ((b - a) + 2 * s * m) := by
  have hq2m : q + 2 * m = 1 := by rw [hm]; ring
  have hb' : b = a + s * (q - k) := by linarith
  have hG : (b + (m - p) * s) * p + s * p ^ 2 / 2 -
      (a * k + ((b + (k - q) * s) * (p - k) + s * (p - k) ^ 2 / 2)) =
      s * (m * q - k ^ 2 / 2) := by
    rcases hp with h | h
    · rw [h, hb']; ring
    · rw [h, hb']; ring
  have e2 : m * ((b - a) + 2 * s * m) = s * (m * (1 - k)) := by
    rw [hbk]; linear_combination (s * m) * hq2m
  rw [hG, e2]
  have := key1 hq0 hq1 k
  rw [← hm] at this
  calc Cq q * (s * (m * q - k ^ 2 / 2)) = s * (Cq q * (m * q - k ^ 2 / 2)) := by ring
    _ ≤ s * (m * (1 - k)) := mul_le_mul_of_nonneg_left this hs0

/-- Chord bound from convexity: `Q u ≤ Q q + (u − q)(Q c − Q q)/(c − q)` on `[q, c]`. -/
lemma chord_above {Q : ℝ → ℝ} {c q : ℝ} (hq : 0 ≤ q) (hqc : q < c)
    (hconv : ConvexOn ℝ (Icc 0 c) Q) {u : ℝ} (hu : u ∈ Icc q c) :
    Q u ≤ Q q + (u - q) * ((Q c - Q q) / (c - q)) := by
  obtain ⟨hu1, hu2⟩ := hu
  rcases eq_or_lt_of_le hu1 with h | h
  · rw [← h, sub_self, zero_mul, add_zero]
  rcases eq_or_lt_of_le hu2 with h' | h'
  · rw [h']; field_simp; ring_nf; rfl
  have := hconv.slope_mono_adjacent ⟨hq, hqc.le⟩ ⟨by linarith, le_rfl⟩ h h'
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
  rw [mul_div_assoc', ← sub_nonneg, show Q q + (u - q) * (Q c - Q q) / (c - q) - Q u
    = ((Q c - Q u) * (u - q) - (Q u - Q q) * (c - u)) / (c - q) by field_simp; ring]
  apply div_nonneg (by linarith) (by linarith)

/-- Secant extension below from convexity: `Q q + (u − q)(Q c − Q q)/(c − q) ≤ Q u` on `[0, q]`. -/
lemma secant_below {Q : ℝ → ℝ} {c q : ℝ} (hqc : q < c)
    (hconv : ConvexOn ℝ (Icc 0 c) Q) {u : ℝ} (hu : u ∈ Icc 0 q) :
    Q q + (u - q) * ((Q c - Q q) / (c - q)) ≤ Q u := by
  obtain ⟨hu1, hu2⟩ := hu
  rcases eq_or_lt_of_le hu2 with h | h
  · rw [h, sub_self, zero_mul, add_zero]
  have := hconv.slope_mono_adjacent ⟨hu1, by linarith⟩ ⟨by linarith, le_rfl⟩ h hqc
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
  rw [mul_div_assoc', ← sub_nonneg, show Q u - (Q q + (u - q) * (Q c - Q q) / (c - q))
    = ((Q c - Q q) * (q - u) - (Q q - Q u) * (c - q)) / (c - q) by field_simp; ring]
  apply div_nonneg (by linarith) (by linarith)

/-- **Bound in closed form.** For `Q` convex and monotone on `[0, (1+q)/2]`,
`C(q) · Sp^ES ≤ Sp^VaR` where both spreads are given by the closed forms of Lemma L1. -/
theorem spread_closed_form_bound {Q : ℝ → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hconv : ConvexOn ℝ (Icc 0 ((1 + q) / 2)) Q)
    (hmono : MonotoneOn Q (Icc 0 ((1 + q) / 2))) :
    Cq q * spESf Q q ≤ spVaRf Q q := by
  have hC := Cq_pos hq0 hq1
  unfold spESf spVaRf
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + q) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (1 - q) / 2 := ⟨_, rfl⟩
  rw [← hc] at hconv hmono ⊢
  rw [← hm]
  have hm0 : 0 < m := by rw [hm]; linarith
  have hcqm : c = q + m := by rw [hc, hm]; ring
  have hqc : q < c := by linarith
  have hmc : m < c := by rw [hc, hm]; linarith
  have h2m : 2 / (1 - q) = 1 / m := by rw [hm]; field_simp
  rw [h2m]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (Q c - Q q) / m := ⟨_, rfl⟩
  have hcq : c - q = m := by linarith
  have hd : Q c = Q q + s * m := by rw [hs]; field_simp; ring
  have mem : ∀ u, 0 ≤ u → u ≤ c → u ∈ Icc (0:ℝ) c := fun u h1 h2 => ⟨h1, h2⟩
  have P1 : ∀ u ∈ Icc q c, Q u ≤ Q q + (u - q) * s := by
    intro u hu; have := chord_above hq0.le hqc hconv hu; rwa [hcq, ← hs] at this
  have P2 : ∀ u ∈ Icc 0 q, Q q + (u - q) * s ≤ Q u := by
    intro u hu; have := secant_below hqc hconv hu; rwa [hcq, ← hs] at this
  have P3 : ∀ u ∈ Icc 0 c, Q 0 ≤ Q u := fun u hu =>
    hmono (mem 0 le_rfl (by linarith)) hu hu.1
  have hab : Q 0 ≤ Q q := P3 q (mem q hq0.le hqc.le)
  have hts : Q q - Q 0 ≤ s * q := by have := P2 0 ⟨le_rfl, hq0.le⟩; linarith
  have hs0 : 0 ≤ s := by nlinarith
  have hint : ∀ x y, x ∈ Icc (0:ℝ) c → y ∈ Icc (0:ℝ) c → IntervalIntegrable Q volume x y :=
    fun x y hx hy => (hmono.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hlin : ∀ x y : ℝ, IntervalIntegrable (fun u => Q q + (u - q) * s) volume x y := fun x y =>
    (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)).intervalIntegrable _ _
  have hshift : IntervalIntegrable (fun v => Q (q + v)) volume 0 m := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [uIcc_of_le hm0.le] at hx hy
    exact hmono (mem _ (by linarith [hx.1]) (by linarith [hx.2])) (mem _ (by linarith [hy.1])
      (by linarith [hy.2])) (by linarith)
  have hI : (∫ v in (0:ℝ)..m, (Q (q + v) - Q v)) = (∫ u in q..c, Q u) - ∫ u in (0:ℝ)..m, Q u := by
    rw [intervalIntegral.integral_sub hshift (hint 0 m (mem 0 le_rfl (by linarith))
      (mem m hm0.le hmc.le)), intervalIntegral.integral_comp_add_left]
    simp [hcqm]
  rw [hI]
  obtain ⟨p, hp0, hpq, hpm, hJ, hpcase⟩ : ∃ p : ℝ, 0 < p ∧ p ≤ q ∧ p ≤ m ∧
      ((∫ u in q..c, Q u) - ∫ u in (0:ℝ)..m, Q u) = (∫ u in (c - p)..c, Q u) - ∫ u in (0:ℝ)..p, Q u ∧
      (p = m ∨ p = q) := by
    rcases le_or_gt m q with h | h
    · refine ⟨m, hm0, h, le_rfl, ?_, Or.inl rfl⟩
      have : c - m = q := by linarith
      rw [this]
    · refine ⟨q, hq0, le_rfl, h.le, ?_, Or.inr rfl⟩
      have e1 := intervalIntegral.integral_add_adjacent_intervals
        (hint q m (mem q hq0.le hqc.le) (mem m hm0.le hmc.le))
        (hint m c (mem m hm0.le hmc.le) (mem c (by linarith) le_rfl))
      have e2 := intervalIntegral.integral_add_adjacent_intervals
        (hint 0 q (mem 0 le_rfl (by linarith)) (mem q hq0.le hqc.le))
        (hint q m (mem q hq0.le hqc.le) (mem m hm0.le hmc.le))
      rw [hcq, ← e1, ← e2]; ring
  rw [hJ]
  have hU : (∫ u in (c - p)..c, Q u) ≤ (Q q + (m - p) * s) * p + s * p ^ 2 / 2 := by
    have := intervalIntegral.integral_mono_on (by linarith : c - p ≤ c)
      (hint _ _ (mem _ (by linarith) (by linarith)) (mem c (by linarith) le_rfl)) (hlin _ _)
      (fun u hu => P1 u ⟨by linarith [hu.1], hu.2⟩)
    rw [integral_line] at this
    have hcp : c - (c - p) = p := by ring
    have hcpq : c - p - q = m - p := by linarith
    rw [hcp, hcpq] at this; exact this
  have hV : 2 * Q c - Q q - Q 0 = (Q q - Q 0) + 2 * s * m := by rw [hd]; ring
  rw [hV]
  -- reduce to a lower bound `Lb` on `∫_0^p Q`
  suffices H : ∃ Lb, Lb ≤ (∫ u in (0:ℝ)..p, Q u) ∧
      Cq q * ((Q q + (m - p) * s) * p + s * p ^ 2 / 2 - Lb) ≤ m * ((Q q - Q 0) + 2 * s * m) by
    obtain ⟨Lb, hLb, hfin⟩ := H
    calc Cq q * (1 / m * ((∫ u in (c - p)..c, Q u) - ∫ u in (0:ℝ)..p, Q u))
        ≤ Cq q * (1 / m * ((Q q + (m - p) * s) * p + s * p ^ 2 / 2 - Lb)) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = (1 / m) * (Cq q * ((Q q + (m - p) * s) * p + s * p ^ 2 / 2 - Lb)) := by ring
      _ ≤ (1 / m) * (m * ((Q q - Q 0) + 2 * s * m)) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = (Q q - Q 0) + 2 * s * m := by field_simp
  by_cases hcase : Q q + (p - q) * s ≤ Q 0
  · refine ⟨Q 0 * p, ?_, final_below hq0 hq1 hm hpcase hab hts hs0 hcase⟩
    have := intervalIntegral.integral_mono_on hp0.le intervalIntegrable_const
      (hint 0 p (mem 0 le_rfl (by linarith)) (mem p hp0.le (by linarith)))
      (fun u hu => P3 u (mem u hu.1 (by linarith [hu.2])))
    simpa [mul_comm] using this
  · push Not at hcase
    have hs' : 0 < s := by
      rcases eq_or_lt_of_le hs0 with h | h
      · rw [← h] at hcase hts; simp at hcase; linarith
      · exact h
    obtain ⟨k, hbk⟩ : ∃ k, Q q - Q 0 = s * (q - k) := ⟨q - (Q q - Q 0) / s, by field_simp; ring⟩
    have hk0 : 0 ≤ k := by nlinarith
    have hkp : k < p := by
      by_contra h; push Not at h
      nlinarith
    refine ⟨Q 0 * k + ((Q q + (k - q) * s) * (p - k) + s * (p - k) ^ 2 / 2), ?_,
      final_cross hq0 hq1 hm hpcase hs0 hbk⟩
    have h1 := intervalIntegral.integral_mono_on hk0 intervalIntegrable_const
      (hint 0 k (mem 0 le_rfl (by linarith)) (mem k hk0 (by linarith)))
      (fun u hu => P3 u (mem u hu.1 (by linarith [hu.2])))
    have h2 := intervalIntegral.integral_mono_on hkp.le (hlin k p)
      (hint k p (mem k hk0 (by linarith)) (mem p hp0.le (by linarith)))
      (fun u hu => P2 u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [integral_line] at h2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 k (mem 0 le_rfl (by linarith)) (mem k hk0 (by linarith)))
      (hint k p (mem k hk0 (by linarith)) (mem p hp0.le (by linarith)))]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    linarith

/-- The hinge family `Q_{ε,k}(u) = εu + (u − k)_+`. -/
noncomputable def hinge (ε k : ℝ) (u : ℝ) : ℝ := ε * u + max (u - k) 0

lemma hinge_convex (ε k : ℝ) : ConvexOn ℝ univ (hinge ε k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [hinge, smul_eq_mul]
  have h1 : max (a * x + b * y - k) 0 ≤ a * max (x - k) 0 + b * max (y - k) 0 := by
    apply max_le
    · have : a * x + b * y - k = a * (x - k) + b * (y - k) := by linear_combination k * hab
      rw [this]
      nlinarith [le_max_left (x - k) 0, le_max_left (y - k) 0]
    · positivity
  nlinarith

lemma hinge_strictMono {ε : ℝ} (hε : 0 < ε) (k : ℝ) : StrictMono (hinge ε k) := by
  intro x y hxy
  simp only [hinge]
  have : max (x - k) 0 ≤ max (y - k) 0 := max_le_max (by linarith) le_rfl
  nlinarith

lemma hinge_continuous (ε k : ℝ) : Continuous (hinge ε k) := by
  unfold hinge; fun_prop

/-- `∫_0^m (v − k)_+ dv = (m − k)²/2` for `0 ≤ k ≤ m`. -/
lemma integral_pos_part {k m : ℝ} (hk0 : 0 ≤ k) (hkm : k ≤ m) :
    ∫ v in (0:ℝ)..m, max (v - k) 0 = (m - k) ^ 2 / 2 := by
  have hc : Continuous fun v : ℝ => max (v - k) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := k) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ v in (0:ℝ)..k, max (v - k) 0 = ∫ v in (0:ℝ)..k, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv; rw [uIcc_of_le hk0] at hv; simp only; exact max_eq_right (by linarith [hv.2])
  have e2 : ∫ v in k..m, max (v - k) 0 = ∫ v in k..m, ((0:ℝ) + (v - k) * 1) := by
    apply intervalIntegral.integral_congr
    intro v hv; rw [uIcc_of_le hkm] at hv; simp only
    rw [max_eq_left (by linarith [hv.1])]; ring
  rw [e1, e2, integral_line]; simp

/-- Closed forms evaluated on the hinge family. -/
lemma hinge_forms {ε k q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hk0 : 0 ≤ k)
    (hkm : k ≤ (1 - q) / 2) (hkq : k ≤ q) :
    spVaRf (hinge ε k) q = ε + (1 - k) ∧
      spESf (hinge ε k) q = ε * q + ((1 - q) / 2 * q - k ^ 2 / 2) / ((1 - q) / 2) := by
  constructor
  · unfold spVaRf hinge
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · unfold spESf
    have hm0 : 0 < (1 - q) / 2 := by linarith
    have e : ∫ v in (0:ℝ)..((1 - q) / 2), (hinge ε k (q + v) - hinge ε k v) =
        ∫ v in (0:ℝ)..((1 - q) / 2), (((ε * q + q - k) + (v - 0) * 1) - max (v - k) 0) := by
      apply intervalIntegral.integral_congr
      intro v hv; rw [uIcc_of_le hm0.le] at hv
      simp only [hinge]
      rw [max_eq_left (by linarith [hv.1])]; ring
    have hc : Continuous fun v : ℝ => max (v - k) 0 := by fun_prop
    have h1 : IntervalIntegrable (fun v : ℝ => (ε * q + q - k) + (v - 0) * 1) volume 0 ((1 - q) / 2) :=
      (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun v : ℝ => max (v - k) 0) volume 0 ((1 - q) / 2) :=
      hc.intervalIntegrable _ _
    rw [e, intervalIntegral.integral_sub h1 h2, integral_line, integral_pos_part hk0 hkm]
    field_simp
    ring

lemma kstar_facts {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < kstar q ∧ kstar q ≤ (1 - q) / 2 ∧ kstar q < q := by
  obtain ⟨hr, hr0, hr1, hrm⟩ := r_facts hq0 hq1
  unfold kstar
  refine ⟨by linarith, by linarith, ?_⟩
  by_contra! h
  nlinarith [sq_nonneg (1 - q)]

/-- **Sharpness in closed form.** For every `C' > C(q)` some law of the hinge family
`Q_ε(u) = εu + (u − k*)_+` (convex, strictly increasing, continuous) has
`Sp^VaR < C' · Sp^ES`. -/
theorem spread_sharp_closed {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {C' : ℝ} (hC' : Cq q < C') :
    ∃ ε > 0, spVaRf (hinge ε (kstar q)) q < C' * spESf (hinge ε (kstar q)) q := by
  obtain ⟨hk0, hkm, hkq⟩ := kstar_facts hq0 hq1
  have heq := key1_eq hq0 hq1
  set k := kstar q
  set m := (1 - q) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hG : 0 < m * q - k ^ 2 / 2 := by nlinarith
  have hCp := Cq_pos hq0 hq1
  set δ := (C' - Cq q) * ((m * q - k ^ 2 / 2) / m) with hδ
  have hδ0 : 0 < δ := mul_pos (by linarith) (div_pos hG hm0)
  refine ⟨δ / 2, by positivity, ?_⟩
  obtain ⟨hV, hE⟩ := hinge_forms (ε := δ / 2) hq0 hq1 hk0.le hkm hkq.le
  rw [hV, hE]
  have h1k : 1 - k = Cq q * ((m * q - k ^ 2 / 2) / m) := by
    rw [mul_div_assoc', eq_div_iff hm0.ne', mul_comm (1 - k)]; linarith
  have hX : ((1 - q) / 2 * q - k ^ 2 / 2) / ((1 - q) / 2) = (m * q - k ^ 2 / 2) / m := by rw [hm]
  rw [hX, h1k]
  have : 0 < C' * q := by nlinarith
  have h3 := mul_pos this hδ0
  have h4 : δ = C' * ((m * q - k ^ 2 / 2) / m) - Cq q * ((m * q - k ^ 2 / 2) / m) := by
    rw [hδ]; ring
  nlinarith

/-- The constant: `C(q) < 1/q` and `q·C(q) ≥ 0.933`. -/
theorem coefficient_facts {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Cq q < 1 / q ∧ (933 : ℝ) / 1000 ≤ q * Cq q := by
  obtain ⟨hr, hr0, hr1, hrm⟩ := r_facts hq0 hq1
  have hp : 0 ≤ 1 - q + q ^ 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have lower : (866 : ℝ) / 1000 ≤ Real.sqrt (1 - q + q ^ 2) := by
    by_contra! h
    nlinarith [sq_nonneg (q - 1 / 2), mul_pos (sub_pos.mpr h)
      (by linarith : 0 < (866 : ℝ) / 1000 + Real.sqrt (1 - q + q ^ 2))]
  unfold Cq
  constructor
  · apply (div_lt_div_iff₀ (by positivity) hq0).2
    nlinarith [mul_pos (sub_pos.mpr hr1) hq0]
  · have he : q * ((1 + Real.sqrt (1 - q + q ^ 2)) / (2 * q)) =
        (1 + Real.sqrt (1 - q + q ^ 2)) / 2 := by field_simp
    rw [he]
    linarith

/-- The bound `1/q` fails at every level (closed form). -/
theorem one_over_q_fails_closed {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ ε > 0, spVaRf (hinge ε (kstar q)) q < (1 / q) * spESf (hinge ε (kstar q)) q :=
  spread_sharp_closed hq0 hq1 (coefficient_facts hq0 hq1).1

/-- The document's example: `q = 0.2`, `Q(u) = εu + (u − 0.05)_+`:
`Sp^VaR = 0.95 + ε`, `Sp^ES = 0.196875 + 0.2ε`, `q·Sp^VaR − Sp^ES = −0.006875` for every `ε`. -/
theorem example_value (ε : ℝ) :
    spVaRf (hinge ε (1 / 20)) (1 / 5) = 19 / 20 + ε ∧
      spESf (hinge ε (1 / 20)) (1 / 5) = 315 / 1600 + ε / 5 ∧
      (1 / 5) * spVaRf (hinge ε (1 / 20)) (1 / 5) - spESf (hinge ε (1 / 20)) (1 / 5)
        = -(6875 : ℝ) / 1000000 := by
  obtain ⟨hV, hE⟩ := hinge_forms (ε := ε) (k := 1 / 20) (q := 1 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hV, hE]
  refine ⟨by ring, by ring, by ring⟩

end Spread
