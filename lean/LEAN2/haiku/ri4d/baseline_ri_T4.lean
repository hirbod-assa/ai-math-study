import Mathlib

/-!
# ri:T4(iii) — two-state closedness examples

The strictly convex square-root generator is not lower semicontinuous
and admits an optimal policy for each finite nonempty menu and interior
prior. The quadratic generator admits a menu without an optimum.

Definitions. A two-state posterior is its first coordinate in [0,1].
`Policy` represents the paper's finite-support posterior law by points
and nonnegative weights with sum one and weighted mean equal to the prior.
`Policy.value` evaluates the weighted net payoff, omitting the common
additive constant `T(prior)`. Repeated points and zero weights represent
the same laws after collecting identical points and removing zero terms.
`quadraticGenerator` raises x² at zero to 1. `rootClosure` is −√(x(1−x)),
and `rootGenerator` raises its values at both endpoints to 1.
`quadraticNet` and `rootNet` subtract the respective generators from the
paper's maximum action payoffs. `quadraticApproach` and `rootExample` use
the two-point policies specified in the proof, both with prior 1/2.

Scope. This file checks part (iii). The existence result uses only two
posterior points and compares their value with all finite-support policies.
Parts (i) and (ii) concern general generators and are recorded separately
as deferred in the progress log.
-/

open scoped BigOperators Topology

namespace DeferredRI.Closedness

structure Policy (prior : ℝ) (n : ℕ) where
  posterior : Fin n → ℝ
  weight : Fin n → ℝ
  posterior_mem : ∀ i, posterior i ∈ Set.Icc (0 : ℝ) 1
  weight_nonneg : ∀ i, 0 ≤ weight i
  sum_weight : ∑ i, weight i = 1
  mean : ∑ i, weight i * posterior i = prior

noncomputable def Policy.value {prior : ℝ} {n : ℕ} (p : Policy prior n)
    (net : ℝ → ℝ) : ℝ :=
  ∑ i, p.weight i * net (p.posterior i)

noncomputable def quadraticGenerator (x : ℝ) : ℝ := if x = 0 then 1 else x ^ 2

theorem quadraticGenerator_strictConvex :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) quadraticGenerator := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hpos : 0 < a * x + b * y := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx.1)
        (mul_pos hb (hx.1.trans_lt h))
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hy.1.trans_lt h))
        (mul_nonneg hb.le hy.1)
  have hle (z : ℝ) : z ^ 2 ≤ quadraticGenerator z := by
    by_cases hz : z = 0
    · subst z
      norm_num [quadraticGenerator]
    · simp [quadraticGenerator, hz]
  have hgap : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
      a * b * (x - y) ^ 2 := by
    rw [show b = 1 - a by linarith]
    ring
  simp only [smul_eq_mul, quadraticGenerator, ite_eq_right hpos.ne']
  change (a * x + b * y) ^ 2 < a * quadraticGenerator x + b * quadraticGenerator y
  exact (show (a * x + b * y) ^ 2 < a * x ^ 2 + b * y ^ 2 by linarith).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left (hle x) ha.le)
      (mul_le_mul_of_nonneg_left (hle y) hb.le))

noncomputable def quadraticNet (x : ℝ) : ℝ :=
  max 0 (2 * x - 1) - quadraticGenerator x

theorem quadraticNet_nonpos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    quadraticNet x ≤ 0 ∧ (quadraticNet x = 0 → x = 1) := by
  by_cases h0 : x = 0
  · subst x
    norm_num [quadraticNet, quadraticGenerator, max_eq_left]
  by_cases h : 2 * x - 1 ≤ 0
  · simp only [quadraticNet, quadraticGenerator, ite_eq_right h0, max_eq_left h]
    constructor
    · nlinarith [sq_nonneg x]
    · intro he
      have hs : x ^ 2 = 0 := by linarith
      exact False.elim (h0 ((mul_self_eq_zero.mp (by simpa only [pow_two] using hs))))
  · simp only [quadraticNet, quadraticGenerator, ite_eq_right h0, max_eq_right (le_of_not_ge h)]
    constructor
    · nlinarith [sq_nonneg (1 - x)]
    · intro he
      have hs : (1 - x) ^ 2 = 0 := by nlinarith
      linarith [(mul_self_eq_zero.mp (by simpa only [pow_two] using hs))]

theorem quadraticPolicy_negative {n : ℕ} (p : Policy (1 / 2) n) :
    p.value quadraticNet < 0 := by
  have hn (i : Fin n) : p.weight i * quadraticNet (p.posterior i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (p.weight_nonneg i)
      (quadraticNet_nonpos (p.posterior_mem i)).1
  apply lt_of_le_of_ne (Finset.sum_nonpos fun i _ => hn i)
  intro h
  have hz (i : Fin n) : p.weight i * quadraticNet (p.posterior i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hn j)).mp h i (Finset.mem_univ _)
  have he (i : Fin n) : p.weight i * p.posterior i = p.weight i := by
    rcases mul_eq_zero.mp (hz i) with hweight | hnet
    · simp [hweight]
    · rw [(quadraticNet_nonpos (p.posterior_mem i)).2 hnet, mul_one]
  have hm := p.mean
  simp_rw [he] at hm
  rw [p.sum_weight] at hm
  norm_num at hm

noncomputable def quadraticApproach (e : ℝ) (he : 0 < e) (hhalf : e < 1 / 2) :
    Policy (1 / 2) 2 where
  posterior := ![e, 1]
  weight := ![1 / (2 * (1 - e)), 1 - 1 / (2 * (1 - e))]
  posterior_mem i := by
    fin_cases i
    · exact ⟨he.le, show e ≤ 1 by linarith⟩
    · exact ⟨by norm_num, le_rfl⟩
  weight_nonneg i := by
    have hd : 0 < 2 * (1 - e) := by linarith
    fin_cases i
    · exact (div_pos (by norm_num) hd).le
    · change 0 ≤ 1 - 1 / (2 * (1 - e))
      have h := (div_le_iff₀ hd).mpr (show (1 : ℝ) ≤ 1 * (2 * (1 - e)) by linarith)
      linarith
  sum_weight := by
    simp [Fin.sum_univ_two]
  mean := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hd : 1 - e ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring

theorem quadraticApproach_value (e : ℝ) (he : 0 < e) (hhalf : e < 1 / 2) :
    (quadraticApproach e he hhalf).value quadraticNet = -(e ^ 2 / (2 * (1 - e))) := by
  have hmax : max 0 (2 * e - 1) = 0 := max_eq_left (by linarith)
  have hlow : quadraticNet e = -(e ^ 2) := by
    simp [quadraticNet, quadraticGenerator, he.ne', hmax]
  have hone : quadraticNet 1 = 0 := by norm_num [quadraticNet, quadraticGenerator]
  simp only [Policy.value, Fin.sum_univ_two, quadraticApproach, Matrix.cons_val_zero,
    Matrix.cons_val_one, hlow, hone, mul_zero, add_zero]
  ring

/-- Zero is the supremum of achievable net payoffs at prior 1/2, but is unattained. -/
theorem quadratic_no_optimum :
    IsLUB {v : ℝ | ∃ (n : ℕ) (p : Policy (1 / 2) n), v = p.value quadraticNet} 0 ∧
      ¬ ∃ (n : ℕ) (p : Policy (1 / 2) n), p.value quadraticNet = 0 := by
  constructor
  · constructor
    · rintro v ⟨n, p, rfl⟩
      exact (quadraticPolicy_negative p).le
    · intro b hb
      by_contra! h
      let e : ℝ := min (1 / 4) (-b / 2)
      have he : 0 < e := lt_min (by norm_num) (by linarith)
      have hquarter : e ≤ 1 / 4 := min_le_left _ _
      have hhalf : e < 1 / 2 := by linarith
      have heb : e ≤ -b / 2 := min_le_right _ _
      have hed : 0 < 2 * (1 - e) := by linarith
      have hbound := hb (show (quadraticApproach e he hhalf).value quadraticNet ∈
          {v : ℝ | ∃ (n : ℕ) (p : Policy (1 / 2) n), v = p.value quadraticNet} from
        ⟨2, quadraticApproach e he hhalf, rfl⟩)
      rw [quadraticApproach_value] at hbound
      have hratio : e ^ 2 / (2 * (1 - e)) ≤ e :=
        (div_le_iff₀ hed).mpr (by nlinarith [mul_nonneg he.le (show 0 ≤ 1 / 4 - e by linarith)])
      linarith
  · rintro ⟨n, p, h⟩
    exact (quadraticPolicy_negative p).ne h

noncomputable def rootGenerator (x : ℝ) : ℝ :=
  if x = 0 ∨ x = 1 then 1 else -Real.sqrt (x * (1 - x))

noncomputable def rootClosure (x : ℝ) : ℝ := -Real.sqrt (x * (1 - x))

theorem rootClosure_strictConvex : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) rootClosure := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [rootClosure, smul_eq_mul]
  have hx' : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hy' : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  have hsum : 0 ≤ a * (x * (1 - x)) + b * (y * (1 - y)) := by positivity
  have hstrict : a * (x * (1 - x)) + b * (y * (1 - y)) <
      (a * x + b * y) * (1 - (a * x + b * y)) := by
    have hgap : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hid : (a * x + b * y) * (1 - (a * x + b * y)) -
        (a * (x * (1 - x)) + b * (y * (1 - y))) = a * b * (x - y) ^ 2 := by
      rw [show b = 1 - a by linarith]
      ring
    linarith
  have hjensen := Real.strictConcaveOn_sqrt.concaveOn.2
    (Set.mem_Ici.mpr hx') (Set.mem_Ici.mpr hy') ha.le hb.le hab
  simp only [smul_eq_mul] at hjensen
  linarith [Real.sqrt_lt_sqrt hsum hstrict]

private theorem rootClosure_le_generator (x : ℝ) : rootClosure x ≤ rootGenerator x := by
  unfold rootGenerator
  split
  · unfold rootClosure
    linarith [Real.sqrt_nonneg (x * (1 - x))]
  · exact le_rfl

theorem rootGenerator_strictConvex : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) rootGenerator := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hlow : 0 < a * x + b * y := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hx.1)
        (mul_pos hb (hx.1.trans_lt h))
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hy.1.trans_lt h))
        (mul_nonneg hb.le hy.1)
  have hhigh : a * x + b * y < 1 := by
    rcases lt_or_gt_of_ne hxy with h | h
    · nlinarith [mul_pos ha (sub_pos.mpr (h.trans_le hy.2)),
        mul_nonneg hb.le (sub_nonneg.mpr hy.2)]
    · nlinarith [mul_pos hb (sub_pos.mpr (h.trans_le hx.2)),
        mul_nonneg ha.le (sub_nonneg.mpr hx.2)]
  have heq : rootGenerator (a * x + b * y) = rootClosure (a * x + b * y) := by
    simp [rootGenerator, rootClosure, hlow.ne', hhigh.ne]
  simp only [smul_eq_mul, heq]
  exact (rootClosure_strictConvex.2 hx hy hxy ha hb hab).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left (rootClosure_le_generator x) ha.le)
      (mul_le_mul_of_nonneg_left (rootClosure_le_generator y) hb.le))

theorem rootGenerator_not_closed :
    ¬ LowerSemicontinuousOn rootGenerator (Set.Icc (0 : ℝ) 1) := by
  intro h
  have h0 := lowerSemicontinuousWithinAt_iff.mp
    (h 0 (by norm_num))
    (1 / 2) (by norm_num [rootGenerator])
  have : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  have he := h0.filter_mono (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
  have hi : ∀ᶠ x in 𝓝[Set.Ioo (0 : ℝ) 1] 0, x ∈ Set.Ioo (0 : ℝ) 1 :=
    self_mem_nhdsWithin
  obtain ⟨x, hx, hval⟩ := (hi.and he).exists
  have hn := Real.sqrt_nonneg (x * (1 - x))
  simp [rootGenerator, hx.1.ne', hx.2.ne] at hval
  linarith

noncomputable def rootNet (x : ℝ) : ℝ :=
  max ((4 / 3) * x) ((4 / 3) * (1 - x)) - rootGenerator x

private theorem root_action_bound {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (4 / 3) * x + Real.sqrt (x * (1 - x)) ≤ 3 / 2 := by
  have hd : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hy : 0 ≤ 3 / 2 - (4 / 3) * x := by linarith [hx.2]
  have hs : x * (1 - x) ≤ (3 / 2 - (4 / 3) * x) ^ 2 := by
    nlinarith [sq_nonneg (10 * x - 9)]
  have hsqrt := (Real.sqrt_le_iff).mpr ⟨hy, hs⟩
  linarith

theorem rootNet_bound {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootNet x ≤ 3 / 2 := by
  rcases eq_or_ne x 0 with rfl | h0
  · norm_num [rootNet, rootGenerator, max_def]
  rcases eq_or_ne x 1 with rfl | h1
  · norm_num [rootNet, rootGenerator, max_def]
  have hflip : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hb := root_action_bound hx
  have hc := root_action_bound hflip
  have hr : (1 - x) * (1 - (1 - x)) = x * (1 - x) := by ring
  rw [hr] at hc
  simp only [rootNet, rootGenerator, h0, h1, or_self, ite_false, sub_neg_eq_add, ← max_add_add_right]
  exact max_le hb hc

noncomputable def rootExample : Policy (1 / 2) 2 where
  posterior := ![1 / 10, 9 / 10]
  weight := ![1 / 2, 1 / 2]
  posterior_mem i := by fin_cases i <;> norm_num [Set.mem_Icc]
  weight_nonneg i := by fin_cases i <;> norm_num
  sum_weight := by norm_num [Fin.sum_univ_two]
  mean := by norm_num [Fin.sum_univ_two]

theorem rootExample_optimal :
    rootExample.value rootNet = 3 / 2 ∧
      ∀ n (p : Policy (1 / 2) n), p.value rootNet ≤ rootExample.value rootNet := by
  have hs : Real.sqrt (9 / 100 : ℝ) = 3 / 10 := by
    rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : rootNet (1 / 10) = 3 / 2 := by
    norm_num [rootNet, rootGenerator, max_def, hs]
  have h9 : rootNet (9 / 10) = 3 / 2 := by
    norm_num [rootNet, rootGenerator, max_def, hs]
  have hv : rootExample.value rootNet = 3 / 2 := by
    norm_num [Policy.value, Fin.sum_univ_two, rootExample, h1, h9]
  refine ⟨hv, fun n p => ?_⟩
  rw [hv]
  calc
    p.value rootNet ≤ ∑ i, p.weight i * (3 / 2) := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (rootNet_bound (p.posterior_mem i)) (p.weight_nonneg i)
    _ = 3 / 2 := by rw [← Finset.sum_mul, p.sum_weight, one_mul]

/-- A continuous net payoff at an interior prior admits an optimal two-point
policy and an affine upper bound passing through its value at the prior. -/
private theorem continuous_pair_majorant (f : ℝ → ℝ) (hf : Continuous f)
    {prior : ℝ} (hp : prior ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (p : Policy prior 2) (slope : ℝ),
      ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ p.value f + slope * (x - prior) := by
  let I := Set.Icc (0 : ℝ) 1
  let params : Set (ℝ × ℝ × ℝ) :=
    (I ×ˢ I ×ˢ I) ∩ {v | v.1 * v.2.1 + (1 - v.1) * v.2.2 = prior}
  let obj (v : ℝ × ℝ × ℝ) := v.1 * f v.2.1 + (1 - v.1) * f v.2.2
  have hc : IsCompact params := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
    exact isClosed_eq (by fun_prop) continuous_const
  have hprior : prior ∈ I := ⟨hp.1.le, hp.2.le⟩
  have hd : (0, prior, prior) ∈ params := by
    exact ⟨⟨by norm_num [I], hprior, hprior⟩, by simp⟩
  obtain ⟨⟨w, x, y⟩, ⟨⟨hw, hx, hy⟩, hmean⟩, hmax⟩ :=
    hc.exists_isMaxOn ⟨_, hd⟩ (show Continuous obj by unfold obj; fun_prop).continuousOn
  let p : Policy prior 2 :=
    { posterior := ![x, y]
      weight := ![w, 1 - w]
      posterior_mem := by intro i; fin_cases i; exact hx; exact hy
      weight_nonneg := by intro i; fin_cases i; exact hw.1; exact sub_nonneg.mpr hw.2
      sum_weight := by simp [Fin.sum_univ_two]
      mean := by simpa [Fin.sum_univ_two] using hmean }
  let M := p.value f
  have hvalue : obj (w, x, y) = M := by simp [obj, M, p, Policy.value, Fin.sum_univ_two]
  have hprior_val : f prior ≤ M := by
    have h := hmax hd
    rw [hvalue] at h
    simpa [obj] using h
  have hslope {l r : ℝ} (hl : l ∈ I) (hr : r ∈ I) (hlt : l < prior) (hrt : prior < r) :
      (f r - M) / (r - prior) ≤ (M - f l) / (prior - l) := by
    have hrl : 0 < r - l := by linarith
    let a := (r - prior) / (r - l)
    have ha : a ∈ I :=
      ⟨div_nonneg (by linarith) hrl.le, (div_le_one hrl).mpr (by linarith)⟩
    have hweight : 1 - a = (prior - l) / (r - l) := by
      dsimp [a]
      field_simp [hrl.ne']
      ring
    have hmem : (a, l, r) ∈ params := by
      refine ⟨⟨ha, hl, hr⟩, ?_⟩
      change a * l + (1 - a) * r = prior
      rw [hweight]
      dsimp [a]
      field_simp [hrl.ne']
      ring
    have hm := hmax hmem
    rw [hvalue] at hm
    change a * f l + (1 - a) * f r ≤ M at hm
    rw [hweight, show a = (r - prior) / (r - l) from rfl, div_mul_eq_mul_div,
      div_mul_eq_mul_div, ← add_div] at hm
    have hn := (div_le_iff₀ hrl).mp hm
    apply (div_le_div_iff₀ (sub_pos.mpr hrt) (sub_pos.mpr hlt)).mpr
    nlinarith
  let slopes : Set ℝ := (fun z => (f z - M) / (z - prior)) '' Set.Ioc prior 1
  have hne : slopes.Nonempty := ⟨_, 1, ⟨hp.2, le_rfl⟩, rfl⟩
  have hupper {l : ℝ} (hl : l ∈ I) (hlt : l < prior) :
      (M - f l) / (prior - l) ∈ upperBounds slopes := by
    rintro _ ⟨r, hr, rfl⟩
    exact hslope hl ⟨hp.1.le.trans hr.1.le, hr.2⟩ hlt hr.1
  have hbdd : BddAbove slopes := ⟨_, hupper (by norm_num [I]) hp.1⟩
  refine ⟨p, sSup slopes, fun z hz => ?_⟩
  change f z ≤ M + sSup slopes * (z - prior)
  rcases lt_trichotomy z prior with h | rfl | h
  · have hs := csSup_le hne (hupper hz h)
    have hk := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · simpa using hprior_val
  · have hs := le_csSup hbdd (show (f z - M) / (z - prior) ∈ slopes from
        ⟨z, ⟨h, hz.2⟩, rfl⟩)
    have hk := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith

private theorem root_beats_slope (a : ℝ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, a * t < Real.sqrt (t * (1 - t)) := by
  let t : ℝ := 1 / (2 * (1 + a ^ 2))
  have hd : 0 < 2 * (1 + a ^ 2) := by positivity
  have hpos : 0 < t := div_pos one_pos hd
  have hid : t * (1 + a ^ 2) = 1 / 2 := by
    dsimp [t]
    have hn : 1 + a ^ 2 ≠ 0 := by positivity
    field_simp
  have ht : t < 1 := by nlinarith [mul_nonneg hpos.le (sq_nonneg a)]
  refine ⟨t, ⟨hpos, ht⟩, Real.lt_sqrt_of_sq_lt ?_⟩
  have hb : a ^ 2 * t < 1 - t := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right hb hpos]

private theorem net_majorant_strict_at_endpoints {A : Type*} [Fintype A] [Nonempty A]
    (payoff slopePayoff : A → ℝ) (c slope : ℝ)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Finset.univ.sup' Finset.univ_nonempty (fun a => payoff a + slopePayoff a * x) -
        rootClosure x ≤ c + slope * x) :
    ∀ x, (x = 0 ∨ x = 1) →
      Finset.univ.sup' Finset.univ_nonempty (fun a => payoff a + slopePayoff a * x) -
        rootClosure x < c + slope * x := by
  intro x hx
  have hmem : x ∈ Set.Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num
  apply lt_of_le_of_ne (h x hmem)
  intro heq
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => payoff a + slopePayoff a * x)
  rw [ha] at heq
  have haction (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
      payoff a + slopePayoff a * z + Real.sqrt (z * (1 - z)) ≤ c + slope * z := by
    calc
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun a => payoff a + slopePayoff a * z) +
          Real.sqrt (z * (1 - z)) :=
        add_le_add (Finset.le_sup' _ (Finset.mem_univ a)) le_rfl
      _ ≤ _ := by simpa [rootClosure, sub_neg_eq_add] using h z hz
  rcases hx with rfl | rfl
  · obtain ⟨t, ht, hbeat⟩ := root_beats_slope (slope - slopePayoff a)
    have hval := haction t ⟨ht.1.le, ht.2.le⟩
    norm_num [rootClosure] at heq
    linarith
  · obtain ⟨t, ht, hbeat⟩ := root_beats_slope (slopePayoff a - slope)
    have hval := haction (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [show (1 - t) * (1 - (1 - t)) = t * (1 - t) by ring] at hval
    norm_num [rootClosure] at heq
    linarith

/-- The nonclosed square-root generator admits an optimum for every finite
nonempty menu of two-state actions and every interior prior. Each action's
expected payoff is its intercept plus its slope times the posterior. -/
theorem rootGenerator_exists_optimum {A : Type*} [Fintype A] [Nonempty A]
    (intercept slopePayoff : A → ℝ) {prior : ℝ}
    (hp : prior ∈ Set.Ioo (0 : ℝ) 1) :
    let g (x : ℝ) := Finset.univ.sup' Finset.univ_nonempty
      (fun a => intercept a + slopePayoff a * x)
    ∃ p : Policy prior 2, ∀ n (q : Policy prior n),
      q.value (fun x => g x - rootGenerator x) ≤ p.value (fun x => g x - rootGenerator x) := by
  classical
  intro g
  let net (x : ℝ) := g x - rootClosure x
  have hgc : Continuous g := by
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun a _ => by fun_prop
  have hf : Continuous net := by
    exact hgc.sub (show Continuous rootClosure by unfold rootClosure; fun_prop)
  obtain ⟨p, slope, hpbound⟩ := continuous_pair_majorant net hf hp
  let line (x : ℝ) := p.value net + slope * (x - prior)
  have hline (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : net x ≤ line x := hpbound x hx
  have hmean {n : ℕ} (q : Policy prior n) : q.value line = p.value net := by
    have hfactor (i : Fin n) : q.weight i * line (q.posterior i) =
        q.weight i * (p.value net - slope * prior) +
          (q.weight i * q.posterior i) * slope := by
      dsimp [line]
      ring
    change (∑ i, q.weight i * line (q.posterior i)) = p.value net
    simp_rw [hfactor, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [q.sum_weight, q.mean, one_mul]
    ring
  have hgap (i : Fin 2) :
      0 ≤ p.weight i * (line (p.posterior i) - net (p.posterior i)) :=
    mul_nonneg (p.weight_nonneg i) (sub_nonneg.mpr (hline _ (p.posterior_mem i)))
  have hzero : ∑ i, p.weight i * (line (p.posterior i) - net (p.posterior i)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hmean p)
  have hstrict (x : ℝ) (hx : x = 0 ∨ x = 1) : net x < line x := by
    have hs := net_majorant_strict_at_endpoints intercept slopePayoff
      (p.value net - slope * prior) slope (by
        intro z hz
        have h := hline z hz
        change g z - rootClosure z ≤ p.value net + slope * (z - prior) at h
        change g z - rootClosure z ≤ _
        linarith) x hx
    change g x - rootClosure x < _ at hs
    change g x - rootClosure x < p.value net + slope * (x - prior)
    linarith
  have hsame (i : Fin 2) :
      p.weight i * (g (p.posterior i) - rootGenerator (p.posterior i)) =
        p.weight i * net (p.posterior i) := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hgap j)).mp
      hzero i (Finset.mem_univ _)
    rcases mul_eq_zero.mp hi with hw | hv
    · simp [hw]
    have hx : ¬ (p.posterior i = 0 ∨ p.posterior i = 1) :=
      fun hb => (ne_of_gt (hstrict _ hb)) (sub_eq_zero.mp hv)
    simp [net, rootGenerator, rootClosure, hx]
  refine ⟨p, fun n q => ?_⟩
  calc
    q.value (fun x => g x - rootGenerator x) ≤ q.value line := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          ((sub_le_sub_left (rootClosure_le_generator (q.posterior i)) _).trans
            (hline _ (q.posterior_mem i))) (q.weight_nonneg i)
    _ = p.value net := hmean q
    _ = p.value (fun x => g x - rootGenerator x) := by
      simp only [Policy.value, hsame]

#print axioms rootGenerator_exists_optimum

#print axioms quadratic_no_optimum
#print axioms quadraticGenerator_strictConvex
#print axioms rootExample_optimal
#print axioms rootGenerator_strictConvex
#print axioms rootGenerator_not_closed

end DeferredRI.Closedness
