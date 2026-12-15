/-
ri:cdl (Proposition after Theorem ri:T4, APPROACH/claims/ri.tex l.190-192; proof APPROACH/proofs/ri.tex
l.461-466).

Statement in words. The example of Theorem ri:T4(iii), T(x) = -sqrt(x(1-x)) on (0,1), T(0) = T(1) = 1
(two states; x is the probability of state 1), has, for every prior mu in (0,1), the convex optimal
posterior set (0,1) (the set of posteriors that lie in the support of an optimal policy of some decision
problem with prior mu); so it satisfies the structural requirements of the working paper on a cost
function: strict convexity, finiteness on the relative interior, convex optimal posterior set.

Lean.
  * `rootGenerator` = T (real valued everywhere, so finite on (0,1) and on [0,1]); `rootClosure` = cl T.
  * A decision problem with prior `prior` in (0,1): a finite non-empty action set, represented as Fin (k+1)
    (every finite non-empty set up to relabelling), and payoffs u(a,1) = c a + s a, u(a,2) = c a (every pair
    of real payoffs has this form), so that the expected payoff of a at posterior x is c a + s a * x; the
    gross value is `gM c s x` = max_a (c a + s a x) (each posterior takes a payoff-maximising action, as in
    the definitions of Section ri:closed).
  * `Policy prior n`: points of [0,1] with non-negative weights summing to one and mean `prior`
    (finite-support Bayes-plausible law of posteriors; repeated points and zero weights allowed), as in the
    Lean check of ri:T4 (PROOF/LEAN2/ri/ri_T4.lean, from which the definitions and the lemmas
    `continuous_pair_majorant`, `root_beats_slope`, `net_majorant_strict_at_endpoints`, the convexity and
    non-closedness lemmas are copied verbatim). `value` = Σ weight * (gM - T)(posterior); the constant
    T(prior) of the cost is omitted, as it is common to all policies.
  * `IsOptimal`: value maximal among all policies with the same prior (any number of atoms).
  * `OptPost prior` = {x | some decision problem with this prior has an optimal policy with an atom of
    positive weight at x}.
  * Main theorem `cdl`: for every prior in (0,1), OptPost prior = Ioo 0 1, this set is convex, T is strictly
    convex on [0,1] and not lower semicontinuous there (`rootGenerator_not_closed`, the example of T4(iii)).
  Also `no_vertex` (no optimal policy puts positive weight on 0 or 1, in any problem) and `interior_mem`.
Differences: none in substance. The proof for "no vertex" is direct (a supporting line of the hull net
payoff that is strict at the vertices), not through the general Theorem T4(i).
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.DenselyOrdered

open scoped BigOperators Topology

namespace RiCdl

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


/-! ### New material for ri:cdl -/

/-- gross value of a menu: payoff-maximising action at posterior `x` -/
noncomputable def gM {k : ℕ} (c s : Fin (k+1) → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => c a + s a * x)

/-- net payoff under the generator `T` -/
noncomputable def netT {k : ℕ} (c s : Fin (k+1) → ℝ) (x : ℝ) : ℝ := gM c s x - rootGenerator x

/-- an optimal policy: value maximal among all policies with the same prior -/
def IsOptimal {prior : ℝ} {n k : ℕ} (c s : Fin (k+1) → ℝ) (q : Policy prior n) : Prop :=
  ∀ (n' : ℕ) (q' : Policy prior n'), q'.value (netT c s) ≤ q.value (netT c s)

/-- the optimal posterior set for the prior `prior` -/
def OptPost (prior : ℝ) : Set ℝ :=
  {x | ∃ (k : ℕ) (c s : Fin (k+1) → ℝ) (n : ℕ) (q : Policy prior n),
    IsOptimal c s q ∧ ∃ i, 0 < q.weight i ∧ q.posterior i = x}

/-- No optimal policy, in any problem with an interior prior, puts positive weight on a vertex. -/
theorem no_vertex {k : ℕ} (c s : Fin (k+1) → ℝ) {prior : ℝ} (hp : prior ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (q : Policy prior n) (hq : IsOptimal c s q) (i : Fin n) (hi : 0 < q.weight i) :
    q.posterior i ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  let net (x : ℝ) := gM c s x - rootClosure x
  have hgc : Continuous (gM c s) := by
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
    have hs := net_majorant_strict_at_endpoints c s
      (p.value net - slope * prior) slope (by
        intro z hz
        have h := hline z hz
        change gM c s z - rootClosure z ≤ p.value net + slope * (z - prior) at h
        change gM c s z - rootClosure z ≤ _
        linarith) x hx
    change gM c s x - rootClosure x < _ at hs
    change gM c s x - rootClosure x < p.value net + slope * (x - prior)
    linarith
  have hsame (i : Fin 2) :
      p.weight i * netT c s (p.posterior i) = p.weight i * net (p.posterior i) := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hgap j)).mp
      hzero i (Finset.mem_univ _)
    rcases mul_eq_zero.mp hi with hw | hv
    · simp [hw]
    have hx : ¬ (p.posterior i = 0 ∨ p.posterior i = 1) :=
      fun hb => (ne_of_gt (hstrict _ hb)) (sub_eq_zero.mp hv)
    simp [netT, net, rootGenerator, rootClosure, hx]
  have hpval : p.value (netT c s) = p.value net := by
    simp only [Policy.value, hsame]
  -- every term of `q` is below the line, and the total equals the line's total
  have hterm (j : Fin n) : q.weight j * netT c s (q.posterior j) ≤ q.weight j * line (q.posterior j) :=
    mul_le_mul_of_nonneg_left
      ((sub_le_sub_left (rootClosure_le_generator (q.posterior j)) _).trans
        (hline _ (q.posterior_mem j))) (q.weight_nonneg j)
  have hqge : p.value net ≤ q.value (netT c s) := by
    have := hq 2 p
    rw [hpval] at this
    exact this
  have hsum : ∑ j, (q.weight j * line (q.posterior j) - q.weight j * netT c s (q.posterior j)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ j, q.weight j * line (q.posterior j) = p.value net := hmean q
    have h2 : ∑ j, q.weight j * netT c s (q.posterior j) ≤ p.value net := by
      rw [← h1]; exact Finset.sum_le_sum fun j _ => hterm j
    change p.value net ≤ ∑ j, q.weight j * netT c s (q.posterior j) at hqge
    linarith
  have hzi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hterm j))).mp
    hsum i (Finset.mem_univ _)
  have heq : netT c s (q.posterior i) = line (q.posterior i) := by
    have := sub_eq_zero.mp hzi
    exact (mul_left_cancel₀ hi.ne' this).symm
  have hmem := q.posterior_mem i
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro h0
    have := hstrict (q.posterior i) (Or.inl h0.symm)
    have h2 : netT c s (q.posterior i) ≤ net (q.posterior i) :=
      sub_le_sub_left (rootClosure_le_generator _) _
    linarith
  · intro h1
    have := hstrict (q.posterior i) (Or.inr h1)
    have h2 : netT c s (q.posterior i) ≤ net (q.posterior i) :=
      sub_le_sub_left (rootClosure_le_generator _) _
    linarith

/-- the tangent inequality of the hull: for `y ∈ (0,1)` and `z ∈ [0,1]`,
`sqrt(z(1-z)) ≤ r + (1-2y)(z-y)/(2r)` with `r = sqrt(y(1-y))`. -/
lemma sqrt_tangent {y z : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (z * (1 - z)) ≤ Real.sqrt (y * (1 - y)) +
      (1 - 2 * y) * (z - y) / (2 * Real.sqrt (y * (1 - y))) := by
  set r := Real.sqrt (y * (1 - y)) with hr
  have hy' : 0 < y * (1 - y) := mul_pos hy.1 (by linarith [hy.2])
  have hrpos : 0 < r := Real.sqrt_pos.mpr hy'
  have hr2 : r ^ 2 = y * (1 - y) := Real.sq_sqrt hy'.le
  have hz' : 0 ≤ z * (1 - z) := mul_nonneg hz.1 (by linarith [hz.2])
  set t := Real.sqrt (z * (1 - z)) with ht
  have ht2 : t ^ 2 = z * (1 - z) := Real.sq_sqrt hz'
  have key : 2 * r * t ≤ 2 * r ^ 2 + (1 - 2 * y) * (z - y) := by
    nlinarith [sq_nonneg (t - r), sq_nonneg (z - y)]
  have : t ≤ r + (1 - 2 * y) * (z - y) / (2 * r) := by
    rw [← sub_nonneg]
    have e : r + (1 - 2 * y) * (z - y) / (2 * r) - t =
        (2 * r ^ 2 + (1 - 2 * y) * (z - y) - 2 * r * t) / (2 * r) := by
      field_simp
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  exact this

/-- intercept and slope of the tangent line of `cl T` at `y` -/
noncomputable def tSlope (y : ℝ) : ℝ := -(1 - 2 * y) / (2 * Real.sqrt (y * (1 - y)))
noncomputable def tInt (y : ℝ) : ℝ := -Real.sqrt (y * (1 - y)) - tSlope y * y

lemma tangent_below {y z : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    tInt y + tSlope y * z ≤ rootClosure z := by
  have h := sqrt_tangent hy hz
  have e : tInt y + tSlope y * z = -(Real.sqrt (y * (1 - y)) +
      (1 - 2 * y) * (z - y) / (2 * Real.sqrt (y * (1 - y)))) := by
    simp only [tInt, tSlope]; ring
  rw [e, rootClosure]
  linarith

lemma tangent_at {y : ℝ} : tInt y + tSlope y * y = rootClosure y := by
  simp only [tInt, rootClosure]; ring

lemma root_eq_closure {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : rootGenerator x = rootClosure x := by
  simp [rootGenerator, rootClosure, hx.1.ne', hx.2.ne]

/-- every interior point is an optimal posterior, for every interior prior -/
theorem interior_mem {prior x : ℝ} (hp : prior ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x ∈ OptPost prior := by
  classical
  rcases eq_or_ne x prior with rfl | hne
  · -- one action with zero payoff; no information is optimal (Jensen)
    let c : Fin 1 → ℝ := fun _ => 0
    let q : Policy x 1 :=
      { posterior := fun _ => x
        weight := fun _ => 1
        posterior_mem := fun _ => ⟨hx.1.le, hx.2.le⟩
        weight_nonneg := fun _ => zero_le_one
        sum_weight := by simp
        mean := by simp }
    refine ⟨0, c, c, 1, q, fun n' q' => ?_, 0, one_pos, rfl⟩
    have hg : ∀ z, gM c c z = 0 := by intro z; simp [gM, c]
    have hj := rootGenerator_strictConvex.convexOn.map_sum_le (t := Finset.univ)
      (w := q'.weight) (p := q'.posterior) (fun i _ => q'.weight_nonneg i) q'.sum_weight
      (fun i _ => q'.posterior_mem i)
    simp only [smul_eq_mul, q'.mean] at hj
    simp only [Policy.value, netT, hg, zero_sub, mul_neg, Finset.sum_neg_distrib, q,
      Finset.univ_unique, Finset.sum_singleton, one_mul, neg_le_neg_iff]
    exact hj
  · -- two tangent actions at `x` and at a point `x'` on the other side of the prior
    obtain ⟨x', hx', hside⟩ : ∃ x' ∈ Set.Ioo (0 : ℝ) 1, (x < prior ∧ prior < x') ∨ (x' < prior ∧ prior < x) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(prior + 1) / 2, ⟨by linarith [hp.1], by linarith [hp.2]⟩, Or.inl ⟨h, by linarith [hp.2]⟩⟩
      · exact ⟨prior / 2, ⟨by linarith [hp.1], by linarith [hp.2]⟩, Or.inr ⟨by linarith [hp.1], h⟩⟩
    have hd : x' - x ≠ 0 := by
      rcases hside with h | h <;> intro h' <;> linarith [h.1, h.2]
    let w := (x' - prior) / (x' - x)
    have hw : 0 < w ∧ 0 < 1 - w := by
      have e : 1 - w = (prior - x) / (x' - x) := by
        simp only [w]; field_simp; ring
      rw [e]
      rcases hside with h | h
      · exact ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩
      · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    let c : Fin 2 → ℝ := ![tInt x, tInt x']
    let s : Fin 2 → ℝ := ![tSlope x, tSlope x']
    let q : Policy prior 2 :=
      { posterior := ![x, x']
        weight := ![w, 1 - w]
        posterior_mem := by
          intro i; fin_cases i
          · exact ⟨hx.1.le, hx.2.le⟩
          · exact ⟨hx'.1.le, hx'.2.le⟩
        weight_nonneg := by intro i; fin_cases i; exact hw.1.le; exact hw.2.le
        sum_weight := by simp [Fin.sum_univ_two]
        mean := by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w]
          field_simp; ring }
    have hgle : ∀ z ∈ Set.Icc (0 : ℝ) 1, gM c s z ≤ rootClosure z := by
      intro z hz
      apply Finset.sup'_le
      intro a _
      fin_cases a
      · exact tangent_below hx hz
      · exact tangent_below hx' hz
    have hnet_le : ∀ z ∈ Set.Icc (0 : ℝ) 1, netT c s z ≤ 0 := by
      intro z hz
      have := hgle z hz
      have := rootClosure_le_generator z
      simp only [netT]; linarith
    have hnet0 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, (y = x ∨ y = x') → netT c s y = 0 := by
      intro y hy hyy
      apply le_antisymm (hnet_le y ⟨hy.1.le, hy.2.le⟩)
      have hge : rootClosure y ≤ gM c s y := by
        rcases hyy with rfl | rfl
        · rw [← tangent_at]
          exact Finset.le_sup' (fun a => c a + s a * y) (Finset.mem_univ (0 : Fin 2))
        · rw [← tangent_at]
          exact Finset.le_sup' (fun a => c a + s a * y) (Finset.mem_univ (1 : Fin 2))
      simp only [netT, root_eq_closure hy]; linarith
    have hq0 : q.value (netT c s) = 0 := by
      simp only [Policy.value, Fin.sum_univ_two, q, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hnet0 x hx (Or.inl rfl), hnet0 x' hx' (Or.inr rfl)]; ring
    refine ⟨1, c, s, 2, q, fun n' q' => ?_, 0, hw.1, rfl⟩
    rw [hq0]
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (q'.weight_nonneg i) (hnet_le _ (q'.posterior_mem i))

/-- **Proposition ri:cdl.** For every prior in (0,1) the optimal posterior set of the example of
Theorem ri:T4(iii) is (0,1), a convex set; the generator is real valued, strictly convex on [0,1] and not
lower semicontinuous. -/
theorem cdl :
    (∀ prior ∈ Set.Ioo (0 : ℝ) 1, OptPost prior = Set.Ioo (0 : ℝ) 1 ∧ Convex ℝ (OptPost prior)) ∧
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) rootGenerator ∧
    ¬ LowerSemicontinuousOn rootGenerator (Set.Icc (0 : ℝ) 1) := by
  refine ⟨fun prior hp => ?_, rootGenerator_strictConvex, rootGenerator_not_closed⟩
  have hset : OptPost prior = Set.Ioo (0 : ℝ) 1 := by
    ext x
    refine ⟨?_, fun hx => interior_mem hp hx⟩
    rintro ⟨k, c, s, n, q, hq, i, hi, rfl⟩
    exact no_vertex c s hp q hq i hi
  exact ⟨hset, hset ▸ convex_Ioo 0 1⟩

end RiCdl

#print axioms RiCdl.cdl
#print axioms RiCdl.no_vertex
#print axioms RiCdl.interior_mem
