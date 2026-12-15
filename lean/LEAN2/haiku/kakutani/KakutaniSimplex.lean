/-
Kakutani's fixed-point theorem on the standard simplex (milestone 1).

STATEMENT IN WORDS. Let ι be a finite nonempty type and Δ = Δ_ι the standard simplex in ℝ^ι,
that is the set of weight vectors x with x_i ≥ 0 for all i and Σ_i x_i = 1. Let φ be a
correspondence (set-valued map) such that, for every x in Δ,
  (a) φ x is nonempty,
  (b) φ x is convex,
  (c) φ x is contained in Δ,
and such that the graph {(x,y) | y ∈ φ x} is closed in Δ × Δ. Then there is x in Δ with x ∈ φ x.

LEAN DEFINITIONS AGAINST THE STANDARD ONES.
- `Δ ι` (def): {x | (∀ i, 0 ≤ x i) ∧ Σ i, x i = 1}. This is the standard simplex, the same set as
  Gametheory's `finiteSimplex ℝ` on the index type ι (it is transferred through `brouwer_Δ` below).
- φ : (ι → ℝ) → Set (ι → ℝ) (kakutani_simplex): a correspondence on the whole of ℝ^ι. Only its
  values on Δ enter the statement; the hypotheses (a)-(c) are imposed only for x ∈ Δ.
- Convexity (b): `Convex ℝ (φ x)` is the usual convexity of a subset of a real vector space.
- Closed graph: the hypothesis `hgraph : IsClosed {p | p.1 ∈ Δ ι ∧ p.2 ∈ φ p.1}` is a closed set in
  the product ℝ^ι × ℝ^ι. Since (c) gives φ x ⊆ Δ, this set equals {(x,y) ∈ Δ×Δ | y ∈ φ x}. Δ×Δ
  is closed in ℝ^ι×ℝ^ι, so "closed in Δ×Δ" and "closed in ℝ^ι×ℝ^ι" are the same condition.
- Conclusion: ∃ x ∈ Δ, x ∈ φ x, the Kakutani fixed point.
- The topology on ℝ^ι is the product topology (Mathlib's Pi topology, equal to the sup-norm topology).

DIFFERENCES FROM THE STANDARD STATEMENT.
1. ι is assumed `Nonempty` (the standard theorem implicitly assumes a nonempty index set; for ι
   empty, Δ is empty and the conclusion is false, so the hypothesis is necessary).
2. φ is defined on all of ℝ^ι rather than on Δ (a harmless extension; values off Δ are not used).
3. Brouwer's theorem is NOT assumed. It is the external theorem `Brouwer` of the Gametheory library
   (math-xmum/Brouwer, MIT), built in PROOF/LEAN2/ext/lib, proving continuous self-maps of
   finiteSimplex ℝ (Fin n) have fixed points for n > 0. It is transferred to a general finite
   nonempty ι by `brouwer_Δ` (the same transfer as PROOF/LEAN2/brouwer/eq_eu_T2a_brouwer.lean).
4. Only the closed-graph hypothesis is used in the form stated; no hemicontinuity or
   lower-semicontinuity hypothesis is needed beyond what the closed graph gives.

PROOF OUTLINE (all steps are in this file).
(i) `approx_fixed`: for each radius r > 0, finitely many centres x in Δ whose r-balls cover Δ,
    a point p x ∈ φ x for each centre, and bump weights g x z / S z. Brouwer (via `brouwer_Δ`)
    gives z = Σ_x w_x p_x, and w_x > 0 forces dist z x < r.
(ii) `uhc_at`: upper hemicontinuity of φ at a point, from the closed graph and compactness.
(iii) `kakutani_simplex`: take r = 1/(n+1), extract a convergent subsequence of the approximate
    fixed points z_n → z0. For ε > 0 the points p_x lie in the ε-thickening of the convex set
    φ z0 (by (ii)), which is convex, so z_n lies in it too; hence z0 is within ε of φ z0 for
    every ε, and φ z0 is closed, so z0 ∈ φ z0.
-/
import Gametheory.Brouwer

open Set Metric Filter Topology
open scoped BigOperators

namespace KakutaniSimplex

/-- The standard simplex in ℝ^ι: nonnegative coordinates summing to one. -/
def Δ (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1}

/-! ## Brouwer for a general finite index type (transfer of the external theorem `Brouwer`) -/

open Gametheory (finiteSimplex)

theorem brouwer_Δ {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : (ι → ℝ) → (ι → ℝ)) (hM : MapsTo F (Δ ι) (Δ ι)) (hc : ContinuousOn F (Δ ι)) :
    ∃ x ∈ Δ ι, F x = x := by
  classical
  let n : ℕ+ := ⟨Fintype.card ι, Fintype.card_pos⟩
  let e : ι ≃ Fin n := Fintype.equivFin ι
  have toΔ : ∀ y : finiteSimplex ℝ (Fin n), (fun i => y.1 (e i)) ∈ Δ ι := by
    intro y
    refine ⟨fun i => y.2.1 (e i), ?_⟩
    have := Equiv.sum_comp e (fun j => y.1 j)
    simpa using this.trans y.2.2
  have ofΔ : ∀ x ∈ Δ ι, (fun j => x (e.symm j)) ∈ finiteSimplex ℝ (Fin n) := by
    intro x hx
    refine ⟨fun j => hx.1 _, ?_⟩
    have := Equiv.sum_comp e.symm (fun i => x i)
    simpa using this.trans hx.2
  let G : finiteSimplex ℝ (Fin n) → finiteSimplex ℝ (Fin n) := fun y =>
    ⟨fun j => F (fun i => y.1 (e i)) (e.symm j), ofΔ _ (hM (toΔ y))⟩
  have hin : Continuous (fun y : finiteSimplex ℝ (Fin n) => (fun i => y.1 (e i))) :=
    continuous_pi fun i => (continuous_apply (e i)).comp continuous_subtype_val
  have hG : Continuous G := by
    have h1 : Continuous (fun y : finiteSimplex ℝ (Fin n) => F (fun i => y.1 (e i))) :=
      hc.comp_continuous hin (fun y => toΔ y)
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun j => (continuous_apply (e.symm j)).comp h1
  obtain ⟨y, hy⟩ := Brouwer G hG
  refine ⟨fun i => y.1 (e i), toΔ y, ?_⟩
  funext i
  have := congrArg (fun z : finiteSimplex ℝ (Fin n) => z.1 (e i)) hy
  simpa [G] using this

/-! ## Basic facts about the simplex -/

variable {ι : Type*} [Fintype ι]

theorem isClosed_Δ : IsClosed (Δ ι) := by
  have h1 : Δ ι = (⋂ i, {x : ι → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
    ext x
    simp [Δ]
  rw [h1]
  exact IsClosed.inter
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
    (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)

theorem Δ_subset_Icc : Δ ι ⊆ Icc (0 : ι → ℝ) 1 := by
  intro x hx
  refine ⟨fun i => hx.1 i, fun i => ?_⟩
  have h := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  rw [hx.2] at h
  exact h

theorem isCompact_Δ : IsCompact (Δ ι) :=
  IsCompact.of_isClosed_subset isCompact_Icc isClosed_Δ Δ_subset_Icc

/-- A convex combination of points of Δ lies in Δ. -/
theorem sum_mem_Δ {α : Type*} (s : Finset α) (w : α → ℝ) (p : α → (ι → ℝ))
    (hw : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1) (hp : ∀ a ∈ s, p a ∈ Δ ι) :
    (∑ a ∈ s, w a • p a) ∈ Δ ι := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun a ha => mul_nonneg (hw a ha) ((hp a ha).1 i)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i, ∑ a ∈ s, w a * p a i = ∑ a ∈ s, ∑ i, w a * p a i := Finset.sum_comm
      _ = ∑ a ∈ s, w a * ∑ i, p a i := by simp only [Finset.mul_sum]
      _ = ∑ a ∈ s, w a := Finset.sum_congr rfl fun a ha => by rw [(hp a ha).2, mul_one]
      _ = 1 := hw1

/-! ## Approximate fixed points from Brouwer -/

/-- For every radius r > 0 there is an approximate fixed point of the correspondence: a point
z ∈ Δ written as a convex combination Σ w_x p_x of values p_x ∈ φ x at finitely many centres x ∈ Δ,
where every centre with positive weight is within r of z. -/
theorem approx_fixed (φ : (ι → ℝ) → Set (ι → ℝ)) [Nonempty ι]
    (hne : ∀ x ∈ Δ ι, (φ x).Nonempty) (hsub : ∀ x ∈ Δ ι, φ x ⊆ Δ ι)
    (r : ℝ) (hr : 0 < r) :
    ∃ z ∈ Δ ι, ∃ (T : Finset (ι → ℝ)) (w : (ι → ℝ) → ℝ) (p : (ι → ℝ) → (ι → ℝ)),
      (∀ x ∈ T, x ∈ Δ ι ∧ p x ∈ φ x) ∧ (∀ x ∈ T, 0 ≤ w x) ∧ (∑ x ∈ T, w x = 1) ∧
      (∀ x ∈ T, 0 < w x → dist z x < r) ∧ z = ∑ x ∈ T, w x • p x := by
  classical
  obtain ⟨t, htΔ, htfin, hcov⟩ := finite_cover_balls_of_compact (isCompact_Δ (ι := ι)) hr
  obtain ⟨T, hT⟩ : ∃ T : Finset (ι → ℝ), ∀ x, x ∈ T ↔ x ∈ t :=
    ⟨htfin.toFinset, fun x => htfin.mem_toFinset⟩
  have hTΔ : ∀ x ∈ T, x ∈ Δ ι := fun x hx => htΔ ((hT x).1 hx)
  have hne' : ∀ x ∈ Δ ι, ∃ y, y ∈ φ x := hne
  choose! p hp using hne'
  obtain ⟨g, hg⟩ : ∃ g : (ι → ℝ) → (ι → ℝ) → ℝ, ∀ x z, g x z = max 0 (r - dist z x) :=
    ⟨fun x z => max 0 (r - dist z x), fun _ _ => rfl⟩
  have hg0 : ∀ x z, 0 ≤ g x z := fun x z => by rw [hg]; exact le_max_left _ _
  have hgc : ∀ x, Continuous (fun z => g x z) := fun x => by
    have : (fun z => g x z) = fun z => max 0 (r - dist z x) := funext fun z => hg x z
    rw [this]
    fun_prop
  obtain ⟨S, hS⟩ : ∃ S : (ι → ℝ) → ℝ, ∀ z, S z = ∑ x ∈ T, g x z :=
    ⟨fun z => ∑ x ∈ T, g x z, fun _ => rfl⟩
  have hSc : Continuous S := by
    have : S = fun z => ∑ x ∈ T, g x z := funext hS
    rw [this]
    exact continuous_finset_sum _ fun x _ => hgc x
  have hSpos : ∀ z ∈ Δ ι, 0 < S z := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hz)
    have hxT : x ∈ T := (hT x).2 hx
    have hpos : 0 < g x z := by
      rw [hg]
      apply lt_max_of_lt_right
      have := mem_ball.1 hzx
      linarith
    rw [hS]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun y _ => hg0 y z) hxT)
  obtain ⟨F, hF⟩ : ∃ F : (ι → ℝ) → (ι → ℝ), ∀ z, F z = ∑ x ∈ T, (g x z / S z) • p x :=
    ⟨fun z => ∑ x ∈ T, (g x z / S z) • p x, fun _ => rfl⟩
  have hpΔ : ∀ x ∈ T, p x ∈ Δ ι := fun x hx => hsub x (hTΔ x hx) (hp x (hTΔ x hx))
  have hw1 : ∀ z ∈ Δ ι, ∑ x ∈ T, g x z / S z = 1 := by
    intro z hz
    rw [← Finset.sum_div, ← hS]
    exact div_self (hSpos z hz).ne'
  have hMaps : MapsTo F (Δ ι) (Δ ι) := by
    intro z hz
    rw [hF]
    exact sum_mem_Δ T (fun x => g x z / S z) p
      (fun x _ => div_nonneg (hg0 x z) (hSpos z hz).le) (hw1 z hz) hpΔ
  have hFc : ContinuousOn F (Δ ι) := by
    have : F = fun z => ∑ x ∈ T, (g x z / S z) • p x := funext hF
    rw [this]
    refine continuousOn_finset_sum T fun x _ => ?_
    exact ((hgc x).continuousOn.div hSc.continuousOn (fun z hz => (hSpos z hz).ne')).smul
      continuousOn_const
  obtain ⟨z, hzΔ, hfix⟩ := brouwer_Δ F hMaps hFc
  refine ⟨z, hzΔ, T, fun x => g x z / S z, p, fun x hx => ⟨hTΔ x hx, hp x (hTΔ x hx)⟩, ?_, ?_, ?_,
    hfix.symm.trans (hF z)⟩
  · intro x _
    exact div_nonneg (hg0 x z) (hSpos z hzΔ).le
  · exact hw1 z hzΔ
  · intro x _ hwx
    dsimp only at hwx
    by_contra hcon
    push_neg at hcon
    have h0 : g x z = 0 := by
      rw [hg]
      exact max_eq_left (by linarith)
    rw [h0, zero_div] at hwx
    exact lt_irrefl _ hwx

/-! ## Upper hemicontinuity of φ at a point (from the closed graph and compactness) -/

theorem uhc_at (φ : (ι → ℝ) → Set (ι → ℝ))
    (hgraph : IsClosed {p : (ι → ℝ) × (ι → ℝ) | p.1 ∈ Δ ι ∧ p.2 ∈ φ p.1})
    (hsub : ∀ x ∈ Δ ι, φ x ⊆ Δ ι) (z : ι → ℝ) (hz : z ∈ Δ ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Δ ι, dist x z < η → ∀ y ∈ φ x, ∃ b ∈ φ z, dist y b < ε := by
  by_contra hcon
  push_neg at hcon
  have hseq : ∀ n : ℕ, ∃ x ∈ Δ ι, dist x z < 1 / ((n : ℝ) + 1) ∧
      ∃ y ∈ φ x, ∀ b ∈ φ z, ε ≤ dist y b :=
    fun n => hcon _ (by positivity)
  choose xs hxsΔ hxsd ys hys hfar using hseq
  have hysΔ : ∀ n, ys n ∈ Δ ι := fun n => hsub (xs n) (hxsΔ n) (hys n)
  obtain ⟨y, _, θ, hθmono, hθlim⟩ := isCompact_Δ.tendsto_subseq hysΔ
  have hxlim : Tendsto (fun k => xs (θ k)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hk : k ≤ θ k := hθmono.id_le k
    have hk' : (k : ℝ) ≤ (θ k : ℝ) := by exact_mod_cast hk
    exact le_trans (hxsd (θ k)).le (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hyz : y ∈ φ z := by
    have hmem : ∀ k, (xs (θ k), ys (θ k)) ∈ {p : (ι → ℝ) × (ι → ℝ) | p.1 ∈ Δ ι ∧ p.2 ∈ φ p.1} :=
      fun k => ⟨hxsΔ (θ k), hys (θ k)⟩
    have hlim : Tendsto (fun k => (xs (θ k), ys (θ k))) atTop (𝓝 (z, y)) :=
      hxlim.prodMk_nhds hθlim
    have hmem' := hgraph.mem_of_tendsto hlim (Eventually.of_forall hmem)
    exact hmem'.2
  have hdist : Tendsto (fun k => dist (ys (θ k)) y) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hθlim
  obtain ⟨k, hk⟩ := (hdist.eventually (gt_mem_nhds hε)).exists
  exact absurd (hfar (θ k) y hyz) (not_le.2 hk)

/-! ## Kakutani's theorem on the simplex -/

/-- **Kakutani's fixed-point theorem on the standard simplex.** Let ι be a finite nonempty type and
φ a correspondence on ℝ^ι with, for x in Δ, nonempty convex values contained in Δ, and with closed
graph. Then some x ∈ Δ satisfies x ∈ φ x. -/
theorem kakutani_simplex [Nonempty ι] (φ : (ι → ℝ) → Set (ι → ℝ))
    (hne : ∀ x ∈ Δ ι, (φ x).Nonempty) (hconv : ∀ x ∈ Δ ι, Convex ℝ (φ x))
    (hsub : ∀ x ∈ Δ ι, φ x ⊆ Δ ι)
    (hgraph : IsClosed {p : (ι → ℝ) × (ι → ℝ) | p.1 ∈ Δ ι ∧ p.2 ∈ φ p.1}) :
    ∃ x ∈ Δ ι, x ∈ φ x := by
  choose z hzΔ T w p hp hw0 hw1 hwr hzrep using
    fun n : ℕ => approx_fixed φ hne hsub (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z0, hz0Δ, θ, hθmono, hθlim⟩ := isCompact_Δ.tendsto_subseq hzΔ
  have hclosed : IsClosed (φ z0) := by
    have h := hgraph.preimage (Continuous.Prod.mk z0)
    have hset : (fun y : ι → ℝ => (z0, y)) ⁻¹'
        {p : (ι → ℝ) × (ι → ℝ) | p.1 ∈ Δ ι ∧ p.2 ∈ φ p.1} = φ z0 := by
      ext y
      simp [hz0Δ]
    rw [hset] at h
    exact h
  refine ⟨z0, hz0Δ, ?_⟩
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨η, hη, huhc⟩ := uhc_at φ hgraph hsub z0 hz0Δ (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hη)
  have hev : ∀ᶠ k in atTop, dist (z (θ k)) z0 < min (η / 2) (ε / 2) := by
    have h := tendsto_iff_dist_tendsto_zero.1 hθlim
    exact h.eventually (gt_mem_nhds (lt_min (half_pos hη) (half_pos hε)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨k, hkK, hkN⟩ : ∃ k, K ≤ k ∧ N ≤ k := ⟨max K N, le_max_left _ _, le_max_right _ _⟩
  have hdz : dist (z (θ k)) z0 < min (η / 2) (ε / 2) := hN k hkN
  have hdz1 : dist (z (θ k)) z0 < η / 2 := lt_of_lt_of_le hdz (min_le_left _ _)
  have hdz2 : dist (z (θ k)) z0 < ε / 2 := lt_of_lt_of_le hdz (min_le_right _ _)
  have hkθ : k ≤ θ k := hθmono.id_le k
  have hrm : 1 / (((θ k : ℕ) : ℝ) + 1) < η / 2 := by
    have h1 : (K : ℝ) ≤ (θ k : ℝ) := by exact_mod_cast le_trans hkK hkθ
    calc 1 / (((θ k : ℕ) : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ < η / 2 := hK
  -- every centre carrying positive weight lies within η of z0, so its value is ε/2-close to φ z0
  have hmain : ∀ x ∈ T (θ k), 0 < w (θ k) x → ∃ b ∈ φ z0, dist (p (θ k) x) b < ε / 2 := by
    intro x hx hwx
    have hxΔ : x ∈ Δ ι := (hp (θ k) x hx).1
    have h1 : dist (z (θ k)) x < η / 2 := lt_trans (hwr (θ k) x hx hwx) hrm
    have h2 := dist_triangle x (z (θ k)) z0
    have h3 := dist_comm x (z (θ k))
    have hd : dist x z0 < η := by linarith
    exact huhc x hxΔ hd _ (hp (θ k) x hx).2
  have hwpos : ∀ x ∈ T (θ k), w (θ k) x ≠ 0 → 0 < w (θ k) x := fun x hx hne0 =>
    lt_of_le_of_ne (hw0 (θ k) x hx) (fun h => hne0 h.symm)
  have hvpos : ∀ x ∈ T (θ k), w (θ k) x • p (θ k) x ≠ 0 → 0 < w (θ k) x := fun x hx hne0 =>
    lt_of_le_of_ne (hw0 (θ k) x hx) (fun h => hne0 (by rw [← h, zero_smul]))
  have hw1S : ∑ x ∈ (T (θ k)).filter (fun x => 0 < w (θ k) x), w (θ k) x = 1 := by
    rw [Finset.sum_filter_of_ne hwpos]
    exact hw1 (θ k)
  have hrep : z (θ k) = ∑ x ∈ (T (θ k)).filter (fun x => 0 < w (θ k) x),
      w (θ k) x • p (θ k) x := by
    rw [Finset.sum_filter_of_ne hvpos]
    exact hzrep (θ k)
  have hzS : z (θ k) ∈ Metric.thickening (ε / 2) (φ z0) := by
    rw [hrep]
    refine Convex.sum_mem ((hconv z0 hz0Δ).thickening (ε / 2)) ?_ hw1S ?_
    · intro x hx
      exact hw0 (θ k) x (Finset.mem_filter.1 hx).1
    · intro x hx
      obtain ⟨b, hb, hd⟩ := hmain x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      exact mem_thickening_iff.2 ⟨b, hb, hd⟩
  obtain ⟨b, hb, hdb⟩ := mem_thickening_iff.1 hzS
  refine ⟨b, hb, ?_⟩
  have h3 := dist_triangle z0 (z (θ k)) b
  have h4 : dist z0 (z (θ k)) < ε / 2 := by
    rw [dist_comm]
    exact hdz2
  linarith

#print axioms brouwer_Δ
#print axioms sum_mem_Δ
#print axioms approx_fixed
#print axioms uhc_at
#print axioms kakutani_simplex

end KakutaniSimplex
