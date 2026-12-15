/-
eq:ups:O1. In the constant-wealth linear-utility range the downward utility
set equals the downward convex hull of scaled jackpot vectors, is convex,
and each Pareto optimum maximises a simplex-weighted sum.
Here U is the utility possibility set, J is the set of jackpot vectors
already scaled by a*x, and down implements subtraction of the nonnegative
orthant. The two inclusions are explicit hypotheses, representing the
jackpot bound and hull-attainment theorems; no probability model is needed
for the finite-dimensional separation step.
-/
import Mathlib
open Set BigOperators
namespace EqUpsO1

def down {ι : Type*} (U : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {z | ∃ v ∈ U, ∀ i, z i ≤ v i}

def weaklyUndominated {ι : Type*} (K : Set (ι → ℝ)) (u : ι → ℝ) : Prop :=
  ¬ ∃ v ∈ K, ∀ i, u i < v i

theorem down_convex {ι : Type*} {U : Set (ι → ℝ)} (hU : Convex ℝ U) :
    Convex ℝ (down U) := by
  rintro x ⟨v,hv,hx⟩ y ⟨w,hw,hy⟩ a b ha hb hab
  exact ⟨a • v + b • w,hU hv hw ha hb hab,fun i =>
    add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)⟩

theorem supporting_simplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hd : ∀ v ∈ K, ∀ z, z ≤ v → z ∈ K) {u : ι → ℝ} (hu : u ∈ K)
    (hmax : weaklyUndominated K u) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) = 1 ∧
      ∀ v ∈ K, ∑ i, l i * v i ≤ ∑ i, l i * u i := by
  have hopen : IsOpen {v : ι → ℝ | ∀ i, v i < u i} := by
    rw [show {v : ι → ℝ | ∀ i, v i < u i} = ⋂ i, {v : ι → ℝ | v i < u i} by ext; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hnonempty : (interior K).Nonempty := by
    refine ⟨fun i => u i - 1, interior_maximal ?_ hopen ?_⟩
    · exact fun v hv => hd u hu v (fun i => (hv i).le)
    · exact fun i => sub_lt_self _ zero_lt_one
  have hboundary : u ∉ interior K := by
    intro hint
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hint
    let v : ι → ℝ := fun i => u i + ε/2
    have hv : v ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      change dist (u i + ε/2) (u i) < ε
      rw [Real.dist_eq]
      rw [show u i + ε/2 - u i = ε/2 by ring, abs_of_pos (by positivity)]
      linarith
    exact hmax ⟨v,interior_subset (hball hv),fun i => by dsimp [v]; linarith⟩
  obtain ⟨F,hF,hbound⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hK hboundary hnonempty
  let e (i : ι) : ι → ℝ := Pi.single i 1
  let a (i : ι) := F (e i)
  have he (i j : ι) : 0 ≤ e i j := by
    by_cases h : j = i <;> simp [e,h,Pi.single_eq_of_ne]
  have ha (i : ι) : 0 ≤ a i := by
    have hv := hbound (u - e i) (hd u hu _ (fun j => sub_le_self _ (he i j)))
    rw [map_sub] at hv
    dsimp [a]
    linarith
  have hrepr (v : ι → ℝ) : F v = ∑ i, a i * v i := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [e,a,mul_comm]
  have hsum : 0 < ∑ i, a i := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => ha i)
    intro hzero
    have haz (i : ι) : a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).mp hzero.symm i (Finset.mem_univ _)
    apply hF
    ext v
    simp [hrepr,haz]
  refine ⟨fun i => a i / (∑ j, a j),fun i => div_nonneg (ha i) hsum.le,?_,?_⟩
  · rw [← Finset.sum_div, div_self hsum.ne']
  · intro v hv
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← hrepr, ← hrepr]
    exact div_le_div_of_nonneg_right (hbound v hv) hsum.le

theorem frontier {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U J : Set (ι → ℝ))
    (jackpot_bound : U ⊆ down (convexHull ℝ J))
    (hull_attainment : convexHull ℝ J ⊆ down U) :
    down U = down (convexHull ℝ J) ∧ Convex ℝ (down U) ∧
    ∀ u ∈ U, (¬ ∃ v ∈ U, u ≤ v ∧ ∃ i, u i < v i) →
      ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) = 1 ∧
        ∀ v ∈ U, ∑ i, l i * v i ≤ ∑ i, l i * u i := by
  have transDown {S T : Set (ι → ℝ)} (h : S ⊆ down T) : down S ⊆ down T := by
    rintro z ⟨v,hv,hz⟩
    obtain ⟨w,hw,hvw⟩ := h hv
    exact ⟨w,hw,fun i => (hz i).trans (hvw i)⟩
  have he := Subset.antisymm (transDown jackpot_bound) (transDown hull_attainment)
  have hc : Convex ℝ (down U) := he ▸ down_convex (convex_convexHull ℝ J)
  refine ⟨he,hc,?_⟩
  intro u hu hpo
  have inc : U ⊆ down U := fun v hv => ⟨v,hv,fun _ => le_rfl⟩
  have hweak : weaklyUndominated (down U) u := by
    rintro ⟨z,⟨v,hv,hz⟩,hstrict⟩
    have hh (i : ι) : u i < v i := (hstrict i).trans_le (hz i)
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact hpo ⟨v,hv,fun j => (hh j).le,i,hh i⟩
  obtain ⟨l,hl,hs,hb⟩ := supporting_simplex hc
    (by rintro v ⟨w,hw,hvw⟩ z hz; exact ⟨w,hw,fun i => (hz i).trans (hvw i)⟩)
    (inc hu) hweak
  exact ⟨l,hl,hs,fun v hv => hb v (inc hv)⟩

#print axioms supporting_simplex
#print axioms frontier
end EqUpsO1
