/-
eq:eu:T2b, finite-dimensional balancing step, from the external (lead-verified) Kakutani theorem
`kakutani_fixed_point` (ext/fpt-src/FixedPointTheorems/kakutani.lean).

`balance_kakutani`: let `R` be a correspondence on the simplex Δ with values in Δ that are convex
and non-empty, whose graph `{(x, y) | x ∈ Δ ∧ y ∈ R x}` is closed, such that `y_i = 0` whenever
`y ∈ R x` and `x_i = 0`, and let `g : Δ → Δ` be continuous. Then `g x ∈ R x` for some `x ∈ Δ`.
(This is the excess-demand Lemma eqP:eu:tangent for `Z = g - R`, proved with the map
`(x, y) ↦ {T(x, y)} × R(x)`, `T(x, y)_i = (x_i + max(g_i(x) - y_i, 0)) / (1 + Σ_j max(...))`.)
No fixed point or balancing property is assumed: Kakutani is the proved external theorem.
-/
import FixedPointTheorems.kakutani
import EqEuT2a

open Set BigOperators Topology

set_option linter.deprecated false

namespace EqEuT2b

open EqEuT2a (Δ)

theorem Δ_eq {ι : Type*} [Fintype ι] : Δ ι = stdSimplex ℝ ι := rfl

theorem Δ_convex {ι : Type*} [Fintype ι] : Convex ℝ (Δ ι) := convex_stdSimplex ℝ ι

theorem Δ_compact {ι : Type*} [Fintype ι] : IsCompact (Δ ι) := isCompact_stdSimplex ℝ ι

theorem Δ_closed {ι : Type*} [Fintype ι] : IsClosed (Δ ι) := isClosed_stdSimplex ℝ ι

theorem Δ_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] : (Δ ι).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

theorem balance_kakutani {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R : (ι → ℝ) → Set (ι → ℝ)) (g : (ι → ℝ) → (ι → ℝ))
    (hgm : MapsTo g (Δ ι) (Δ ι)) (hg : ContinuousOn g (Δ ι))
    (hRsub : ∀ x ∈ Δ ι, R x ⊆ Δ ι) (hRcvx : ∀ x ∈ Δ ι, Convex ℝ (R x))
    (hRne : ∀ x ∈ Δ ι, (R x).Nonempty)
    (hRcl : IsClosed {p : (ι → ℝ) × (ι → ℝ) | p.1 ∈ Δ ι ∧ p.2 ∈ R p.1})
    (hzero : ∀ x ∈ Δ ι, ∀ y ∈ R x, ∀ i, x i = 0 → y i = 0) :
    ∃ x ∈ Δ ι, g x ∈ R x := by
  let P (p : (ι → ℝ) × (ι → ℝ)) (i : ι) : ℝ := max (g p.1 i - p.2 i) 0
  let C (p : (ι → ℝ) × (ι → ℝ)) : ℝ := ∑ i, P p i
  let T (p : (ι → ℝ) × (ι → ℝ)) : ι → ℝ := fun i => (p.1 i + P p i) / (1 + C p)
  have hP (p) (i : ι) : 0 ≤ P p i := le_max_right _ _
  have hC (p) : 0 ≤ C p := Finset.sum_nonneg fun i _ => hP p i
  have hc' (p) : 0 < 1 + C p := by linarith [hC p]
  have hTmaps (p : (ι → ℝ) × (ι → ℝ)) (hx : p.1 ∈ Δ ι) : T p ∈ Δ ι := by
    refine ⟨fun i => div_nonneg (add_nonneg (hx.1 i) (hP p i)) (hc' p).le, ?_⟩
    change (∑ i, (p.1 i + P p i) / (1 + C p)) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, hx.2]
    exact div_self (hc' p).ne'
  let s : Set ((ι → ℝ) × (ι → ℝ)) := Δ ι ×ˢ Δ ι
  have hgs : ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) => g p.1) s :=
    hg.comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hPc (i : ι) : ContinuousOn (fun p => P p i) s :=
    (((continuous_apply i).comp_continuousOn hgs).sub
      ((continuous_apply i).comp continuous_snd).continuousOn).sup continuousOn_const
  have hTon : ContinuousOn T s := by
    apply continuousOn_pi.mpr
    intro i
    exact (((continuous_apply i).comp continuous_fst).continuousOn.add (hPc i)).div
      (continuousOn_const.add (continuousOn_finsetSum _ fun j _ => hPc j))
      (fun p _ => (hc' p).ne')
  have hTc : Continuous (fun z : s => T z.1) := hTon.restrict
  let f : s → Set ((ι → ℝ) × (ι → ℝ)) := fun z => ({T z.1} : Set (ι → ℝ)) ×ˢ R z.1.1
  have hcg : closedGraph f := by
    have he : {z : s × ((ι → ℝ) × (ι → ℝ)) | z.2 ∈ f z.1} =
        {z | z.2.1 = T z.1.1} ∩
          (fun z : s × ((ι → ℝ) × (ι → ℝ)) => (z.1.1.1, z.2.2)) ⁻¹'
            {p : (ι → ℝ) × (ι → ℝ) | p.1 ∈ Δ ι ∧ p.2 ∈ R p.1} := by
      ext z
      simp only [f, mem_setOf_eq, mem_prod, mem_singleton_iff, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, z.1.2.1, h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
    unfold closedGraph
    rw [he]
    refine IsClosed.inter (isClosed_eq (continuous_fst.comp continuous_snd)
      (hTc.comp continuous_fst)) (hRcl.preimage ?_)
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd)
  have hne : s.Nonempty := Δ_nonempty.prod Δ_nonempty
  have hs_cvx : Convex ℝ s := Δ_convex.prod Δ_convex
  have hs_cpt : IsCompact s := Δ_compact.prod Δ_compact
  obtain ⟨z, hz⟩ := kakutani_fixed_point s hs_cvx hs_cpt hne f hcg (fun z =>
    ⟨prod_subset_prod_iff.2 (Or.inl ⟨singleton_subset_iff.2 (hTmaps z.1 z.2.1),
        hRsub _ z.2.1⟩),
      (convex_singleton _).prod (hRcvx _ z.2.1),
      (singleton_nonempty _).prod (hRne _ z.2.1)⟩)
  -- z.1 = (x, y) with x = T(x, y) and y ∈ R x
  obtain ⟨hfix, hyR⟩ := hz
  set x : ι → ℝ := z.1.1 with hxdef
  set y : ι → ℝ := z.1.2 with hydef
  have hx : x ∈ Δ ι := z.2.1
  have hy : y ∈ Δ ι := hRsub x hx hyR
  have hfix' : T z.1 = x := (mem_singleton_iff.1 hfix).symm
  have hcoord (i : ι) : P z.1 i = x i * C z.1 := by
    have hh := congrFun hfix' i
    change (x i + P z.1 i) / (1 + C z.1) = x i at hh
    have he := (div_eq_iff (hc' z.1).ne').mp hh
    linarith [show x i * (1 + C z.1) = x i + x i * C z.1 by ring]
  have hsum : ∑ i, (g x i - y i) = 0 := by
    rw [Finset.sum_sub_distrib, (hgm hx).2, hy.2, sub_self]
  have hPdef (i : ι) : P z.1 i = max (g x i - y i) 0 := rfl
  have hcz : C z.1 = 0 := by
    by_contra hn
    have hp : 0 < C z.1 := lt_of_le_of_ne (hC z.1) (fun he => hn he.symm)
    have hdpos (i : ι) : 0 ≤ g x i - y i := by
      rcases (hx.1 i).eq_or_lt with hz0 | hz0
      · rw [hzero x hx y hyR i hz0.symm, sub_zero]
        exact (hgm hx).1 i
      · have hh : 0 < P z.1 i := by rw [hcoord]; exact mul_pos hz0 hp
        by_contra hn'
        have hd : g x i - y i ≤ 0 := le_of_not_ge hn'
        rw [hPdef, max_eq_right hd] at hh
        exact lt_irrefl _ hh
    have hd0 (i : ι) : g x i - y i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hdpos j).mp hsum i (Finset.mem_univ _)
    apply hn
    change ∑ i, P z.1 i = 0
    simp only [hPdef, hd0, max_self, Finset.sum_const_zero]
  have hdle (i : ι) : g x i - y i ≤ 0 := by
    have hpz : P z.1 i = 0 := by rw [hcoord, hcz, mul_zero]
    rw [hPdef] at hpz
    exact (le_max_left (g x i - y i) 0).trans_eq hpz
  have hd0 (i : ι) : g x i - y i = 0 := by
    have hh : ∑ j, -(g x j - y j) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => neg_nonneg.mpr (hdle j)).mp hh i (Finset.mem_univ _)
    linarith
  have hgy : g x = y := funext fun i => by linarith [hd0 i]
  exact ⟨x, hx, hgy ▸ hyR⟩

#print axioms balance_kakutani

end EqEuT2b
