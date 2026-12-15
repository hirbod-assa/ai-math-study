/-
eq:eu:T2b. The ties-and-atoms proof balances winner and endowment fractions
by a convex-valued fixed point, then uses ER to implement the split.
Here Δ is the weight and fraction simplex, g is the endowment-income
map, and R is the correspondence of feasible tie-split income fractions.
The finite-dimensional balancing step is proved with the product form
of Kakutani as an explicit hypothesis. The closed graph, compactness,
and measurable implementation of R from the economic primitives are
external to this check.
-/
import Mathlib
open Set BigOperators
namespace EqEuT2b

def Δ (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1}

theorem balance_of_kakutani {ι : Type*} [Fintype ι]
    (R : Δ ι → Set (Δ ι)) (g : (ι → ℝ) → (ι → ℝ))
    (hgm : MapsTo g (Δ ι) (Δ ι)) (hg : ContinuousOn g (Δ ι))
    (hzero : ∀ (x y : Δ ι), y ∈ R x → ∀ i, x.val i = 0 → y.val i = 0)
    (kakutani : ∀ T : Δ ι × Δ ι → Δ ι, Continuous T →
      ∃ (x y : Δ ι), T (x,y) = x ∧ y ∈ R x) :
    ∃ x : Δ ι, (⟨g x,hgm x.property⟩ : Δ ι) ∈ R x := by
  let d (x y : ι → ℝ) (i : ι) := g x i - y i
  let P (x y : ι → ℝ) (i : ι) := max (d x y i) 0
  let C (x y : ι → ℝ) := ∑ i, P x y i
  let F (x y : ι → ℝ) (i : ι) := (x i + P x y i) / (1 + C x y)
  have hP (x y : ι → ℝ) (i : ι) : 0 ≤ P x y i := le_max_right _ _
  have hC (x y : ι → ℝ) : 0 ≤ C x y := Finset.sum_nonneg fun i _ => hP x y i
  have hc' (x y : ι → ℝ) : 0 < 1 + C x y := by linarith [hC x y]
  have hMaps (x y : ι → ℝ) (hx : x ∈ Δ ι) : F x y ∈ Δ ι := by
    refine ⟨fun i => div_nonneg (add_nonneg (hx.1 i) (hP x y i)) (hc' x y).le,?_⟩
    change (∑ i, (x i + P x y i)/(1+C x y)) = 1
    rw [← Finset.sum_div,Finset.sum_add_distrib,hx.2]
    exact div_self (hc' x y).ne'
  let T (xy : Δ ι × Δ ι) : Δ ι := ⟨F xy.1 xy.2, hMaps xy.1 xy.2 xy.1.property⟩
  have hxcont : Continuous (fun q : Δ ι × Δ ι => (q.1 : ι → ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hycont : Continuous (fun q : Δ ι × Δ ι => (q.2 : ι → ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hPc (i : ι) : Continuous (fun q : Δ ι × Δ ι => P q.1 q.2 i) := by
    exact (((continuous_apply i).comp ((continuousOn_iff_continuous_domRestrict.mp hg).comp continuous_fst)).sub
      ((continuous_apply i).comp hycont)).max continuous_const
  have hT : Continuous T := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (((continuous_apply i).comp hxcont).add (hPc i)).div
      (continuous_const.add (continuous_finsetSum _ (fun j _ => hPc j)))
      (fun q => (hc' q.1 q.2).ne')
  obtain ⟨x,y,hfix,hyF⟩ := kakutani T hT
  have hx := x.property
  have hy := y.property
  have hfix' : F x y = (x : ι → ℝ) := congrArg Subtype.val hfix
  have hcoord (i : ι) : P x y.val i = x.val i * C x y := by
    have hh := congrFun hfix' i
    change (x.val i + P x y.val i)/(1+C x y) = x.val i at hh
    have he := (div_eq_iff (hc' x y).ne').mp hh
    linarith [show x.val i * (1+C x y) = x.val i + x.val i * C x y by ring]
  have hsum : ∑ i, d x y.val i = 0 := by
    change ∑ i, (g x.val i - y.val i) = 0
    rw [Finset.sum_sub_distrib,(hgm hx).2,hy.2,sub_self]
  have hcz : C x y = 0 := by
    by_contra hn
    have hp : 0 < C x y := lt_of_le_of_ne (hC x y) (fun he => hn he.symm)
    have hdpos (i : ι) : 0 ≤ d x y.val i := by
      rcases (hx.1 i).eq_or_lt with hz | hz
      · change 0 ≤ g x.val i - y.val i
        rw [hzero x y hyF i hz.symm,sub_zero]
        exact (hgm hx).1 i
      · have hh : 0 < P x y.val i := by rw [hcoord]; exact mul_pos hz hp
        by_contra hn'
        have hd : d x y.val i ≤ 0 := le_of_not_ge hn'
        simp [P,max_eq_right hd] at hh
    have hd0 (i : ι) : d x y.val i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hdpos j).mp hsum i (Finset.mem_univ _)
    apply hn
    simp [C,P,hd0]
  have hdle (i : ι) : d x y.val i ≤ 0 := by
    have hpz : P x y.val i = 0 := by simp [hcoord,hcz]
    exact (le_max_left (d x y.val i) 0).trans_eq hpz
  have hd0 (i : ι) : d x y.val i = 0 := by
    have hh : ∑ j, -d x y j = 0 := by rw [Finset.sum_neg_distrib,hsum,neg_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => neg_nonneg.mpr (hdle j)).mp hh i (Finset.mem_univ _)
    linarith
  exact ⟨x, by
    have he : g x = (y : ι → ℝ) := funext fun i => by
      have h := hd0 i
      dsimp [d] at h
      linarith
    simpa [he] using hyF⟩

#print axioms balance_of_kakutani
end EqEuT2b
