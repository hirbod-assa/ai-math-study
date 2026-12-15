/-
eq:eu:T2a. With no ties the winner-income fractions f and endowment-income
fractions g have a common value at a simplex weight, yielding the specified
jackpot equilibrium. Here Δ is the simplex of weights and f,g are the two
fraction maps from the document, represented as continuous simplex maps.
The zero-weight property is supplied directly. The theorem checks the
fixed-point reduction conditional on Brouwer's fixed-point theorem.
Continuity from the no-tie assumption, the probability integrals, and
the implementation of the equilibrium after balancing are outside the file.
-/
import Mathlib
open Set BigOperators
namespace EqEuT2a

def Δ (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1}

theorem balance_of_brouwer {ι : Type*} [Fintype ι]
    (f g : (ι → ℝ) → (ι → ℝ))
    (hf : MapsTo f (Δ ι) (Δ ι)) (hg : MapsTo g (Δ ι) (Δ ι))
    (hfc : ContinuousOn f (Δ ι)) (hgc : ContinuousOn g (Δ ι))
    (hzero : ∀ x ∈ Δ ι, ∀ i, x i = 0 → f x i = 0)
    (brouwer : ∀ F : (ι → ℝ) → (ι → ℝ), MapsTo F (Δ ι) (Δ ι) →
      ContinuousOn F (Δ ι) → ∃ x ∈ Δ ι, F x = x) :
    ∃ x ∈ Δ ι, f x = g x := by
  let d (x : ι → ℝ) (i : ι) := g x i - f x i
  let P (x : ι → ℝ) (i : ι) := max (d x i) 0
  let C (x : ι → ℝ) := ∑ i, P x i
  let F (x : ι → ℝ) (i : ι) := (x i + P x i) / (1 + C x)
  have hP (x : ι → ℝ) (i : ι) : 0 ≤ P x i := le_max_right _ _
  have hC (x : ι → ℝ) : 0 ≤ C x := Finset.sum_nonneg fun i _ => hP x i
  have hc' (x : ι → ℝ) : 0 < 1 + C x := by linarith [hC x]
  have hMaps : MapsTo F (Δ ι) (Δ ι) := by
    intro x hx
    refine ⟨fun i => div_nonneg (add_nonneg (hx.1 i) (hP x i)) (hc' x).le,?_⟩
    change (∑ i, (x i + P x i)/(1+C x)) = 1
    rw [← Finset.sum_div,Finset.sum_add_distrib,hx.2]
    exact div_self (hc' x).ne'
  have hPc (i : ι) : ContinuousOn (fun x => P x i) (Δ ι) := by
    apply ContinuousOn.sup _ continuousOn_const
    exact ((continuous_apply i).continuousOn.comp hgc (hg)).sub
      ((continuous_apply i).continuousOn.comp hfc (hf))
  have hFc : ContinuousOn F (Δ ι) := by
    apply continuousOn_pi.mpr
    intro i
    exact ((continuous_apply i).continuousOn.add (hPc i)).div
      (continuousOn_const.add (continuousOn_finsetSum _ fun j _ => hPc j))
      (fun x _ => (hc' x).ne')
  obtain ⟨x,hx,hfix⟩ := brouwer F hMaps hFc
  have hcoord (i : ι) : P x i = x i * C x := by
    have hh := congrFun hfix i
    change (x i + P x i)/(1+C x) = x i at hh
    have he := (div_eq_iff (hc' x).ne').mp hh
    linarith [show x i * (1+C x) = x i + x i * C x by ring]
  have hsum : ∑ i, d x i = 0 := by
    change ∑ i, (g x i - f x i) = 0
    rw [Finset.sum_sub_distrib,(hg hx).2,(hf hx).2,sub_self]
  have hcz : C x = 0 := by
    by_contra hn
    have hp : 0 < C x := lt_of_le_of_ne (hC x) (fun he => hn he.symm)
    have hdpos (i : ι) : 0 ≤ d x i := by
      rcases (hx.1 i).eq_or_lt with hz | hz
      · change 0 ≤ g x i - f x i
        rw [hzero x hx i hz.symm,sub_zero]
        exact (hg hx).1 i
      · have hh : 0 < P x i := by rw [hcoord]; positivity
        by_contra hn'
        have hd : d x i ≤ 0 := le_of_not_ge hn'
        simp [P,max_eq_right hd] at hh
    have hd0 (i : ι) : d x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hdpos j).mp hsum i (Finset.mem_univ _)
    apply hn
    simp [C,P,hd0]
  have hdle (i : ι) : d x i ≤ 0 := by
    have hpz : P x i = 0 := by simp [hcoord,hcz]
    exact (le_max_left (d x i) 0).trans_eq hpz
  have hd0 (i : ι) : d x i = 0 := by
    have hh : ∑ j, -d x j = 0 := by rw [Finset.sum_neg_distrib,hsum,neg_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => neg_nonneg.mpr (hdle j)).mp hh i (Finset.mem_univ _)
    linarith
  exact ⟨x,hx,funext fun i => by have h := hd0 i; dsimp [d] at h; linarith⟩

#print axioms balance_of_brouwer
end EqEuT2a
