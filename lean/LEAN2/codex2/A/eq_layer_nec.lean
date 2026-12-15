/-
eq:layer:nec. Every continuous initially concave distortion satisfying ND
but not globally concave admits a three-valued counterexample for each
number of agents n>=2.
This file specialises to one inverse-S distortion h, linear through
(0,0),(1/4,1/4),(1/2,1/4),(1,1). splitScores is the sum of h on a
probability split, so its least elements compute the two layer costs.
The interleaving example uses two events of probability 1/2, with
intersection 1/4 and union 3/4. The costs of the unit indicators and
of the two layers are computed exactly for every n>=2. Realising
the events with ER and the general necessity argument are outside this file. The shape facts about h (initially concave, not globally concave, not convex) are not proved here.
-/
import Mathlib
open Set BigOperators
namespace EqLayerNec

noncomputable def h (s : ℝ) : ℝ :=
  if s ≤ 1/2 then min s (1/4) else 3/2*s-1/2

def splitScores (n : ℕ) (s : ℝ) : Set ℝ :=
  {u | ∃ p : Fin n → ℝ, (∀ i, p i ∈ Icc 0 1) ∧ (∑ i, p i) = s ∧
    u = ∑ i, h (p i)}

private theorem h_small {s : ℝ} (hs : s ≤ 1/4) : h s = s := by
  unfold h
  rw [ite_eq_left (by linarith : s ≤ 1/2),min_eq_left hs]

private theorem h_mid {s : ℝ} (hs : 1/4 ≤ s) (ht : s ≤ 1/2) : h s = 1/4 := by
  unfold h
  rw [ite_eq_left ht,min_eq_right hs]

private theorem h_big {s : ℝ} (hs : 1/2 < s) : h s = 3/2*s-1/2 :=
  ite_eq_right hs.not_ge

private theorem h_nn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ h s := by
  unfold h
  split
  · exact le_min hs (by norm_num)
  · linarith

theorem lower_high {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) = 3/4) :
    1/2 ≤ ∑ i, h (p i) := by
  classical
  by_cases hb : ∃ j, (1/2 : ℝ) < p j
  · obtain ⟨j,hj⟩ := hb
    let R := Finset.univ.erase j
    have hr : (∑ i ∈ R, p i) + p j = 3/4 :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ j)).trans hs
    have hsmall : ∀ i ∈ R, p i ≤ 1/4 := by
      intro i hi
      have hh := Finset.single_le_sum (f := p) (fun k _ => hp k) hi
      linarith
    have he : (∑ i ∈ R, h (p i)) = ∑ i ∈ R, p i :=
      Finset.sum_congr rfl fun i hi => h_small (hsmall i hi)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    change _ ≤ (∑ i ∈ R, h (p i)) + h (p j)
    rw [he,h_big hj]
    linarith
  · have hcap (j : ι) : p j ≤ 1/2 := le_of_not_gt (fun hj => hb ⟨j,hj⟩)
    by_cases hm : ∃ j, (1/4 : ℝ) < p j
    · obtain ⟨j,hj⟩ := hm
      let R := Finset.univ.erase j
      have hr : (∑ i ∈ R, p i) + p j = 3/4 :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ j)).trans hs
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      change _ ≤ (∑ i ∈ R, h (p i)) + h (p j)
      rw [h_mid hj.le (hcap j)]
      by_cases htwo : ∃ i ∈ R, (1/4 : ℝ) < p i
      · obtain ⟨i,hi,hip⟩ := htwo
        have hh := Finset.single_le_sum (f := fun i => h (p i))
          (fun k _ => h_nn (hp k)) hi
        rw [h_mid hip.le (hcap i)] at hh
        linarith
      · have he : (∑ i ∈ R, h (p i)) = ∑ i ∈ R, p i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact h_small (le_of_not_gt (fun h => htwo ⟨i,hi,h⟩))
        rw [he]
        linarith [hcap j]
    · have he : (∑ i, h (p i)) = ∑ i, p i :=
        Finset.sum_congr rfl fun i _ => h_small (le_of_not_gt (fun hi => hm ⟨i,hi⟩))
      rw [he,hs]
      norm_num

theorem layer_values (n : ℕ) :
    IsLeast (splitScores (n+2) (1/4)) (1/4) ∧
    IsLeast (splitScores (n+2) (3/4)) (1/2) := by
  classical
  let p (a b : ℝ) : Fin (n+2) → ℝ := Fin.cons a (Fin.cons b 0)
  have hp (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      ∀ i, p a b i ∈ Icc (0 : ℝ) 1 := by
    intro i
    refine Fin.cases ha (fun j => ?_) i
    exact Fin.cases hb (fun _ => ⟨le_rfl,zero_le_one⟩) j
  have he (a b : ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
      ∑ i, f (p a b i) = f a+f b := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp [p,hf]
  have he' (a b : ℝ) : ∑ i, p a b i = a+b := he a b id rfl
  constructor
  · refine ⟨⟨p (1/4) 0,hp _ _ (by constructor <;> norm_num) (by constructor <;> norm_num),
      by rw [he']; norm_num,by rw [he _ _ h (by norm_num [h])]; norm_num [h]⟩,?_⟩
    rintro u ⟨q,hq,hs,rfl⟩
    have heq : (∑ i, h (q i)) = ∑ i, q i := by
      apply Finset.sum_congr rfl
      intro i _
      have hh := Finset.single_le_sum (f := q) (fun j _ => (hq j).1) (Finset.mem_univ i)
      rw [hs] at hh
      exact h_small hh
    rw [heq,hs]
  · refine ⟨⟨p (1/2) (1/4),hp _ _ (by constructor <;> norm_num) (by constructor <;> norm_num),
      by rw [he']; norm_num,by rw [he _ _ h (by norm_num [h])]; norm_num [h]⟩,?_⟩
    rintro u ⟨q,hq,hs,rfl⟩
    exact lower_high q (fun i => (hq i).1) hs

theorem interleaving_gap (n : ℕ) :
    ∃ c d : ℝ, IsLeast (splitScores (n+2) (1/4)) c ∧
      IsLeast (splitScores (n+2) (3/4)) d ∧ h (1/2)+h (1/2) < c+d := by
  exact ⟨1/4,1/2,(layer_values n).1,(layer_values n).2,by norm_num [h]⟩

#print axioms lower_high
#print axioms layer_values
#print axioms interleaving_gap
end EqLayerNec
