/-
rdu:wmain, core part 1: the layer functional of a lottery written as a weakly ordered list with
levels, the bridge to the `Lottery` definitions of `WBase`, the exact gap formula for
`u = id + ε g`, `h(s) = s - ε e(s)` on the levels, and the snapping reduction
(every lottery with at most `k` values is dominated by a list with `k` points and levels in `T`).
-/
import WBase

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false

namespace LPB1

lemma exists_vec' (X : Lottery) (k : ℕ) (hk : X.supp.card ≤ k) :
    ∃ (x p : ℕ → ℝ), IsVec k x p ∧ 0 < p 0 ∧ (∀ i < k, x i ∈ X.supp) ∧
      X.mean = ∑ i ∈ Finset.range k, p i * x i ∧
      ∀ u H : ℝ → ℝ, V u H X
        = ∑ i ∈ Finset.range k, (H (sig p k i) - H (sig p k (i+1))) * u (x i) := by
  classical
  set m := X.supp.card with hm
  have hm0 : 0 < m := Finset.card_pos.2 X.supp_nonempty
  set e := X.supp.orderEmbOfFin hm.symm with he
  set x : ℕ → ℝ := fun i => e ⟨min i (m-1), by omega⟩ with hx
  set p : ℕ → ℝ := fun i => if i < m then X.p (x i) else 0 with hp
  have hmem : ∀ i, x i ∈ X.supp := fun i => Finset.orderEmbOfFin_mem _ _ _
  have himg : (Finset.range m).image x = X.supp := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
      exact hmem i
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      have hi' : i < m := by simpa using hi
      have hj' : j < m := by simpa using hj
      have := e.injective hij
      rw [Fin.mk.injEq] at this
      omega
  have hinj : Set.InjOn x (Finset.range m) :=
    Finset.injOn_of_card_image_eq (by rw [himg, Finset.card_range])
  have hsum : ∀ g : ℝ → ℝ, ∑ i ∈ Finset.range k, p i * g (x i) = ∑ y ∈ X.supp, X.p y * g y := by
    intro g
    have : ∑ i ∈ Finset.range k, p i * g (x i) = ∑ i ∈ Finset.range m, X.p (x i) * g (x i) := by
      rw [← Finset.sum_subset (Finset.range_mono hk)]
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [hp, if_pos (Finset.mem_range.1 hi)]
      · intro i _ hi
        simp only [hp, if_neg (show ¬ i < m by simpa using hi), zero_mul]
    rw [this, ← himg, Finset.sum_image hinj]
  have hvec : IsVec k x p := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij _
      apply e.monotone
      show min i (m-1) ≤ min j (m-1)
      omega
    · intro i _
      simp only [hp]
      split
      · exact (X.pos _ (hmem i)).le
      · exact le_rfl
    · have := hsum (fun _ => 1)
      simpa [X.total] using this
  have hX : ∀ y ∈ (ofVec k x p hvec).supp, y ∈ X.supp := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := ofVec_supp_mem hvec hy
    exact hmem i
  have hpeq : ∀ y ∈ X.supp, (ofVec k x p hvec).p y = X.p y := by
    intro y hy
    have h1 := hsum (fun z => if z = y then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h1
    rw [← Finset.sum_filter, Finset.sum_ite_eq' X.supp y, if_pos hy] at h1
    exact h1
  have hsupp : (ofVec k x p hvec).supp = X.supp := by
    apply Finset.Subset.antisymm hX
    intro y hy
    have h0 : 0 < (ofVec k x p hvec).p y := by rw [hpeq y hy]; exact X.pos y hy
    have : ∃ i ∈ (Finset.range k).filter (fun i => x i = y), 0 < p i := by
      by_contra hc
      push Not at hc
      exact absurd (Finset.sum_nonpos hc) (not_le.2 h0)
    obtain ⟨i, hi, hpi⟩ := this
    obtain ⟨hik, rfl⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_image_of_mem x (Finset.mem_filter.2 ⟨hik, hpi⟩)
  have hS : ∀ t, (ofVec k x p hvec).S t = X.S t := by
    intro t
    unfold Lottery.S
    rw [hsupp]
    exact Finset.sum_congr rfl (fun y hy => hpeq y (Finset.mem_filter.1 hy).1)
  have hSgt : ∀ t, (ofVec k x p hvec).Sgt t = X.Sgt t := by
    intro t
    unfold Lottery.Sgt
    rw [hsupp]
    exact Finset.sum_congr rfl (fun y hy => hpeq y (Finset.mem_filter.1 hy).1)
  refine ⟨x, p, hvec, ?_, fun i _ => hmem i, ?_, ?_⟩
  · simp only [hp, if_pos hm0]; exact X.pos _ (hmem 0)
  · have := hsum id
    simpa [Lottery.mean] using this.symm
  · intro u H
    rw [← ofVec_V hvec]
    unfold V
    rw [hsupp]
    exact Finset.sum_congr rfl (fun y _ => by rw [hS, hSgt])
end LPB1

namespace WMain
open LPB1

/-- Layer functional `Σ_{1 ≤ i < n} φ(S_i) (ψ(x_i) - ψ(x_{i-1}))`. -/
noncomputable def Lam (φ ψ : ℝ → ℝ) (n : ℕ) (x S : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 n, φ (S i) * (ψ (x i) - ψ (x (i-1)))

/-- `W = E X - x_0 = Σ S_i (x_i - x_{i-1})`. -/
noncomputable def Wf (n : ℕ) (x S : ℕ → ℝ) : ℝ := Lam id id n x S

/-- First-order functional `F_{g,e} = E g(X) - g(E X) - Σ e(S_i)(x_i - x_{i-1})`
(layer form `E g(X) = g(x_0) + Σ S_i (g(x_i) - g(x_{i-1}))`). -/
noncomputable def Ff (g e : ℝ → ℝ) (n : ℕ) (x S : ℕ → ℝ) : ℝ :=
  g (x 0) + Lam id g n x S - g (x 0 + Wf n x S) - Lam e id n x S

/-- Abel summation. -/
lemma abel (a b : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, (a i - a (i+1)) * b i =
      a 0 * b 0 - a n * b (n-1) + ∑ i ∈ Finset.Ico 1 n, a i * (b i - b (i-1)) := by
  induction n, hn using Nat.le_induction with
  | base => simp; ring
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hn]
    have : n + 1 - 1 = n := by omega
    rw [this]
    ring

/-- A list with `n` points `x_0 ≤ … ≤ x_{n-1}` in `[0,B]`, levels `S_0 = 1`, `S_i ∈ T` (`i ≥ 1`),
non-increasing. -/
structure IsLR (B : ℝ) (T : Set ℝ) (n : ℕ) (x S : ℕ → ℝ) : Prop where
  pos : 1 ≤ n
  xmem : ∀ i < n, x i ∈ Set.Icc 0 B
  xmono : ∀ i j, i ≤ j → j < n → x i ≤ x j
  S0 : S 0 = 1
  Smem : ∀ i, 1 ≤ i → i < n → S i ∈ T
  Santi : ∀ i, 1 ≤ i → i + 1 < n → S (i+1) ≤ S i

/-- levels extended by `0` from `n` on -/
noncomputable def Sx (n : ℕ) (S : ℕ → ℝ) (i : ℕ) : ℝ := if i < n then S i else 0

/-- masses of the list -/
noncomputable def pm (n : ℕ) (S : ℕ → ℝ) (i : ℕ) : ℝ := Sx n S i - Sx n S (i+1)

section bridge
variable {B : ℝ} {T : Set ℝ} {n : ℕ} {x S : ℕ → ℝ}

lemma LR_S_nonneg (hT : T ⊆ Set.Icc 0 1) (h : IsLR B T n x S) (i : ℕ) (hi : i < n) :
    0 ≤ S i ∧ S i ≤ 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [h.S0]; norm_num
  · exact hT (h.Smem i hi0 hi)

lemma LR_S_succ_le (hT : T ⊆ Set.Icc 0 1) (h : IsLR B T n x S) (i : ℕ) (hi : i + 1 < n) :
    S (i+1) ≤ S i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [h.S0]; exact (hT (h.Smem 1 le_rfl hi)).2
  · exact h.Santi i hi0 hi

lemma isVec_LR (hT : T ⊆ Set.Icc 0 1) (h : IsLR B T n x S) : IsVec n x (pm n S) := by
  refine ⟨h.xmono, ?_, ?_⟩
  · intro i hi
    unfold pm Sx
    rw [if_pos hi]
    by_cases h1 : i + 1 < n
    · rw [if_pos h1]; linarith [LR_S_succ_le hT h i h1]
    · rw [if_neg h1]; linarith [(LR_S_nonneg hT h i hi).1]
  · unfold pm
    rw [Finset.sum_range_sub']
    unfold Sx
    rw [if_pos (by have := h.pos; omega), if_neg (lt_irrefl n), h.S0]
    norm_num

lemma sig_LR (i : ℕ) (hi : i ≤ n) : sig (pm n S) n i = Sx n S i := by
  unfold sig pm
  rw [Finset.sum_Ico_eq_sub _ hi, Finset.sum_range_sub', Finset.sum_range_sub']
  unfold Sx
  rw [if_neg (lt_irrefl n)]
  ring

lemma V_LR (hT : T ⊆ Set.Icc 0 1) (h : IsLR B T n x S) (u H : ℝ → ℝ) (h0 : H 0 = 0)
    (h1 : H 1 = 1) :
    V u H (ofVec n x (pm n S) (isVec_LR hT h)) =
      u (x 0) + ∑ i ∈ Finset.Ico 1 n, H (S i) * (u (x i) - u (x (i-1))) := by
  rw [ofVec_V]
  have hn := h.pos
  have e1 : ∑ i ∈ Finset.range n, (H (sig (pm n S) n i) - H (sig (pm n S) n (i+1))) * u (x i) =
      ∑ i ∈ Finset.range n, ((H ∘ Sx n S) i - (H ∘ Sx n S) (i+1)) * u (x i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [sig_LR i hi'.le, sig_LR (i+1) hi']
    rfl
  rw [e1, abel _ _ n hn]
  simp only [Function.comp]
  have hs0 : Sx n S 0 = 1 := by unfold Sx; rw [if_pos (by omega), h.S0]
  have hsn : Sx n S n = 0 := by unfold Sx; rw [if_neg (lt_irrefl n)]
  rw [hs0, hsn, h0, h1]
  have : ∑ i ∈ Finset.Ico 1 n, H (Sx n S i) * (u (x i) - u (x (i - 1))) =
      ∑ i ∈ Finset.Ico 1 n, H (S i) * (u (x i) - u (x (i - 1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold Sx; rw [if_pos (Finset.mem_Ico.1 hi).2]
  rw [this]; ring

lemma mean_LR (hT : T ⊆ Set.Icc 0 1) (h : IsLR B T n x S) :
    (ofVec n x (pm n S) (isVec_LR hT h)).mean = x 0 + Wf n x S := by
  rw [ofVec_mean]
  have hn := h.pos
  unfold pm
  rw [abel _ _ n hn]
  have hs0 : Sx n S 0 = 1 := by unfold Sx; rw [if_pos (by omega), h.S0]
  have hsn : Sx n S n = 0 := by unfold Sx; rw [if_neg (lt_irrefl n)]
  rw [hs0, hsn]
  unfold Wf Lam
  have : ∑ i ∈ Finset.Ico 1 n, Sx n S i * (x i - x (i - 1)) =
      ∑ i ∈ Finset.Ico 1 n, id (S i) * (id (x i) - id (x (i - 1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold Sx; rw [if_pos (Finset.mem_Ico.1 hi).2]; rfl
  rw [this]; ring

lemma ofVec_InI_LR (hT : T ⊆ Set.Icc 0 1) (h : IsLR B T n x S) :
    (ofVec n x (pm n S) (isVec_LR hT h)).InI 0 B :=
  ofVec_InI _ (fun i hi => h.xmem i hi)

end bridge

/-- The exact gap formula (Lemma "first-order gap"): for `u = id + ε g` and levels with
`H(S_i) = S_i - ε e(S_i)`, `V - u(x_0 + W) = ε F_{g,e} - ε² Σ e(S_i)(g(x_i) - g(x_{i-1}))`. -/
lemma gap_formula (g e H : ℝ → ℝ) (ε : ℝ) (n : ℕ) (x S : ℕ → ℝ)
    (hS : ∀ i, 1 ≤ i → i < n → H (S i) = S i - ε * e (S i)) :
    ((fun t => t + ε * g t) (x 0) +
      ∑ i ∈ Finset.Ico 1 n, H (S i) * ((fun t => t + ε * g t) (x i) - (fun t => t + ε * g t) (x (i-1))))
      - (fun t => t + ε * g t) (x 0 + Wf n x S)
      = ε * Ff g e n x S - ε ^ 2 * Lam e g n x S := by
  have key : ∑ i ∈ Finset.Ico 1 n,
      H (S i) * ((fun t => t + ε * g t) (x i) - (fun t => t + ε * g t) (x (i-1)))
      = Wf n x S + ε * Lam id g n x S - ε * Lam e id n x S - ε ^ 2 * Lam e g n x S := by
    unfold Wf Lam
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    rw [hS i hi'.1 hi'.2]
    simp only [id]
    ring
  rw [key]
  unfold Ff
  simp only
  ring

end WMain
