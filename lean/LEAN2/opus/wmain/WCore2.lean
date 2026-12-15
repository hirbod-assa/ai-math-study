/-
rdu:wmain, core part 2: snapping reduction (k-WRA from the lists with k points), the violation
from one list, and the concrete weighting `h_ε` and snapping map.
-/
import WCore1

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain
open LPB1

/-- Snapping: every lottery with at most `k` values is dominated by a list with `k` points and
levels in `T`. -/
theorem snap_lemma {B : ℝ} {T : Set ℝ} (X : Lottery) (hX : X.InI 0 B) (k : ℕ)
    (hk : X.supp.card ≤ k)
    (u H sn : ℝ → ℝ) (hu : MonotoneOn u (Set.Icc 0 B)) (h0 : H 0 = 0) (h1 : H 1 = 1)
    (hsnT : ∀ s, 0 ≤ s → s < 1 → sn s ∈ T) (hsnle : ∀ s, 0 ≤ s → s < 1 → sn s ≤ s)
    (hsnH : ∀ s, 0 ≤ s → s < 1 → H (sn s) = H s)
    (hsnmono : ∀ s t, 0 ≤ s → s ≤ t → t < 1 → sn s ≤ sn t) (hT : T ⊆ Set.Icc 0 1) :
    ∃ x S : ℕ → ℝ, IsLR B T k x S ∧
      gap u H X ≤ u (x 0) + ∑ i ∈ Finset.Ico 1 k, H (S i) * (u (x i) - u (x (i-1)))
        - u (x 0 + Wf k x S) := by
  obtain ⟨x, p, hv, hp0, hmem, hmean, hV⟩ := exists_vec' X k hk
  have hk1 : 1 ≤ k := le_trans (Finset.card_pos.2 X.supp_nonempty) hk
  set σ : ℕ → ℝ := fun i => sig p k i with hσdef
  have hσsub : ∀ i < k, σ i - σ (i+1) = p i := by
    intro i hi
    simp only [hσdef, sig]
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]; ring
  have hσk : σ k = 0 := by simp [hσdef, sig]
  have hσ0 : σ 0 = 1 := by
    simp only [hσdef, sig]; rw [← Finset.range_eq_Ico]; exact hv.total
  have hσanti : ∀ i j, i ≤ j → σ j ≤ σ i := by
    intro i j hij
    simp only [hσdef, sig]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl; rw [Finset.mem_Ico] at hl ⊢; omega
    · intro l hl _; exact hv.nonneg l (Finset.mem_Ico.1 hl).2
  have hσnn : ∀ i, 0 ≤ σ i := by
    intro i; simp only [hσdef, sig]
    exact Finset.sum_nonneg (fun l hl => hv.nonneg l (Finset.mem_Ico.1 hl).2)
  have hσ1 : ∀ i, 1 ≤ i → σ i < 1 := by
    intro i hi
    have h1' := hσsub 0 (by omega)
    have := hσanti 1 i hi
    rw [hσ0] at h1'
    simp only [zero_add] at h1'
    linarith
  set S : ℕ → ℝ := fun i => if i = 0 then 1 else sn (σ i) with hSdef
  have hSi : ∀ i, 1 ≤ i → S i = sn (σ i) := by
    intro i hi; simp only [hSdef]; rw [if_neg (by omega)]
  have hLR : IsLR B T k x S := by
    refine ⟨hk1, fun i hi => hX _ (hmem i hi), hv.mono, by simp [hSdef], ?_, ?_⟩
    · intro i hi1 hik; rw [hSi i hi1]; exact hsnT _ (hσnn i) (hσ1 i hi1)
    · intro i hi1 hik
      rw [hSi i hi1, hSi (i+1) (by omega)]
      exact hsnmono _ _ (hσnn _) (hσanti i (i+1) (by omega)) (hσ1 i hi1)
  refine ⟨x, S, hLR, ?_⟩
  have eV : V u H X = u (x 0) + ∑ i ∈ Finset.Ico 1 k, H (S i) * (u (x i) - u (x (i-1))) := by
    rw [hV u H]
    have e1 : ∑ i ∈ Finset.range k, (H (sig p k i) - H (sig p k (i+1))) * u (x i) =
        ∑ i ∈ Finset.range k, ((H ∘ σ) i - (H ∘ σ) (i+1)) * u (x i) := rfl
    rw [e1, abel _ _ k hk1]
    simp only [Function.comp]
    rw [hσ0, hσk, h0, h1]
    have : ∑ i ∈ Finset.Ico 1 k, H (σ i) * (u (x i) - u (x (i - 1))) =
        ∑ i ∈ Finset.Ico 1 k, H (S i) * (u (x i) - u (x (i - 1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      rw [hSi i hi'.1, hsnH _ (hσnn i) (hσ1 i hi'.1)]
    rw [this]; ring
  have hdx : ∀ i ∈ Finset.Ico 1 k, 0 ≤ x i - x (i-1) := by
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    exact sub_nonneg.2 (hv.mono (i-1) i (by omega) hi'.2)
  have emean : X.mean = x 0 + ∑ i ∈ Finset.Ico 1 k, σ i * (x i - x (i-1)) := by
    rw [hmean]
    have e1 : ∑ i ∈ Finset.range k, p i * x i = ∑ i ∈ Finset.range k, (σ i - σ (i+1)) * x i := by
      apply Finset.sum_congr rfl
      intro i hi; rw [hσsub i (Finset.mem_range.1 hi)]
    rw [e1, abel _ _ k hk1, hσ0, hσk]; ring
  have hWle : Wf k x S ≤ ∑ i ∈ Finset.Ico 1 k, σ i * (x i - x (i-1)) := by
    unfold Wf Lam
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    simp only [id]
    rw [hSi i hi'.1]
    exact mul_le_mul_of_nonneg_right (hsnle _ (hσnn i) (hσ1 i hi'.1)) (hdx i hi)
  have hW0 : 0 ≤ Wf k x S := by
    unfold Wf Lam
    apply Finset.sum_nonneg
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    simp only [id]
    exact mul_nonneg (hT (hLR.Smem i hi'.1 hi'.2)).1 (hdx i hi)
  have hx0 := (hX _ (hmem 0 (by omega))).1
  have hmeanB : X.mean ≤ B := by
    rw [hmean]
    calc ∑ i ∈ Finset.range k, p i * x i ≤ ∑ i ∈ Finset.range k, p i * B := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (hX _ (hmem i (Finset.mem_range.1 hi))).2
            (hv.nonneg i (Finset.mem_range.1 hi))
      _ = B := by rw [← Finset.sum_mul, hv.total, one_mul]
  have hmono : u (x 0 + Wf k x S) ≤ u X.mean := by
    apply hu ⟨by linarith, by linarith⟩ ⟨by linarith, hmeanB⟩
    rw [emean]; linarith
  unfold gap
  rw [eV]
  linarith

/-- k-WRA from the lists with `k` points. -/
theorem kWRA_of_LR {B : ℝ} {T : Set ℝ} (k : ℕ) (u H sn : ℝ → ℝ) (hu : MonotoneOn u (Set.Icc 0 B))
    (h0 : H 0 = 0) (h1 : H 1 = 1)
    (hsnT : ∀ s, 0 ≤ s → s < 1 → sn s ∈ T) (hsnle : ∀ s, 0 ≤ s → s < 1 → sn s ≤ s)
    (hsnH : ∀ s, 0 ≤ s → s < 1 → H (sn s) = H s)
    (hsnmono : ∀ s t, 0 ≤ s → s ≤ t → t < 1 → sn s ≤ sn t) (hT : T ⊆ Set.Icc 0 1)
    (hLR : ∀ x S, IsLR B T k x S →
      u (x 0) + ∑ i ∈ Finset.Ico 1 k, H (S i) * (u (x i) - u (x (i-1))) - u (x 0 + Wf k x S) ≤ 0) :
    kWRA k 0 B u H := by
  intro X hX hk
  obtain ⟨x, S, hS, hg⟩ := snap_lemma X hX k hk u H sn hu h0 h1 hsnT hsnle hsnH hsnmono hT
  exact le_trans hg (hLR x S hS)

/-- A list with positive gap violates WRA. -/
theorem not_WRA_of_LR {B : ℝ} {T : Set ℝ} (hT : T ⊆ Set.Icc 0 1) {m : ℕ} {x S : ℕ → ℝ}
    (h : IsLR B T m x S) (u H : ℝ → ℝ) (h0 : H 0 = 0) (h1 : H 1 = 1)
    (hpos : 0 < u (x 0) + ∑ i ∈ Finset.Ico 1 m, H (S i) * (u (x i) - u (x (i-1)))
      - u (x 0 + Wf m x S)) : ¬ WRA 0 B u H := by
  intro hW
  have := hW _ (ofVec_InI_LR hT h)
  unfold gap at this
  rw [V_LR hT h u H h0 h1, mean_LR hT h] at this
  linarith

/-! ## The concrete weighting and snapping map -/

/-- `h_ε`: `s - ε e(s)` on `[0,p]`, constant `p - ε e(p)` on `(p,t*)`, constant `t* - ε e(t*)` on
`[t*,1)`, and `1` at `1`. -/
noncomputable def hEps (p ts ε : ℝ) (e : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ p then s - ε * e s else if s < ts then p - ε * e p else if s < 1 then ts - ε * e ts else 1

/-- the snapping map -/
noncomputable def snp (p ts : ℝ) (s : ℝ) : ℝ := if s ≤ p then s else if s < ts then p else ts

/-- the level set `T = [0,p] ∪ {t*}` -/
def Tset (p ts : ℝ) : Set ℝ := Set.Icc 0 p ∪ {ts}

section concrete
variable {p ts : ℝ} (hp : 0 < p) (hpts : p < ts) (hts : ts < 1)
include hp hpts hts

lemma Tset_sub : Tset p ts ⊆ Set.Icc 0 1 := by
  intro s hs
  rcases hs with hs | hs
  · exact ⟨hs.1, by linarith [hs.2]⟩
  · rw [Set.mem_singleton_iff.1 hs]; exact ⟨by linarith, by linarith⟩

lemma snp_mem (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) : snp p ts s ∈ Tset p ts := by
  unfold snp Tset
  split_ifs with ha hb
  · exact Or.inl ⟨h0, ha⟩
  · exact Or.inl ⟨hp.le, le_rfl⟩
  · exact Or.inr rfl

lemma snp_le (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) : snp p ts s ≤ s := by
  unfold snp
  split_ifs with ha hb
  · exact le_rfl
  · linarith
  · linarith

lemma snp_mono (s t : ℝ) (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t < 1) : snp p ts s ≤ snp p ts t := by
  unfold snp
  split_ifs <;> linarith

lemma hEps_snp (ε : ℝ) (e : ℝ → ℝ) (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) :
    hEps p ts ε e (snp p ts s) = hEps p ts ε e s := by
  unfold snp hEps
  by_cases ha : s ≤ p
  · simp [ha]
  · by_cases hb : s < ts
    · simp [ha, hb]
    · simp only [ha, hb, if_false]
      have : ¬ ts ≤ p := by linarith
      simp [this, h1, hts]

lemma hEps_T (ε : ℝ) (e : ℝ → ℝ) (s : ℝ) (hs : s ∈ Tset p ts) :
    hEps p ts ε e s = s - ε * e s := by
  unfold hEps
  rcases hs with hs | hs
  · rw [if_pos hs.2]
  · rw [Set.mem_singleton_iff.1 hs]
    have : ¬ ts ≤ p := by linarith
    simp [this, hts]

lemma hEps_zero (ε : ℝ) (e : ℝ → ℝ) (he : e 0 = 0) : hEps p ts ε e 0 = 0 := by
  unfold hEps; rw [if_pos hp.le, he]; ring

lemma hEps_one (ε : ℝ) (e : ℝ → ℝ) : hEps p ts ε e 1 = 1 := by
  unfold hEps
  have a : ¬ (1:ℝ) ≤ p := by linarith
  have b : ¬ (1:ℝ) < ts := by linarith
  simp [a, b]

lemma hEps_mono (ε : ℝ) (e : ℝ → ℝ)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ p → s - ε * e s ≤ t - ε * e t)
    (hb : p - ε * e p ≤ ts - ε * e ts) (hc : ts - ε * e ts ≤ 1) :
    MonotoneOn (hEps p ts ε e) (Set.Icc 0 1) := by
  intro s hs t ht hst
  have hs0 := hs.1; have ht1 := ht.2
  unfold hEps
  by_cases h1 : s ≤ p
  · rw [if_pos h1]
    by_cases h2 : t ≤ p
    · rw [if_pos h2]; exact ha s t hs0 hst h2
    · rw [if_neg h2]
      have := ha s p hs0 h1 le_rfl
      split_ifs <;> linarith
  · rw [if_neg h1, if_neg (by linarith : ¬ t ≤ p)]
    by_cases h3 : s < ts
    · rw [if_pos h3]
      split_ifs <;> linarith
    · rw [if_neg h3, if_neg (by linarith : ¬ t < ts)]
      by_cases h4 : s < 1
      · rw [if_pos h4]; split_ifs <;> linarith
      · have : s = 1 := le_antisymm hs.2 (not_lt.1 h4)
        have : t = 1 := le_antisymm ht1 (by linarith)
        subst_vars; simp

lemma hEps_weighting (ε : ℝ) (e : ℝ → ℝ) (he : e 0 = 0)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ p → s - ε * e s ≤ t - ε * e t)
    (hb : p - ε * e p ≤ ts - ε * e ts) (hc : ts - ε * e ts ≤ 1) :
    IsWeighting (hEps p ts ε e) := by
  have hm := hEps_mono hp hpts hts ε e ha hb hc
  refine ⟨hm, hEps_zero hp hpts hts ε e he, hEps_one hp hpts hts ε e, ?_⟩
  intro s hs
  have h0 := hm ⟨le_rfl, zero_le_one⟩ hs hs.1
  have h1 := hm hs ⟨zero_le_one, le_rfl⟩ hs.2
  rw [hEps_zero hp hpts hts ε e he] at h0
  rw [hEps_one hp hpts hts ε e] at h1
  exact ⟨h0, h1⟩

end concrete

end WMain
