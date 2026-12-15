/-
Claim ins:thm:C4 (no pure SPNE with different pricing bases), claims/ins.tex l.359-364.
(a) Statement in words: Θ=[0,∞), X on {0,1,2} with probabilities (1/2,1/4,1/4) (two layers of
  length 1, s=(1/2,1/4)), f=(4/5,3/10), g1=(2/5,7/20), g2=(2/5,1/10), r1=(1/5,1/5),
  r2=(1/2,1/10).  The game has no pure-strategy SPNE under any insurer response that is optimal
  after every pair of loadings (including pair-dependent and randomised ones).  The efficient
  allocation of the unrestricted game (reinsurer 1 serves layer 1, reinsurer 2 layer 2) is not
  attained.
(b) Definitions: `Fin 2` layers of length D=(1,1); price (1+t)g_j; `IsResponse`: shares >=0, sum
  <=1, a positive share only on a cheapest source, positive retention only if retention is cheapest
  (arbitrary reals, so pair-dependent and randomised responses are included); payoffs
  U_j = sum D w_j (price - r_j); `IsSPNE`: no profitable unilateral deviation in [θmin,∞), θmin=0.
(c) Differences: none.  "The efficient allocation is not attained" is read as: no SPNE outcome
  exists at all, hence none realises it (corollary `efficient_not_attained`).
Proof: the five steps of proofs/ins.tex.
-/
import Mathlib

namespace InsC4

open Finset

noncomputable def D : Fin 2 → ℝ := ![1, 1]
noncomputable def f : Fin 2 → ℝ := ![4/5, 3/10]
noncomputable def g1 : Fin 2 → ℝ := ![2/5, 7/20]
noncomputable def g2 : Fin 2 → ℝ := ![2/5, 1/10]
noncomputable def r1 : Fin 2 → ℝ := ![1/5, 1/5]
noncomputable def r2 : Fin 2 → ℝ := ![1/2, 1/10]

def IsResponse (θmin : ℝ) (w1 w2 : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t1 t2, θmin ≤ t1 → θmin ≤ t2 → ∀ i,
    0 ≤ w1 t1 t2 i ∧ 0 ≤ w2 t1 t2 i ∧ w1 t1 t2 i + w2 t1 t2 i ≤ 1 ∧
    (0 < w1 t1 t2 i → (1+t1) * g1 i ≤ f i ∧ (1+t1) * g1 i ≤ (1+t2) * g2 i) ∧
    (0 < w2 t1 t2 i → (1+t2) * g2 i ≤ f i ∧ (1+t2) * g2 i ≤ (1+t1) * g1 i) ∧
    (w1 t1 t2 i + w2 t1 t2 i < 1 → f i ≤ (1+t1) * g1 i ∧ f i ≤ (1+t2) * g2 i)

noncomputable def U1 (w1 : ℝ → ℝ → Fin 2 → ℝ) (t1 t2 : ℝ) : ℝ :=
  ∑ i, D i * w1 t1 t2 i * ((1+t1) * g1 i - r1 i)
noncomputable def U2 (w2 : ℝ → ℝ → Fin 2 → ℝ) (t1 t2 : ℝ) : ℝ :=
  ∑ i, D i * w2 t1 t2 i * ((1+t2) * g2 i - r2 i)

def IsSPNE (θmin : ℝ) (w1 w2 : ℝ → ℝ → Fin 2 → ℝ) (t1 t2 : ℝ) : Prop :=
  θmin ≤ t1 ∧ θmin ≤ t2 ∧ (∀ t, θmin ≤ t → U1 w1 t t2 ≤ U1 w1 t1 t2) ∧
    (∀ t, θmin ≤ t → U2 w2 t1 t ≤ U2 w2 t1 t2)

variable {θmin : ℝ} {w1 w2 : ℝ → ℝ → Fin 2 → ℝ}

/-- Strictly cheapest source gets everything / a strictly dearer source gets nothing. -/
lemma share_zero1 (h : IsResponse θmin w1 w2) {t1 t2 : ℝ} (h1 : θmin ≤ t1) (h2 : θmin ≤ t2)
    (i : Fin 2) (hd : f i < (1+t1) * g1 i ∨ (1+t2) * g2 i < (1+t1) * g1 i) :
    w1 t1 t2 i = 0 := by
  obtain ⟨a, _, _, d, _, _⟩ := h t1 t2 h1 h2 i
  rcases a.lt_or_eq with hp | hp
  · rcases hd with hd | hd
    · exact absurd (d hp).1 (not_le.mpr hd)
    · exact absurd (d hp).2 (not_le.mpr hd)
  · exact hp.symm

lemma share_zero2 (h : IsResponse θmin w1 w2) {t1 t2 : ℝ} (h1 : θmin ≤ t1) (h2 : θmin ≤ t2)
    (i : Fin 2) (hd : f i < (1+t2) * g2 i ∨ (1+t1) * g1 i < (1+t2) * g2 i) :
    w2 t1 t2 i = 0 := by
  obtain ⟨_, a, _, _, d, _⟩ := h t1 t2 h1 h2 i
  rcases a.lt_or_eq with hp | hp
  · rcases hd with hd | hd
    · exact absurd (d hp).1 (not_le.mpr hd)
    · exact absurd (d hp).2 (not_le.mpr hd)
  · exact hp.symm

lemma share_one1 (h : IsResponse θmin w1 w2) {t1 t2 : ℝ} (h1 : θmin ≤ t1) (h2 : θmin ≤ t2)
    (i : Fin 2) (hf : (1+t1) * g1 i < f i) (hr : (1+t1) * g1 i < (1+t2) * g2 i) :
    w1 t1 t2 i = 1 := by
  have h20 := share_zero2 h h1 h2 i (Or.inr hr)
  obtain ⟨_, _, c, _, _, e⟩ := h t1 t2 h1 h2 i
  rw [h20, add_zero] at c e
  rcases c.lt_or_eq with hp | hp
  · exact absurd (e hp).1 (not_le.mpr hf)
  · exact hp

lemma share_one2 (h : IsResponse θmin w1 w2) {t1 t2 : ℝ} (h1 : θmin ≤ t1) (h2 : θmin ≤ t2)
    (i : Fin 2) (hf : (1+t2) * g2 i < f i) (hr : (1+t2) * g2 i < (1+t1) * g1 i) :
    w2 t1 t2 i = 1 := by
  have h10 := share_zero1 h h1 h2 i (Or.inr hr)
  obtain ⟨_, _, c, _, _, e⟩ := h t1 t2 h1 h2 i
  rw [h10, zero_add] at c e
  rcases c.lt_or_eq with hp | hp
  · exact absurd (e hp).2 (not_le.mpr hf)
  · exact hp

theorem no_SPNE (hw : IsResponse 0 w1 w2) : ¬ ∃ t1 t2, IsSPNE 0 w1 w2 t1 t2 := by
  rintro ⟨t1, t2, h1, h2, dev1, dev2⟩
  obtain ⟨a0, b0, c0, d0, e0, k0⟩ := hw t1 t2 h1 h2 0
  obtain ⟨a1, b1, c1, d1, e1, k1⟩ := hw t1 t2 h1 h2 1
  have U1e : U1 w1 t1 t2 = w1 t1 t2 0 * ((1+t1) * (2/5) - 1/5)
      + w1 t1 t2 1 * ((1+t1) * (7/20) - 1/5) := by
    simp [U1, Fin.sum_univ_two, D, g1, r1]
  have U2e : U2 w2 t1 t2 = w2 t1 t2 0 * ((1+t2) * (2/5) - 1/2)
      + w2 t1 t2 1 * ((1+t2) * (1/10) - 1/10) := by
    simp [U2, Fin.sum_univ_two, D, g2, r2]
  simp [f, g1, g2] at d0 e0 k0 d1 e1 k1
  -- reinsurer 1 never gets layer N
  have n1 : w1 t1 t2 1 = 0 := by
    apply share_zero1 hw h1 h2 1; left
    simp only [f, g1, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  rw [n1] at U1e
  -- Step 1
  have step1 : 1/5 ≤ U2 w2 t1 t2 := by
    by_contra hc
    push Not at hc
    set ε : ℝ := min (1/5 - U2 w2 t1 t2) (1/10) with hε
    have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε ≤ 1/10 := min_le_right _ _
    have hε2 : ε ≤ 1/5 - U2 w2 t1 t2 := min_le_left _ _
    have hT : (0:ℝ) ≤ 2 - ε := by linarith
    have s0 : w2 t1 (2-ε) 0 = 0 := by
      apply share_zero2 hw h1 hT 0; left
      simp only [f, g2, Matrix.cons_val_zero]; linarith
    have s1 : w2 t1 (2-ε) 1 = 1 := by
      apply share_one2 hw h1 hT 1
      · simp only [f, g2, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
      · simp only [g1, g2, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    have := dev2 _ hT
    rw [show U2 w2 t1 (2-ε) = (1+(2-ε)) * (1/10) - 1/10 by
      simp [U2, Fin.sum_univ_two, D, g2, r2, s0, s1]] at this
    linarith
  -- Step 2
  have step2 : w2 t1 t2 0 = 0 := by
    by_contra hc
    have hpos : 0 < w2 t1 t2 0 := lt_of_le_of_ne b0 (Ne.symm hc)
    obtain ⟨p1, p2⟩ := e0 hpos
    have ht21 : t2 ≤ t1 := by linarith
    have ht2 : t2 ≤ 1 := by linarith
    rcases h2.lt_or_eq with ht0 | ht0
    · have hw1 : w1 t1 t2 0 ≤ 1 - w2 t1 t2 0 := by linarith
      have hm : 0 < (1+t2) * (2/5) - 1/5 := by linarith
      have hu1 : U1 w1 t1 t2 ≤ (1 - w2 t1 t2 0) * ((1+t2) * (2/5) - 1/5) := by
        rw [U1e, zero_mul, add_zero]
        rcases a0.lt_or_eq with hp | hp
        · have := (d0 hp).2
          have : t1 = t2 := le_antisymm (by linarith) ht21
          rw [this] at hw1 ⊢
          exact mul_le_mul_of_nonneg_right hw1 hm.le
        · rw [← hp, zero_mul]
          exact mul_nonneg (by linarith) hm.le
      set gap : ℝ := w2 t1 t2 0 * ((1+t2) * (2/5) - 1/5) with hgap
      have hgpos : 0 < gap := mul_pos hpos hm
      set δ : ℝ := min t2 gap with hδ
      have hδpos : 0 < δ := lt_min ht0 hgpos
      have hδ1 : δ ≤ t2 := min_le_left _ _
      have hδ2 : δ ≤ gap := min_le_right _ _
      have hT : (0:ℝ) ≤ t2 - δ := by linarith
      have s0 : w1 (t2-δ) t2 0 = 1 := by
        apply share_one1 hw hT h2 0
        · simp only [f, g1, Matrix.cons_val_zero]; linarith
        · simp only [g1, g2, Matrix.cons_val_zero]; linarith
      have s1 : w1 (t2-δ) t2 1 = 0 := by
        apply share_zero1 hw hT h2 1; left
        simp only [f, g1, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
      have := dev1 _ hT
      rw [show U1 w1 (t2-δ) t2 = (1+(t2-δ)) * (2/5) - 1/5 by
        simp [U1, Fin.sum_univ_two, D, g1, r1, s0, s1]] at this
      have : (1 - w2 t1 t2 0) * ((1+t2) * (2/5) - 1/5) = (1+t2) * (2/5) - 1/5 - gap := by
        rw [hgap]; ring
      linarith
    · rw [← ht0] at U2e
      have : U2 w2 t1 t2 = - (w2 t1 t2 0 / 10) := by
        rw [← ht0, U2e]; ring
      linarith
  rw [step2, zero_mul, zero_add] at U2e
  -- Step 3
  have hw21 : w2 t1 t2 1 ≤ 1 := by linarith
  have hw21pos : 0 < w2 t1 t2 1 := by
    rcases b1.lt_or_eq with hp | hp
    · exact hp
    · rw [← hp, zero_mul] at U2e; linarith
  have ht2le : t2 ≤ 2 := by have := (e1 hw21pos).1; linarith
  have ht2 : t2 = 2 := by
    have : w2 t1 t2 1 * ((1+t2) * (1/10) - 1/10) ≤ 1 * (t2/10) := by
      have e : (1+t2) * (1/10) - 1/10 = t2/10 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hw21 (by linarith)
    linarith
  have u2val : U2 w2 t1 t2 ≤ 1/5 := by
    rw [U2e, ht2]; rw [ht2] at hw21
    linarith
  -- Step 4
  have low1 : ∀ t, 0 ≤ t → t < 1 → (1+t) * (2/5) - 1/5 ≤ U1 w1 t1 t2 := by
    intro t ht ht1
    have s0 : w1 t t2 0 = 1 := by
      apply share_one1 hw ht h2 0
      · simp only [f, g1, Matrix.cons_val_zero]; linarith
      · simp only [g1, g2, Matrix.cons_val_zero]; rw [ht2]; linarith
    have s1 : w1 t t2 1 = 0 := by
      apply share_zero1 hw ht h2 1; left
      simp only [f, g1, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    have := dev1 t ht
    rwa [show U1 w1 t t2 = (1+t) * (2/5) - 1/5 by
      simp [U1, Fin.sum_univ_two, D, g1, r1, s0, s1]] at this
  have u1ge : 3/5 ≤ U1 w1 t1 t2 := by
    by_contra hc
    push Not at hc
    set δ : ℝ := min (3/5 - U1 w1 t1 t2) (1/2) with hδ
    have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ ≤ 1/2 := min_le_right _ _
    have hδ2 : δ ≤ 3/5 - U1 w1 t1 t2 := min_le_left _ _
    have := low1 (1-δ) (by linarith) (by linarith)
    linarith
  rw [zero_mul, add_zero] at U1e
  have hw10 : w1 t1 t2 0 ≤ 1 := by linarith
  have hw10pos : 0 < w1 t1 t2 0 := by
    rcases a0.lt_or_eq with hp | hp
    · exact hp
    · rw [← hp, zero_mul] at U1e; linarith
  have ht1le : t1 ≤ 1 := by have := (d0 hw10pos).1; linarith
  have hm1 : 0 ≤ (1+t1) * (2/5) - 1/5 := by linarith
  have hle : U1 w1 t1 t2 ≤ (1+t1) * (2/5) - 1/5 := by
    rw [U1e]
    calc _ ≤ 1 * ((1+t1) * (2/5) - 1/5) := mul_le_mul_of_nonneg_right hw10 hm1
      _ = _ := one_mul _
  have ht1 : t1 = 1 := by linarith
  -- Step 5
  have hT : (0:ℝ) ≤ 9/10 := by norm_num
  have s0 : w2 t1 (9/10) 0 = 1 := by
    apply share_one2 hw h1 hT 0
    · norm_num [f, g2]
    · simp only [g1, g2, Matrix.cons_val_zero]; rw [ht1]; norm_num
  have s1 : w2 t1 (9/10) 1 = 1 := by
    apply share_one2 hw h1 hT 1
    · norm_num [f, g2]
    · simp only [g1, g2, Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [ht1]; norm_num
  have := dev2 _ hT
  rw [show U2 w2 t1 (9/10) = ((1+9/10) * (2/5) - 1/2) + ((1+9/10) * (1/10) - 1/10) by
    simp [U2, Fin.sum_univ_two, D, g2, r2, s0, s1]] at this
  have hpos : (1:ℝ)/5 < ((1+9/10) * (2/5) - 1/2) + ((1+9/10) * (1/10) - 1/10) := by norm_num
  linarith

/-- No pure SPNE realises the efficient split (layer 1 to reinsurer 1, layer 2 to reinsurer 2). -/
theorem efficient_not_attained (hw : IsResponse 0 w1 w2) :
    ¬ ∃ t1 t2, IsSPNE 0 w1 w2 t1 t2 ∧ w1 t1 t2 0 = 1 ∧ w2 t1 t2 1 = 1 :=
  fun ⟨t1, t2, h, _, _⟩ => no_SPNE hw ⟨t1, t2, h⟩

#print axioms no_SPNE
#print axioms efficient_not_attained

end InsC4
