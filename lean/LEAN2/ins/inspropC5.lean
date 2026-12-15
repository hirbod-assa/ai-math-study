/-
Claim ins:prop:C5 (non-existence with all shapes concave), claims/ins.tex l.370-373.
(a) Statement in words: for the instance X on {0,1,3} with probabilities (4/9,4/9,1/9), layer
  values s=(5/9,1/9), f=(91/99,20/99), g1=(212/315,16/105), g2=(172/243,4/27),
  r1=(65/81,20/81), r2=(175/198,20/99), the loading-only game has no pure SPNE under any insurer
  response.  The document labels this "claimed, unrefereed" (grid search, "not a proof").
  HERE IT IS PROVED, for the continuum of loadings.
(b) Definitions:
  * two layers `Fin 2` with lengths D=(1,2) (layers (0,1] and (1,3]).
  * price of reinsurer j on layer i: (1+t) g_j i ; margin price - r_j i.
  * `IsResponse θmin w1 w2` : the insurer's response: for every pair of loadings in
    Θ=[θmin,∞) the shares are >=0, sum <=1, a positive share sits only on a cheapest source, and a
    positive retained share only if retention is cheapest (the document's "cheapest source" rule).
    Shares are arbitrary reals, so this covers responses depending on the pair and randomised
    responses (expected shares).
  * payoff U_j = sum_i D_i w_ji (price_ji - r_ji); `IsSPNE` = no profitable unilateral deviation.
  * `concave_shapes` : the node values of the five functions on {0,1/9,5/9,1} are those of a
    concave nondecreasing function with value 0 at 0 and 1 at 1 (slopes nonincreasing), which is
    the sense of "all shapes concave".  Since only the node values on {1/9,5/9} enter the game,
    f,g,r are understood as piecewise linear through these nodes.
(c) Differences: the document does not name θmin; the theorem holds for every θmin in (-1, 1/6]
  (so in particular for θmin=0).  The sentence "three of 40 random instances" is a report on a
  search and is not formalised.
-/
import Mathlib

namespace InsC5

open Finset

noncomputable def D : Fin 2 → ℝ := ![1, 2]
noncomputable def f : Fin 2 → ℝ := ![91/99, 20/99]
noncomputable def g1 : Fin 2 → ℝ := ![212/315, 16/105]
noncomputable def g2 : Fin 2 → ℝ := ![172/243, 4/27]
noncomputable def r1 : Fin 2 → ℝ := ![65/81, 20/81]
noncomputable def r2 : Fin 2 → ℝ := ![175/198, 20/99]

/-- Concave distortion through the nodes (0,0), (1/9,lo), (5/9,hi), (1,1). -/
def ConcaveNodes (v : Fin 2 → ℝ) : Prop :=
  0 ≤ v 1 ∧ v 1 ≤ v 0 ∧ v 0 ≤ 1 ∧
  (v 0 - v 1) / (4/9) ≤ v 1 / (1/9) ∧ (1 - v 0) / (4/9) ≤ (v 0 - v 1) / (4/9)

theorem concave_shapes :
    ConcaveNodes f ∧ ConcaveNodes g1 ∧ ConcaveNodes g2 ∧ ConcaveNodes r1 ∧ ConcaveNodes r2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [f, g1, g2, r1, r2]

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

/-- The instance has no pure-strategy SPNE, whatever optimal insurer response is used. -/
theorem no_SPNE (hθ : -1 < θmin) (hθ' : θmin ≤ 1/6) (hw : IsResponse θmin w1 w2) :
    ¬ ∃ t1 t2, IsSPNE θmin w1 w2 t1 t2 := by
  rintro ⟨t1, t2, h1, h2, dev1, dev2⟩
  -- both reinsurers earn at least zero (exit with a huge loading)
  have exit1 : 0 ≤ U1 w1 t1 t2 := by
    have hT : θmin ≤ (10:ℝ) := by linarith
    have z0 : w1 10 t2 0 = 0 := share_zero1 hw hT h2 0 (Or.inl (by norm_num [f, g1]))
    have z1 : w1 10 t2 1 = 0 := share_zero1 hw hT h2 1 (Or.inl (by norm_num [f, g1]))
    have := dev1 10 hT
    simpa [U1, Fin.sum_univ_two, z0, z1] using this
  have exit2 : 0 ≤ U2 w2 t1 t2 := by
    have hT : θmin ≤ (10:ℝ) := by linarith
    have z0 : w2 t1 10 0 = 0 := share_zero2 hw h1 hT 0 (Or.inl (by norm_num [f, g2]))
    have z1 : w2 t1 10 1 = 0 := share_zero2 hw h1 hT 1 (Or.inl (by norm_num [f, g2]))
    have := dev2 10 hT
    simpa [U2, Fin.sum_univ_two, z0, z1] using this
  obtain ⟨a0, b0, c0, d0, e0, k0⟩ := hw t1 t2 h1 h2 0
  obtain ⟨a1, b1, c1, d1, e1, k1⟩ := hw t1 t2 h1 h2 1
  have U1e : U1 w1 t1 t2 = w1 t1 t2 0 * ((1+t1) * (212/315) - 65/81)
      + 2 * w1 t1 t2 1 * ((1+t1) * (16/105) - 20/81) := by
    simp [U1, Fin.sum_univ_two, D, g1, r1]
  have U2e : U2 w2 t1 t2 = w2 t1 t2 0 * ((1+t2) * (172/243) - 175/198)
      + 2 * w2 t1 t2 1 * ((1+t2) * (4/27) - 20/99) := by
    simp [U2, Fin.sum_univ_two, D, g2, r2]
  simp [f, g1, g2] at d0 e0 k0 d1 e1 k1
  by_cases hcase : 65/81 < (1+t2) * (172/243 : ℝ)
  · -- reinsurer 1 can profitably serve layer 1 alone
    set τ : ℝ := min (91/99) ((1+t2) * (172/243)) / (212/315) - 1 with hτ
    have hτ1 : (1+τ) * (212/315) = min (91/99) ((1+t2) * (172/243)) := by
      rw [hτ]; ring
    have key : (1+τ) * (212/315) - 65/81 ≤ U1 w1 t1 t2 := by
      by_contra hlt
      push Not at hlt
      -- a loading slightly below τ
      set ε : ℝ := min ((1+τ) * (212/315) - 65/81 - U1 w1 t1 t2) (1/1000) / 2 with hε
      have hmpos : 65/81 < min (91/99 : ℝ) ((1+t2) * (172/243)) :=
        lt_min (by norm_num) hcase
      have hεpos : 0 < ε := by
        have : 0 < min ((1+τ) * (212/315) - 65/81 - U1 w1 t1 t2) (1/1000 : ℝ) :=
          lt_min (by linarith) (by norm_num)
        positivity
      have hεle : ε ≤ 1/2000 := by
        have := min_le_right ((1+τ) * (212/315) - 65/81 - U1 w1 t1 t2) (1/1000 : ℝ)
        rw [hε]; linarith
      have hεle' : ε < (1+τ) * (212/315) - 65/81 - U1 w1 t1 t2 := by
        have := min_le_left ((1+τ) * (212/315) - 65/81 - U1 w1 t1 t2) (1/1000 : ℝ)
        rw [hε] at *; linarith
      set t : ℝ := τ - ε / (212/315) with ht
      have hp : (1+t) * (212/315) = (1+τ) * (212/315) - ε := by rw [ht]; ring
      have hlow : θmin ≤ t := by
        have h3 : (7/6 : ℝ) * (212/315) ≤ (1+t) * (212/315) := by rw [hp, hτ1]; linarith
        linarith
      have p0 : (1+t) * g1 0 < f 0 := by
        have := min_le_left (91/99 : ℝ) ((1+t2) * (172/243))
        simp only [g1, f, Matrix.cons_val_zero]; linarith [hτ1]
      have q0 : (1+t) * g1 0 < (1+t2) * g2 0 := by
        have := min_le_right (91/99 : ℝ) ((1+t2) * (172/243))
        simp only [g1, g2, Matrix.cons_val_zero]; linarith [hτ1]
      have s0 := share_one1 hw hlow h2 0 p0 q0
      have s1 : w1 t t2 1 = 0 := by
        apply share_zero1 hw hlow h2 1
        simp only [g1, g2, f, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rcases le_total (91/99 : ℝ) ((1+t2) * (172/243)) with hc | hc
        · left
          rw [min_eq_left hc] at hτ1
          nlinarith
        · right
          rw [min_eq_right hc] at hτ1
          nlinarith
      have := dev1 t hlow
      rw [show U1 w1 t t2 = (1+t) * (212/315) - 65/81 by
        simp [U1, Fin.sum_univ_two, D, g1, r1, s0, s1]] at this
      linarith
    rw [hτ1] at key
    have m11 : w1 t1 t2 1 * ((1+t1) * (16/105) - 20/81) ≤ 0 := by
      rcases a1.lt_or_eq with hp | hp
      · have := (d1 hp).1
        exact mul_nonpos_of_nonneg_of_nonpos a1 (by linarith)
      · rw [← hp]; simp
    have hmpos : 65/81 < min (91/99 : ℝ) ((1+t2) * (172/243)) := lt_min (by norm_num) hcase
    have hw10 : 0 < w1 t1 t2 0 := by
      rcases a0.lt_or_eq with hp | hp
      · exact hp
      · rw [← hp] at U1e; linarith
    have hP : (1+t1) * (212/315) ≤ min (91/99 : ℝ) ((1+t2) * (172/243)) :=
      le_min (d0 hw10).1 (d0 hw10).2
    have hw10le : w1 t1 t2 0 ≤ 1 := by linarith
    have hprod : w1 t1 t2 0 * ((1+t1) * (212/315) - 65/81)
        ≤ w1 t1 t2 0 * (min (91/99) ((1+t2) * (172/243)) - 65/81) :=
      mul_le_mul_of_nonneg_left (by linarith) a0
    have hone : w1 t1 t2 0 = 1 := by
      refine le_antisymm hw10le ?_
      by_contra hc
      push Not at hc
      have : w1 t1 t2 0 * (min (91/99) ((1+t2) * (172/243)) - 65/81)
          < 1 * (min (91/99) ((1+t2) * (172/243)) - 65/81) :=
        mul_lt_mul_of_pos_right hc (by linarith)
      linarith
    rw [hone] at hprod U1e
    have hPeq : (1+t1) * (212/315) = min (91/99 : ℝ) ((1+t2) * (172/243)) :=
      le_antisymm hP (by linarith)
    have w20 : w2 t1 t2 0 = 0 := by linarith
    rw [w20] at U2e
    rcases le_total (91/99 : ℝ) ((1+t2) * (172/243)) with hc | hc
    · rw [min_eq_left hc] at hPeq
      have hu2 : U2 w2 t1 t2 ≤ 0 := by
        have : w2 t1 t2 1 * ((1+t2) * (4/27) - 20/99) ≤ 0 := by
          rcases b1.lt_or_eq with hp | hp
          · have := (e1 hp).1
            exact mul_nonpos_of_nonneg_of_nonpos b1 (by linarith)
          · rw [← hp]; simp
        linarith
      have hT : θmin ≤ (295/1000 : ℝ) := by linarith
      have s0 : w2 t1 (295/1000) 0 = 1 := by
        apply share_one2 hw h1 hT 0
        · norm_num [f, g2]
        · simp only [g1, g2, Matrix.cons_val_zero]; rw [hPeq]; norm_num
      have s1 : w2 t1 (295/1000) 1 = 1 := by
        apply share_one2 hw h1 hT 1
        · norm_num [f, g2]
        · simp only [g1, g2, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have : (1+t1) = (91/99) / (212/315) := by
            rw [eq_div_iff (by norm_num)]; linarith
          rw [this]; norm_num
      have := dev2 _ hT
      rw [show U2 w2 t1 (295/1000) = ((1+295/1000) * (172/243) - 175/198)
          + 2 * ((1+295/1000) * (4/27) - 20/99) by
        simp [U2, Fin.sum_univ_two, D, g2, r2, s0, s1]] at this
      have hpos : (0:ℝ) < ((1+295/1000) * (172/243) - 175/198)
          + 2 * ((1+295/1000) * (4/27) - 20/99) := by norm_num
      linarith
    · rw [min_eq_right hc] at hPeq
      have hlt : (1+t2) * (4/27) < 20/99 := by linarith
      have hpos : 0 < 1 + t2 := by linarith
      have s1 : w2 t1 t2 1 = 1 := by
        apply share_one2 hw h1 h2 1
        · simpa [f, g2] using hlt
        · simp only [g1, g2, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have : (1+t1) = (1+t2) * (172/243) / (212/315) := by
            rw [eq_div_iff (by norm_num)]; linarith
          rw [this]; nlinarith
      rw [s1] at U2e
      linarith
  · push Not at hcase
    have m20 : (1+t2) * (172/243) - 175/198 < 0 := by linarith
    have m21 : (1+t2) * (4/27) - 20/99 < 0 := by linarith
    have n0 : w2 t1 t2 0 * ((1+t2) * (172/243) - 175/198) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos b0 m20.le
    have n1 : w2 t1 t2 1 * ((1+t2) * (4/27) - 20/99) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos b1 m21.le
    have z0 : w2 t1 t2 0 = 0 := by
      have : w2 t1 t2 0 * ((1+t2) * (172/243) - 175/198) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right m20.ne
    have z1 : w2 t1 t2 1 = 0 := by
      have : w2 t1 t2 1 * ((1+t2) * (4/27) - 20/99) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right m21.ne
    rw [z0, add_zero] at c0 k0
    rw [z1, add_zero] at c1 k1
    have o0 : w1 t1 t2 0 = 1 := by
      rcases c0.lt_or_eq with hp | hp
      · have := (k0 hp).2; linarith
      · exact hp
    have o1 : w1 t1 t2 1 = 1 := by
      rcases c1.lt_or_eq with hp | hp
      · have := (k1 hp).2; linarith
      · exact hp
    have q := (d1 (by rw [o1]; norm_num)).2
    rw [o0, o1] at U1e
    linarith

#print axioms no_SPNE
#print axioms concave_shapes

end InsC5
