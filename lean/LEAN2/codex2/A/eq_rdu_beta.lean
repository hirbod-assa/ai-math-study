/-
eq:rdu:beta (Remark "the source forces β_w = γ", claimed, unrefereed).

Claim: The source states that "w = wb on [0,1/n] is equivalent to n ≥ 1/β_w". Since w = wb on [0,1/n]
iff 1/n ≤ γ, this holds for every n only with β_w = γ. Instance: w piecewise linear through (0,0),
(1/5,2/5),(3/5,7/10),(4/5,3/4),(1,1) is cavex with β = 1/5, γ = 3/5, and satisfies w = wb on [0,1/n]
for n = 2,3,4 while 1/β = 5.
(Status caution in the document: for integers n alone the equivalence determines only
⌈1/β_w⌉ = ⌈1/γ⌉; it identifies β_w = γ exactly when read for arbitrary thresholds t ∈ (0,1].)

Lean (EqBase shape notions `IsCavex`, `IsConcEnv`, `gammaSet` (γ = its greatest element), `betaSet`
(β = its least element/infimum)):
* `w_weight`, `w_cavex`, `env`, `beta_fifth`, `gamma_three_fifths` : the instance is a weighting
  function, cavex (p0 = 3/5), its concave envelope is wb = min(2s, 1/4 + 3/4 s), β = 1/5, γ = 3/5;
* `contact_n` : w = wb on [0,1/n] for n = 2,3,4, and 1/β = 5;
* `iff_gamma` : (general) w = wb on [0,t] iff t ≤ γ, for t ∈ [0,1];
* `real_reading` : (general) if "w = wb on [0,t] ⟺ t ≤ β_w" holds for every t ∈ (0,1], then β_w = γ;
* `integer_reading_false` : FINDING. The literal integer reading of the remark is false: for this
  w, β_w = 11/20 ≠ γ satisfies "w = wb on [0,1/n] ⟺ n ≥ 1/β_w" for EVERY integer n ≥ 1.
  (This is exactly the document's own caution; the remark's sentence "holds for every n only with
  β_w = γ" is true only for the real-threshold reading.)
* `beta_incompatible` : β_w = β = 1/5 violates the integer equivalence (at n = 2), as the status says.
-/
import EqBase

open Set EqBase

namespace EqRduBeta

noncomputable def w (s : ℝ) : ℝ :=
  if s ≤ 1/5 then 2 * s else if s ≤ 3/5 then 2/5 + 3/4 * (s - 1/5)
  else if s ≤ 4/5 then 7/10 + 1/4 * (s - 3/5) else 3/4 + 5/4 * (s - 4/5)

lemma w_weight : IsWeight w where
  mono := by
    intro a _ b _ hab
    unfold w
    split_ifs <;> linarith
  zero := by norm_num [w]
  one := by norm_num [w]

lemma w_cavex : IsCavex w := by
  refine ⟨?_, 3/5, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ => min (min (2 * s) (1/4 + 3/4 * s))
        (max (11/20 + 1/4 * s) (-1/4 + 5/4 * s))) := by fun_prop
    refine hc.continuousOn.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    unfold w; simp only [min_def, max_def]; split_ifs <;> linarith
  · have hconc : ConcaveOn ℝ (Icc 0 (3/5)) ((fun s : ℝ => 0 + 2 * s) ⊓ fun s => 1/4 + 3/4 * s) :=
      (concaveOn_affine _ (convex_Icc _ _) _ _).inf (concaveOn_affine _ (convex_Icc _ _) _ _)
    refine hconc.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    simp only [Pi.inf_apply, w, min_def]
    split_ifs <;> linarith
  · have hconv : ConvexOn ℝ (Icc (3/5) 1) ((fun s : ℝ => 11/20 + 1/4 * s) ⊔ fun s => -1/4 + 5/4 * s) :=
      (convexOn_affine _ (convex_Icc _ _) _ _).sup (convexOn_affine _ (convex_Icc _ _) _ _)
    refine hconv.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    simp only [Pi.sup_apply, w, max_def]
    split_ifs <;> linarith

noncomputable def wb (s : ℝ) : ℝ := min (2 * s) (1/4 + 3/4 * s)

lemma wb_eq_w {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 3/5) : wb s = w s := by
  unfold wb w; simp only [min_def]; split_ifs <;> linarith

lemma w_lt_wb {s : ℝ} (h0 : 3/5 < s) (h1 : s < 1) : w s < wb s := by
  unfold wb w; simp only [min_def]; split_ifs <;> linarith

theorem env : IsConcEnv w wb := by
  refine ⟨?_, ?_, ?_⟩
  · have := (concaveOn_affine (Icc (0:ℝ) 1) (convex_Icc _ _) 0 2).inf
      (concaveOn_affine _ (convex_Icc _ _) (1/4) (3/4))
    exact this.congr (fun s _ => by simp [wb])
  · intro s ⟨h0, h1⟩
    unfold wb w; simp only [min_def]; split_ifs <;> linarith
  · intro h hh hw s ⟨h0, h1⟩
    by_cases hs : s ≤ 1/5
    · rw [wb_eq_w h0 (by linarith)]; exact hw s ⟨h0, h1⟩
    · push_neg at hs
      have ch := concave_chord hh (x := 1/5) (y := 1) (s := s) (by norm_num) (by norm_num) le_rfl
        hs.le h1
      have a1 := hw (1/5) ⟨by norm_num, by norm_num⟩
      have a2 := hw 1 ⟨by norm_num, le_rfl⟩
      norm_num [w] at a1 a2
      have e : wb s = 1/4 + 3/4 * s := by unfold wb; simp only [min_def]; split_ifs <;> linarith
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 1 - s by linarith),
        mul_le_mul_of_nonneg_left a2 (show (0:ℝ) ≤ s - 1/5 by linarith)]

theorem beta_fifth : IsLeast (betaSet wb) (1/5) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, 1/4, 3/4, fun s hs => ?_⟩, ?_⟩
  · unfold wb; simp only [min_def]; split_ifs <;> linarith [hs.1]
  · rintro p ⟨⟨hp0, hp1⟩, a, b, hab⟩
    by_contra hlt; push_neg at hlt
    have e1 := hab p ⟨le_rfl, hp1⟩
    have e2 := hab (1/5) ⟨hlt.le, by norm_num⟩
    have e3 := hab 1 ⟨hp1, le_rfl⟩
    have w1 : wb p = 2 * p := by unfold wb; simp only [min_def]; split_ifs <;> linarith
    have w2 : wb (1/5) = 2/5 := by norm_num [wb]
    have w3 : wb 1 = 1 := by norm_num [wb]
    rw [w1] at e1; rw [w2] at e2; rw [w3] at e3
    -- slopes 2 (on [p,1/5]) and 3/4 (on [1/5,1]) cannot both equal b
    have : b = 3/4 := by linarith
    subst this
    nlinarith

theorem gamma_three_fifths : IsGreatest (gammaSet w wb) (3/5) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, fun s hs => (wb_eq_w hs.1 hs.2).symm⟩, ?_⟩
  rintro p ⟨⟨hp0, hp1⟩, hp⟩
  by_contra hlt; push_neg at hlt
  have := hp ((3/5 + p)/2) ⟨by linarith, by linarith⟩
  have := w_lt_wb (s := (3/5 + p)/2) (by linarith) (by linarith)
  linarith

/-- general: `w = wb on [0,t]` iff `t ≤ γ` -/
theorem iff_gamma {v vb : ℝ → ℝ} {g : ℝ} (hg : IsGreatest (gammaSet v vb) g) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (∀ s ∈ Icc 0 t, v s = vb s) ↔ t ≤ g := by
  constructor
  · intro h; exact hg.2 ⟨⟨ht0, ht1⟩, h⟩
  · intro h s hs; exact hg.1.2 s ⟨hs.1, hs.2.trans h⟩

theorem contact_n : (∀ n ∈ ({2, 3, 4} : Set ℕ), ∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), w s = wb s) ∧
    1 / (1/5 : ℝ) = 5 := by
  refine ⟨fun n hn s hs => ?_, by norm_num⟩
  have hn' : (1:ℝ) / n ≤ 1/2 := by
    rcases hn with rfl | rfl | rfl <;> norm_num
  exact (wb_eq_w hs.1 (by linarith [hs.2])).symm

/-- general: the real-threshold reading forces `β_w = γ` -/
theorem real_reading {v vb : ℝ → ℝ} {g bw : ℝ} (hg : IsGreatest (gammaSet v vb) g)
    (hbw0 : 0 < bw) (hbw1 : bw ≤ 1)
    (h : ∀ t, 0 < t → t ≤ 1 → ((∀ s ∈ Icc 0 t, v s = vb s) ↔ t ≤ bw)) : bw = g := by
  have hg0 : 0 ≤ g := hg.1.1.1
  have hg1 : g ≤ 1 := hg.1.1.2
  apply le_antisymm
  · exact hg.2 ⟨⟨hbw0.le, hbw1⟩, (h bw hbw0 hbw1).2 le_rfl⟩
  · by_contra hlt; push_neg at hlt
    have := (h g (lt_of_le_of_lt hbw0.le hlt |> lt_of_lt_of_le' <| le_rfl) hg1).1 hg.1.2
    linarith

/-- FINDING: the literal integer reading does not force `β_w = γ` -/
theorem integer_reading_false :
    ∃ bw : ℝ, bw ≠ 3/5 ∧ ∀ n : ℕ, 1 ≤ n →
      ((∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), w s = wb s) ↔ (1 / bw ≤ (n:ℝ))) := by
  refine ⟨11/20, by norm_num, fun n hn => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [iff_gamma gamma_three_fifths (by positivity) (by rw [div_le_one (by linarith)]; exact hn')]
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; norm_num
  · have h2 : (2:ℝ) ≤ n := by exact_mod_cast h
    constructor
    · intro _; norm_num; linarith
    · intro _; rw [div_le_iff₀ (by linarith)]; linarith

/-- with `β_w = β = 1/5` the integer equivalence fails (at `n = 2`) -/
theorem beta_incompatible :
    ¬ ∀ n : ℕ, 1 ≤ n → ((∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), w s = wb s) ↔ (1 / (1/5 : ℝ) ≤ (n:ℝ))) := by
  intro h
  have := (h 2 (by norm_num)).1 (fun s hs => (wb_eq_w hs.1 (by norm_num at hs; linarith [hs.2])).symm)
  norm_num at this

end EqRduBeta

#print axioms EqRduBeta.w_cavex
#print axioms EqRduBeta.env
#print axioms EqRduBeta.beta_fifth
#print axioms EqRduBeta.gamma_three_fifths
#print axioms EqRduBeta.contact_n
#print axioms EqRduBeta.real_reading
#print axioms EqRduBeta.integer_reading_false
#print axioms EqRduBeta.beta_incompatible
