/-
CREDIT result: Part E, Theorem 5.22 (pE:thm:C3, "identical bases, different risks: limit pricing")
Statement in words: g1 = g2 = g, r1 ≠ r2, tie rule T*: at an f-tie cede iff the reinsurer's margin
  is positive; at a tie between reinsurers, all to reinsurer 1.  Pi_j^u(t) = profit of j if it wins
  every layer it prices at most f, taking only positive margins at f-ties (usc);
  hat theta_j = inf{t in Theta : Pi_j^u(t) > 0}, labelled hat theta_1 <= hat theta_2 < infinity.
  Then theta_2^* = hat theta_2 and theta_1^* in argmax{Pi_1^u(t) : t in Theta, t <= hat theta_2} form
  an SPNE: reinsurer 2 earns 0, reinsurer 1 earns max Pi_1^u >= 0 and wins every ceded layer.
  If Pi_1^u is nondecreasing on [theta_min, hat theta_2], the pairs (t,t), t <= hat theta_2, are SPNE.
Lean statement: `LPDEA.E522.limit_pricing_SPNE` (main part, for every maximiser),
  `LPDEA.E522.argmax_exists` (the argmax is nonempty: Pi_1^u usc, `Piu_usc`),
  `LPDEA.E522.Tstar_optimal` (T* is an optimal insurer response after every pair of loadings),
  `LPDEA.E522.multiplicity_fixed` (multiplicity WITH the referee's extra hypothesis Pi_1^u >= 0),
  `LPDEA.E522.multiplicity_printed_false` (COUNTEREXAMPLE: the multiplicity sentence as printed in
  CREDIT, without Pi_1^u >= 0, is false).
Definitions and fidelity (partE.tex l.168-172 Setting, l.188-191 statement; H14-note.tex l.474-511):
  * finitely many layers `ι` (Fintype) with lengths D_i > 0; layer values f_i = f(s_i),
    g_i = g(s_i) > 0 (common base g1 = g2 = g), r1_i, r2_i; Theta = [theta_min, inf),
    theta_min > -1; price (1+t) g_i; margin m_ji(t) = (1+t) g_i - r_ji.
  * T* (`w1T`, `w2T`): per layer, if P1 <= P2 (reinsurer tie -> 1) then reinsurer 1 gets the layer
    when P1 < f, or P1 = f and m_1 > 0; otherwise retained; symmetrically for 2 when P2 < P1.
    `Tstar_optimal`: every positive share is on a cheapest source (the insurer's optimal response,
    partE.tex l.170).
  * payoffs U_j = sum_i D_i w_ji (P_ji - r_ji) (partE.tex l.170).
  * SPNE (`IsSPNE`): both loadings in Theta and no profitable unilateral deviation in Theta, with the
    insurer's response T* after every pair (T* is part of the insurer's strategy, as in CREDIT).
  * Pi_j^u(t) = sum_{(1+t)g<f} D m_j(t) + sum_{(1+t)g=f} D max(m_j(t),0)  (H14-note.tex l.508-510).
  * hat theta_j = sInf{t in Theta : Pi_j^u(t) > 0}; hypotheses: both sets nonempty (hat theta < inf)
    and hat theta_1 <= hat theta_2.  r1 ≠ r2 is not needed for the proof (kept as a hypothesis for
    fidelity; unused).
Proof route: H14-note.tex l.512-514 (proof of L-B3): reinsurer 2 undercutting to t' < theta_1^*
  earns Pi_2^u(t') <= 0 as t' < hat theta_2; matching or going higher earns 0; reinsurer 1 earns
  Pi_1^u(t) for t <= hat theta_2 and 0 above; attainment by upper semicontinuity on a compact set.
  "max Pi_1^u >= 0": not argued in the note; proved here via usc of Pi_1^u at hat theta_1
  (Pi_1^u(hat theta_1) >= 0).
DISAGREEMENT FOUND: the last sentence of the CREDIT statement ("If Pi_1^u is nondecreasing on
  [theta_min, hat theta_2], the pairs (t,t) with t <= hat theta_2 are also SPNE") omits the referee's
  hypothesis Pi_1^u >= 0 (mentioned only in the status line; it IS in H14-note.tex l.511).  Without
  it the sentence is false: `multiplicity_printed_false` is a one-layer instance (D=1, g=1, f=2,
  r1=3/2, r2=9/5, Theta=[0,inf)): hat theta_1 = 1/2 <= hat theta_2 = 4/5, Pi_1^u nondecreasing on
  [0,4/5], but (0,0) is not an SPNE (reinsurer 1 earns -1/2 and gains by moving to 9/10).
  With the hypothesis it is proved (`multiplicity_fixed`).
Not covered: nothing else.
-/
import Mathlib

namespace LPDEA.E522

open Set Filter Topology

variable {ι : Type*} [Fintype ι]

/-- Data of the game with a common pricing base. -/
structure Game (ι : Type*) where
  D : ι → ℝ
  f : ι → ℝ
  g : ι → ℝ
  r1 : ι → ℝ
  r2 : ι → ℝ
  θmin : ℝ
  Dpos : ∀ i, 0 < D i
  gpos : ∀ i, 0 < g i
  θmin_gt : -1 < θmin

variable (G : Game ι)

def Θ : Set ℝ := Ici G.θmin
def price (t : ℝ) (i : ι) : ℝ := (1 + t) * G.g i
def m1 (t : ℝ) (i : ι) : ℝ := price G t i - G.r1 i
def m2 (t : ℝ) (i : ι) : ℝ := price G t i - G.r2 i

open Classical in
/-- Tie rule T*: share of reinsurer 1 on layer `i`. -/
noncomputable def w1T (t1 t2 : ℝ) (i : ι) : ℝ :=
  if price G t1 i ≤ price G t2 i then
    (if price G t1 i < G.f i then 1 else if price G t1 i = G.f i ∧ 0 < price G t1 i - G.r1 i then 1 else 0)
  else 0

open Classical in
/-- Tie rule T*: share of reinsurer 2 on layer `i`. -/
noncomputable def w2T (t1 t2 : ℝ) (i : ι) : ℝ :=
  if price G t1 i ≤ price G t2 i then 0
  else (if price G t2 i < G.f i then 1 else if price G t2 i = G.f i ∧ 0 < price G t2 i - G.r2 i then 1 else 0)

noncomputable def w0T (t1 t2 : ℝ) (i : ι) : ℝ := 1 - w1T G t1 t2 i - w2T G t1 t2 i

noncomputable def U1 (t1 t2 : ℝ) : ℝ := ∑ i, G.D i * w1T G t1 t2 i * m1 G t1 i
noncomputable def U2 (t1 t2 : ℝ) : ℝ := ∑ i, G.D i * w2T G t1 t2 i * m2 G t2 i

open Classical in
noncomputable def Piu (r : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, G.D i * (if price G t i < G.f i then price G t i - r i
    else if price G t i = G.f i then max (price G t i - r i) 0 else 0)

noncomputable def thetaHat (r : ι → ℝ) : ℝ := sInf {t | t ∈ Θ G ∧ 0 < Piu G r t}

def IsSPNE (t1 t2 : ℝ) : Prop :=
  t1 ∈ Θ G ∧ t2 ∈ Θ G ∧ (∀ t ∈ Θ G, U1 G t t2 ≤ U1 G t1 t2) ∧ (∀ t ∈ Θ G, U2 G t1 t ≤ U2 G t1 t2)

lemma price_le_iff (t1 t2 : ℝ) (i : ι) : price G t1 i ≤ price G t2 i ↔ t1 ≤ t2 := by
  unfold price
  have := G.gpos i
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

/-- T* is an optimal insurer response: positive shares only on cheapest sources, shares in a
simplex. -/
theorem Tstar_optimal (t1 t2 : ℝ) (i : ι) :
    (0 ≤ w0T G t1 t2 i ∧ 0 ≤ w1T G t1 t2 i ∧ 0 ≤ w2T G t1 t2 i ∧
      w0T G t1 t2 i + w1T G t1 t2 i + w2T G t1 t2 i = 1) ∧
    (0 < w1T G t1 t2 i → price G t1 i ≤ G.f i ∧ price G t1 i ≤ price G t2 i) ∧
    (0 < w2T G t1 t2 i → price G t2 i ≤ G.f i ∧ price G t2 i ≤ price G t1 i) ∧
    (0 < w0T G t1 t2 i → G.f i ≤ price G t1 i ∧ G.f i ≤ price G t2 i) := by
  unfold w0T w1T w2T
  by_cases h12 : price G t1 i ≤ price G t2 i
  · rw [if_pos h12, if_pos h12]
    by_cases hf : price G t1 i < G.f i
    · rw [if_pos hf]
      refine ⟨⟨by norm_num, by norm_num, by norm_num, by ring⟩, fun _ => ⟨hf.le, h12⟩,
        fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
    · rw [if_neg hf]
      by_cases he : price G t1 i = G.f i ∧ 0 < price G t1 i - G.r1 i
      · rw [if_pos he]
        refine ⟨⟨by norm_num, by norm_num, by norm_num, by ring⟩, fun _ => ⟨he.1.le, h12⟩,
          fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
      · rw [if_neg he]
        push Not at hf
        refine ⟨⟨by norm_num, le_rfl, le_rfl, by ring⟩, fun h => absurd h (by norm_num),
          fun h => absurd h (by norm_num), fun _ => ⟨hf, le_trans hf h12⟩⟩
  · rw [if_neg h12, if_neg h12]
    push Not at h12
    by_cases hf : price G t2 i < G.f i
    · rw [if_pos hf]
      refine ⟨⟨by norm_num, le_rfl, by norm_num, by ring⟩, fun h => absurd h (by norm_num),
        fun _ => ⟨hf.le, h12.le⟩, fun h => absurd h (by norm_num)⟩
    · rw [if_neg hf]
      by_cases he : price G t2 i = G.f i ∧ 0 < price G t2 i - G.r2 i
      · rw [if_pos he]
        refine ⟨⟨by norm_num, le_rfl, by norm_num, by ring⟩, fun h => absurd h (by norm_num),
          fun _ => ⟨he.1.le, h12.le⟩, fun h => absurd h (by norm_num)⟩
      · rw [if_neg he]
        push Not at hf
        refine ⟨⟨by norm_num, le_rfl, le_rfl, by ring⟩, fun h => absurd h (by norm_num),
          fun h => absurd h (by norm_num), fun _ => ⟨le_trans hf h12.le, hf⟩⟩

/-- Per-layer T* payoff equals the `Piu` summand. -/
lemma layer_eq (t : ℝ) (r : ι → ℝ) (i : ι) :
    (if price G t i < G.f i then (1:ℝ) else
      if price G t i = G.f i ∧ 0 < price G t i - r i then 1 else 0) * (price G t i - r i)
    = (if price G t i < G.f i then price G t i - r i
      else if price G t i = G.f i then max (price G t i - r i) 0 else 0) := by
  by_cases hf : price G t i < G.f i
  · rw [if_pos hf, if_pos hf, one_mul]
  · rw [if_neg hf, if_neg hf]
    by_cases he : price G t i = G.f i
    · rw [if_pos he]
      by_cases hm : 0 < price G t i - r i
      · rw [if_pos ⟨he, hm⟩, one_mul, max_eq_left hm.le]
      · rw [if_neg (fun h => hm h.2), zero_mul]
        push Not at hm; rw [max_eq_right hm]
    · rw [if_neg (fun h => he h.1), if_neg he, zero_mul]

lemma U1_eq (t1 t2 : ℝ) : U1 G t1 t2 = if t1 ≤ t2 then Piu G G.r1 t1 else 0 := by
  unfold U1 Piu
  by_cases h : t1 ≤ t2
  · simp only [h, ite_true]
    apply Finset.sum_congr rfl; intro i _
    have hp : price G t1 i ≤ price G t2 i := (price_le_iff G t1 t2 i).mpr h
    simp only [w1T, hp, ite_true, m1]
    rw [mul_assoc, layer_eq]
  · simp only [h, ite_false]
    apply Finset.sum_eq_zero; intro i _
    have hp : ¬ price G t1 i ≤ price G t2 i := fun hh => h ((price_le_iff G t1 t2 i).mp hh)
    simp [w1T, hp]

lemma U2_eq (t1 t2 : ℝ) : U2 G t1 t2 = if t2 < t1 then Piu G G.r2 t2 else 0 := by
  unfold U2 Piu
  by_cases h : t2 < t1
  · simp only [h, ite_true]
    apply Finset.sum_congr rfl; intro i _
    have hp : ¬ price G t1 i ≤ price G t2 i := fun hh =>
      absurd ((price_le_iff G t1 t2 i).mp hh) (not_le.mpr h)
    simp only [w2T, hp, ite_false, m2]
    rw [mul_assoc, layer_eq]
  · simp only [h, ite_false]
    apply Finset.sum_eq_zero; intro i _
    have hp : price G t1 i ≤ price G t2 i := (price_le_iff G t1 t2 i).mpr (not_lt.mp h)
    simp [w2T, hp]

/-- `Piu` is upper semicontinuous. -/
theorem Piu_usc (r : ι → ℝ) : UpperSemicontinuous (Piu G r) := by
  unfold Piu
  apply upperSemicontinuous_sum
  intro i _
  set b := G.f i / G.g i - 1 with hb
  have hgi := G.gpos i
  have hDi := G.Dpos i
  have hlt : ∀ t, price G t i < G.f i ↔ t < b := by
    intro t; unfold price; rw [hb, lt_sub_iff_add_lt, lt_div_iff₀ hgi]; constructor <;> intro h <;>
      linarith
  have heq : ∀ t, price G t i = G.f i ↔ t = b := by
    intro t; unfold price; rw [hb]; constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp; ring
  set ℓ : ℝ → ℝ := fun t => G.D i * (price G t i - r i) with hℓ
  have hℓc : Continuous ℓ := by simp only [hℓ, price]; fun_prop
  intro x y hy
  rcases lt_trichotomy x b with hx | hx | hx
  · have h1 : ∀ᶠ t in 𝓝 x, t < b := Iio_mem_nhds hx
    have hyx : ℓ x < y := by
      simp only [(hlt x).mpr hx, ite_true] at hy; exact hy
    have h2 : ∀ᶠ t in 𝓝 x, ℓ t < y := hℓc.continuousAt.eventually_lt continuousAt_const hyx
    filter_upwards [h1, h2] with t ht1 ht2
    simp only [(hlt t).mpr ht1, ite_true]; exact ht2
  · subst hx
    have hb' : price G b i = G.f i := (heq b).mpr rfl
    have hnb : ¬ price G b i < G.f i := by rw [hb']; exact lt_irrefl _
    simp only at hy
    rw [if_neg hnb, if_pos hb', hb'] at hy
    have hyl : ℓ b < y := by
      have := mul_le_mul_of_nonneg_left (le_max_left (G.f i - r i) 0) hDi.le
      simp only [hℓ]; rw [hb']; linarith
    have hy0 : 0 < y := by
      have := mul_le_mul_of_nonneg_left (le_max_right (G.f i - r i) 0) hDi.le
      linarith
    have h2 : ∀ᶠ t in 𝓝 b, ℓ t < y := hℓc.continuousAt.eventually_lt continuousAt_const hyl
    filter_upwards [h2] with t ht
    by_cases h1 : price G t i < G.f i
    · simp only [h1, ite_true]; exact ht
    · simp only [h1, ite_false]
      by_cases h3 : price G t i = G.f i
      · have : t = b := (heq t).mp h3
        subst this; rw [if_pos h3, h3]; exact hy
      · simp only [h3, ite_false, mul_zero]; exact hy0
  · have h1 : ∀ᶠ t in 𝓝 x, b < t := Ioi_mem_nhds hx
    have hnx : ¬ price G x i < G.f i := fun h => absurd ((hlt x).mp h) (not_lt.mpr hx.le)
    have hnx' : ¬ price G x i = G.f i := fun h => absurd ((heq x).mp h) (ne_of_gt hx)
    simp only [hnx, hnx', ite_false, mul_zero] at hy
    filter_upwards [h1] with t ht
    have hnt : ¬ price G t i < G.f i := fun h => absurd ((hlt t).mp h) (not_lt.mpr ht.le)
    have hnt' : ¬ price G t i = G.f i := fun h => absurd ((heq t).mp h) (ne_of_gt ht)
    simp only [hnt, hnt', ite_false, mul_zero]; exact hy

lemma thetaHat_mem (r : ι → ℝ) (hne : {t | t ∈ Θ G ∧ 0 < Piu G r t}.Nonempty) :
    thetaHat G r ∈ Θ G :=
  le_csInf hne (fun t ht => ht.1)

lemma thetaHat_bdd (r : ι → ℝ) : BddBelow {t | t ∈ Θ G ∧ 0 < Piu G r t} :=
  ⟨G.θmin, fun t ht => ht.1⟩

/-- Below the break-even loading the unconstrained profit is `≤ 0`. -/
lemma Piu_nonpos_below (r : ι → ℝ) (t : ℝ) (ht : t ∈ Θ G) (hlt : t < thetaHat G r) :
    Piu G r t ≤ 0 := by
  by_contra h; push Not at h
  have := csInf_le (thetaHat_bdd G r) ⟨ht, h⟩
  unfold thetaHat at hlt; linarith

/-- `Piu(θ̂) ≥ 0` (usc at the infimum). -/
lemma Piu_thetaHat_nonneg (r : ι → ℝ) (hne : {t | t ∈ Θ G ∧ 0 < Piu G r t}.Nonempty) :
    0 ≤ Piu G r (thetaHat G r) := by
  by_contra h; push Not at h
  have hev := Piu_usc G r (thetaHat G r) 0 h
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  obtain ⟨t, ⟨ht, hpos⟩, htlt⟩ := exists_lt_of_csInf_lt hne (show thetaHat G r <
    thetaHat G r + ε by linarith)
  have hge : thetaHat G r ≤ t := csInf_le (thetaHat_bdd G r) ⟨ht, hpos⟩
  have : dist t (thetaHat G r) < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  linarith [hball this]

/-- The argmax of `Π_1^u` over `{t ∈ Θ, t ≤ θ̂₂}` is nonempty. -/
theorem argmax_exists (hne2 : {t | t ∈ Θ G ∧ 0 < Piu G G.r2 t}.Nonempty) :
    ∃ θ1 ∈ Icc G.θmin (thetaHat G G.r2), IsMaxOn (Piu G G.r1) (Icc G.θmin (thetaHat G G.r2)) θ1 :=
  UpperSemicontinuousOn.exists_isMaxOn (nonempty_Icc.mpr (thetaHat_mem G G.r2 hne2)) isCompact_Icc
    ((Piu_usc G G.r1).upperSemicontinuousOn _)

/-- **Theorem 5.22, main part (limit pricing).** -/
theorem limit_pricing_SPNE (hr : G.r1 ≠ G.r2)
    (hne1 : {t | t ∈ Θ G ∧ 0 < Piu G G.r1 t}.Nonempty)
    (hne2 : {t | t ∈ Θ G ∧ 0 < Piu G G.r2 t}.Nonempty)
    (hlab : thetaHat G G.r1 ≤ thetaHat G G.r2)
    (θ1 : ℝ) (hθ1 : θ1 ∈ Icc G.θmin (thetaHat G G.r2))
    (hmax : IsMaxOn (Piu G G.r1) (Icc G.θmin (thetaHat G G.r2)) θ1) :
    IsSPNE G θ1 (thetaHat G G.r2) ∧ U2 G θ1 (thetaHat G G.r2) = 0 ∧
    U1 G θ1 (thetaHat G G.r2) = Piu G G.r1 θ1 ∧ 0 ≤ Piu G G.r1 θ1 ∧
    (∀ i, w2T G θ1 (thetaHat G G.r2) i = 0) := by
  set θ2 := thetaHat G G.r2 with hθ2
  have hU1 : U1 G θ1 θ2 = Piu G G.r1 θ1 := by rw [U1_eq]; simp [hθ1.2]
  have hU2 : U2 G θ1 θ2 = 0 := by rw [U2_eq]; simp [not_lt.mpr hθ1.2]
  have hnonneg : 0 ≤ Piu G G.r1 θ1 := by
    have h1 := Piu_thetaHat_nonneg G G.r1 hne1
    have hmem : thetaHat G G.r1 ∈ Icc G.θmin θ2 := ⟨thetaHat_mem G G.r1 hne1, hlab⟩
    exact le_trans h1 (hmax hmem)
  refine ⟨⟨hθ1.1, thetaHat_mem G G.r2 hne2, ?_, ?_⟩, hU2, hU1, hnonneg, ?_⟩
  · intro t ht
    rw [hU1, U1_eq]
    by_cases htle : t ≤ θ2
    · simp only [htle, ite_true]; exact hmax ⟨ht, htle⟩
    · simp only [htle, ite_false]; exact hnonneg
  · intro t ht
    rw [hU2, U2_eq]
    by_cases hlt : t < θ1
    · simp only [hlt, ite_true]
      exact Piu_nonpos_below G G.r2 t ht (lt_of_lt_of_le hlt hθ1.2)
    · simp [hlt]
  · intro i
    have hp : price G θ1 i ≤ price G θ2 i := (price_le_iff G θ1 θ2 i).mpr hθ1.2
    simp [w2T, hp]

/-- Multiplicity, with the referee's hypothesis `Π_1^u ≥ 0` (H14-note.tex l.511). -/
theorem multiplicity_fixed
    (hne2 : {t | t ∈ Θ G ∧ 0 < Piu G G.r2 t}.Nonempty)
    (hmono : MonotoneOn (Piu G G.r1) (Icc G.θmin (thetaHat G G.r2)))
    (hnn : ∀ t ∈ Icc G.θmin (thetaHat G G.r2), 0 ≤ Piu G G.r1 t)
    (t : ℝ) (ht : t ∈ Icc G.θmin (thetaHat G G.r2)) : IsSPNE G t t := by
  refine ⟨ht.1, ht.1, ?_, ?_⟩
  · intro t' ht'
    rw [U1_eq, U1_eq]; simp only [le_refl, ite_true]
    by_cases h : t' ≤ t
    · simp only [h, ite_true]; exact hmono ⟨ht', le_trans h ht.2⟩ ht h
    · simp only [h, ite_false]; exact hnn t ht
  · intro t' ht'
    rw [U2_eq, U2_eq]; simp only [lt_irrefl, ite_false]
    by_cases h : t' < t
    · simp only [h, ite_true]; exact Piu_nonpos_below G G.r2 t' ht' (lt_of_lt_of_le h ht.2)
    · simp [h]

/-! ### Counterexample to the multiplicity sentence as printed (without `Π_1^u ≥ 0`). -/

/-- One layer: D = 1, g = 1, f = 2, r1 = 3/2, r2 = 9/5, θ_min = 0. -/
noncomputable def cex : Game Unit where
  D := fun _ => 1
  f := fun _ => 2
  g := fun _ => 1
  r1 := fun _ => 3/2
  r2 := fun _ => 9/5
  θmin := 0
  Dpos := fun _ => one_pos
  gpos := fun _ => one_pos
  θmin_gt := by norm_num

lemma cex_Piu1 (t : ℝ) (ht : t < 1) : Piu cex cex.r1 t = t - 1/2 := by
  unfold Piu price; simp [cex]
  rw [if_pos (by linarith)]; ring

lemma cex_Piu2 (t : ℝ) (ht : t < 1) : Piu cex cex.r2 t = t - 4/5 := by
  unfold Piu price; simp [cex]
  rw [if_pos (by linarith)]; ring

lemma cex_thetaHat1 : thetaHat cex cex.r1 = 1/2 := by
  unfold thetaHat
  apply le_antisymm
  · apply le_of_forall_gt
    intro c hc
    -- some t ∈ (1/2, min c 1) has Piu > 0
    set t := min ((1/2 + c)/2) (3/4) with htdef
    have ht1 : t < 1 := by simp only [htdef]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have htc : t < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht12 : 1/2 < t := lt_min (by linarith) (by norm_num)
    exact lt_of_le_of_lt (csInf_le (thetaHat_bdd cex cex.r1)
      ⟨show (0:ℝ) ≤ t by linarith, by rw [cex_Piu1 t ht1]; linarith⟩) htc
  · apply le_csInf
    · exact ⟨3/4, show (0:ℝ) ≤ 3/4 by norm_num, by rw [cex_Piu1 _ (by norm_num)]; norm_num⟩
    · rintro t ⟨ht0, hpos⟩
      by_contra h; push Not at h
      rw [cex_Piu1 t (by linarith)] at hpos; linarith

lemma cex_thetaHat2 : thetaHat cex cex.r2 = 4/5 := by
  unfold thetaHat
  apply le_antisymm
  · apply le_of_forall_gt
    intro c hc
    set t := min ((4/5 + c)/2) (9/10) with htdef
    have ht1 : t < 1 := by simp only [htdef]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have htc : t < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht45 : 4/5 < t := lt_min (by linarith) (by norm_num)
    exact lt_of_le_of_lt (csInf_le (thetaHat_bdd cex cex.r2)
      ⟨show (0:ℝ) ≤ t by linarith, by rw [cex_Piu2 t ht1]; linarith⟩) htc
  · apply le_csInf
    · exact ⟨9/10, show (0:ℝ) ≤ 9/10 by norm_num, by rw [cex_Piu2 _ (by norm_num)]; norm_num⟩
    · rintro t ⟨ht0, hpos⟩
      by_contra h; push Not at h
      rw [cex_Piu2 t (by linarith)] at hpos; linarith

/-- The multiplicity sentence as printed in CREDIT (no `Π_1^u ≥ 0`) is false: all its hypotheses
hold (`r1 ≠ r2`, `θ̂₁ ≤ θ̂₂ < ∞`, `Π_1^u` nondecreasing on `[θ_min, θ̂₂]`), but `(0,0)` is not an
SPNE although `0 ≤ θ̂₂`. -/
theorem multiplicity_printed_false :
    cex.r1 ≠ cex.r2 ∧
    {t | t ∈ Θ cex ∧ 0 < Piu cex cex.r1 t}.Nonempty ∧
    {t | t ∈ Θ cex ∧ 0 < Piu cex cex.r2 t}.Nonempty ∧
    thetaHat cex cex.r1 ≤ thetaHat cex cex.r2 ∧
    MonotoneOn (Piu cex cex.r1) (Icc cex.θmin (thetaHat cex cex.r2)) ∧
    (0:ℝ) ∈ Icc cex.θmin (thetaHat cex cex.r2) ∧
    ¬ IsSPNE cex 0 0 := by
  have hθ2 := cex_thetaHat2
  refine ⟨?_, ⟨3/4, show (0:ℝ) ≤ 3/4 by norm_num, by rw [cex_Piu1 _ (by norm_num)]; norm_num⟩,
    ⟨9/10, show (0:ℝ) ≤ 9/10 by norm_num, by rw [cex_Piu2 _ (by norm_num)]; norm_num⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h ()
    simp [cex] at this; norm_num at this
  · rw [cex_thetaHat1, hθ2]; norm_num
  · intro a ha b hb hab
    rw [hθ2] at ha hb
    rw [cex_Piu1 a (by linarith [ha.2]), cex_Piu1 b (by linarith [hb.2])]; linarith
  · rw [hθ2]; exact ⟨le_rfl, by norm_num⟩
  · rintro ⟨-, -, h1, -⟩
    have := h1 (9/10) (show (0:ℝ) ≤ 9/10 by norm_num)
    rw [U1_eq, U1_eq] at this
    simp only [le_refl, ite_true] at this
    rw [if_neg (by norm_num), cex_Piu1 0 (by norm_num)] at this
    norm_num at this

end LPDEA.E522

#print axioms LPDEA.E522.Tstar_optimal
#print axioms LPDEA.E522.Piu_usc
#print axioms LPDEA.E522.argmax_exists
#print axioms LPDEA.E522.limit_pricing_SPNE
#print axioms LPDEA.E522.multiplicity_fixed
#print axioms LPDEA.E522.multiplicity_printed_false
