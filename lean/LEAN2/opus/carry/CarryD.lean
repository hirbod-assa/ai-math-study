/-
rdu:carry (d) — convexity under nondegenerate expected utility, with maxmin relatedness (opus/carry).

Statement (document): Let `T ∈ {T_min, T_max, T_min ∪ T_max}`. Under nondegenerate expected utility,
convexity of `≽`, `T`-convexity and concavity of `U` are equivalent.

Setting formalised here (no published theorem is assumed; the AC step is proved from scratch):
* state space: an arbitrary measurable space `Ω`; outcomes: an arbitrary mixture space `C` (`MixSpace`);
* `P` a finitely additive probability and `I = E_P` (`Represents P I`, from rdu_thmB);
* `U : C → ℝ` mixture continuous (`MixCont U`: `α ↦ U (α x + (1-α) y)` continuous on `[0,1]`);
* nondegenerate: some event `A` with `0 < P A < 1`;
* acts: maps `X : Ω → C` that are measurable and bounded for the order induced by `U` (`IsAct (Ru U)`);
  `E_P U(X)` is `eu I U X = I (U ∘ X)` (`U ∘ X` is a bounded measurable real act, `util_measurable`);
* `X ≽ Y iff E_P U(X) ≥ E_P U(Y)` (`seuPref`);
* convexity: `X ∼ Y`, `0<α<1` imply `αX+(1-α)Y ≽ X`, for acts `X, Y` whose mixture is again an act
  (with a merely mixture-continuous `U` a statewise mixture of acts need not be measurable, so the
  comparison is only asked when it is meaningful); `T`-convexity: the same for pairs in `T`, the class
  defined with the preference order on outcomes (`TK k (Ru U)`);
* concavity of `U`: `U (α x + (1-α) y) ≥ α U x + (1-α) U y` for all outcomes and `α ∈ [0,1]`.

Proof of `T`-convex ⇒ concave (new, replaces the cited AC theorem): on the segment `g(t) = U(t x + (1-t) y)`
and the two-cell acts on `{A, Aᶜ}`, pairs of constant acts give quasiconcavity of `g`; if `g` were not
concave, take the largest minimiser `x0` of `g - chord`; quasiconcavity shows `g ≤ g x0` on one side of
`x0` and `≥` on the other, the intermediate value theorem gives `u ≥ 0 ≥ w`, not both `0`, with the acts
`(x0+u, x0+w)` and `(x0-u, x0-w)` indifferent; they are oppositely ordered, hence in `T_min ∩ T_max`, and
their midpoint is the constant `x0`; `T`-convexity then contradicts strict minimality to the right of `x0`.
-/
import CarryBase

noncomputable section

open Set Filter Topology RduThmB LPDEA.D448

namespace RduCarry

open MixSpace

/-! ### A real-analysis lemma: two-cell `T`-convexity forces concavity -/

/-- Expected utility of the two-cell act with values `a` on `A` and `b` on `Aᶜ` (segment coordinates). -/
def V2 (p : ℝ) (g : ℝ → ℝ) (a b : ℝ) : ℝ := p * g a + (1 - p) * g b

/-- `T`-convexity restricted to two-cell acts on a segment. -/
def TwoCell (p : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ a b c d : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → c ∈ Icc (0:ℝ) 1 → d ∈ Icc (0:ℝ) 1 →
    ∀ α ∈ Ioo (0:ℝ) 1, (g a - g b) * (g c - g d) ≤ 0 → V2 p g a b = V2 p g c d →
    V2 p g a b ≤ V2 p g (α * a + (1 - α) * c) (α * b + (1 - α) * d)

section real

variable {p : ℝ} {g : ℝ → ℝ}

lemma V2_diag (p : ℝ) (g : ℝ → ℝ) (x : ℝ) : V2 p g x x = g x := by unfold V2; ring

lemma level (h : TwoCell p g) {x y z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxz : x < z) (hzy : z < y) (he : g x = g y) : g x ≤ g z := by
  have hyx : 0 < y - x := by linarith
  have hα : (y - z) / (y - x) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (by linarith) hyx, (div_lt_one hyx).2 (by linarith)⟩
  have hz : (y - z) / (y - x) * x + (1 - (y - z) / (y - x)) * y = z := by
    field_simp; ring
  have := h x x y y hx hx hy hy _ hα (by simp) (by rw [V2_diag, V2_diag, he])
  rw [hz, V2_diag, V2_diag] at this
  exact this

lemma quasi (hg : ContinuousOn g (Icc 0 1)) (h : TwoCell p g) {z1 z2 z3 : ℝ}
    (h1 : 0 ≤ z1) (h12 : z1 < z2) (h23 : z2 < z3) (h3 : z3 ≤ 1) : min (g z1) (g z3) ≤ g z2 := by
  by_contra hcon
  rw [not_le, lt_min_iff] at hcon
  rcases le_total (g z1) (g z3) with hle | hle
  · have hc : ContinuousOn g (Icc z2 z3) := hg.mono (Icc_subset_Icc (by linarith) h3)
    obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc h23.le hc ⟨hcon.1.le, hle⟩
    have hyz2 : z2 < y := lt_of_le_of_ne hy.1 (fun e => by rw [← e] at hgy; linarith [hcon.1])
    have := level h (x := z1) (y := y) (z := z2) ⟨h1, by linarith⟩
      ⟨by linarith, by linarith [hy.2]⟩ h12 hyz2 hgy.symm
    linarith [hcon.1]
  · have hc : ContinuousOn g (Icc z1 z2) := hg.mono (Icc_subset_Icc h1 (by linarith))
    obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc' h12.le hc ⟨hcon.2.le, hle⟩
    have hyz2 : y < z2 := lt_of_le_of_ne hy.2 (fun e => by rw [e] at hgy; linarith [hcon.2])
    have := level h (x := y) (y := z3) (z := z2) ⟨by linarith [hy.1], by linarith⟩
      ⟨by linarith, h3⟩ hyz2 h23 hgy
    linarith [hcon.2]

lemma chord (hp0 : 0 < p) (hp1 : p < 1) (hg : ContinuousOn g (Icc 0 1)) (h : TwoCell p g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (t : ℝ) (ht : t ∈ Icc a b) :
    g a + (g b - g a) / (b - a) * (t - a) ≤ g t := by
  set s := (g b - g a) / (b - a) with hs_def
  set hh : ℝ → ℝ := fun t => g t - (g a + s * (t - a)) with hhh
  by_contra hcon
  rw [not_le] at hcon
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have hcont : ContinuousOn hh (Icc a b) :=
    (hg.mono hsub).sub (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  obtain ⟨x1, hx1, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.2 hab.le⟩ hcont
  rw [isMinOn_iff] at hmin
  set K := Icc a b ∩ hh ⁻¹' Iic (hh x1) with hK
  have hKc : IsClosed K := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hKne : K.Nonempty := ⟨x1, hx1, mem_preimage.2 (mem_Iic.2 le_rfl)⟩
  have hKb : BddAbove K := ⟨b, fun z hz => hz.1.2⟩
  set x0 := sSup K with hx0_def
  have hx0K : x0 ∈ K := hKc.csSup_mem hKne hKb
  have hx0 : x0 ∈ Icc a b := hx0K.1
  have hx0le : hh x0 ≤ hh x1 := hx0K.2
  have hge : ∀ z ∈ Icc a b, hh x0 ≤ hh z := fun z hz => le_trans hx0le (hmin z hz)
  have hgt : ∀ z ∈ Icc a b, x0 < z → hh x0 < hh z := by
    intro z hz hxz
    by_contra hc
    rw [not_lt] at hc
    have : z ∈ K := ⟨hz, le_trans hc hx0le⟩
    exact absurd (le_csSup hKb this) (not_le.2 hxz)
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hha : hh a = 0 := by simp only [hh]; ring
  have hhb : hh b = 0 := by
    simp only [hh, hs_def]; rw [div_mul_cancel₀ _ hba]; ring
  have hneg : hh x0 < 0 := lt_of_le_of_lt (hge t ht) (by simp only [hh]; linarith)
  have hax : a < x0 := lt_of_le_of_ne hx0.1 (fun e => by rw [← e] at hneg; linarith)
  have hxb : x0 < b := lt_of_le_of_ne hx0.2 (fun e => by rw [e] at hneg; linarith)
  have hdiff : ∀ z, g z - g x0 = hh z - hh x0 + s * (z - x0) := by
    intro z; simp only [hh]; ring
  have hgL : ∀ z, g z = hh z + (g a + s * (z - a)) := by intro z; simp only [hh]; ring
  -- the crossing property at `x0`
  have hcross : ((∀ z ∈ Icc a b, x0 ≤ z → g x0 ≤ g z) ∧ (∀ z ∈ Icc a b, z ≤ x0 → g z ≤ g x0)) ∨
      ((∀ z ∈ Icc a b, z ≤ x0 → g x0 ≤ g z) ∧ (∀ z ∈ Icc a b, x0 ≤ z → g z ≤ g x0)) := by
    rcases le_or_gt 0 s with hs | hs
    · have r : ∀ z ∈ Icc a b, x0 < z → g x0 < g z := by
        intro z hz hxz
        have h1 := hdiff z
        have h2 := hgt z hz hxz
        have h3 := mul_nonneg hs (sub_nonneg.2 hxz.le)
        linarith
      left
      constructor
      · intro z hz hxz
        rcases eq_or_lt_of_le hxz with e | e
        · rw [e]
        · exact (r z hz e).le
      · intro z hz hzx
        rcases eq_or_lt_of_le hzx with e | e
        · rw [e]
        have q := quasi hg h (z1 := z) (z2 := x0) (z3 := b) (by linarith [hz.1]) e hxb hb
        have rb := r b (right_mem_Icc.2 hab.le) hxb
        rcases min_le_iff.1 q with q | q
        · exact q
        · linarith
    · have l : ∀ z ∈ Icc a b, z < x0 → g x0 < g z := by
        intro z hz hzx
        have h1 := hdiff z
        have h2 := hge z hz
        have h3 := mul_pos_of_neg_of_neg hs (sub_neg.2 hzx)
        linarith
      right
      constructor
      · intro z hz hzx
        rcases eq_or_lt_of_le hzx with e | e
        · rw [e]
        · exact (l z hz e).le
      · intro z hz hxz
        rcases eq_or_lt_of_le hxz with e | e
        · rw [e]
        have q := quasi hg h (z1 := a) (z2 := x0) (z3 := z) ha hax e (by linarith [hz.2])
        have la := l a (left_mem_Icc.2 hab.le) hax
        rcases min_le_iff.1 q with q | q
        · linarith
        · exact q
  -- the construction
  set δ := min (x0 - a) (b - x0) with hδ_def
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ x0 - a := min_le_left _ _
  have hδ2 : δ ≤ b - x0 := min_le_right _ _
  have memP : ∀ v, -δ ≤ v → v ≤ δ → x0 + v ∈ Icc a b :=
    fun v h1 h2 => ⟨by linarith, by linarith⟩
  have memM : ∀ v, -δ ≤ v → v ≤ δ → x0 - v ∈ Icc a b :=
    fun v h1 h2 => ⟨by linarith, by linarith⟩
  set D : ℝ → ℝ := fun v => g (x0 + v) - g (x0 - v) with hD_def
  have hDc : ContinuousOn D (Icc (-δ) δ) := by
    apply ContinuousOn.sub
    · exact (hg.mono hsub).comp (continuousOn_const.add continuousOn_id)
        (fun v hv => memP v hv.1 hv.2)
    · exact (hg.mono hsub).comp (continuousOn_const.sub continuousOn_id)
        (fun v hv => memM v hv.1 hv.2)
  have hD0 : D 0 = 0 := by simp [D]
  have hDneg : ∀ v, D (-v) = - D v := by
    intro v; simp only [D, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  obtain ⟨u, w, hu0, hu1, hw0, hw1, hne, hDuw⟩ : ∃ u w : ℝ, 0 ≤ u ∧ u ≤ δ ∧ -δ ≤ w ∧ w ≤ 0 ∧
      (0 < u ∨ w < 0) ∧ p * D u + (1 - p) * D w = 0 := by
    rcases le_or_gt p (1/2) with hp | hp
    · have hk0 : 0 ≤ p / (1 - p) := div_nonneg hp0.le (by linarith)
      have hk1 : p / (1 - p) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have hc : ContinuousOn D (uIcc (-δ) 0) := by
        rw [uIcc_of_le (by linarith)]
        exact hDc.mono (Icc_subset_Icc le_rfl hδ.le)
      have hmem : p / (1 - p) * D (-δ) ∈ uIcc (D (-δ)) (D 0) := by
        rw [hD0, mem_uIcc]
        rcases le_total (D (-δ)) 0 with hv | hv
        · left; constructor <;> nlinarith
        · right; constructor <;> nlinarith
      obtain ⟨w, hw, hDw⟩ := intermediate_value_uIcc hc hmem
      rw [uIcc_of_le (by linarith)] at hw
      refine ⟨δ, w, hδ.le, le_rfl, hw.1, hw.2, Or.inl hδ, ?_⟩
      rw [hDw, hDneg]
      field_simp
      ring
    · have hk0 : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
      have hk1 : (1 - p) / p ≤ 1 := (div_le_one hp0).2 (by linarith)
      have hc : ContinuousOn D (uIcc 0 δ) := by
        rw [uIcc_of_le hδ.le]
        exact hDc.mono (Icc_subset_Icc (by linarith) le_rfl)
      have hmem : (1 - p) / p * D δ ∈ uIcc (D 0) (D δ) := by
        rw [hD0, mem_uIcc]
        rcases le_total (D δ) 0 with hv | hv
        · right; constructor <;> nlinarith
        · left; constructor <;> nlinarith
      obtain ⟨u, hu, hDu⟩ := intermediate_value_uIcc hc hmem
      rw [uIcc_of_le hδ.le] at hu
      refine ⟨u, -δ, hu.1, hu.2, le_rfl, by linarith, Or.inr (by linarith), ?_⟩
      rw [hDu, hDneg]
      field_simp
      ring
  have hpu := memP u (by linarith) hu1
  have hpw := memP w hw0 (by linarith)
  have hmu := memM u (by linarith) hu1
  have hmw := memM w hw0 (by linarith)
  have hT : (g (x0 + u) - g (x0 + w)) * (g (x0 - u) - g (x0 - w)) ≤ 0 := by
    rcases hcross with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · apply mul_nonpos_iff.2
      left
      constructor
      · linarith [c1 _ hpu (by linarith), c2 _ hpw (by linarith)]
      · linarith [c2 _ hmu (by linarith), c1 _ hmw (by linarith)]
    · apply mul_nonpos_iff.2
      right
      constructor
      · linarith [c2 _ hpu (by linarith), c1 _ hpw (by linarith)]
      · linarith [c1 _ hmu (by linarith), c2 _ hmw (by linarith)]
  have hV : V2 p g (x0 + u) (x0 + w) = V2 p g (x0 - u) (x0 - w) := by
    simp only [V2]
    simp only [D] at hDuw
    linear_combination hDuw
  have key := h (x0 + u) (x0 + w) (x0 - u) (x0 - w) (hsub hpu) (hsub hpw) (hsub hmu) (hsub hmw)
    (1/2) ⟨by norm_num, by norm_num⟩ hT hV
  rw [show (1/2:ℝ) * (x0 + u) + (1 - 1/2) * (x0 - u) = x0 by ring,
    show (1/2:ℝ) * (x0 + w) + (1 - 1/2) * (x0 - w) = x0 by ring, V2_diag] at key
  simp only [V2] at key hV
  rw [hgL (x0 + u), hgL (x0 + w), hgL x0] at key
  rw [hgL (x0 + u), hgL (x0 + w), hgL (x0 - u), hgL (x0 - w)] at hV
  have e1 := hge _ hpu
  have e2 := hge _ hmu
  have e3 := hge _ hpw
  have e4 := hge _ hmw
  have f1 := mul_nonneg hp0.le (sub_nonneg.2 e1)
  have f2 := mul_nonneg hp0.le (sub_nonneg.2 e2)
  have f3 := mul_nonneg (sub_nonneg.2 hp1.le) (sub_nonneg.2 e3)
  have f4 := mul_nonneg (sub_nonneg.2 hp1.le) (sub_nonneg.2 e4)
  rcases hne with hu | hw
  · have s1 := mul_pos hp0 (sub_pos.2 (hgt _ hpu (by linarith)))
    linarith only [key, hV, f1, f2, f3, f4, s1]
  · have s4 := mul_pos (sub_pos.2 hp1) (sub_pos.2 (hgt _ hmw (by linarith)))
    linarith only [key, hV, f1, f2, f3, f4, s4]

/-- Two-cell `T`-convexity on a segment, with a continuous `g`, forces concavity of `g`. -/
theorem concave_of_twoCell (hp0 : 0 < p) (hp1 : p < 1) (hg : ContinuousOn g (Icc 0 1))
    (h : TwoCell p g) : ConcaveOn ℝ (Icc 0 1) g := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  obtain rfl : α = 1 - β := by linarith
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have hmem : (1 - β) * x + β * y ∈ Icc x y := ⟨by nlinarith, by nlinarith⟩
    have hc := chord hp0 hp1 hg h hx.1 hxy hy.2 _ hmem
    have e : (g y - g x) / (y - x) * ((1 - β) * x + β * y - x) = β * (g y - g x) := by
      rw [show (1 - β) * x + β * y - x = β * (y - x) by ring]
      field_simp [sub_ne_zero.2 hxy.ne']
    rw [e] at hc
    linarith
  · rw [show (1 - β) * x + β * x = x by ring]; linarith
  · have hmem : (1 - β) * x + β * y ∈ Icc y x := ⟨by nlinarith, by nlinarith⟩
    have hc := chord hp0 hp1 hg h hy.1 hxy hx.2 _ hmem
    have e : (g x - g y) / (x - y) * ((1 - β) * x + β * y - y) = (1 - β) * (g x - g y) := by
      rw [show (1 - β) * x + β * y - y = (1 - β) * (x - y) by ring]
      field_simp [sub_ne_zero.2 hxy.ne']
    rw [e] at hc
    linarith

end real

/-! ### Part (d) in a mixture space, on an arbitrary measurable state space -/

variable {Ω : Type*} [MeasurableSpace Ω] {C : Type*} [MixSpace C]

local instance (priority := 1) stateTopology' (α : Type*) : TopologicalSpace α := ⊥

/-- `E_P U(X)`. -/
def eu (I : Act Ω → ℝ) (U : C → ℝ) (X : Ω → C) : ℝ := I (toAct (fun ω => U (X ω)))

/-- The expected utility preference: `X ≽ Y iff E_P U(X) ≥ E_P U(Y)`. -/
def seuPref (I : Act Ω → ℝ) (U : C → ℝ) (X Y : Ω → C) : Prop := eu I U Y ≤ eu I U X

/-- Convexity of a preference: `X ∼ Y`, `0 < α < 1` give `αX + (1-α)Y ≽ X` (acts only). -/
def ConvexP (isAct : (Ω → C) → Prop) (pref : (Ω → C) → (Ω → C) → Prop) : Prop :=
  ∀ X Y, isAct X → isAct Y → ∀ α ∈ Ioo (0:ℝ) 1, isAct (mixA α X Y) →
    pref X Y → pref Y X → pref (mixA α X Y) X

/-- `T`-convexity: the same for pairs in `T`. -/
def TConvexP (T : (Ω → C) → (Ω → C) → Prop) (isAct : (Ω → C) → Prop)
    (pref : (Ω → C) → (Ω → C) → Prop) : Prop :=
  ∀ X Y, isAct X → isAct Y → T X Y → ∀ α ∈ Ioo (0:ℝ) 1, isAct (mixA α X Y) →
    pref X Y → pref Y X → pref (mixA α X Y) X

/-- Concavity of a utility on a mixture space. -/
def ConcaveU (U : C → ℝ) : Prop :=
  ∀ x y : C, ∀ α ∈ Icc (0:ℝ) 1, α * U x + (1 - α) * U y ≤ U (mix α x y)

/-- Nondegeneracy: some event has probability strictly between `0` and `1`. -/
def NonDeg (P : Probability Ω) : Prop := ∃ A : Event Ω, 0 < P.mass A ∧ P.mass A < 1

open Classical in
/-- The two-cell act: `u` on `A`, `v` off `A`. -/
def twoCell (A : Set Ω) (u v : C) : Ω → C := fun ω => if ω ∈ A then u else v

lemma twoCell_pos {A : Set Ω} {u v : C} {ω : Ω} (h : ω ∈ A) : twoCell A u v ω = u := by
  simp [twoCell, h]

lemma twoCell_neg {A : Set Ω} {u v : C} {ω : Ω} (h : ω ∉ A) : twoCell A u v ω = v := by
  simp [twoCell, h]

lemma twoCell_set_measurable {A : Set Ω} (hA : MeasurableSet A) (Q : C → Prop) (u v : C) :
    MeasurableSet {ω | Q (twoCell A u v ω)} := by
  have e : {ω | Q (twoCell A u v ω)} = (A ∩ {_ω | Q u}) ∪ (Aᶜ ∩ {_ω | Q v}) := by
    ext ω
    by_cases h : ω ∈ A
    · simp [h, twoCell_pos h]
    · simp [h, twoCell_neg h]
  rw [e]
  exact (hA.inter (MeasurableSet.const _)).union (hA.compl.inter (MeasurableSet.const _))

lemma twoCell_isAct {U : C → ℝ} {A : Set Ω} (hA : MeasurableSet A) (u v : C) :
    IsAct (Ru U) (twoCell A u v) := by
  refine ⟨fun x => twoCell_set_measurable hA (fun c => Ru U c x) u v,
    fun x => twoCell_set_measurable hA (fun c => Ru U x c) u v, ?_⟩
  have hv : ∀ ω, twoCell A u v ω = u ∨ twoCell A u v ω = v := by
    intro ω; by_cases h : ω ∈ A
    · exact Or.inl (twoCell_pos h)
    · exact Or.inr (twoCell_neg h)
  rcases le_total (U u) (U v) with huv | huv
  · refine ⟨u, v, fun ω => ?_⟩
    rcases hv ω with e | e <;> rw [e] <;> simp only [Ru] <;> constructor <;> linarith
  · refine ⟨v, u, fun ω => ?_⟩
    rcases hv ω with e | e <;> rw [e] <;> simp only [Ru] <;> constructor <;> linarith

lemma mixA_twoCell (A : Set Ω) (α : ℝ) (u v u' v' : C) :
    mixA α (twoCell A u v) (twoCell A u' v') = twoCell A (mix α u u') (mix α v v') := by
  funext ω
  by_cases h : ω ∈ A
  · simp only [mixA, twoCell_pos h]
  · simp only [mixA, twoCell_neg h]

lemma TK_twoCell {U : C → ℝ} {A : Set Ω} (k : Kind) (u v u' v' : C)
    (h : (U u - U v) * (U u' - U v') ≤ 0) :
    TK k (Ru U) (twoCell A u v) (twoCell A u' v') := by
  have hv : ∀ (a b : C) ω, twoCell A a b ω = a ∨ twoCell A a b ω = b := by
    intro a b ω; by_cases h : ω ∈ A
    · exact Or.inl (twoCell_pos h)
    · exact Or.inr (twoCell_neg h)
  -- `ω` is an argmin / argmax as soon as its value is the smaller / larger one
  have amin : ∀ (a b : C) ω, (U (twoCell A a b ω) ≤ U a ∧ U (twoCell A a b ω) ≤ U b) →
      ArgminR (Ru U) (twoCell A a b) ω := by
    intro a b ω hab ω'
    simp only [Ru]
    rcases hv a b ω' with e | e <;> rw [e] <;> linarith [hab.1, hab.2]
  have amax : ∀ (a b : C) ω, (U a ≤ U (twoCell A a b ω) ∧ U b ≤ U (twoCell A a b ω)) →
      ArgmaxR (Ru U) (twoCell A a b) ω := by
    intro a b ω hab ω'
    simp only [Ru]
    rcases hv a b ω' with e | e <;> rw [e] <;> linarith [hab.1, hab.2]
  have hmin : ∀ ω, ArgminR (Ru U) (twoCell A u v) ω ∨ ArgminR (Ru U) (twoCell A u' v') ω := by
    intro ω
    rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hω : ω ∈ A
      · right; apply amin; rw [twoCell_pos hω]; constructor <;> linarith
      · left; apply amin; rw [twoCell_neg hω]; constructor <;> linarith
    · by_cases hω : ω ∈ A
      · left; apply amin; rw [twoCell_pos hω]; constructor <;> linarith
      · right; apply amin; rw [twoCell_neg hω]; constructor <;> linarith
  have hmax : ∀ ω, ArgmaxR (Ru U) (twoCell A u v) ω ∨ ArgmaxR (Ru U) (twoCell A u' v') ω := by
    intro ω
    rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hω : ω ∈ A
      · left; apply amax; rw [twoCell_pos hω]; constructor <;> linarith
      · right; apply amax; rw [twoCell_neg hω]; constructor <;> linarith
    · by_cases hω : ω ∈ A
      · right; apply amax; rw [twoCell_pos hω]; constructor <;> linarith
      · left; apply amax; rw [twoCell_neg hω]; constructor <;> linarith
  cases k
  · exact hmin
  · exact hmax
  · exact Or.inl hmin

/-- The complement event. -/
def complEv (A : Event Ω) : Event Ω := ⟨A.val ᶜ, A.property.compl⟩

lemma mass_compl (P : Probability Ω) (A : Event Ω) : P.mass (complEv A) = 1 - P.mass A := by
  have h := P.additive A (complEv A) disjoint_compl_right
  have e : (⟨A.val ∪ (complEv A).val, A.property.union (complEv A).property⟩ : Event Ω) =
      ⟨univ, MeasurableSet.univ⟩ := Subtype.ext (union_compl_self A.val)
  rw [e, P.normalized] at h
  linarith

lemma eu_twoCell {P : Probability Ω} {I : Act Ω → ℝ} (hI : Represents P I) {U : C → ℝ}
    (hU : MixCont U) (A : Event Ω) (u v : C) :
    eu I U (twoCell A.val u v) = P.mass A * U u + (1 - P.mass A) * U v := by
  obtain ⟨hm, hb⟩ := util_measurable hU (twoCell_isAct (U := U) A.property u v)
  have e : toAct (fun ω => U (twoCell A.val u v ω)) =
      U u • indicatorAct A + U v • indicatorAct (complEv A) := by
    apply toAct_eq_of hm hb
    intro w
    rw [add_value, smul_val, smul_val, indicatorAct_val, indicatorAct_val]
    by_cases h : w ∈ A.val
    · have h' : w ∉ (complEv A).val := fun h2 => h2 h
      rw [twoCell_pos h, Set.indicator_of_mem h, Set.indicator_of_notMem h']; ring
    · have h' : w ∈ (complEv A).val := h
      rw [twoCell_neg h, Set.indicator_of_notMem h, Set.indicator_of_mem h']; ring
  unfold eu
  rw [e, rep_add hI, rep_smul hI, rep_smul hI, rep_ind hI, rep_ind hI, mass_compl]
  ring

/-- Concavity of `U` implies convexity of the expected utility preference. -/
theorem convex_of_concave {P : Probability Ω} {I : Act Ω → ℝ} (hI : Represents P I)
    {U : C → ℝ} (hU : MixCont U) (hc : ConcaveU U) :
    ConvexP (IsAct (Ru U)) (seuPref I U) := by
  intro X Y hX hY α hα hM hXY hYX
  obtain ⟨mX, bX⟩ := util_measurable hU hX
  obtain ⟨mY, bY⟩ := util_measurable hU hY
  obtain ⟨mM, bM⟩ := util_measurable hU hM
  have eXY : eu I U X = eu I U Y := le_antisymm hYX hXY
  have hle : I (α • toAct (fun ω => U (X ω)) + (1 - α) • toAct (fun ω => U (Y ω))) ≤
      I (toAct (fun ω => U (mixA α X Y ω))) := by
    apply rep_mono hI
    intro w
    rw [add_value, smul_val, smul_val, toAct_val mX bX, toAct_val mY bY, toAct_val mM bM]
    exact hc (X w) (Y w) α ⟨hα.1.le, hα.2.le⟩
  rw [rep_add hI, rep_smul hI, rep_smul hI] at hle
  show eu I U X ≤ eu I U (mixA α X Y)
  unfold eu at eXY ⊢
  rw [eXY] at hle ⊢
  linarith

/-- `T`-convexity implies concavity of `U` (no published theorem is used). -/
theorem concave_of_tconvex {P : Probability Ω} {I : Act Ω → ℝ} (hI : Represents P I)
    {U : C → ℝ} (hU : MixCont U) (hnd : NonDeg P) (k : Kind)
    (h : TConvexP (TK k (Ru U)) (IsAct (Ru U)) (seuPref I U)) : ConcaveU U := by
  intro x y α hα
  obtain ⟨A, hA0, hA1⟩ := hnd
  set p := P.mass A with hp
  set g : ℝ → ℝ := fun t => U (mix t x y) with hg
  have Zeu : ∀ a b : ℝ, eu I U (twoCell A.val (mix a x y) (mix b x y)) = V2 p g a b := by
    intro a b; rw [eu_twoCell hI hU]; rfl
  have htc : TwoCell p g := by
    intro a b c d ha hb hc hd β hβ hT hV
    have hmix : mixA β (twoCell A.val (mix a x y) (mix b x y)) (twoCell A.val (mix c x y) (mix d x y))
        = twoCell A.val (mix (β * a + (1 - β) * c) x y) (mix (β * b + (1 - β) * d) x y) := by
      rw [mixA_twoCell, mix_seg _ _ _ ⟨hβ.1.le, hβ.2.le⟩ ha hc, mix_seg _ _ _ ⟨hβ.1.le, hβ.2.le⟩ hb hd]
    have := h _ _ (twoCell_isAct A.property _ _) (twoCell_isAct A.property _ _)
      (TK_twoCell k _ _ _ _ hT) β hβ (by rw [hmix]; exact twoCell_isAct A.property _ _)
      (by simp only [seuPref, Zeu]; rw [hV]) (by simp only [seuPref, Zeu]; rw [hV])
    simp only [seuPref] at this
    rw [hmix, Zeu, Zeu] at this
    exact this
  have hconc := concave_of_twoCell hA0 hA1 (hU x y) htc
  have := hconc.2 (x := 1) (y := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ hα.1
    (sub_nonneg.2 hα.2) (by ring)
  simp only [smul_eq_mul, mix_one, mix_zero] at this
  rwa [show α * 1 + (1 - α) * 0 = α by ring] at this

/-- **rdu:carry (d)**: under nondegenerate expected utility (finitely additive `P`, mixture-continuous
`U` on a mixture space, arbitrary measurable state space), convexity of the preference, `T`-convexity
(`T = T_min`, `T_max` or `T_min ∪ T_max`, by `k`) and concavity of `U` are equivalent. -/
theorem carry_d (P : Probability Ω) (I : Act Ω → ℝ) (hI : Represents P I) (U : C → ℝ)
    (hU : MixCont U) (hnd : NonDeg P) (k : Kind) :
    (ConvexP (IsAct (Ru U)) (seuPref I U) ↔ ConcaveU U) ∧
      (TConvexP (TK k (Ru U)) (IsAct (Ru U)) (seuPref I U) ↔ ConcaveU U) := by
  have tc : ConvexP (IsAct (Ru U)) (seuPref I U) →
      TConvexP (TK k (Ru U)) (IsAct (Ru U)) (seuPref I U) :=
    fun hc X Y hX hY _ α hα hM h1 h2 => hc X Y hX hY α hα hM h1 h2
  exact ⟨⟨fun hc => concave_of_tconvex hI hU hnd k (tc hc), convex_of_concave hI hU⟩,
    ⟨concave_of_tconvex hI hU hnd k, fun hc => tc (convex_of_concave hI hU hc)⟩⟩

end RduCarry

#print axioms RduCarry.concave_of_twoCell
#print axioms RduCarry.carry_d
