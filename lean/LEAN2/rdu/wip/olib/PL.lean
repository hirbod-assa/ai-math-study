import Mathlib
import Block

open Finset
namespace LPB1

/-- A piecewise-linear function with knots `c 0 < ... < c n` and slopes `σ j` on
`[c j, c (j+1)]`. -/
structure PLdata (u : ℝ → ℝ) (n : ℕ) (c σ : ℕ → ℝ) : Prop where
  inc : ∀ j < n, c j < c (j+1)
  slope_pos : ∀ j < n, 0 < σ j
  aff : ∀ j < n, ∀ t ∈ Set.Icc (c j) (c (j+1)), u t = u (c j) + σ j * (t - c j)

namespace PLdata

variable {u : ℝ → ℝ} {n : ℕ} {c σ : ℕ → ℝ}

lemma mono_c (P : PLdata u n c σ) : ∀ i j, i ≤ j → j ≤ n → c i ≤ c j := by
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | @step m _ ih =>
    intro h
    exact le_trans (ih (by omega)) (P.inc m (by omega)).le

lemma cont (P : PLdata u n c σ) : ∀ k ≤ n, ContinuousOn u (Set.Icc (c 0) (c k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Set.Icc_self]
    exact continuousOn_singleton _ _
  | succ k ih =>
    intro hk
    have h1 : c 0 ≤ c k := P.mono_c 0 k (Nat.zero_le _) (by omega)
    have h2 : c k ≤ c (k+1) := (P.inc k (by omega)).le
    rw [← Set.Icc_union_Icc_eq_Icc h1 h2]
    refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    have : ContinuousOn (fun t => u (c k) + σ k * (t - c k)) (Set.Icc (c k) (c (k+1))) :=
      (by fun_prop : Continuous _).continuousOn
    exact this.congr (fun t ht => P.aff k (by omega) t ht)

/-- The set of knots. -/
noncomputable def knots (_P : PLdata u n c σ) : Finset ℝ := (Finset.range (n+1)).image c

lemma mem_knots (P : PLdata u n c σ) {j : ℕ} (hj : j ≤ n) : c j ∈ P.knots :=
  Finset.mem_image_of_mem c (Finset.mem_range.2 (by omega))

lemma card_knots (P : PLdata u n c σ) : P.knots.card ≤ n+1 :=
  le_trans Finset.card_image_le (by simp)

/-- Around a non-knot of the interval, `u` is affine. -/
lemma affine_nonknot (P : PLdata u n c σ) {v : ℝ} (hv : v ∈ Set.Icc (c 0) (c n))
    (hk : v ∉ P.knots) : v ∈ Set.Ioo (c 0) (c n) ∧
      ∃ δ > 0, ∃ s, ∀ t, |t| < δ → u (v + t) = u v + s * t := by
  have h0 : c 0 < v := lt_of_le_of_ne hv.1 (fun e => hk (e ▸ P.mem_knots (Nat.zero_le _)))
  have hn : v < c n := lt_of_le_of_ne hv.2 (fun e => hk (e ▸ P.mem_knots le_rfl))
  refine ⟨⟨h0, hn⟩, ?_⟩
  have find : ∀ m ≤ n, v < c m → ∃ j < m, c j < v ∧ v < c (j+1) := by
    intro m
    induction m with
    | zero => intro _ h; exact absurd (lt_trans h0 h) (lt_irrefl _)
    | succ m ih =>
      intro hm h
      rcases lt_trichotomy v (c m) with a | a | a
      · obtain ⟨j, hj, h'⟩ := ih (by omega) a
        exact ⟨j, by omega, h'⟩
      · exact absurd (a ▸ P.mem_knots (by omega)) hk
      · exact ⟨m, by omega, a, h⟩
  obtain ⟨j, hj, a, b⟩ := find n le_rfl hn
  refine ⟨min (v - c j) (c (j+1) - v), lt_min (by linarith) (by linarith), σ j, fun t ht => ?_⟩
  obtain ⟨t1, t2⟩ := lt_min_iff.1 ht
  have b1 := abs_lt.1 t1
  have b2 := abs_lt.1 t2
  rw [P.aff j hj (v + t) ⟨by linarith [b1.1], by linarith [b2.2]⟩, P.aff j hj v ⟨a.le, b.le⟩]
  ring

lemma midCvx_nonknot (P : PLdata u n c σ) {v : ℝ} (hv : v ∈ Set.Icc (c 0) (c n))
    (hk : v ∉ P.knots) : MidCvx u v := by
  obtain ⟨_, δ, hδ, s, h⟩ := P.affine_nonknot hv hk
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [h t ht, sub_eq_add_neg v t, h (-t) (by rwa [abs_neg])]
  linarith

/-- Interior points other than convex kinks: `u` is locally mid-concave. -/
lemma midCcv (P : PLdata u n c σ) {m : ℝ} (hm : m ∈ Set.Ioo (c 0) (c n))
    (hk : ∀ j, 0 < j → j < n → σ (j-1) < σ j → m ≠ c j) : MidCcv u m := by
  by_cases h : m ∈ P.knots
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
    have hj' : j ≤ n := by have := Finset.mem_range.1 hj; omega
    have j0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with e | e
      · subst e; exact absurd hm.1 (lt_irrefl _)
      · exact e
    have jn : j < n := by
      rcases lt_or_eq_of_le hj' with e | e
      · exact e
      · rw [e] at hm; exact absurd hm.2 (lt_irrefl _)
    have hs : σ j ≤ σ (j-1) := not_lt.1 (fun hh => hk j j0 jn hh rfl)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
    simp only [Nat.add_sub_cancel] at hs
    have l1 := P.inc i (by omega)
    have l2 := P.inc (i+1) jn
    refine ⟨min (c (i+1) - c i) (c (i+1+1) - c (i+1)), lt_min (by linarith) (by linarith), ?_⟩
    have key : ∀ t, 0 ≤ t → t < min (c (i+1) - c i) (c (i+1+1) - c (i+1)) →
        u (c (i+1) + t) + u (c (i+1) - t) ≤ 2 * u (c (i+1)) := by
      intro t t0 ht
      obtain ⟨t1, t2⟩ := lt_min_iff.1 ht
      have e1 := P.aff (i+1) jn (c (i+1) + t) ⟨by linarith, by linarith⟩
      have e2 := P.aff i (by omega) (c (i+1) - t) ⟨by linarith, by linarith⟩
      have e3 := P.aff i (by omega) (c (i+1)) ⟨l1.le, le_rfl⟩
      have := mul_le_mul_of_nonneg_right hs t0
      rw [e1, e2, e3]
      nlinarith
    intro t ht
    rcases le_total 0 t with s | s
    · exact key t s (by rwa [abs_of_nonneg s] at ht)
    · have := key (-t) (by linarith) (by rwa [abs_of_nonpos s] at ht)
      rw [← sub_eq_add_neg, sub_neg_eq_add] at this
      linarith
  · obtain ⟨_, δ, hδ, s, g⟩ := P.affine_nonknot ⟨hm.1.le, hm.2.le⟩ h
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [g t ht, sub_eq_add_neg m t, g (-t) (by rwa [abs_neg])]
    linarith

end PLdata

/-- Moving one block of equal coordinates. -/
lemma one_block {n : ℕ} {a b : ℝ} (p ω x : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hω : ∀ i, 0 ≤ ω i)
    (u : ℝ → ℝ) (hx : x ∈ MonoBox n a b) (v : ℝ) (m1 : ∃ i, x i = v) (i1 : v ∈ Set.Ioo a b)
    (c1 : MidCvx u v) (δ' : ℝ) (hδ' : 0 < δ') (h1 : ∑ i, p i = 1) :
    ∃ d : Fin n → ℝ, x + d ∈ MonoBox n a b ∧ x - d ∈ MonoBox n a b ∧ d ≠ 0 ∧
      (∃ t, |t| < δ' ∧ ∑ i, p i * (x + d) i = ∑ i, p i * x i + t ∧
        ∑ i, p i * (x - d) i = ∑ i, p i * x i - t) ∧
      2 * ∑ i, ω i * u (x i) ≤ ∑ i, ω i * u ((x + d) i) + ∑ i, ω i * u ((x - d) i) := by
  obtain ⟨δ, hδ, hbox⟩ := blocks_move hx {v} (fun z hz => by
    rw [Finset.mem_singleton.1 hz]; exact i1)
  obtain ⟨δ1, hδ1, g1⟩ := c1
  set ε := min δ (min δ1 δ') / 2 with hε
  have h0 : 0 < min δ (min δ1 δ') := lt_min hδ (lt_min hδ1 hδ')
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := by have := min_le_left δ (min δ1 δ'); linarith [hε]
  have hε1 : ε < δ1 := by
    have := le_trans (min_le_right δ (min δ1 δ')) (min_le_left _ _); linarith [hε]
  have hε' : ε < δ' := by
    have := le_trans (min_le_right δ (min δ1 δ')) (min_le_right _ _); linarith [hε]
  have μ0 := bm_pos hp m1
  have μ1 := bm_le_one (x := x) hp h1 v
  set τ : ℝ → ℝ := fun y => if y = v then ε else 0 with hτ
  have τ0 : ∀ y, y ∉ ({v} : Finset ℝ) → τ y = 0 := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    simp only [hτ, if_neg hy]
  have τs : ∀ y, |τ y| < δ := by
    intro y
    simp only [hτ]
    split_ifs
    · rwa [abs_of_pos hε0]
    · simpa using hδ
  have P := hbox τ τ0 τs
  have M := hbox (fun y => -τ y) (fun y hy => by rw [τ0 y hy, neg_zero])
    (fun y => by rw [abs_neg]; exact τs y)
  have hsum : ∑ i, p i * τ (x i) = ε * bm p x v := by
    unfold bm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hτ]
    split_ifs <;> ring
  have eP : x + (fun i => τ (x i)) = fun i => x i + τ (x i) := rfl
  have eM : x - (fun i => τ (x i)) = fun i => x i + -τ (x i) := by
    funext i; simp [sub_eq_add_neg]
  refine ⟨fun i => τ (x i), eP ▸ P, eM ▸ M, ?_, ⟨ε * bm p x v, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := m1
    have := congrFun h i
    simp only [hτ, if_pos hi, Pi.zero_apply] at this
    linarith
  · rw [abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hε0.le μ1) hε'
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hsum]
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum]
  · simp only [Pi.add_apply, Pi.sub_apply]
    refine second_diff_nonneg ω x (fun i => τ (x i)) hω u (fun i => ?_)
    simp only [hτ]
    split_ifs with e1
    · rw [e1]; exact g1 ε (by rwa [abs_of_pos hε0])
    · rw [add_zero, sub_zero]; linarith

/-- **rdu:wPL**: weak risk aversion for a piecewise-linear utility. -/
theorem wPL (u H : ℝ → ℝ) (n : ℕ) (c σ : ℕ → ℝ) (P : PLdata u n c σ) (hw : IsWeighting H) :
    WRA (c 0) (c n) u H ↔
      (∀ X : Lottery, (∀ v ∈ X.supp, v ∈ P.knots) → gap u H X ≤ 0) ∧
      (∀ j, 0 < j → j < n → σ (j-1) < σ j → ∀ z ∈ Set.Icc (c 0) (c n), ∀ X : Lottery,
        (∀ v ∈ X.supp, v ∈ insert z P.knots) → X.mean = c j → V u H X ≤ u (c j)) := by
  have knot_mem : ∀ v ∈ P.knots, v ∈ Set.Icc (c 0) (c n) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    have := Finset.mem_range.1 hj
    exact ⟨P.mono_c 0 j (Nat.zero_le _) (by omega), P.mono_c j n (by omega) le_rfl⟩
  constructor
  · intro h
    refine ⟨fun X hX => h X (fun v hv => knot_mem v (hX v hv)), fun j _ _ _ z hz X hX hm => ?_⟩
    have := h X (fun v hv => by
      rcases Finset.mem_insert.1 (hX v hv) with e | e
      · exact e ▸ hz
      · exact knot_mem v e)
    unfold gap at this
    rw [hm] at this
    linarith
  · rintro ⟨hi, hii⟩ X hX
    obtain ⟨N, x0, p, hp, h1, hm, hmem, hmean, hV⟩ := exists_vecF X
    set a := c 0 with ha
    set b := c n with hb
    have hx0 : x0 ∈ MonoBox N a b := ⟨hm, fun i => hX _ (hmem i)⟩
    have hucont : ContinuousOn u (Set.Icc a b) := P.cont n le_rfl
    have hmean_mem : ∀ y ∈ MonoBox N a b, ∑ i, p i * y i ∈ Set.Icc a b := by
      intro y hy
      constructor
      · calc a = ∑ i, p i * a := by rw [← Finset.sum_mul, h1, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hy.2 i).1 (hp i).le)
      · calc ∑ i, p i * y i ≤ ∑ i, p i * b :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hy.2 i).2 (hp i).le)
        _ = b := by rw [← Finset.sum_mul, h1, one_mul]
    set ω := rw_ p H with hω'
    have hω : ∀ i, 0 ≤ ω i := rw_nonneg (fun i => (hp i).le) h1 hw
    set G : (Fin N → ℝ) → ℝ := fun y => ∑ i, ω i * u (y i) - u (∑ i, p i * y i) with hG
    have hGc : ContinuousOn G (MonoBox N a b) :=
      (continuousOn_sum_u ω hucont).sub
        (hucont.comp (by fun_prop : Continuous fun y : Fin N → ℝ => ∑ i, p i * y i).continuousOn
          hmean_mem)
    obtain ⟨x, hx, hmax, hext⟩ :=
      exists_extremal_max _ (isCompact_monoBox N a b) ⟨x0, hx0⟩ G hGc
    obtain ⟨Y, hY, _, hYm, hYV⟩ := lot_of x p hp h1 hx.1
    have hg : gap u H X ≤ gap u H Y := by
      have := hmax x0 hx0
      unfold gap
      rw [hYm, hYV, hmean, hV]
      exact this
    refine le_trans hg ?_
    have two : ∀ v1 v2, v1 ≠ v2 → (∃ i, x i = v1) → (∃ i, x i = v2) → v1 ∉ P.knots →
        v2 ∉ P.knots → False := by
      intro v1 v2 ne m1 m2 k1 k2
      have mem : ∀ v, (∃ i, x i = v) → v ∈ Set.Icc a b := by
        rintro v ⟨i, rfl⟩; exact hx.2 i
      obtain ⟨d, A, B, hd, eA, eB, hs⟩ := two_blocks p ω x hp h1 hω u hx v1 v2 ne m1 m2
        (P.affine_nonknot (mem v1 m1) k1).1 (P.affine_nonknot (mem v2 m2) k2).1
        (P.midCvx_nonknot (mem v1 m1) k1) (P.midCvx_nonknot (mem v2 m2) k2)
      refine hd (hext d A B ?_)
      simp only [hG]
      rw [eA, eB]
      linarith
    by_cases hfree : ∃ i, x i ∉ P.knots
    swap
    · refine hi Y (fun v hv => ?_)
      obtain ⟨i, rfl⟩ := hY v hv
      by_contra hc
      exact hfree ⟨i, hc⟩
    obtain ⟨i0, hi0⟩ := hfree
    set z := x i0 with hz
    have hzI : z ∈ Set.Icc a b := hx.2 i0
    have hvals : ∀ v ∈ Y.supp, v ∈ insert z P.knots := by
      intro v hv
      obtain ⟨i, rfl⟩ := hY v hv
      rw [Finset.mem_insert]
      by_cases hk : x i ∈ P.knots
      · exact Or.inr hk
      · refine Or.inl (by_contra (fun ne => ?_))
        exact two (x i) z ne ⟨i, rfl⟩ ⟨i0, rfl⟩ hk hi0
    have hzo := (P.affine_nonknot hzI hi0).1
    set m := ∑ i, p i * x i with hm'
    have hmo : m ∈ Set.Ioo a b := by
      constructor
      · have : ∑ i, p i * a < ∑ i, p i * x i :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).1 (hp i).le)
            ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left hzo.1 (hp i0)⟩
        rwa [← Finset.sum_mul, h1, one_mul] at this
      · have : ∑ i, p i * x i < ∑ i, p i * b :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).2 (hp i).le)
            ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left hzo.2 (hp i0)⟩
        rwa [← Finset.sum_mul, h1, one_mul] at this
    by_cases hkink : ∃ j, 0 < j ∧ j < n ∧ σ (j-1) < σ j ∧ m = c j
    · obtain ⟨j, j0, jn, js, ej⟩ := hkink
      have := hii j j0 jn js z hzI Y hvals (by rw [hYm]; exact ej)
      unfold gap
      rw [hYm, ej]
      linarith
    · exfalso
      obtain ⟨δ', hδ', gm⟩ := P.midCcv hmo (fun j j0 jn js e => hkink ⟨j, j0, jn, js, e⟩)
      obtain ⟨d, A, B, hd, ⟨t, ht, eA, eB⟩, hs⟩ := one_block p ω x hp hω u hx z ⟨i0, rfl⟩ hzo
        (P.midCvx_nonknot hzI hi0) δ' hδ' h1
      refine hd (hext d A B ?_)
      have := gm t ht
      simp only [hG]
      rw [eA, eB]
      linarith

/-- **rdu:wPL**, last sentence: it is enough to check values in the knots plus one free point
(at most `n+2` values). -/
theorem wPL_free (u H : ℝ → ℝ) (n : ℕ) (c σ : ℕ → ℝ) (P : PLdata u n c σ) (hw : IsWeighting H) :
    (WRA (c 0) (c n) u H ↔ ∀ z ∈ Set.Icc (c 0) (c n), ∀ X : Lottery,
      (∀ v ∈ X.supp, v ∈ insert z P.knots) → gap u H X ≤ 0) ∧
    (WRA (c 0) (c n) u H ↔ kWRA (n+2) (c 0) (c n) u H) := by
  have knot_mem : ∀ v ∈ P.knots, v ∈ Set.Icc (c 0) (c n) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    have := Finset.mem_range.1 hj
    exact ⟨P.mono_c 0 j (Nat.zero_le _) (by omega), P.mono_c j n (by omega) le_rfl⟩
  have hc0 : c 0 ∈ Set.Icc (c 0) (c n) := knot_mem _ (P.mem_knots (Nat.zero_le _))
  have in_I : ∀ z ∈ Set.Icc (c 0) (c n), ∀ X : Lottery,
      (∀ v ∈ X.supp, v ∈ insert z P.knots) → X.InI (c 0) (c n) := by
    intro z hz X hX v hv
    rcases Finset.mem_insert.1 (hX v hv) with e | e
    · exact e ▸ hz
    · exact knot_mem v e
  have main : (∀ z ∈ Set.Icc (c 0) (c n), ∀ X : Lottery,
      (∀ v ∈ X.supp, v ∈ insert z P.knots) → gap u H X ≤ 0) → WRA (c 0) (c n) u H := by
    intro h
    refine (wPL u H n c σ P hw).2 ⟨fun X hX => h _ hc0 X
      (fun v hv => Finset.mem_insert_of_mem (hX v hv)), fun j _ _ _ z hz X hX hm => ?_⟩
    have := h z hz X hX
    unfold gap at this
    rw [hm] at this
    linarith
  refine ⟨⟨fun h z hz X hX => h X (in_I z hz X hX), main⟩, fun h X hX _ => h X hX, fun h => ?_⟩
  refine main (fun z hz X hX => h X (in_I z hz X hX) ?_)
  refine le_trans (Finset.card_le_card (show X.supp ⊆ insert z P.knots from hX)) ?_
  exact le_trans (Finset.card_insert_le _ _) (by have := P.card_knots; omega)

end LPB1
