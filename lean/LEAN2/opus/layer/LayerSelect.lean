/-
eq:layer:main, file LayerSelect (opus/layer): optimal splits of g = h□h, Lemma eqP:layer:sel, and the
strictly S-shaped approximation used in the proof of (ii).

* `optL h s`  : the larger parts ℓ ∈ [s/2, s] of the optimal splits (s-ℓ, ℓ) of s.
* `lsel h s`  : ℓ*(s) = the largest of them (sSup; attained, `lsel_mem`); u*(s) = s - ℓ*(s).
  Lemma eqP:layer:facts (a) "the infimum is attained" is `opt_nonempty` (h continuous on [0,1]).
* `sel_a`, `sel_b`, `sel_c`, `sel_d` : Lemma eqP:layer:sel (a)-(d) ((d) for strictly S-shaped h).
* `unimodal_sel` : the consequence stated after the lemma: along levels p_0 ≥ p_1 ≥ ... ≥ p_K = 0,
  ℓ*(p_m) is nonincreasing and u*(p_m) nondecreasing up to some M and nonincreasing after
  (the hypotheses of Lemma eqP:layer:real).
* `qpert`, `hpert` : h_η = h + η q with q(x) = x - ((x-t0)^3 + t0^3)/3: strictly convex on [0,t0],
  strictly concave on [t0,1], nondecreasing, q(0) = 0, 0 ≤ q ≤ 1 on [0,1].  This replaces the
  document's k (x^2/t0 then a concave quadratic) and h_ε = (1-ε)h + εk: the same role (a strictly
  S-shaped distortion within ε of h with the same t0), with one formula for every t0 ∈ [0,1].
-/
import LayerShape
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.ContinuousOn
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open Set

namespace LayerOpus

variable {h : ℝ → ℝ}

/-! ## Optimal splits -/

/-- larger parts of the optimal splits of `s` -/
def optL (h : ℝ → ℝ) (s : ℝ) : Set ℝ := {l | l ∈ Icc (s / 2) s ∧ h (s - l) + h l = boxn 2 h s}

/-- `ℓ*(s)`: the largest larger part over all optimal splits of `s` -/
noncomputable def lsel (h : ℝ → ℝ) (s : ℝ) : ℝ := sSup (optL h s)

lemma optL_bdd (s : ℝ) : BddAbove (optL h s) := ⟨s, fun l hl => hl.1.2⟩

section opt
variable (hc : ContinuousOn h (Icc 0 1)) (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x)
include hc hnn

/-- every split costs at least `g(s)` -/
lemma split_ge {s x : ℝ} (hs : s ≤ 1) (hx0 : 0 ≤ x) (hxs : x ≤ s) :
    boxn 2 h s ≤ h x + h (s - x) := by
  have := box2_le hnn (⟨hx0, by linarith⟩ : x ∈ Icc (0:ℝ) 1)
    (⟨by linarith, by linarith⟩ : s - x ∈ Icc (0:ℝ) 1)
  rwa [show x + (s - x) = s by ring] at this

lemma opt_nonempty {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : (optL h s).Nonempty := by
  have hcont : ContinuousOn (fun x => h x + h (s - x)) (Icc 0 s) := by
    refine (hc.mono (Icc_subset_Icc le_rfl hs.2)).add (hc.comp (continuousOn_const.sub continuousOn_id)
      (fun x hx => ⟨by simp; linarith [hx.2], by simp; linarith [hx.1, hs.2]⟩))
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hs.1) hcont
  have hg : boxn 2 h s = h x + h (s - x) := by
    refine le_antisymm (split_ge hc hnn hs.2 hx.1 hx.2) (le_box2 hs (fun y z hy hz hyz => ?_))
    have hz' : z = s - y := by linarith
    have := hmin (show y ∈ Icc 0 s from ⟨hy.1, by linarith [hz.1]⟩)
    simp only [mem_setOf_eq] at this
    rw [hz']; exact this
  rcases le_total x (s - x) with h1 | h1
  · refine ⟨s - x, ⟨⟨by linarith, by linarith [hx.1]⟩, ?_⟩⟩
    rw [hg, show s - (s - x) = x by ring]
  · refine ⟨x, ⟨⟨by linarith, hx.2⟩, ?_⟩⟩
    rw [hg]; ring

lemma optL_closed {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : IsClosed (optL h s) := by
  have hcont : ContinuousOn (fun l => h (s - l) + h l) (Icc (s / 2) s) := by
    refine (hc.comp (continuousOn_const.sub continuousOn_id)
      (fun l hl => ⟨by simp; linarith [hl.2], by simp; linarith [hl.1, hs.1, hs.2]⟩)).add
      (hc.mono (fun l hl => ⟨by linarith [hl.1, hs.1], by linarith [hl.2, hs.2]⟩))
  have e : optL h s = Icc (s / 2) s ∩ (fun l => h (s - l) + h l) ⁻¹' {boxn 2 h s} := by
    ext l; simp [optL]
  rw [e]
  exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton

lemma lsel_mem {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : lsel h s ∈ optL h s :=
  (optL_closed hc hnn hs).csSup_mem (opt_nonempty hc hnn hs) (optL_bdd s)

lemma lsel_ge {s l : ℝ} (hl : l ∈ optL h s) : l ≤ lsel h s := le_csSup (optL_bdd s) hl

/-- an optimal split `(x, s-x)` has larger part at most `ℓ*(s)` -/
lemma opt_le_lsel {s x : ℝ} (hx0 : 0 ≤ x) (hxs : x ≤ s) (hopt : h x + h (s - x) = boxn 2 h s) :
    max x (s - x) ≤ lsel h s := by
  apply lsel_ge hc hnn
  rcases le_total x (s - x) with h1 | h1
  · rw [max_eq_right h1]
    exact ⟨⟨by linarith, by linarith⟩, by rw [show s - (s - x) = x by ring]; exact hopt⟩
  · rw [max_eq_left h1]
    exact ⟨⟨by linarith, hxs⟩, by rw [← hopt]; ring⟩

/-- the selected split: `0 ≤ u* ≤ ℓ* ≤ s` and it is optimal -/
lemma lsel_props {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    s / 2 ≤ lsel h s ∧ lsel h s ≤ s ∧ h (s - lsel h s) + h (lsel h s) = boxn 2 h s :=
  ⟨(lsel_mem hc hnn hs).1.1, (lsel_mem hc hnn hs).1.2, (lsel_mem hc hnn hs).2⟩

lemma lsel_zero : lsel h 0 = 0 := by
  have := lsel_props hc hnn (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1)
  linarith [this.1, this.2.1]

end opt

/-! ## Lemma eqP:layer:sel -/

section sel
variable {t0 : ℝ} (hc : ContinuousOn h (Icc 0 1)) (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x)
  (ht0 : t0 ∈ Icc (0:ℝ) 1)
include hc hnn ht0

/-- (a) `u*(s) ≤ t0` -/
lemma sel_a (hcc : ConcaveOn ℝ (Icc t0 1) h) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    s - lsel h s ≤ t0 := by
  obtain ⟨h1, h2, h3⟩ := lsel_props hc hnn hs
  set l := lsel h s
  by_contra hu
  push Not at hu
  set c := s - l - t0 with hcdef
  have hc0 : 0 < c := by linarith
  -- spreading inside the concave part
  have key := concave_incr hcc (x := t0) (y := l) (c := c) ⟨le_rfl, ht0.2⟩
    ⟨by linarith, by linarith [hs.2, ht0.1]⟩ (by linarith) hc0.le
  have e1 : t0 + c = s - l := by ring
  rw [e1] at key
  have hge := split_ge hc hnn hs.2 ht0.1 (show t0 ≤ s by linarith)
  have hopt : h t0 + h (s - t0) = boxn 2 h s := by
    have : s - t0 = l + c := by ring
    rw [this] at hge ⊢; linarith
  have := opt_le_lsel hc hnn ht0.1 (by linarith) hopt
  have : s - t0 ≤ l := (le_max_right _ _).trans this
  linarith

/-- (b) `ℓ*` is nondecreasing -/
lemma sel_b (hcv : ConvexOn ℝ (Icc 0 t0) h) (hcc : ConcaveOn ℝ (Icc t0 1) h) {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hs' : s' ∈ Icc (0:ℝ) 1) (hss : s ≤ s') :
    lsel h s ≤ lsel h s' := by
  obtain ⟨a1, a2, a3⟩ := lsel_props hc hnn hs
  obtain ⟨b1, b2, b3⟩ := lsel_props hc hnn hs'
  have hu' := sel_a hc hnn ht0 hcc hs'
  set l := lsel h s
  set l' := lsel h s'
  by_contra hlt
  push Not at hlt
  set δ := l - l' with hδdef
  have hδ : 0 < δ := by linarith
  -- u = s - l, u' = s' - l'; convexity on [0,t0] at u ≤ u'-δ
  have key := convex_incr hcv (x := s - l) (y := s' - l' - δ) (c := δ)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) hδ.le
  have e1 : s - l + δ = s - l' := by ring
  have e2 : s' - l' - δ + δ = s' - l' := by ring
  have e3 : s' - l' - δ = s' - l := by ring
  rw [e1, e2, e3] at key
  have g1 := split_ge hc hnn hs.2 (show 0 ≤ s - l' by linarith) (by linarith)
  have g2 := split_ge hc hnn hs'.2 (show 0 ≤ s' - l by linarith) (by linarith)
  rw [show s - (s - l') = l' by ring] at g1
  rw [show s' - (s' - l) = l by ring] at g2
  have hopt : h (s' - l) + h (s' - (s' - l)) = boxn 2 h s' := by
    rw [show s' - (s' - l) = l by ring]; linarith
  have := opt_le_lsel hc hnn (show 0 ≤ s' - l by linarith) (by linarith) hopt
  have : l ≤ l' := le_trans (by rw [show s' - (s' - l) = l by ring]; exact le_max_right _ _) this
  linarith

/-- (c) if `s < s'` and `u*(s) > u*(s')` then `ℓ*(s') > t0` -/
lemma sel_c (hcv : ConvexOn ℝ (Icc 0 t0) h) {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hs' : s' ∈ Icc (0:ℝ) 1) (hss : s < s')
    (hu : s' - lsel h s' < s - lsel h s) : t0 < lsel h s' := by
  obtain ⟨a1, a2, a3⟩ := lsel_props hc hnn hs
  obtain ⟨b1, b2, b3⟩ := lsel_props hc hnn hs'
  set l := lsel h s
  set l' := lsel h s'
  by_contra hle
  push Not at hle
  set c := (s - l) - (s' - l') with hcdef
  have hc0 : 0 < c := by linarith
  have key := convex_incr hcv (x := l) (y := l' - c) (c := c)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) hc0.le
  have e1 : l + c = s - (s' - l') := by ring
  have e2 : l' - c + c = l' := by ring
  have e3 : l' - c = s' - (s - l) := by ring
  rw [e1, e2, e3] at key
  have g1 := split_ge hc hnn hs.2 (show 0 ≤ s' - l' by linarith) (by linarith)
  have g2 := split_ge hc hnn hs'.2 (show 0 ≤ s - l by linarith) (by linarith)
  have hopt : h (s' - l') + h (s - (s' - l')) = boxn 2 h s := by linarith
  have := opt_le_lsel hc hnn (show 0 ≤ s' - l' by linarith) (by linarith) hopt
  have : s - (s' - l') ≤ l := (le_max_right _ _).trans this
  linarith

/-- (d) strictly S-shaped: if `s < s'` and `ℓ*(s) > t0` then `u*(s) ≥ u*(s')` -/
lemma sel_d (hscv : StrictConvexOn ℝ (Icc 0 t0) h) (hscc : StrictConcaveOn ℝ (Icc t0 1) h)
    {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hs' : s' ∈ Icc (0:ℝ) 1) (hss : s < s')
    (hl : t0 < lsel h s) : s' - lsel h s' ≤ s - lsel h s := by
  obtain ⟨a1, a2, a3⟩ := lsel_props hc hnn hs
  obtain ⟨b1, b2, b3⟩ := lsel_props hc hnn hs'
  have hu' := sel_a hc hnn ht0 hscc.concaveOn hs'
  set l := lsel h s
  set l' := lsel h s'
  set u := s - l with hudef
  set u' := s' - l' with hu'def
  by_contra hlt
  push Not at hlt
  set c := u' - u with hcdef
  have hc0 : 0 < c := by linarith
  -- I(x) = h(x+c) - h(x); points u < s - u' < l'
  have hq := qc_incr_strict ht0 hscv hscc (m := c) (l := u) (w := s - u') (r := l') hc0
    (by linarith) (by linarith) (by linarith) (by linarith [hs'.2])
  -- optimality of (u,l) for s against the split (u', s-u')
  have g1 := split_ge hc hnn hs.2 (show 0 ≤ u' by linarith) (show u' ≤ s by linarith)
  -- the split (u, s'-u) of s' is not optimal (its larger part exceeds ℓ*(s'))
  have g2 := split_ge hc hnn hs'.2 (show 0 ≤ u by linarith) (show u ≤ s' by linarith)
  have hnot : h u + h (s' - u) ≠ boxn 2 h s' := by
    intro heq
    have := opt_le_lsel hc hnn (show 0 ≤ u by linarith) (by linarith) heq
    have : s' - u ≤ l' := (le_max_right _ _).trans this
    linarith
  have g2' : boxn 2 h s' < h u + h (s' - u) := lt_of_le_of_ne g2 (Ne.symm hnot)
  have e1 : u + c = u' := by ring
  have e2 : s - u' + c = l := by ring
  have e3 : l' + c = s' - u := by ring
  rw [e1, e2, e3] at hq
  -- I(r) > I(l), so min = I(l), and I(w) ≤ I(l)
  have hIr : h u' - h u < h (s' - u) - h l' := by linarith
  rw [min_eq_left hIr.le] at hq
  linarith

end sel

/-! ## Unimodality along a decreasing sequence of levels -/

lemma unimodal_of {K : ℕ} (A : ℕ → Prop) (u : ℕ → ℝ) (hAK : ¬ A K)
    (hdown : ∀ m < K, A (m + 1) → A m)
    (hup : ∀ m < K, A (m + 1) → u m ≤ u (m + 1))
    (hdn : ∀ m < K, ¬ A m → u (m + 1) ≤ u m) :
    ∃ M ≤ K, (∀ m < M, u m ≤ u (m + 1)) ∧ (∀ m, M ≤ m → m < K → u (m + 1) ≤ u m) := by
  classical
  have hex : ∃ m, ¬ A m := ⟨K, hAK⟩
  set M0 := Nat.find hex with hM0
  have hM0K : M0 ≤ K := Nat.find_min' hex hAK
  have hlt : ∀ m < M0, A m := fun m hm => by
    have := Nat.find_min hex hm; push Not at this; exact this
  have hnot : ∀ m, M0 ≤ m → m ≤ K → ¬ A m := by
    intro m hm hmK hAm
    -- downward closure from m to M0
    have : ∀ d, d ≤ m - M0 → A (m - d) := by
      intro d
      induction d with
      | zero => intro _; simpa using hAm
      | succ d ih =>
        intro hd
        have := ih (by omega)
        exact hdown (m - (d + 1)) (by omega) (by rwa [show m - (d + 1) + 1 = m - d by omega])
    have := this (m - M0) le_rfl
    rw [show m - (m - M0) = M0 by omega] at this
    exact Nat.find_spec hex this
  rcases Nat.eq_zero_or_pos M0 with h0 | hpos
  · refine ⟨0, Nat.zero_le K, fun m hm => absurd hm (Nat.not_lt_zero m), fun m _ hmK => ?_⟩
    exact hdn m hmK (hnot m (by omega) hmK.le)
  · obtain ⟨M1, hM1⟩ : ∃ M1, M0 = M1 + 1 := ⟨M0 - 1, by omega⟩
    rcases le_total (u M1) (u (M1 + 1)) with hb | hb
    · refine ⟨M0, hM0K, fun m hm => ?_, fun m hm hmK => hdn m hmK (hnot m hm hmK.le)⟩
      rcases (show m < M1 ∨ m = M1 by omega) with h1 | h1
      · exact hup m (by omega) (hlt (m + 1) (by omega))
      · subst h1; exact hb
    · refine ⟨M1, by omega, fun m hm => hup m (by omega) (hlt (m + 1) (by omega)), fun m hm hmK => ?_⟩
      rcases (show m = M1 ∨ M0 ≤ m by omega) with h1 | h1
      · subst h1; exact hb
      · exact hdn m hmK (hnot m h1 hmK.le)

/-- the selection along levels `p_0 ≥ ... ≥ p_K = 0` satisfies the hypotheses of eqP:layer:real -/
theorem unimodal_sel {t0 : ℝ} (hc : ContinuousOn h (Icc 0 1))
    (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) (ht0 : t0 ∈ Icc (0:ℝ) 1)
    (hscv : StrictConvexOn ℝ (Icc 0 t0) h) (hscc : StrictConcaveOn ℝ (Icc t0 1) h)
    {K : ℕ} (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Icc (0:ℝ) 1) (hpa : ∀ m < K, p (m + 1) ≤ p m)
    (hpK : p K = 0) :
    (∀ m < K, lsel h (p (m + 1)) ≤ lsel h (p m)) ∧
      ∃ M ≤ K, (∀ m < M, p m - lsel h (p m) ≤ p (m + 1) - lsel h (p (m + 1))) ∧
        (∀ m, M ≤ m → m < K → p (m + 1) - lsel h (p (m + 1)) ≤ p m - lsel h (p m)) := by
  have hcv := hscv.convexOn
  have hcc := hscc.concaveOn
  have hla : ∀ m < K, lsel h (p (m + 1)) ≤ lsel h (p m) := fun m hm =>
    sel_b hc hnn ht0 hcv hcc (hp _) (hp _) (hpa m hm)
  refine ⟨hla, unimodal_of (fun m => t0 < lsel h (p m)) (fun m => p m - lsel h (p m)) ?_ ?_ ?_ ?_⟩
  · simp only [hpK, lsel_zero hc hnn, not_lt]; exact ht0.1
  · intro m hm hA; exact lt_of_lt_of_le hA (hla m hm)
  · intro m hm hA
    rcases (hpa m hm).eq_or_lt with e | hlt
    · simp only [e, le_refl]
    · exact sel_d hc hnn ht0 hscv hscc (hp _) (hp _) hlt hA
  · intro m hm hA
    by_contra hcon
    push Not at hcon
    rcases (hpa m hm).eq_or_lt with e | hlt
    · rw [e] at hcon; exact lt_irrefl _ hcon
    · exact hA (sel_c hc hnn ht0 hcv (hp _) (hp _) hlt hcon)

/-! ## The strictly S-shaped perturbation -/

/-- `q(x) = x - ((x - t0)^3 + t0^3)/3` -/
noncomputable def qpert (t0 x : ℝ) : ℝ := x - ((x - t0) ^ 3 + t0 ^ 3) / 3

/-- `h_η = h + η q` -/
noncomputable def hpert (h : ℝ → ℝ) (t0 η : ℝ) (x : ℝ) : ℝ := h x + η * qpert t0 x

lemma cube_strict {a b X Y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hXY : X ≠ Y) : (a * X + b * Y) ^ 3 < a * X ^ 3 + b * Y ^ 3 := by
  have key : a * X ^ 3 + b * Y ^ 3 - (a * X + b * Y) ^ 3 =
      a * b * (X - Y) ^ 2 * ((1 + a) * X + (1 + b) * Y) := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  have h1 : 0 < (X - Y) ^ 2 := by
    have : X - Y ≠ 0 := sub_ne_zero.2 hXY
    positivity
  have h2 : 0 < (1 + a) * X + (1 + b) * Y := by
    rcases hX.eq_or_lt with e | e
    · subst e
      have : 0 < Y := lt_of_le_of_ne hY hXY
      nlinarith
    · nlinarith
  have : 0 < a * b * (X - Y) ^ 2 * ((1 + a) * X + (1 + b) * Y) := by positivity
  linarith

section pert
variable {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) 1)
include ht0

lemma qpert_zero : qpert t0 0 = 0 := by unfold qpert; ring

lemma qpert_mono : MonotoneOn (qpert t0) (Icc 0 1) := by
  intro x hx y hy hxy
  unfold qpert
  have key : (y - t0) ^ 3 - (x - t0) ^ 3 =
      (y - x) * ((x - t0) ^ 2 + (x - t0) * (y - t0) + (y - t0) ^ 2) := by ring
  have hQ : (x - t0) ^ 2 + (x - t0) * (y - t0) + (y - t0) ^ 2 ≤ 3 := by
    have ha1 : (x - t0) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2, ht0.1, ht0.2]
    have hb1 : (y - t0) ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2, ht0.1, ht0.2]
    nlinarith [sq_nonneg ((x - t0) - (y - t0))]
  have : 0 ≤ (y - x) * (3 - ((x - t0) ^ 2 + (x - t0) * (y - t0) + (y - t0) ^ 2)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma qpert_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ qpert t0 x := by
  have := qpert_mono ht0 ⟨le_rfl, zero_le_one⟩ hx hx.1
  rwa [qpert_zero ht0] at this

lemma qpert_le_one {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : qpert t0 x ≤ 1 := by
  unfold qpert
  have e : (x - t0) ^ 3 + t0 ^ 3 = x * ((x - t0) ^ 2 - (x - t0) * t0 + t0 ^ 2) := by ring
  have : 0 ≤ (x - t0) ^ 2 - (x - t0) * t0 + t0 ^ 2 := by
    nlinarith [sq_nonneg ((x - t0) - t0), sq_nonneg (x - t0), sq_nonneg t0]
  have : 0 ≤ (x - t0) ^ 3 + t0 ^ 3 := by rw [e]; exact mul_nonneg hx.1 this
  linarith [hx.2]

lemma qpert_strictConvex {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ (Icc 0 t0) (fun x => η * qpert t0 x) := by
  refine ⟨convex_Icc 0 t0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold qpert
  have hc := cube_strict ha hb hab (X := t0 - x) (Y := t0 - y) (by linarith [hx.2])
    (by linarith [hy.2]) (by intro e; exact hxy (by linarith))
  have e1 : a * x + b * y - t0 = -(a * (t0 - x) + b * (t0 - y)) := by
    have : b = 1 - a := by linarith
    subst this; ring
  have e2 : (a * x + b * y - t0) ^ 3 = -(a * (t0 - x) + b * (t0 - y)) ^ 3 := by rw [e1]; ring
  have e3 : (x - t0) ^ 3 = -(t0 - x) ^ 3 := by ring
  have e4 : (y - t0) ^ 3 = -(t0 - y) ^ 3 := by ring
  rw [e2, e3, e4]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

lemma qpert_strictConcave {η : ℝ} (hη : 0 < η) :
    StrictConcaveOn ℝ (Icc t0 1) (fun x => η * qpert t0 x) := by
  refine ⟨convex_Icc t0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold qpert
  have hc := cube_strict ha hb hab (X := x - t0) (Y := y - t0) (by linarith [hx.1])
    (by linarith [hy.1]) (by intro e; exact hxy (by linarith))
  have e1 : a * x + b * y - t0 = a * (x - t0) + b * (y - t0) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e1]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

variable {η : ℝ} (hη : 0 < η)
include hη

lemma hpert_zero (h0 : h 0 = 0) : hpert h t0 η 0 = 0 := by
  simp [hpert, h0, qpert_zero ht0]

lemma hpert_mono (hm : MonotoneOn h (Icc 0 1)) : MonotoneOn (hpert h t0 η) (Icc 0 1) := by
  intro x hx y hy hxy
  unfold hpert
  have := hm hx hy hxy
  have := qpert_mono ht0 hx hy hxy
  nlinarith

lemma hpert_ge {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : h x ≤ hpert h t0 η x := by
  unfold hpert
  have := qpert_nonneg ht0 hx
  nlinarith

lemma hpert_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : hpert h t0 η x ≤ h x + η := by
  unfold hpert
  have := qpert_le_one ht0 hx
  nlinarith

lemma hpert_cont (hc : ContinuousOn h (Icc 0 1)) : ContinuousOn (hpert h t0 η) (Icc 0 1) := by
  unfold hpert qpert
  exact hc.add (continuousOn_const.mul (by fun_prop))

lemma hpert_strictConvex (hcv : ConvexOn ℝ (Icc 0 t0) h) :
    StrictConvexOn ℝ (Icc 0 t0) (hpert h t0 η) :=
  hcv.add_strictConvexOn (qpert_strictConvex ht0 hη)

lemma hpert_strictConcave (hcc : ConcaveOn ℝ (Icc t0 1) h) :
    StrictConcaveOn ℝ (Icc t0 1) (hpert h t0 η) :=
  hcc.add_strictConcaveOn (qpert_strictConcave ht0 hη)

/-- `□^2 h_η ≤ □^2 h + 2η` on `[0,1]` -/
lemma box_hpert_le (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    boxn 2 (hpert h t0 η) s ≤ boxn 2 h s + 2 * η := by
  have hnn' : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ hpert h t0 η x := fun x hx =>
    (hnn x hx).trans (hpert_ge ht0 hη hx)
  have : boxn 2 (hpert h t0 η) s - 2 * η ≤ boxn 2 h s := by
    refine le_box2 hs (fun x y hx hy hxy => ?_)
    have := box2_le hnn' hx hy
    rw [hxy] at this
    linarith [hpert_le ht0 hη (h := h) hx, hpert_le ht0 hη (h := h) hy]
  linarith

end pert

end LayerOpus
