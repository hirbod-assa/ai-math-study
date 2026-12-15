/-
rdu:p9, part 2: the cited fact, proved.  Every Choquet expected utility preference with affine utility and a
double-cautious capacity is AC-convex (`ceu_ACconvex`), via concavity of the Choquet integral on anticomonotonic
pairs (`choquet_concave_AC`), which follows from superadditivity on AC pairs (`choquet_superadd_AC`).

Idea.  For an act `X` let `a_X = sup {s : W(X > s) > 0}` (`piv`).  Then `W(X>s) > 0` for `s < a_X`,
`W(X>s) = 0` for `s > a_X`, and `W(X>s) ≤ 1/2` for `s > inf X` (weight-caution).  If `(X,Y)` is AC, then for
`s < a_X`, `u < a_Y` the events `{X>s}`, `{Y>u}` cover `Ω` (otherwise AC makes them disjoint, and
event-caution gives `W({Y>u}) ≤ W({X>s}ᶜ) = 0`); so `Y(ω) < a_Y ⇒ X(ω) ≥ a_X` (`pivot_bound`).
With `b = a_Y - inf Y ≤ a = a_X - inf X`, `S = X + Y`, `s₀ = inf X + inf Y`:
`W(S>t) = 1` on `(s₀, s₀+b)` and `W(S>t) ≥ W(X > t - a_Y)` on `(s₀+b, s₀+a)`, so
`V(S) ≥ s₀ + b + ∫_{inf X}^{a_X - b} W(X>s) ds ≥ V(X) + V(Y)`, since the rest of `V(X)` and `V(Y)` is at most
`b/2` each.
-/
import Mathlib
import P9Choq

open MeasureTheory

namespace P9

section Super

variable {Ω : Type*} [MeasurableSpace Ω]

/-- pivot level of an act: `sup {s | W(X > s) > 0}`. -/
noncomputable def piv (W : Set Ω → ℝ) (X : Ω → ℝ) : ℝ := sSup {s | 0 < W {ω | s < X ω}}

lemma AC_symm {X Y : Ω → ℝ} (h : AC X Y) : AC Y X := by
  rintro ⟨ω, ω', h1, h2⟩; exact h ⟨ω, ω', h2, h1⟩

lemma AC_affine {X Y : Ω → ℝ} (h : AC X Y) (p q : ℝ) :
    AC (fun ω => p * X ω + q) (fun ω => p * Y ω + q) := by
  rintro ⟨ω, ω', h1, h2⟩
  simp only at h1 h2
  rcases lt_trichotomy p 0 with hp | hp | hp
  · exact h ⟨ω', ω, by nlinarith, by nlinarith⟩
  · subst hp; simp at h1
  · exact h ⟨ω, ω', by nlinarith, by nlinarith⟩

lemma AC_smul {X Y : Ω → ℝ} (h : AC X Y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AC (fun ω => a * X ω) (fun ω => b * Y ω) := by
  rintro ⟨ω, ω', h1, h2⟩
  simp only at h1 h2
  exact h ⟨ω, ω', by nlinarith, by nlinarith⟩

lemma IsAct.mix {X Y : Ω → ℝ} (hX : IsAct X) (hY : IsAct Y) (a b : ℝ) :
    IsAct (fun ω => a * X ω + b * Y ω) := by
  have := (hX.affine a 0).add (hY.affine b 0)
  simp only [add_zero] at this
  exact this

lemma IsAct.smul {X : Ω → ℝ} (hX : IsAct X) (a : ℝ) : IsAct (fun ω => a * X ω) := by
  have := hX.affine a 0
  simp only [add_zero] at this
  exact this

variable {W : Set Ω → ℝ}

lemma lev_le_half (hW : DoubleCautious W) {X : Ω → ℝ} (hX : IsAct X) {s : ℝ} (hs : (⨅ ω, X ω) < s) :
    W {ω | s < X ω} ≤ 1/2 := by
  haveI := hW.nonempty
  refine hW.weightCautious _ (measurableSet_gt hX.1 s) ?_
  obtain ⟨ω, hω⟩ := exists_lt_of_ciInf_lt hs
  intro h
  have : ω ∈ {ω | s < X ω} := h ▸ Set.mem_univ ω
  exact absurd (lt_trans this hω) (lt_irrefl _)

lemma piv_props (hW : DoubleCautious W) {X : Ω → ℝ} (hX : IsAct X) :
    (⨅ ω, X ω) ≤ piv W X ∧ piv W X ≤ (⨆ ω, X ω) ∧ (∀ s, s < piv W X → 0 < W {ω | s < X ω}) ∧
      (∀ s, piv W X < s → W {ω | s < X ω} = 0) := by
  haveI := hW.nonempty
  obtain ⟨hm, hb, hB⟩ := hX
  set P := {s | 0 < W {ω | s < X ω}} with hP
  have univ_of : ∀ s, s < (⨅ ω, X ω) → s ∈ P := by
    intro s hs
    have : {ω | s < X ω} = Set.univ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le hs (ciInf_le hb ω)
    show 0 < W {ω | s < X ω}
    rw [this, hW.univ]; norm_num
  have hne : P.Nonempty := ⟨(⨅ ω, X ω) - 1, univ_of _ (by linarith)⟩
  have hup : ∀ s ∈ P, s ≤ ⨆ ω, X ω := by
    intro s hs
    by_contra h
    push Not at h
    have : {ω | s < X ω} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans (le_ciSup hB ω) h.le
    have hs' : 0 < W {ω | s < X ω} := hs
    rw [this, hW.empty] at hs'
    exact lt_irrefl _ hs'
  have hbdd : BddAbove P := ⟨_, hup⟩
  refine ⟨?_, csSup_le hne hup, ?_, ?_⟩
  · by_contra h
    push Not at h
    have hm' : (piv W X + ⨅ ω, X ω) / 2 ∈ P := univ_of _ (by linarith)
    have := le_csSup hbdd hm'
    change piv W X < (⨅ ω, X ω) at h
    change (piv W X + (⨅ ω, X ω)) / 2 ≤ piv W X at this
    linarith
  · intro s hs
    obtain ⟨s', hs'P, hss'⟩ := exists_lt_of_lt_csSup hne hs
    have : W {ω | s' < X ω} ≤ W {ω | s < X ω} :=
      hW.mono _ _ (measurableSet_gt hm s') (measurableSet_gt hm s)
        (fun ω (h : s' < X ω) => (lt_trans hss' h : s < X ω))
    exact lt_of_lt_of_le hs'P this
  · intro s hs
    have hnot : s ∉ P := fun h => absurd (le_csSup hbdd h) (not_le.2 hs)
    have h0 := hW.nonneg (measurableSet_gt hm s)
    simp only [hP, Set.mem_setOf_eq, not_lt] at hnot
    exact le_antisymm hnot h0

lemma cover (hW : DoubleCautious W) {X Y : Ω → ℝ} (hX : IsAct X) (hY : IsAct Y) (hAC : AC X Y)
    {s u : ℝ} (hs : s < piv W X) (hu : u < piv W Y) (ω : Ω) : s < X ω ∨ u < Y ω := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hE := (piv_props hW hX).2.2.1 s hs
  have hF := (piv_props hW hY).2.2.1 u hu
  have hc := hW.eventCautious _ (measurableSet_gt hX.1 s) hE
  have hsub : {ω | u < Y ω} ⊆ {ω | s < X ω}ᶜ := by
    intro ω' hω' hω''
    exact hAC ⟨ω', ω, lt_of_le_of_lt h1 hω'', lt_of_le_of_lt h2 hω'⟩
  have := hW.mono _ _ (measurableSet_gt hY.1 u) (measurableSet_gt hX.1 s).compl hsub
  linarith

lemma pivot_bound (hW : DoubleCautious W) {X Y : Ω → ℝ} (hX : IsAct X) (hY : IsAct Y) (hAC : AC X Y)
    (ω : Ω) (h : Y ω < piv W Y) : piv W X ≤ X ω := by
  by_contra h'
  push Not at h'
  rcases cover hW hX hY hAC h' h ω with h1 | h1 <;> exact lt_irrefl _ h1

/-- the main estimate, in the case `a_Y - inf Y ≤ a_X - inf X`. -/
theorem superadd_key (hW : DoubleCautious W) {X Y : Ω → ℝ} (hX : IsAct X) (hY : IsAct Y) (hAC : AC X Y)
    (hab : piv W Y - (⨅ ω, Y ω) ≤ piv W X - (⨅ ω, X ω)) :
    choquet W X + choquet W Y ≤ choquet W (fun ω => X ω + Y ω) := by
  haveI := hW.nonempty
  obtain ⟨hxa, hxb, -, hx0⟩ := piv_props hW hX
  obtain ⟨hya, hyb, -, hy0⟩ := piv_props hW hY
  have hS := hX.add hY
  have hXb := hX.2.1; have hXB := hX.2.2; have hYb := hY.2.1; have hYB := hY.2.2
  set x0 := ⨅ ω, X ω with hx0d
  set y0 := ⨅ ω, Y ω with hy0d
  set MX := ⨆ ω, X ω with hMXd
  set MY := ⨆ ω, Y ω with hMYd
  set aX := piv W X with haX
  set aY := piv W Y with haY
  have iiX := lev_ii hW hX.1
  have iiY := lev_ii hW hY.1
  have iiS := lev_ii hW hS.1
  have hMXY : y0 ≤ MY := le_trans (ciInf_le hYb (Classical.arbitrary Ω)) (le_ciSup hYB _)
  -- V(X)
  have VX : choquet W X = x0 + ((∫ t in x0..(aX + y0 - aY), W {ω | t < X ω}) +
      (∫ t in (aX + y0 - aY)..aX, W {ω | t < X ω}) + ∫ t in aX..MX, W {ω | t < X ω}) := by
    unfold choquet
    rw [← hx0d, ← hMXd, intervalIntegral.integral_add_adjacent_intervals (iiX _ _) (iiX _ _),
      intervalIntegral.integral_add_adjacent_intervals (iiX _ _) (iiX _ _)]
  have X2 : (∫ t in (aX + y0 - aY)..aX, W {ω | t < X ω}) ≤ (aX - (aX + y0 - aY)) * (1/2) :=
    integral_le_of_Ioo (by linarith) (iiX _ _) (fun t ht => lev_le_half hW hX (by linarith [ht.1]))
  have X3 : (∫ t in aX..MX, W {ω | t < X ω}) = (MX - aX) * 0 :=
    integral_eq_of_Ioo hxb (iiX _ _) (fun t ht => hx0 t ht.1)
  -- V(Y)
  have VY : choquet W Y = y0 + ((∫ t in y0..aY, W {ω | t < Y ω}) + ∫ t in aY..MY, W {ω | t < Y ω}) := by
    unfold choquet
    rw [← hy0d, ← hMYd, intervalIntegral.integral_add_adjacent_intervals (iiY _ _) (iiY _ _)]
  have Y1 : (∫ t in y0..aY, W {ω | t < Y ω}) ≤ (aY - y0) * (1/2) :=
    integral_le_of_Ioo hya (iiY _ _) (fun t ht => lev_le_half hW hY ht.1)
  have Y2 : (∫ t in aY..MY, W {ω | t < Y ω}) = (MY - aY) * 0 :=
    integral_eq_of_Ioo hyb (iiY _ _) (fun t ht => hy0 t ht.1)
  -- V(X+Y)
  have VS : choquet W (fun ω => X ω + Y ω) = (x0 + y0) +
      ((∫ t in (x0 + y0)..(x0 + aY), W {ω | t < X ω + Y ω}) +
       (∫ t in (x0 + aY)..(aX + y0), W {ω | t < X ω + Y ω}) +
       ∫ t in (aX + y0)..(MX + MY), W {ω | t < X ω + Y ω}) := by
    rw [choquet_eq_bounds hW hS (c := x0 + y0) (C := MX + MY)
      (fun ω => add_le_add (ciInf_le hXb ω) (ciInf_le hYb ω))
      (fun ω => add_le_add (le_ciSup hXB ω) (le_ciSup hYB ω))]
    rw [intervalIntegral.integral_add_adjacent_intervals (iiS _ _) (iiS _ _),
      intervalIntegral.integral_add_adjacent_intervals (iiS _ _) (iiS _ _)]
  have S1 : (x0 + aY - (x0 + y0)) * 1 ≤ ∫ t in (x0 + y0)..(x0 + aY), W {ω | t < X ω + Y ω} := by
    refine le_integral_of_Ioo (by linarith) (iiS _ _) (fun t ht => ?_)
    have : {ω | t < X ω + Y ω} = Set.univ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have hxω := ciInf_le hXb ω
      have hyω := ciInf_le hYb ω
      by_cases hc : t - x0 < Y ω
      · linarith
      · push Not at hc
        have := pivot_bound hW hX hY hAC ω (by linarith [ht.2])
        linarith [ht.2]
    rw [this, hW.univ]
  have S2 : (∫ t in (x0 + aY)..(aX + y0), W {ω | t - aY < X ω}) ≤
      ∫ t in (x0 + aY)..(aX + y0), W {ω | t < X ω + Y ω} := by
    have hii : IntervalIntegrable (fun t => W {ω | t - aY < X ω}) volume (x0 + aY) (aX + y0) :=
      ((lev_antitone hW hX.1).comp_monotone (fun s t (h : s ≤ t) => by linarith : Monotone
        (fun t : ℝ => t - aY))).intervalIntegrable
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) hii (iiS _ _) (fun t ht => ?_)
    refine hW.mono _ _ (measurableSet_gt hX.1 _) (measurableSet_gt hS.1 _) (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hyω := ciInf_le hYb ω
    by_cases hc : aY ≤ Y ω
    · linarith
    · push Not at hc
      have := pivot_bound hW hX hY hAC ω hc
      linarith [ht.2]
  have S2' : (∫ t in (x0 + aY)..(aX + y0), W {ω | t - aY < X ω}) =
      ∫ t in x0..(aX + y0 - aY), W {ω | t < X ω} := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => W {ω | t < X ω}) aY, add_sub_cancel_right]
  have S3 : 0 ≤ ∫ t in (aX + y0)..(MX + MY), W {ω | t < X ω + Y ω} :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hW.nonneg (measurableSet_gt hS.1 t))
  rw [VX, VY, VS]
  linarith

/-- Superadditivity of the Choquet integral on anticomonotonic pairs (double-cautious capacity). -/
theorem choquet_superadd_AC (hW : DoubleCautious W) {X Y : Ω → ℝ} (hX : IsAct X) (hY : IsAct Y)
    (hAC : AC X Y) : choquet W X + choquet W Y ≤ choquet W (fun ω => X ω + Y ω) := by
  rcases le_total (piv W Y - (⨅ ω, Y ω)) (piv W X - (⨅ ω, X ω)) with h | h
  · exact superadd_key hW hX hY hAC h
  · have := superadd_key hW hY hX (AC_symm hAC) h
    have e : (fun ω => Y ω + X ω) = (fun ω => X ω + Y ω) := funext fun ω => add_comm _ _
    rw [e] at this
    linarith

/-- Concavity of the Choquet integral on anticomonotonic pairs (double-cautious capacity). -/
theorem choquet_concave_AC (hW : DoubleCautious W) {X Y : Ω → ℝ} (hX : IsAct X) (hY : IsAct Y)
    (hAC : AC X Y) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    α * choquet W X + (1 - α) * choquet W Y ≤ choquet W (fun ω => α * X ω + (1 - α) * Y ω) := by
  have h := choquet_superadd_AC hW (hX.smul α) (hY.smul (1 - α)) (AC_smul hAC h0 (by linarith))
  rw [choquet_smul hW hX h0, choquet_smul hW hY (by linarith)] at h
  exact h

/-- **The cited fact, proved**: a Choquet expected utility preference with affine utility `U x = p x + q` and a
double-cautious capacity is AC-convex: `X ∼ Y`, `(X,Y)` AC, `0 < α < 1` imply `αX + (1-α)Y ≽ X`. -/
theorem ceu_ACconvex (hW : DoubleCautious W) (p q : ℝ) : TConvex (ceuPref W p q) AC := by
  intro X Y hAC hXY hYX α h0 h1
  obtain ⟨hX, hY, hle⟩ := hXY
  obtain ⟨-, -, hge⟩ := hYX
  refine ⟨hX.mix hY α (1 - α), hX, ?_⟩
  have e : (fun ω => p * (α * X ω + (1 - α) * Y ω) + q) =
      (fun ω => α * (p * X ω + q) + (1 - α) * (p * Y ω + q)) := funext fun ω => by ring
  beta_reduce
  rw [e]
  have h := choquet_concave_AC hW (hX.affine p q) (hY.affine p q) (AC_affine hAC p q) h0 h1
  have hAB : choquet W (fun ω => p * Y ω + q) = choquet W (fun ω => p * X ω + q) := le_antisymm hle hge
  rw [hAB] at h
  have e2 : α * choquet W (fun ω => p * X ω + q) + (1 - α) * choquet W (fun ω => p * X ω + q) =
      choquet W (fun ω => p * X ω + q) := by ring
  linarith

end Super

end P9
