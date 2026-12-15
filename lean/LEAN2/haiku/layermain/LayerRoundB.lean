/-
eq:layer:main, helper file B: the integer rounding step (document: Lemma "integer rounding",
label eqP:layer:round).

Document statement (APPROACH/proofs/eq.tex, eqP:layer:round): for h in H, X integer-valued and
(X1,X2) an allocation of X, there is an integer-valued allocation of no larger cost.
Document's proof: for y in [0,1) put X1^y = max(0, ceil(X1-y)), X2^y = X - X1^y; then
{X1^y > k} = {X1 - y > k} and {X2^y > k} = {X2 >= k+1-y} (k integer), and integrating over y
gives the total cost, so some y has cost <= C(X1,X2).

Lean statement proved here (`round_int`): for `Omega` with a probability measure mu, h with
MonotoneOn h (Icc 0 1) and h 0 = 0, X in {0..L} integer-valued, and IsAlloc X ![X1,X2]:
there exist Y1, Y2 with IsAlloc X ![Y1,Y2], both integer-valued in {0..L}, and
  rho_h(Y1) + rho_h(Y2) <= rho_h(X1) + rho_h(X2).
Definitions: as in EqBase (`IsAlloc`, `rho`, `surv`) and helper file LayerRoundA (`IntBdd`, `rho_step`).
Differences from the document: (a) the document's "integer-valued" is `IntBdd L` (values in {0..L}),
the bound L makes all integrals finite; (b) the averaging over y is replaced by the contradiction
argument "if every y in (0,1) has cost > C, the integral over y of (cost - C) is > 0, but the integral
equals 0"; the integral identity is the same one the document uses; (c) y ranges over (0,1) (open),
which suffices. (d) The integer-valued allocation is given as real-valued functions with integer values.
No atomlessness is used.
-/
import LayerRoundA
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory Set EqBase intervalIntegral EqLayerRoundA

namespace EqLayerRoundB

variable {Ω : Type*} [MeasurableSpace Ω]

/-- integer-valued representation: `Z = m` with `0 <= m <= L` gives `IntBdd L Z`. -/
lemma intBdd_of_int {L : ℕ} {Z : Ω → ℝ} {m : Ω → ℤ} (h0 : ∀ ω, 0 ≤ m ω)
    (hL : ∀ ω, m ω ≤ L) (hZ : ∀ ω, Z ω = m ω) : IntBdd L Z := by
  intro ω
  refine ⟨(m ω).toNat, by have := hL ω; have := h0 ω; omega, ?_⟩
  rw [hZ ω]
  exact_mod_cast (Int.toNat_of_nonneg (h0 ω)).symm

/-- `k < max(0, ceil(x-y))` iff `k + y < x`, for `k` natural and `0 <= y < 1`. -/
lemma max_ceil_gt (k : ℕ) (x y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ((k : ℝ) < ((max 0 ⌈x - y⌉ : ℤ) : ℝ)) ↔ (k : ℝ) + y < x := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases le_total x y with hxy | hxy
  · have hc : ⌈x - y⌉ ≤ 0 := Int.ceil_le.2 (by push_cast; linarith)
    rw [max_eq_left hc]
    push_cast
    constructor
    · intro h; linarith
    · intro h; linarith
  · have hc : 0 ≤ ⌈x - y⌉ := Int.ceil_nonneg (by linarith)
    rw [max_eq_right hc]
    have h1 : (k : ℝ) < ((⌈x - y⌉ : ℤ) : ℝ) ↔ ((k : ℤ) < ⌈x - y⌉) := by
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    rw [h1, Int.lt_ceil]
    push_cast
    constructor <;> intro h <;> linarith

/-- second agent: `k < X - max(0, ceil(x1-y))` iff `k + 1 - y <= x2`, with `x1 + x2 = X` integer. -/
lemma second_gt_iff (k : ℕ) (x1 x2 y : ℝ) (Xz : ℤ) (hsum : x1 + x2 = (Xz : ℝ))
    (hx1 : 0 ≤ x1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ((k : ℝ) < ((Xz - max 0 ⌈x1 - y⌉ : ℤ) : ℝ)) ↔ ((k : ℝ) + 1 - y ≤ x2) := by
  have hc1 : x1 - y ≤ (⌈x1 - y⌉ : ℝ) := Int.le_ceil _
  have hc2 : (⌈x1 - y⌉ : ℝ) < x1 - y + 1 := Int.ceil_lt_add_one _
  rcases le_total x1 y with hxy | hxy
  · have hc : ⌈x1 - y⌉ ≤ 0 := Int.ceil_le.2 (by push_cast; linarith)
    rw [max_eq_left hc]
    simp only [sub_zero]
    constructor
    · intro h
      have h' : (k : ℤ) < Xz := by exact_mod_cast h
      have h'' : (k : ℤ) + 1 ≤ Xz := h'
      have h3 : ((k : ℤ) + 1 : ℝ) ≤ (Xz : ℝ) := by exact_mod_cast h''
      push_cast at h3
      linarith
    · intro h
      have : (k : ℝ) < (Xz : ℝ) := by linarith
      exact_mod_cast this
  · have hc : 0 ≤ ⌈x1 - y⌉ := Int.ceil_nonneg (by linarith)
    rw [max_eq_right hc]
    have e1 : ((k : ℝ) < ((Xz - ⌈x1 - y⌉ : ℤ) : ℝ)) ↔ ((k : ℤ) < Xz - ⌈x1 - y⌉) := by
      constructor
      · intro h; exact_mod_cast h
      · intro h; exact_mod_cast h
    rw [e1]
    constructor
    · intro h
      have h' : (k : ℤ) + 1 ≤ Xz - ⌈x1 - y⌉ := h
      have h3 : ((k : ℤ) + 1 : ℝ) ≤ ((Xz - ⌈x1 - y⌉ : ℤ) : ℝ) := by exact_mod_cast h'
      push_cast at h3
      linarith
    · intro h
      have hlt : ((⌈x1 - y⌉ : ℤ) : ℝ) < ((Xz - (k : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith
      have hlt' : ⌈x1 - y⌉ < Xz - (k : ℤ) := by exact_mod_cast hlt
      have : (k : ℤ) < Xz - ⌈x1 - y⌉ := by omega
      exact this

/-- `t -> h(P(S t))` is antitone when `S` is antitone (sets ordered by inclusion). -/
lemma comp_anti {μ : Measure Ω} [IsProbabilityMeasure μ] {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Icc 0 1)) {S : ℝ → Set Ω} (hS : Antitone S) :
    Antitone (fun t => h (μ.real (S t))) := by
  intro a b hab
  exact hmono ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩
    (measureReal_mono (hS hab))

/-- `t -> h(P(S t))` is monotone when `S` is monotone. -/
lemma comp_mono' {μ : Measure Ω} [IsProbabilityMeasure μ] {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Icc 0 1)) {S : ℝ → Set Ω} (hS : Monotone S) :
    Monotone (fun t => h (μ.real (S t))) := by
  intro a b hab
  exact hmono ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩
    (measureReal_mono (hS hab))

/-- sum of the unit-cell integrals of an integrable function is the integral over `[0,L]`. -/
lemma sum_cells (f : ℝ → ℝ) (L : ℕ) (hf : ∀ k : ℕ, IntervalIntegrable f volume (k : ℝ) ((k : ℝ) + 1)) :
    ∑ k ∈ Finset.range L, ∫ x in (k : ℝ)..((k : ℝ) + 1), f x = ∫ x in (0 : ℝ)..(L : ℝ), f x := by
  have := sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) (f := f) (μ := volume) (n := L)
    (fun k _ => by simpa only [Nat.cast_add, Nat.cast_one] using hf k)
  simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using this

/-- **Integer rounding** (document: Lemma eqP:layer:round). -/
theorem round_int {μ : Measure Ω} [IsProbabilityMeasure μ] {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Icc 0 1)) (h0 : h 0 = 0) {L : ℕ} {X X1 X2 : Ω → ℝ}
    (hX : IntBdd L X) (hal : IsAlloc X ![X1, X2]) :
    ∃ Y1 Y2 : Ω → ℝ, IsAlloc X ![Y1, Y2] ∧ IntBdd L Y1 ∧ IntBdd L Y2 ∧
      rho μ h Y1 + rho μ h Y2 ≤ rho μ h X1 + rho μ h X2 := by
  obtain ⟨hmeas, hnn, hsum⟩ := hal
  have hsum2 : ∀ ω, X1 ω + X2 ω = X ω := fun ω => by
    have := hsum ω; simpa [Fin.sum_univ_two] using this
  have hX1 : Measurable X1 := hmeas 0
  have hX2 : Measurable X2 := hmeas 1
  have hXm : Measurable X := by
    have : X = fun ω => X1 ω + X2 ω := funext (fun ω => (hsum2 ω).symm)
    rw [this]; exact hX1.add hX2
  have hX1nn : ∀ ω, 0 ≤ X1 ω := fun ω => hnn 0 ω
  have hX2nn : ∀ ω, 0 ≤ X2 ω := fun ω => hnn 1 ω
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  unfold IntBdd at hX
  choose xn hxn1 hxn2 using hX
  set Xz : Ω → ℤ := fun ω => (xn ω : ℤ) with hXz
  have hXZ : ∀ ω, X ω = (Xz ω : ℝ) := fun ω => by simp [hXz, hxn2 ω]
  have hXzL : ∀ ω, Xz ω ≤ (L : ℤ) := fun ω => by simp only [hXz]; exact_mod_cast hxn1 ω
  have hXz0 : ∀ ω, 0 ≤ Xz ω := fun ω => by simp only [hXz]; positivity
  have hXzLr : ∀ ω, (Xz ω : ℝ) ≤ L := fun ω => by exact_mod_cast hXzL ω
  have hX1L : ∀ ω, X1 ω ≤ L := fun ω => by linarith [hsum2 ω, hX2nn ω, hXZ ω, hXzLr ω]
  have hX2L : ∀ ω, X2 ω ≤ L := fun ω => by linarith [hsum2 ω, hX1nn ω, hXZ ω, hXzLr ω]
  -- the rounded variables, parametrised by y in (0,1)
  let M : ℝ → Ω → ℤ := fun y ω => max 0 ⌈X1 ω - y⌉
  let Z1 : ℝ → Ω → ℝ := fun y ω => ((M y ω : ℤ) : ℝ)
  let Z2 : ℝ → Ω → ℝ := fun y ω => X ω - Z1 y ω
  have hMle : ∀ y, 0 ≤ y → ∀ ω, M y ω ≤ Xz ω := by
    intro y hy ω
    apply max_le (hXz0 ω)
    apply Int.ceil_le.2
    have := hXZ ω
    push_cast
    linarith [hsum2 ω, hX2nn ω]
  have hZ1m : ∀ y, Measurable (Z1 y) := by
    intro y
    have hc : Measurable (fun x : ℝ => ⌈x⌉) := Int.measurable_ceil
    have hm : Measurable (fun ω => M y ω) :=
      measurable_const.max (hc.comp (hX1.sub_const y))
    exact Measurable.of_discrete.comp hm
  have hZ2m : ∀ y, Measurable (Z2 y) := fun y => hXm.sub (hZ1m y)
  have hIntZ1 : ∀ y, 0 ≤ y → IntBdd L (Z1 y) := by
    intro y hy
    exact intBdd_of_int (m := fun ω => M y ω) (fun ω => le_max_left _ _)
      (fun ω => (hMle y hy ω).trans (hXzL ω)) (fun ω => rfl)
  have hIntZ2 : ∀ y, 0 ≤ y → IntBdd L (Z2 y) := by
    intro y hy
    refine intBdd_of_int (m := fun ω => Xz ω - M y ω) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_)
    · have := hMle y hy ω; linarith
    · have := hXzL ω; have := le_max_left (0:ℤ) ⌈X1 ω - y⌉; linarith [hXz0 ω]
    · simp only [Z2, Z1, hXZ ω]; push_cast; ring
  -- the cost as a function of y
  let I : ℝ → ℝ := fun y => ∑ k ∈ Finset.range L,
    (h (μ.real {ω | (k : ℝ) + y < X1 ω}) + h (μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω}))
  have hkey : ∀ y ∈ Ioo (0 : ℝ) 1, rho μ h (Z1 y) + rho μ h (Z2 y) = I y := by
    intro y hy
    rw [rho_step hmono h0 (hIntZ1 y hy.1.le), rho_step hmono h0 (hIntZ2 y hy.1.le),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have e1 : surv μ (Z1 y) k = μ.real {ω | (k : ℝ) + y < X1 ω} := by
      unfold surv; congr 1; ext ω
      exact max_ceil_gt k (X1 ω) y hy.1.le hy.2
    have e2 : surv μ (Z2 y) k = μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω} := by
      unfold surv; congr 1; ext ω
      show (k : ℝ) < X ω - ((M y ω : ℤ) : ℝ) ↔ _
      rw [hXZ ω]
      have hs := hsum2 ω
      have e : (Xz ω : ℝ) - ((M y ω : ℤ) : ℝ) = ((Xz ω - M y ω : ℤ) : ℝ) := by push_cast; ring
      rw [e]
      exact second_gt_iff k (X1 ω) (X2 ω) y (Xz ω) (by rw [← hXZ ω]; exact hs) (hX1nn ω)
        hy.1.le hy.2
    rw [e1, e2]
  -- integrability and monotonicity in y
  have hF1anti : ∀ k : ℕ, Antitone (fun y : ℝ => h (μ.real {ω | (k : ℝ) + y < X1 ω})) := fun k =>
    comp_anti hmono (S := fun y : ℝ => {ω | (k : ℝ) + y < X1 ω})
      (by intro a b hab ω hω; simp only [Set.mem_setOf_eq] at hω ⊢; linarith)
  have hF2mono : ∀ k : ℕ, Monotone (fun y : ℝ => h (μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω})) :=
    fun k => comp_mono' hmono (S := fun y : ℝ => {ω | (k : ℝ) + 1 - y ≤ X2 ω})
      (by intro a b hab ω hω; simp only [Set.mem_setOf_eq] at hω ⊢; linarith)
  have hF1i : ∀ k : ℕ, IntervalIntegrable (fun y : ℝ => h (μ.real {ω | (k : ℝ) + y < X1 ω}))
      volume 0 1 := fun k => (hF1anti k).intervalIntegrable
  have hF2i : ∀ k : ℕ, IntervalIntegrable (fun y : ℝ => h (μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω}))
      volume 0 1 := fun k => (hF2mono k).intervalIntegrable
  have hIint : IntervalIntegrable I volume 0 1 := by
    have hfs := IntervalIntegrable.sum (a := 0) (b := 1) (μ := (volume : Measure ℝ))
      (Finset.range L) (fun (k : ℕ) _ => (hF1i k).add (hF2i k))
    convert hfs using 1
    funext y
    simp only [Finset.sum_apply]
    rfl
  -- the integral of the cost over y
  have hf1 : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ => h (μ.real {ω | s < X1 ω})) volume
      (k : ℝ) ((k : ℝ) + 1) := fun k =>
    (Antitone.intervalIntegrable (wsurv_antitone' hmono X1))
  have hg2 : ∀ k : ℕ, IntervalIntegrable (fun s : ℝ => h (μ.real {ω | s ≤ X2 ω})) volume
      (k : ℝ) ((k : ℝ) + 1) := fun k =>
    (Antitone.intervalIntegrable (comp_anti hmono (S := fun s : ℝ => {ω | s ≤ X2 ω})
      (by intro a b hab ω hω; simp only [Set.mem_setOf_eq] at hω ⊢; linarith)))
  have step2 : ∀ k : ℕ, ∫ y in (0 : ℝ)..1, h (μ.real {ω | (k : ℝ) + y < X1 ω}) =
      ∫ s in (k : ℝ)..((k : ℝ) + 1), h (μ.real {ω | s < X1 ω}) := by
    intro k
    have := intervalIntegral.integral_comp_add_left (fun s : ℝ => h (μ.real {ω | s < X1 ω}))
      (k : ℝ) (a := 0) (b := 1)
    simpa using this
  have step3 : ∀ k : ℕ, ∫ y in (0 : ℝ)..1, h (μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω}) =
      ∫ s in (k : ℝ)..((k : ℝ) + 1), h (μ.real {ω | s ≤ X2 ω}) := by
    intro k
    have := intervalIntegral.integral_comp_sub_left (fun s : ℝ => h (μ.real {ω | s ≤ X2 ω}))
      ((k : ℝ) + 1) (a := 0) (b := 1)
    have e1 : (k : ℝ) + 1 - 1 = k := by ring
    have e0 : (k : ℝ) + 1 - 0 = k + 1 := by ring
    rw [e1, e0] at this
    exact this
  have hIeq : ∫ y in (0 : ℝ)..1, I y = rho μ h X1 + rho μ h X2 := by
    have hF1 : ∀ k : ℕ, IntervalIntegrable (fun y : ℝ => h (μ.real {ω | (k : ℝ) + y < X1 ω}))
        volume 0 1 := fun k => (hF1anti k).intervalIntegrable
    have hF2 : ∀ k : ℕ, IntervalIntegrable (fun y : ℝ => h (μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω}))
        volume 0 1 := fun k => (hF2mono k).intervalIntegrable
    have hsplit : ∫ y in (0 : ℝ)..1, I y = ∑ k ∈ Finset.range L,
        ((∫ y in (0 : ℝ)..1, h (μ.real {ω | (k : ℝ) + y < X1 ω})) +
          (∫ y in (0 : ℝ)..1, h (μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω}))) := by
      show ∫ y in (0 : ℝ)..1, (∑ k ∈ Finset.range L,
        (h (μ.real {ω | (k : ℝ) + y < X1 ω}) + h (μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω}))) = _
      rw [intervalIntegral.integral_finsetSum (f := fun (k : ℕ) (y : ℝ) =>
        h (μ.real {ω | (k : ℝ) + y < X1 ω}) + h (μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω}))
        (fun k _ => (hF1 k).add (hF2 k))]
      exact Finset.sum_congr rfl (fun k _ => intervalIntegral.integral_add (hF1 k) (hF2 k))
    have hsum' : ∑ k ∈ Finset.range L,
        ((∫ y in (0 : ℝ)..1, h (μ.real {ω | (k : ℝ) + y < X1 ω})) +
          (∫ y in (0 : ℝ)..1, h (μ.real {ω | (k : ℝ) + 1 - y ≤ X2 ω}))) =
        ∑ k ∈ Finset.range L, ((∫ s in (k : ℝ)..((k : ℝ) + 1), h (μ.real {ω | s < X1 ω})) +
          (∫ s in (k : ℝ)..((k : ℝ) + 1), h (μ.real {ω | s ≤ X2 ω}))) :=
      Finset.sum_congr rfl (fun k _ => by rw [step2 k, step3 k])
    rw [hsplit, hsum', Finset.sum_add_distrib, sum_cells _ L hf1, sum_cells _ L hg2]
    rw [rho_eq_interval h0 hL hX1L, rho_eq_interval h0 hL hX2L]
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_atom (μ := μ) hX2] with u hu
    intro _
    simp only [surv]
    rw [hu]
  -- some y in (0,1) has cost at most the original cost (otherwise the integral would be > 0)
  have hex : ∃ y ∈ Ioo (0 : ℝ) 1, rho μ h (Z1 y) + rho μ h (Z2 y) ≤ rho μ h X1 + rho μ h X2 := by
    by_contra hne
    push_neg at hne
    have hpos : 0 < ∫ y in (0 : ℝ)..1, (I y - (rho μ h X1 + rho μ h X2)) :=
      intervalIntegral_pos_of_pos_on (hIint.sub intervalIntegrable_const)
        (fun y hy => by rw [← hkey y hy]; linarith [hne y hy]) zero_lt_one
    rw [intervalIntegral.integral_sub hIint intervalIntegrable_const, hIeq] at hpos
    simp at hpos
  obtain ⟨y, hy, hle⟩ := hex
  refine ⟨Z1 y, Z2 y, ⟨?_, ?_, ?_⟩, hIntZ1 y hy.1.le, hIntZ2 y hy.1.le, hle⟩
  · intro i; fin_cases i
    · exact hZ1m y
    · exact hZ2m y
  · intro i ω; fin_cases i
    · show 0 ≤ ((M y ω : ℤ) : ℝ)
      exact_mod_cast le_max_left _ _
    · show 0 ≤ X ω - ((M y ω : ℤ) : ℝ)
      have h1 := hMle y hy.1.le ω
      have h2 : ((M y ω : ℤ) : ℝ) ≤ ((Xz ω : ℤ) : ℝ) := by exact_mod_cast h1
      rw [hXZ ω]; linarith
  · intro ω
    simp [Fin.sum_univ_two, Z2]

end EqLayerRoundB
