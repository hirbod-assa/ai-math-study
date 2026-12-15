/-
rdu:p9, part 1: Choquet expected utility on bounded measurable acts.
Setting (rdu.tex, Subsection "Maxmin relatedness"): a state space `Ω` with a σ-algebra (`MeasurableSpace Ω`);
events are the measurable sets; acts are bounded measurable maps `Ω → ℝ` (`IsAct`).
A capacity `W : Set Ω → ℝ` is used only on events.  `DoubleCautious W`: `W ∅ = 0`, `W Ω = 1`, monotone on
events, event-cautious (`W E > 0 → W Eᶜ = 0`) and weight-cautious (`W E ≤ 1/2` for `E ≠ Ω`).
The Choquet integral of an act (`choquet`) is the standard one,
  `V(X) = c₀ + ∫_{c₀}^{C₀} W({X > t}) dt`,  `c₀ = inf X`, `C₀ = sup X`
(equal to `∫_0^∞ W(X>t) dt + ∫_{-∞}^0 (W(X>t) - 1) dt`), and `choquet_eq_bounds` shows that any bounds
`c ≤ X ≤ C` may be used.  The Choquet expected utility preference with affine utility `U x = p x + q` is
`ceuPref W p q X Y :↔ X, Y acts ∧ V(U∘X) ≥ V(U∘Y)` (a relation on maps, supported on acts).
-/
import Mathlib
import rduP9

open MeasureTheory

namespace P9

section Choq

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Monotone normalised capacity on events that is event-cautious and weight-cautious. -/
structure DoubleCautious (W : Set Ω → ℝ) : Prop where
  empty : W ∅ = 0
  univ : W Set.univ = 1
  mono : ∀ E F : Set Ω, MeasurableSet E → MeasurableSet F → E ⊆ F → W E ≤ W F
  eventCautious : ∀ E : Set Ω, MeasurableSet E → 0 < W E → W Eᶜ = 0
  weightCautious : ∀ E : Set Ω, MeasurableSet E → E ≠ Set.univ → W E ≤ 1/2

/-- Acts: bounded measurable maps `Ω → ℝ`. -/
def IsAct (X : Ω → ℝ) : Prop := Measurable X ∧ BddBelow (Set.range X) ∧ BddAbove (Set.range X)

/-- Choquet integral of a bounded act with respect to `W` (layer-cake form). -/
noncomputable def choquet (W : Set Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  (⨅ ω, X ω) + ∫ t in (⨅ ω, X ω)..(⨆ ω, X ω), W {ω | t < X ω}

/-- Choquet expected utility preference with affine utility `U x = p * x + q`:
`X ≽ Y` iff both are acts and `V(U∘X) ≥ V(U∘Y)`. -/
def ceuPref (W : Set Ω → ℝ) (p q : ℝ) (X Y : Ω → ℝ) : Prop :=
  IsAct X ∧ IsAct Y ∧ choquet W (fun ω => p * Y ω + q) ≤ choquet W (fun ω => p * X ω + q)

lemma DoubleCautious.nonempty {W : Set Ω → ℝ} (hW : DoubleCautious W) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.2 h
  have h1 := hW.univ
  rw [this, hW.empty] at h1
  norm_num at h1

lemma DoubleCautious.nonneg {W : Set Ω → ℝ} (hW : DoubleCautious W) {E : Set Ω} (hE : MeasurableSet E) :
    0 ≤ W E := by
  have := hW.mono ∅ E MeasurableSet.empty hE (Set.empty_subset E)
  rwa [hW.empty] at this

lemma DoubleCautious.le_one {W : Set Ω → ℝ} (hW : DoubleCautious W) {E : Set Ω} (hE : MeasurableSet E) :
    W E ≤ 1 := by
  have := hW.mono E Set.univ hE MeasurableSet.univ (Set.subset_univ E)
  rwa [hW.univ] at this

lemma measurableSet_gt {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) : MeasurableSet {ω | t < X ω} :=
  measurableSet_lt measurable_const hX

lemma lev_antitone {W : Set Ω → ℝ} (hW : DoubleCautious W) {X : Ω → ℝ} (hX : Measurable X) :
    Antitone (fun t => W {ω | t < X ω}) := by
  intro s t hst
  exact hW.mono _ _ (measurableSet_gt hX t) (measurableSet_gt hX s)
    (fun ω (h : t < X ω) => (lt_of_le_of_lt hst h : s < X ω))

lemma lev_ii {W : Set Ω → ℝ} (hW : DoubleCautious W) {X : Ω → ℝ} (hX : Measurable X) (a b : ℝ) :
    IntervalIntegrable (fun t => W {ω | t < X ω}) volume a b :=
  (lev_antitone hW hX).intervalIntegrable

/-- integral of a function bounded on the open interval. -/
lemma integral_le_of_Ioo {f : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ Set.Ioo a b, f t ≤ k) : ∫ t in a..b, f t ≤ (b - a) * k := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab hf intervalIntegrable_const h
  simpa [intervalIntegral.integral_const] using this

lemma le_integral_of_Ioo {f : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ Set.Ioo a b, k ≤ f t) : (b - a) * k ≤ ∫ t in a..b, f t := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const hf h
  simpa [intervalIntegral.integral_const] using this

lemma integral_eq_of_Ioo {f : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ Set.Ioo a b, f t = k) : ∫ t in a..b, f t = (b - a) * k :=
  le_antisymm (integral_le_of_Ioo hab hf (fun t ht => (h t ht).le))
    (le_integral_of_Ioo hab hf (fun t ht => (h t ht).ge))

/-- Any bounds `c ≤ X ≤ C` give the Choquet integral. -/
theorem choquet_eq_bounds {W : Set Ω → ℝ} (hW : DoubleCautious W) {X : Ω → ℝ} (hX : IsAct X)
    {c C : ℝ} (hc : ∀ ω, c ≤ X ω) (hC : ∀ ω, X ω ≤ C) :
    choquet W X = c + ∫ t in c..C, W {ω | t < X ω} := by
  haveI := hW.nonempty
  obtain ⟨hm, hb, hB⟩ := hX
  set c0 := ⨅ ω, X ω with hc0
  set C0 := ⨆ ω, X ω with hC0
  have h1 : c ≤ c0 := le_ciInf hc
  have h3 : C0 ≤ C := ciSup_le hC
  have h2 : c0 ≤ C0 := le_trans (ciInf_le hb (Classical.arbitrary Ω)) (le_ciSup hB _)
  have ii := lev_ii hW hm
  unfold choquet
  rw [← hc0, ← hC0, ← intervalIntegral.integral_add_adjacent_intervals (ii c c0) (ii c0 C),
    ← intervalIntegral.integral_add_adjacent_intervals (ii c0 C0) (ii C0 C)]
  have e1 : ∫ t in c..c0, W {ω | t < X ω} = (c0 - c) * 1 := by
    refine integral_eq_of_Ioo h1 (ii c c0) (fun t ht => ?_)
    have : {ω | t < X ω} = Set.univ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact lt_of_lt_of_le ht.2 (ciInf_le hb ω)
    rw [this, hW.univ]
  have e2 : ∫ t in C0..C, W {ω | t < X ω} = (C - C0) * 0 := by
    refine integral_eq_of_Ioo h3 (ii C0 C) (fun t ht => ?_)
    have : {ω | t < X ω} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans (le_ciSup hB ω) ht.1.le
    rw [this, hW.empty]
  rw [e1, e2]; ring

lemma IsAct.affine {X : Ω → ℝ} (hX : IsAct X) (p q : ℝ) : IsAct (fun ω => p * X ω + q) := by
  obtain ⟨hm, ⟨l, hl⟩, ⟨u, hu⟩⟩ := hX
  refine ⟨(measurable_const.mul hm).add measurable_const, ?_, ?_⟩
  · refine ⟨-(|p| * max |l| |u|) + q, ?_⟩
    rintro _ ⟨ω, rfl⟩
    have h1 := hl ⟨ω, rfl⟩; have h2 := hu ⟨ω, rfl⟩
    have : |X ω| ≤ max |l| |u| := by
      rw [abs_le]; constructor
      · have := neg_abs_le l; have := le_max_left |l| |u|; linarith
      · have := le_abs_self u; have := le_max_right |l| |u|; linarith
    have : |p * X ω| ≤ |p| * max |l| |u| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left this (abs_nonneg p)
    have := neg_abs_le (p * X ω)
    show _ ≤ p * X ω + q
    linarith
  · refine ⟨|p| * max |l| |u| + q, ?_⟩
    rintro _ ⟨ω, rfl⟩
    have h1 := hl ⟨ω, rfl⟩; have h2 := hu ⟨ω, rfl⟩
    have : |X ω| ≤ max |l| |u| := by
      rw [abs_le]; constructor
      · have := neg_abs_le l; have := le_max_left |l| |u|; linarith
      · have := le_abs_self u; have := le_max_right |l| |u|; linarith
    have : |p * X ω| ≤ |p| * max |l| |u| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left this (abs_nonneg p)
    have := le_abs_self (p * X ω)
    show p * X ω + q ≤ _
    linarith

lemma IsAct.add {X Y : Ω → ℝ} (hX : IsAct X) (hY : IsAct Y) : IsAct (fun ω => X ω + Y ω) := by
  obtain ⟨hm, ⟨l, hl⟩, ⟨u, hu⟩⟩ := hX
  obtain ⟨hm', ⟨l', hl'⟩, ⟨u', hu'⟩⟩ := hY
  refine ⟨hm.add hm', ⟨l + l', ?_⟩, ⟨u + u', ?_⟩⟩
  · rintro _ ⟨ω, rfl⟩; exact add_le_add (hl ⟨ω, rfl⟩) (hl' ⟨ω, rfl⟩)
  · rintro _ ⟨ω, rfl⟩; exact add_le_add (hu ⟨ω, rfl⟩) (hu' ⟨ω, rfl⟩)

/-- positive homogeneity of the Choquet integral. -/
theorem choquet_smul {W : Set Ω → ℝ} (hW : DoubleCautious W) {X : Ω → ℝ} (hX : IsAct X) {α : ℝ}
    (hα : 0 < α) : choquet W (fun ω => α * X ω) = α * choquet W X := by
  haveI := hW.nonempty
  have hX' : IsAct (fun ω => α * X ω) := by simpa using hX.affine α 0
  obtain ⟨hm, hb, hB⟩ := hX
  set c0 := ⨅ ω, X ω with hc0
  set C0 := ⨆ ω, X ω with hC0
  rw [choquet_eq_bounds hW hX' (c := α * c0) (C := α * C0)
    (fun ω => mul_le_mul_of_nonneg_left (ciInf_le hb ω) hα.le)
    (fun ω => mul_le_mul_of_nonneg_left (le_ciSup hB ω) hα.le)]
  rw [← intervalIntegral.smul_integral_comp_mul_left]
  have : ∀ s : ℝ, {ω | α * s < α * X ω} = {ω | s < X ω} := by
    intro s; ext ω; simp only [Set.mem_setOf_eq]; exact mul_lt_mul_iff_right₀ hα
  simp only [this, smul_eq_mul]
  unfold choquet
  rw [← hc0, ← hC0]; ring

end Choq

end P9
