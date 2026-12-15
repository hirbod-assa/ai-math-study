/-
eq:eu:T2a, core lemmas (economy model, f and g, continuity, simplex maps, zero-weight
boundary condition). The final theorem and the faithfulness docstring are in eq_eu_T2a.lean.

Notation (document APPROACH/claims/eq.tex, Section eq:eu, "Definitions"):
* `Hu v`      : (Hu)  v x > 0 for x > 0, and x ↦ v x / x nondecreasing on (0,∞).
* `Setting μ X M u` : X measurable, 0 ≤ X ≤ M (M > 0), μ(X > 0) ≠ 0, u_i(0) = 0, (Hu) for all i.
* `NT μ X u`  : (NT)  for i ≠ j and λ_i, λ_j > 0 the set {x ≥ 0 : λ_i u_i x = λ_j u_j x} is
                finite, and X has a continuous distribution (μ(X = x) = 0 for every x).
* `Vmax u l X ω` (from EqEuS4) : V_λ(X ω) = max_i λ_i u_i(X ω).
* `A u l X i` : A_i^λ = {λ_i u_i(X) = V_λ(X)} with ties assigned to the smallest index.
* `Q μ X V` (from EqEuS4) : the measure with density (V/X)/E[V/X], i.e. Q^λ for V = V_λ(X).
* `f`, `g`    : f_i(λ) = E_{Q^λ}[X 1_{A_i^λ}] / E_{Q^λ} X,  g_i(λ) = E_{Q^λ} ξ_i / E_{Q^λ} X.
-/
import Mathlib
import EqEuS4
import EqEuT2aBrouwer

open MeasureTheory Filter Set Topology

set_option linter.unusedSectionVars false

namespace EqEuT2aFull

open EqEuS4 (J q Vmax Q)
open EqEuT2a (Δ)

/-- (Hu): `v x > 0` for `x > 0` and `x ↦ v x / x` is nondecreasing on `(0,∞)`. -/
def Hu (v : ℝ → ℝ) : Prop :=
  (∀ x, 0 < x → 0 < v x) ∧ MonotoneOn (fun x => v x / x) (Ioi 0)

section setting
variable {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]

/-- The standing assumptions of Section eq:eu (total wealth, utilities). -/
structure Setting (μ : Measure Ω) (X : Ω → ℝ) (M : ℝ) (u : Fin n → ℝ → ℝ) : Prop where
  X_meas : Measurable X
  X_nonneg : ∀ ω, 0 ≤ X ω
  X_le : ∀ ω, X ω ≤ M
  M_pos : 0 < M
  X_pos : μ {ω | 0 < X ω} ≠ 0
  u_zero : ∀ i, u i 0 = 0
  hu : ∀ i, Hu (u i)

/-- (NT) of the document. -/
def NT (μ : Measure Ω) (X : Ω → ℝ) (u : Fin n → ℝ → ℝ) : Prop :=
  (∀ l ∈ Δ (Fin n), ∀ i j, i ≠ j → 0 < l i → 0 < l j →
      {x : ℝ | 0 ≤ x ∧ l i * u i x = l j * u j x}.Finite) ∧
  ∀ x : ℝ, μ (X ⁻¹' {x}) = 0

/-- The allocation set `𝒜_n(X)` (random variables, statements almost sure). -/
def Alloc (μ : Measure Ω) (X : Ω → ℝ) (ξ : Fin n → Ω → ℝ) : Prop :=
  (∀ i, Measurable (ξ i)) ∧ (∀ i, ∀ᵐ ω ∂μ, 0 ≤ ξ i ω) ∧ ∀ᵐ ω ∂μ, ∑ i, ξ i ω = X ω

/-- `A_i^λ = {λ_i u_i(X) = V_λ(X)}`, ties assigned to the smallest index. -/
def A (u : Fin n → ℝ → ℝ) (l : Fin n → ℝ) (X : Ω → ℝ) (i : Fin n) : Set Ω :=
  {ω | l i * u i (X ω) = Vmax u l X ω ∧ ∀ j, j < i → l j * u j (X ω) < Vmax u l X ω}

/-- `f_i(λ) = E_{Q^λ}[X 1_{A_i^λ}] / E_{Q^λ} X`. -/
noncomputable def f (μ : Measure Ω) (X : Ω → ℝ) (u : Fin n → ℝ → ℝ) (l : Fin n → ℝ) :
    Fin n → ℝ := fun i =>
  (∫ ω, J X (A u l X i) ω ∂(Q μ X (Vmax u l X))) / ∫ ω, X ω ∂(Q μ X (Vmax u l X))

/-- `g_i(λ) = E_{Q^λ} ξ_i / E_{Q^λ} X`. -/
noncomputable def g (μ : Measure Ω) (X : Ω → ℝ) (u : Fin n → ℝ → ℝ) (ξ : Fin n → Ω → ℝ)
    (l : Fin n → ℝ) : Fin n → ℝ := fun i =>
  (∫ ω, ξ i ω ∂(Q μ X (Vmax u l X))) / ∫ ω, X ω ∂(Q μ X (Vmax u l X))

/-! ### (Hu) facts -/

theorem Hu.chord {v : ℝ → ℝ} (h : Hu v) (h0 : v 0 = 0) :
    ∀ x y, 0 ≤ y → y ≤ x → 0 < x → v y ≤ y * (v x / x) := by
  intro x y hy hyx hx
  rcases hy.eq_or_lt with rfl | hy
  · simp [h0]
  · have := h.2 (show y ∈ Ioi (0:ℝ) from hy) (show x ∈ Ioi (0:ℝ) from hx) hyx
    calc v y = y * (v y / y) := by field_simp
      _ ≤ y * (v x / x) := mul_le_mul_of_nonneg_left this hy.le

theorem Hu.nonneg {v : ℝ → ℝ} (h : Hu v) (h0 : v 0 = 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ v x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [h0]
  · exact (h.1 x hx).le

theorem Hu.mono {v : ℝ → ℝ} (h : Hu v) (h0 : v 0 = 0) : MonotoneOn v (Ici 0) := by
  intro a ha b hb hab
  rcases (show (0:ℝ) ≤ b from hb).eq_or_lt with hb0 | hb0
  · have : a = 0 := le_antisymm (hab.trans hb0.ge) ha
    rw [this, ← hb0]
  · calc v a ≤ a * (v b / b) := h.chord h0 b a ha hab hb0
      _ ≤ b * (v b / b) := mul_le_mul_of_nonneg_right hab (div_nonneg (h.1 b hb0).le hb0.le)
      _ = v b := by field_simp

variable {μ : Measure Ω} {X : Ω → ℝ} {M : ℝ} {u : Fin n → ℝ → ℝ}

theorem Setting.u_meas (hS : Setting μ X M u) (i : Fin n) : Measurable fun ω => u i (X ω) := by
  have hm : Monotone (fun z => u i (max z 0)) := by
    intro a b hab
    exact (hS.hu i).mono (hS.u_zero i) (show 0 ≤ max a 0 from le_max_right _ _)
      (show 0 ≤ max b 0 from le_max_right _ _) (max_le_max_right 0 hab)
  have := hm.measurable.comp hS.X_meas
  simpa only [Function.comp_def, max_eq_left (hS.X_nonneg _)] using this

/-! ### V_λ -/

theorem le_Vmax (l : Fin n → ℝ) (ω : Ω) (i : Fin n) : l i * u i (X ω) ≤ Vmax u l X ω :=
  Finset.le_sup' (fun j => l j * u j (X ω)) (Finset.mem_univ i)

theorem Vmax_meas (hS : Setting μ X M u) (l : Fin n → ℝ) : Measurable (Vmax u l X) := by
  apply measurable_of_Iic
  intro c
  have he : Vmax u l X ⁻¹' Iic c = ⋂ i, {ω | l i * u i (X ω) ≤ c} := by
    ext ω
    change Vmax u l X ω ≤ c ↔ _
    simp [Vmax, Finset.sup'_le_iff]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le ((hS.u_meas i).const_mul _) measurable_const

theorem Vmax_of_X0 (hS : Setting μ X M u) (l : Fin n → ℝ) {ω : Ω} (hx : X ω = 0) :
    Vmax u l X ω = 0 := by
  simp [Vmax, hx, hS.u_zero, Finset.sup'_const]

theorem Δ_le_one {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (i : Fin n) : l i ≤ 1 := by
  rw [← hl.2]
  exact Finset.single_le_sum (fun j _ => hl.1 j) (Finset.mem_univ i)

theorem Δ_exists_pos {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) : ∃ i, 0 < l i := by
  by_contra! h
  have : ∑ i, l i ≤ 0 := Finset.sum_nonpos fun i _ => h i
  linarith [hl.2]

theorem Vmax_pos (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) {ω : Ω}
    (hx : 0 < X ω) : 0 < Vmax u l X ω := by
  obtain ⟨i, hi⟩ := Δ_exists_pos hl
  exact (mul_pos hi ((hS.hu i).1 _ hx)).trans_le (le_Vmax l ω i)

theorem Vmax_nonneg (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (ω : Ω) :
    0 ≤ Vmax u l X ω := by
  rcases (hS.X_nonneg ω).eq_or_lt with h | h
  · rw [Vmax_of_X0 hS l h.symm]
  · exact (Vmax_pos hS hl h).le

/-- The constant bound `B = ∑_j u_j(M)` for `V_λ(X)`, `λ ∈ Δ`. -/
noncomputable def Bnd (u : Fin n → ℝ → ℝ) (M : ℝ) : ℝ := ∑ j, u j M

theorem Vmax_le (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (ω : Ω) :
    Vmax u l X ω ≤ Bnd u M := by
  apply Finset.sup'_le
  intro i _
  have h1 : u i (X ω) ≤ u i M :=
    (hS.hu i).mono (hS.u_zero i) (hS.X_nonneg ω) hS.M_pos.le (hS.X_le ω)
  have h2 : 0 ≤ u i (X ω) := (hS.hu i).nonneg (hS.u_zero i) (hS.X_nonneg ω)
  have h3 : u i M ≤ Bnd u M :=
    Finset.single_le_sum (f := fun j => u j M)
      (fun j _ => (hS.hu j).nonneg (hS.u_zero j) hS.M_pos.le) (Finset.mem_univ i)
  calc l i * u i (X ω) ≤ 1 * u i (X ω) := mul_le_mul_of_nonneg_right (Δ_le_one hl i) h2
    _ ≤ Bnd u M := by linarith

theorem abs_Vmax_le (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (ω : Ω) :
    ‖Vmax u l X ω‖ ≤ Bnd u M := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Vmax_nonneg hS hl ω)]
  exact Vmax_le hS hl ω

/-- The constant `D = ∑_j u_j(M)/M` bounding the price density `V_λ(X)/X`. -/
noncomputable def Dnd (u : Fin n → ℝ → ℝ) (M : ℝ) : ℝ := ∑ j, u j M / M

theorem Vmax_le_mul (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (ω : Ω) :
    Vmax u l X ω ≤ Dnd u M * X ω := by
  apply Finset.sup'_le
  intro i _
  have hx := hS.X_nonneg ω
  have h2 : 0 ≤ u i (X ω) := (hS.hu i).nonneg (hS.u_zero i) hx
  have hc : u i (X ω) ≤ X ω * (u i M / M) :=
    (hS.hu i).chord (hS.u_zero i) M (X ω) hx (hS.X_le ω) hS.M_pos
  have h3 : u i M / M ≤ Dnd u M :=
    Finset.single_le_sum (f := fun j => u j M / M)
      (fun j _ => div_nonneg ((hS.hu j).nonneg (hS.u_zero j) hS.M_pos.le) hS.M_pos.le)
      (Finset.mem_univ i)
  calc l i * u i (X ω) ≤ 1 * u i (X ω) := mul_le_mul_of_nonneg_right (Δ_le_one hl i) h2
    _ ≤ X ω * (u i M / M) := by linarith
    _ ≤ X ω * Dnd u M := mul_le_mul_of_nonneg_left h3 hx
    _ = Dnd u M * X ω := mul_comm _ _

theorem Vmax_cont (ω : Ω) : Continuous fun l : Fin n → ℝ => Vmax u l X ω := by
  show Continuous fun l : Fin n → ℝ => Finset.univ.sup' Finset.univ_nonempty
    fun i => l i * u i (X ω)
  exact Continuous.finset_sup'_apply _ fun i _ => (continuous_apply i).mul continuous_const

/-! ### The events A_i^λ -/

theorem A_meas (hS : Setting μ X M u) (l : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (A u l X i) := by
  have hV := Vmax_meas hS l
  have h1 : MeasurableSet {ω | l i * u i (X ω) = Vmax u l X ω} :=
    measurableSet_eq_fun ((hS.u_meas i).const_mul _) hV
  have h2 : MeasurableSet {ω | ∀ j, j < i → l j * u j (X ω) < Vmax u l X ω} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hji : j < i
    · simpa [hji] using measurableSet_lt ((hS.u_meas j).const_mul (l j)) hV
    · simp [hji]
  exact h1.inter h2

theorem A_part (l : Fin n → ℝ) (ω : Ω) : ∃! i, ω ∈ A u l X i := by
  classical
  let S := Finset.univ.filter fun i => l i * u i (X ω) = Vmax u l X ω
  have hS : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n))
      (fun i => l i * u i (X ω))
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.symm⟩⟩
  have hmem : ω ∈ A u l X (S.min' hS) := by
    refine ⟨(Finset.mem_filter.1 (S.min'_mem hS)).2, fun j hj => ?_⟩
    refine lt_of_le_of_ne (le_Vmax l ω j) fun he => ?_
    have : S.min' hS ≤ j := S.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
    exact absurd hj (not_lt.2 this)
  refine ⟨S.min' hS, hmem, fun y hy => ?_⟩
  rcases lt_trichotomy y (S.min' hS) with h | h | h
  · exact absurd hy.1 (hmem.2 y h).ne
  · exact h
  · exact absurd hmem.1 (hy.2 _ h).ne

theorem A_win {l : Fin n → ℝ} {i : Fin n} {ω : Ω} (h : ω ∈ A u l X i) :
    Vmax u l X ω = l i * u i (X ω) := h.1.symm

theorem A_zero (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) {i : Fin n}
    (hli : l i = 0) {ω : Ω} (h : ω ∈ A u l X i) : X ω = 0 := by
  by_contra hne
  have hp : 0 < X ω := lt_of_le_of_ne (hS.X_nonneg ω) (Ne.symm hne)
  have := Vmax_pos hS hl hp
  rw [A_win h, hli, zero_mul] at this
  exact lt_irrefl _ this

theorem sum_indicator_A (l : Fin n → ℝ) (ω : Ω) :
    ∑ i, (A u l X i).indicator (Vmax u l X) ω = Vmax u l X ω := by
  obtain ⟨k, hk, huniq⟩ := A_part (u := u) (X := X) l ω
  rw [Fintype.sum_eq_single k]
  · simp [Set.indicator_of_mem hk]
  · intro j hj
    exact Set.indicator_of_notMem (fun h => hj (huniq j h)) _

/-! ### The price Q^λ -/

theorem integral_Q (μ : Measure Ω) (X V : Ω → ℝ) (hqm : Measurable (q X V))
    (hqn : ∀ ω, 0 ≤ q X V ω) (Y : Ω → ℝ) :
    ∫ ω, Y ω ∂(Q μ X V) = (∫ ω, q X V ω * Y ω ∂μ) / ∫ ω, q X V ω ∂μ := by
  have hd : 0 ≤ ∫ ω, q X V ω ∂μ := integral_nonneg hqn
  have hnorm (ω : Ω) : 0 ≤ q X V ω / ∫ x, q X V x ∂μ := div_nonneg (hqn ω) hd
  unfold Q
  rw [integral_withDensity_eq_integral_toReal_smul ((hqm.div_const _).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hnorm _), smul_eq_mul, div_mul_eq_mul_div, integral_div]

theorem q_meas (hS : Setting μ X M u) (l : Fin n → ℝ) : Measurable (q X (Vmax u l X)) :=
  (Vmax_meas hS l).div hS.X_meas

theorem q_nonneg (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (ω : Ω) :
    0 ≤ q X (Vmax u l X) ω :=
  div_nonneg (Vmax_nonneg hS hl ω) (hS.X_nonneg ω)

theorem q_le (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (ω : Ω) :
    q X (Vmax u l X) ω ≤ Dnd u M := by
  have hD : 0 ≤ Dnd u M := Finset.sum_nonneg fun j _ =>
    div_nonneg ((hS.hu j).nonneg (hS.u_zero j) hS.M_pos.le) hS.M_pos.le
  rcases (hS.X_nonneg ω).eq_or_lt with h | h
  · simpa [q, ← h] using hD
  · exact (div_le_iff₀ h).2 (Vmax_le_mul hS hl ω)

theorem q_mul_X (hS : Setting μ X M u) (l : Fin n → ℝ) (ω : Ω) :
    q X (Vmax u l X) ω * X ω = Vmax u l X ω := by
  rcases (hS.X_nonneg ω).eq_or_lt with h | h
  · rw [← h, mul_zero, Vmax_of_X0 hS l h.symm]
  · exact div_mul_cancel₀ _ h.ne'

theorem q_mul_J (hS : Setting μ X M u) (l : Fin n → ℝ) (i : Fin n) (ω : Ω) :
    q X (Vmax u l X) ω * J X (A u l X i) ω = (A u l X i).indicator (Vmax u l X) ω := by
  by_cases h : ω ∈ A u l X i
  · simp only [J, Set.indicator_of_mem h]; exact q_mul_X hS l ω
  · simp [J, Set.indicator_of_notMem h]

variable [IsProbabilityMeasure μ]

theorem bdd_int {F : Ω → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ B) :
    Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable B hB

theorem V_int (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) :
    Integrable (Vmax u l X) μ :=
  bdd_int (Vmax_meas hS l) (Eventually.of_forall (abs_Vmax_le hS hl))

theorem c_pos (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) :
    0 < ∫ ω, Vmax u l X ω ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (Vmax_nonneg hS hl) (V_int hS hl)).2
  apply pos_iff_ne_zero.mpr
  exact fun h => hS.X_pos (measure_mono_null (fun ω hw => (Vmax_pos hS hl hw).ne') h)

theorem d_pos (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) :
    0 < ∫ ω, q X (Vmax u l X) ω ∂μ := by
  have hqi : Integrable (q X (Vmax u l X)) μ :=
    bdd_int (q_meas hS l) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg hS hl ω)]; exact q_le hS hl ω)
  apply (integral_pos_iff_support_of_nonneg (q_nonneg hS hl) hqi).2
  apply pos_iff_ne_zero.mpr
  exact fun h => hS.X_pos (measure_mono_null (fun ω hw =>
    (div_pos (Vmax_pos hS hl hw) hw).ne') h)

theorem f_eq (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (i : Fin n) :
    f μ X u l i = (∫ ω, (A u l X i).indicator (Vmax u l X) ω ∂μ) / ∫ ω, Vmax u l X ω ∂μ := by
  unfold f
  rw [integral_Q μ X _ (q_meas hS l) (q_nonneg hS hl),
    integral_Q μ X _ (q_meas hS l) (q_nonneg hS hl),
    div_div_div_cancel_right₀ (d_pos hS hl).ne']
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun ω => q_mul_J hS l i ω)
  · exact integral_congr_ae (Eventually.of_forall fun ω => q_mul_X hS l ω)

theorem g_eq (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n))
    (ξ : Fin n → Ω → ℝ) (i : Fin n) :
    g μ X u ξ l i = (∫ ω, Vmax u l X ω * (ξ i ω / X ω) ∂μ) / ∫ ω, Vmax u l X ω ∂μ := by
  unfold g
  rw [integral_Q μ X _ (q_meas hS l) (q_nonneg hS hl),
    integral_Q μ X _ (q_meas hS l) (q_nonneg hS hl),
    div_div_div_cancel_right₀ (d_pos hS hl).ne']
  congr 1
  · exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [q]; ring)
  · exact integral_congr_ae (Eventually.of_forall fun ω => q_mul_X hS l ω)

/-! ### Endowment ratios -/

theorem ratio_bound {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (hξ : Alloc μ X ξ) (i : Fin n) :
    ∀ᵐ ω ∂μ, 0 ≤ ξ i ω / X ω ∧ ξ i ω / X ω ≤ 1 := by
  filter_upwards [ae_all_iff.2 hξ.2.1, hξ.2.2] with ω h0 hs
  have hle : ξ i ω ≤ X ω := by
    rw [← hs]
    exact Finset.single_le_sum (f := fun j => ξ j ω) (fun j _ => h0 j) (Finset.mem_univ i)
  refine ⟨div_nonneg (h0 i) (hS.X_nonneg ω), ?_⟩
  rcases (hS.X_nonneg ω).eq_or_lt with h | h
  · simp [← h]
  · exact (div_le_one h).2 hle

theorem G_bound {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (hξ : Alloc μ X ξ)
    {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (i : Fin n) :
    ∀ᵐ ω ∂μ, ‖Vmax u l X ω * (ξ i ω / X ω)‖ ≤ Bnd u M := by
  filter_upwards [ratio_bound hS hξ i] with ω h
  rw [norm_mul, Real.norm_eq_abs (ξ i ω / X ω), abs_of_nonneg h.1]
  calc ‖Vmax u l X ω‖ * (ξ i ω / X ω) ≤ ‖Vmax u l X ω‖ * 1 :=
        mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)
    _ ≤ Bnd u M := by rw [mul_one]; exact abs_Vmax_le hS hl ω

theorem G_int {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (hξ : Alloc μ X ξ)
    {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (i : Fin n) :
    Integrable (fun ω => Vmax u l X ω * (ξ i ω / X ω)) μ :=
  bdd_int ((Vmax_meas hS l).mul ((hξ.1 i).div hS.X_meas)) (G_bound hS hξ hl i)

theorem N_int (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (i : Fin n) :
    Integrable ((A u l X i).indicator (Vmax u l X)) μ :=
  (V_int hS hl).indicator (A_meas hS l i)

/-! ### Maps into the simplex, zero-weight condition -/

theorem f_maps (hS : Setting μ X M u) : MapsTo (f μ X u) (Δ (Fin n)) (Δ (Fin n)) := by
  intro l hl
  have hc := c_pos (μ := μ) hS hl
  refine ⟨fun i => ?_, ?_⟩
  · rw [f_eq hS hl]
    exact div_nonneg (integral_nonneg fun ω =>
      Set.indicator_nonneg (fun ω _ => Vmax_nonneg hS hl ω) ω) hc.le
  · simp_rw [f_eq hS hl]
    rw [← Finset.sum_div, ← integral_finsetSum _ (fun i _ => N_int hS hl i)]
    simp_rw [sum_indicator_A]
    exact div_self hc.ne'

theorem f_zero (hS : Setting μ X M u) :
    ∀ l ∈ Δ (Fin n), ∀ i, l i = 0 → f μ X u l i = 0 := by
  intro l hl i hli
  rw [f_eq hS hl]
  have h0 : (A u l X i).indicator (Vmax u l X) = fun _ => 0 := by
    funext ω
    by_cases h : ω ∈ A u l X i
    · rw [Set.indicator_of_mem h, Vmax_of_X0 hS l (A_zero hS hl hli h)]
    · exact Set.indicator_of_notMem h _
  rw [h0, integral_zero, zero_div]

theorem g_maps {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (hξ : Alloc μ X ξ) :
    MapsTo (g μ X u ξ) (Δ (Fin n)) (Δ (Fin n)) := by
  intro l hl
  have hc := c_pos (μ := μ) hS hl
  refine ⟨fun i => ?_, ?_⟩
  · rw [g_eq hS hl]
    refine div_nonneg (integral_nonneg_of_ae ?_) hc.le
    filter_upwards [ratio_bound hS hξ i] with ω h
    exact mul_nonneg (Vmax_nonneg hS hl ω) h.1
  · simp_rw [g_eq hS hl]
    rw [← Finset.sum_div, ← integral_finsetSum _ (fun i _ => G_int hS hξ hl i)]
    rw [integral_congr_ae (g := Vmax u l X) ?_]
    · exact div_self hc.ne'
    filter_upwards [hξ.2.2] with ω hs
    rw [← Finset.mul_sum, ← Finset.sum_div, hs]
    rcases (hS.X_nonneg ω).eq_or_lt with h | h
    · rw [Vmax_of_X0 hS l h.symm, zero_mul]
    · rw [div_self h.ne', mul_one]

/-! ### Continuity -/

theorem c_cont (hS : Setting μ X M u) :
    ContinuousOn (fun l => ∫ ω, Vmax u l X ω ∂μ) (Δ (Fin n)) :=
  continuousOn_of_dominated (fun l _ => (Vmax_meas hS l).aestronglyMeasurable)
    (fun l hl => Eventually.of_forall (abs_Vmax_le hS hl)) (integrable_const _)
    (Eventually.of_forall fun ω => (Vmax_cont ω).continuousOn)

theorem G_cont {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (hξ : Alloc μ X ξ) (i : Fin n) :
    ContinuousOn (fun l => ∫ ω, Vmax u l X ω * (ξ i ω / X ω) ∂μ) (Δ (Fin n)) :=
  continuousOn_of_dominated
    (fun l _ => ((Vmax_meas hS l).mul ((hξ.1 i).div hS.X_meas)).aestronglyMeasurable)
    (fun l hl => G_bound hS hξ hl i) (integrable_const _)
    (Eventually.of_forall fun ω => ((Vmax_cont ω).mul continuous_const).continuousOn)

/-- Under (NT), for a fixed `λ₀ ∈ Δ`, almost every `ω` has a unique maximiser at `λ₀`, so the
integrand `1_{A_i^λ} V_λ(X)` is continuous in `λ` at `λ₀`. -/
theorem ae_contAt (hS : Setting μ X M u) (hNT : NT μ X u) {l₀ : Fin n → ℝ}
    (hl₀ : l₀ ∈ Δ (Fin n)) (i : Fin n) :
    ∀ᵐ ω ∂μ, ContinuousAt (fun l => (A u l X i).indicator (Vmax u l X) ω) l₀ := by
  classical
  let T : Set ℝ := ⋃ j, ⋃ k,
    {x | 0 ≤ x ∧ j ≠ k ∧ 0 < l₀ j ∧ 0 < l₀ k ∧ l₀ j * u j x = l₀ k * u k x}
  have hT : T.Finite := Set.finite_iUnion fun j => Set.finite_iUnion fun k => by
    by_cases h : j ≠ k ∧ 0 < l₀ j ∧ 0 < l₀ k
    · exact (hNT.1 l₀ hl₀ j k h.1 h.2.1 h.2.2).subset fun x hx => ⟨hx.1, hx.2.2.2.2⟩
    · exact Set.finite_empty.subset fun x hx => absurd ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩ h
  have hnull : μ (X ⁻¹' T) = 0 := by
    rw [← Set.biUnion_preimage_singleton]
    exact (measure_biUnion_null_iff hT.countable).2 fun x _ => hNT.2 x
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  rcases (hS.X_nonneg ω).eq_or_lt with hx0 | hx
  · have : (fun l => (A u l X i).indicator (Vmax u l X) ω) = fun _ => 0 := by
      funext l
      by_cases h : ω ∈ A u l X i
      · rw [Set.indicator_of_mem h, Vmax_of_X0 hS l hx0.symm]
      · exact Set.indicator_of_notMem h _
    rw [this]; exact continuousAt_const
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n))
    (fun j => l₀ j * u j (X ω))
  have hk' : Vmax u l₀ X ω = l₀ k * u k (X ω) := hk
  have hVp := Vmax_pos hS hl₀ hx
  have hposof : ∀ j, l₀ j * u j (X ω) = Vmax u l₀ X ω → 0 < l₀ j := by
    intro j hj
    refine lt_of_le_of_ne (hl₀.1 j) fun h => ?_
    rw [← h, zero_mul] at hj
    linarith
  have hkpos := hposof k hk'.symm
  have hstrict : ∀ j, j ≠ k → l₀ j * u j (X ω) < l₀ k * u k (X ω) := by
    intro j hj
    refine lt_of_le_of_ne (hk' ▸ le_Vmax l₀ ω j) fun he => hω ?_
    have hjpos := hposof j (he.trans hk'.symm)
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨k, ⟨hS.X_nonneg ω, hj, hjpos, hkpos, he⟩⟩⟩
  have hev : ∀ᶠ l in 𝓝 l₀, ∀ j, j ≠ k → l j * u j (X ω) < l k * u k (X ω) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j = k
    · exact Eventually.of_forall fun _ h => absurd hj h
    · have h1 : ContinuousAt (fun l : Fin n → ℝ => l j * u j (X ω)) l₀ :=
        ((continuous_apply j).mul continuous_const).continuousAt
      have h2 : ContinuousAt (fun l : Fin n → ℝ => l k * u k (X ω)) l₀ :=
        ((continuous_apply k).mul continuous_const).continuousAt
      exact (h1.eventually_lt h2 (hstrict j hj)).mono fun _ h _ => h
  have heq : (fun l => (A u l X i).indicator (Vmax u l X) ω) =ᶠ[𝓝 l₀]
      fun l => if i = k then l k * u k (X ω) else 0 := by
    filter_upwards [hev] with l hl
    have hVl : Vmax u l X ω = l k * u k (X ω) := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) (le_Vmax l ω k)
      by_cases hj : j = k
      · rw [hj]
      · exact (hl j hj).le
    by_cases hik : i = k
    · subst hik
      have hmem : ω ∈ A u l X i :=
        ⟨hVl.symm, fun j hj => by rw [hVl]; exact hl j (ne_of_lt hj)⟩
      simp [Set.indicator_of_mem hmem, hVl]
    · have hnm : ω ∉ A u l X i := fun h => by
        have := h.1
        rw [hVl] at this
        exact (hl i hik).ne this
      simp [Set.indicator_of_notMem hnm, hik]
  refine ContinuousAt.congr_of_eventuallyEq ?_ heq
  by_cases hik : i = k
  · simp only [hik, ite_true]
    exact ((continuous_apply k).mul continuous_const).continuousAt
  · simp only [hik, ite_false]
    exact continuousAt_const

theorem N_cont (hS : Setting μ X M u) (hNT : NT μ X u) (i : Fin n) :
    ContinuousOn (fun l => ∫ ω, (A u l X i).indicator (Vmax u l X) ω ∂μ) (Δ (Fin n)) := by
  intro l₀ hl₀
  refine continuousWithinAt_of_dominated (bound := fun _ => Bnd u M)
    (Eventually.of_forall fun l =>
      ((Vmax_meas hS l).indicator (A_meas hS l i)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun l hl => Eventually.of_forall fun ω =>
      (norm_indicator_le_norm_self _ _).trans (abs_Vmax_le hS hl ω))
    (integrable_const _) ?_
  filter_upwards [ae_contAt hS hNT hl₀ i] with ω hω
  exact hω.continuousWithinAt

theorem f_cont (hS : Setting μ X M u) (hNT : NT μ X u) :
    ContinuousOn (f μ X u) (Δ (Fin n)) := by
  refine continuousOn_pi.2 fun i => ?_
  refine ((N_cont hS hNT i).div (c_cont hS) fun l hl => (c_pos hS hl).ne').congr ?_
  intro l hl
  exact f_eq hS hl i

theorem g_cont {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (hξ : Alloc μ X ξ) :
    ContinuousOn (g μ X u ξ) (Δ (Fin n)) := by
  refine continuousOn_pi.2 fun i => ?_
  refine ((G_cont hS hξ i).div (c_cont hS) fun l hl => (c_pos hS hl).ne').congr ?_
  intro l hl
  exact g_eq hS hl ξ i

/-- The fixed point: some `λ ∈ Δ` with `f(λ) = g(λ)` (Brouwer, proved, via EqEuT2aBrouwer). -/
theorem exists_fg {ξ : Fin n → Ω → ℝ} (hS : Setting μ X M u) (hNT : NT μ X u)
    (hξ : Alloc μ X ξ) : ∃ l ∈ Δ (Fin n), f μ X u l = g μ X u ξ l :=
  EqEuT2aBrouwer.balance (f μ X u) (g μ X u ξ) (f_maps hS) (g_maps hS hξ)
    (f_cont hS hNT) (g_cont hS hξ) (f_zero hS)

end setting

#print axioms f_cont
#print axioms g_cont
#print axioms exists_fg

end EqEuT2aFull
