/-
eq:eu:T2b (existence with ties and atoms). APPROACH/claims/eq.tex, Section eq:eu; proof
APPROACH/proofs/eq.tex, section eqP:eu ("Proof of Theorem eq:eu:T2b").

(a) Claim. Assume ER and (Hu) for every agent; X may have atoms (also at 0) and utilities may
coincide. For every n ≥ 2 and every ξ ∈ 𝒜_n(X) a competitive equilibrium exists, of the form
(X 1_{A_1}, …, X 1_{A_n}, Q^λ) with (A_i) a partition and A_i ∩ {X > 0} ⊆ {λ_i u_i(X) = V_λ(X)}.

(b) Lean definitions against the document. Economy, (Hu), 𝒜_n(X), V_λ, Q^λ, J X A = X 1_A and the
competitive equilibrium `IsCE` are reused unchanged from the lead-verified eq:eu:T2a development
(t2a/EqEuT2aCore.lean, t2a/EqEuS4.lean, t2a/eq_eu_T2a.lean); see the docstring of eq_eu_T2a.lean.
* ER = `ER μ X U`: `U` is a random variable (measurable), independent of `X`
  (`ProbabilityTheory.IndepFun X U μ`), with law uniform on [0,1] (`μ.map U = Leb|[0,1]`).
* No (NT): atoms of X (also at 0) and coinciding utilities are allowed (nothing is assumed).
* The conclusion of `T2b`: `λ ∈ Δ_n`, a measurable partition `A` of Ω (every ω lies in exactly one
  `A i`), `ω ∈ A i ∧ X ω > 0 → λ_i u_i(X ω) = V_λ(X ω)`, and `IsCE μ X u ξ (X 1_{A_i})_i Q^λ`.

Proof route (as in the document): the income correspondence F on Δ_n (EqEuT2bCorr.lean: convex,
non-empty values in Δ_n, closed graph, F_i = 0 when λ_i = 0) and the continuous endowment-income
map g (t2a: g_cont, g_maps) give, by the external Kakutani theorem (EqEuT2bKak.balance_kakutani,
from FixedPointTheorems.kakutani), a λ with g(λ) ∈ F(λ). The tie split is realised with the
uniform U of ER (`realize`: A_i = {Σ_{j<i} π_j(X) ≤ U < Σ_{j≤i} π_j(X)}, π(x) = w(M(λ, x)); by
independence E[V_λ(X) 1_{A_i}] = E[V_λ(X) π_i(X)], `indep_Ico`), and Proposition eq:eu:S4
(t2a/EqEuS4.equilibrium) gives the equilibrium.

(c) Differences.
* As in t2a: X is a fixed representative with 0 ≤ X ≤ M at every ω (document: almost surely);
  `[NeZero n]` is an instance argument (follows from n ≥ 2). The partition is pointwise (stronger).
* ER is stated as above (uniform law on [0,1] as `volume.restrict (Icc 0 1)`).
No hypothesis assumes a fixed point, an equilibrium or budget balance.
-/
import eq_eu_T2a
import EqEuT2bCorr

open MeasureTheory Filter Set Topology ProbabilityTheory

set_option linter.unusedSectionVars false

namespace EqEuT2bFull

open EqEuS4 (J q Vmax Q)
open EqEuT2a (Δ)
open EqEuT2aFull

variable {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]

/-- Assumption ER: a random variable `U`, uniform on `[0,1]` and independent of `X`. -/
def ER (μ : Measure Ω) (X U : Ω → ℝ) : Prop :=
  Measurable U ∧ IndepFun X U μ ∧ μ.map U = volume.restrict (Icc (0:ℝ) 1)

/-- Independence computation: `E[h(X) 1{a(X) ≤ U < b(X)}] = E[h(X) (b(X) - a(X))]`. -/
theorem indep_Ico {μ : Measure Ω} [IsProbabilityMeasure μ] {X U : Ω → ℝ} (hXm : Measurable X)
    (hER : ER μ X U) (h a b : ℝ → ℝ) (hh : Measurable h) (ha : Measurable a) (hb : Measurable b)
    {C : ℝ} (hC : ∀ x, |h x| ≤ C) (ha0 : ∀ x, 0 ≤ a x) (hab : ∀ x, a x ≤ b x)
    (hb1 : ∀ x, b x ≤ 1) :
    ∫ ω, {ω | a (X ω) ≤ U ω ∧ U ω < b (X ω)}.indicator (fun ω => h (X ω)) ω ∂μ =
      ∫ ω, h (X ω) * (b (X ω) - a (X ω)) ∂μ := by
  obtain ⟨hUm, hind, hmap⟩ := hER
  let G : ℝ × ℝ → ℝ := {p : ℝ × ℝ | a p.1 ≤ p.2 ∧ p.2 < b p.1}.indicator (fun p => h p.1)
  have hGs : MeasurableSet {p : ℝ × ℝ | a p.1 ≤ p.2 ∧ p.2 < b p.1} :=
    (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst))
  have hGm : Measurable G := (hh.comp measurable_fst).indicator hGs
  have hpair : Measurable (fun ω => (X ω, U ω)) := hXm.prodMk hUm
  have hL : ∫ ω, {ω | a (X ω) ≤ U ω ∧ U ω < b (X ω)}.indicator (fun ω => h (X ω)) ω ∂μ =
      ∫ ω, G (X ω, U ω) ∂μ := by
    congr 1
  have : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hGi : Integrable G ((μ.map X).prod (volume.restrict (Icc (0:ℝ) 1))) :=
    Integrable.of_bound hGm.aestronglyMeasurable C (Eventually.of_forall fun p =>
      (norm_indicator_le_norm_self _ _).trans (by rw [Real.norm_eq_abs]; exact hC p.1))
  rw [hL, ← integral_map hpair.aemeasurable hGm.aestronglyMeasurable,
    (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hUm.aemeasurable).1 hind, hmap,
    integral_prod G hGi]
  have hin : ∀ x, ∫ t, G (x, t) ∂(volume.restrict (Icc (0:ℝ) 1)) = h x * (b x - a x) := by
    intro x
    have hG : (fun t => G (x, t)) = (Ico (a x) (b x)).indicator (fun _ => h x) := by
      funext t
      simp only [G, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ico]
    rw [hG, integral_indicator_const _ measurableSet_Ico, measureReal_def,
      Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.2 (Ico_subset_Icc_self.trans (Icc_subset_Icc (ha0 x) (hb1 x))),
      Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 (hab x)), smul_eq_mul, mul_comm]
  simp_rw [hin]
  exact integral_map hXm.aemeasurable (hh.mul (hb.sub ha)).aestronglyMeasurable

/-- Partition of `[0,1)` into consecutive intervals of lengths `P_0, …, P_{n-1}`. -/
theorem interval_part (P : Fin n → ℝ) (hP : ∀ j, 0 ≤ P j) (hs : ∑ j, P j = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃! i, (∑ j ∈ Finset.Iio i, P j) ≤ t ∧ t < ∑ j ∈ Finset.Iic i, P j := by
  classical
  let T := Finset.univ.filter fun i => t < ∑ j ∈ Finset.Iic i, P j
  have hlast : Finset.Iic (Finset.univ.max' (Finset.univ_nonempty (α := Fin n))) =
      (Finset.univ : Finset (Fin n)) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    exact Finset.le_max' _ j (Finset.mem_univ j)
  have hT : T.Nonempty := ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hlast, hs]; exact ht1⟩⟩
  have hi0 : t < ∑ j ∈ Finset.Iic (T.min' hT), P j := (Finset.mem_filter.1 (T.min'_mem hT)).2
  have hmono : ∀ a b : Fin n, a < b → ∑ j ∈ Finset.Iic a, P j ≤ ∑ j ∈ Finset.Iio b, P j :=
    fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_Iio.2 (lt_of_le_of_lt (Finset.mem_Iic.1 hj) hab))
      (fun j _ _ => hP j)
  have hlo : ∑ j ∈ Finset.Iio (T.min' hT), P j ≤ t := by
    by_contra hcon
    push Not at hcon
    by_cases he : (Finset.Iio (T.min' hT)).Nonempty
    · have hk : (Finset.Iio (T.min' hT)).max' he < T.min' hT :=
        Finset.mem_Iio.1 ((Finset.Iio (T.min' hT)).max'_mem he)
      have hIic : Finset.Iic ((Finset.Iio (T.min' hT)).max' he) = Finset.Iio (T.min' hT) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_Iio]
        exact ⟨fun h => lt_of_le_of_lt h hk,
          fun h => (Finset.Iio (T.min' hT)).le_max' j (Finset.mem_Iio.2 h)⟩
      have hkT : (Finset.Iio (T.min' hT)).max' he ∈ T :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hIic]; exact hcon⟩
      exact absurd (T.min'_le _ hkT) (not_le.2 hk)
    · rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.sum_empty] at hcon
      linarith
  refine ⟨T.min' hT, ⟨hlo, hi0⟩, fun i hi => ?_⟩
  rcases lt_trichotomy i (T.min' hT) with h | h | h
  · exact absurd (T.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2⟩)) (not_le.2 h)
  · exact h
  · linarith [hmono (T.min' hT) i h, hi.1]

/-- The tie-splitting weights `π_j(x) = w(M(λ, x))_j`. -/
noncomputable def Pw (u : Fin n → ℝ → ℝ) (l : Fin n → ℝ) (w : Finset (Fin n) → Fin n → ℝ)
    (j : Fin n) (x : ℝ) : ℝ := w (Ms u l x) j

noncomputable def lo (u : Fin n → ℝ → ℝ) (l : Fin n → ℝ) (w : Finset (Fin n) → Fin n → ℝ)
    (i : Fin n) (x : ℝ) : ℝ := ∑ j ∈ Finset.Iio i, Pw u l w j x

noncomputable def hi (u : Fin n → ℝ → ℝ) (l : Fin n → ℝ) (w : Finset (Fin n) → Fin n → ℝ)
    (i : Fin n) (x : ℝ) : ℝ := ∑ j ∈ Finset.Iic i, Pw u l w j x

variable {μ : Measure Ω} {X : Ω → ℝ} {M : ℝ} {u : Fin n → ℝ → ℝ}

theorem Pw_meas (hS : Setting μ X M u) (l : Fin n → ℝ) (w : Finset (Fin n) → Fin n → ℝ)
    (j : Fin n) : Measurable (Pw u l w j) := by
  have : Pw u l w j = fun x => ∑ S, {x | Ms u l x = S}.indicator (fun _ => w S j) x := by
    funext x
    rw [Fintype.sum_eq_single (Ms u l x)]
    · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | Ms u l y = Ms u l x} from rfl)]
      rfl
    · intro S hS
      exact Set.indicator_of_notMem (fun h => hS h.symm) _
  rw [this]
  exact Finset.measurable_sum _ fun S _ => measurable_const.indicator (measSet_Ms hS l S)

theorem hi_eq (l : Fin n → ℝ) (w : Finset (Fin n) → Fin n → ℝ) (i : Fin n) (x : ℝ) :
    hi u l w i x = lo u l w i x + Pw u l w i x := by
  unfold hi lo
  rw [← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self, add_comm]

theorem vm_bound (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) {y : ℝ}
    (hy0 : 0 ≤ y) (hyM : y ≤ M) : |vm u l y| ≤ Bnd u M := by
  have hu (i : Fin n) : 0 ≤ ub u i y := by
    simp only [ub, max_eq_left hy0]; exact (hS.hu i).nonneg (hS.u_zero i) hy0
  obtain ⟨j, hj⟩ := exists_max (u := u) l y
  have h0 : 0 ≤ vm u l y := hj ▸ mul_nonneg (hl.1 j) (hu j)
  rw [abs_of_nonneg h0]
  apply Finset.sup'_le
  intro i _
  have h1 : u i y ≤ u i M := (hS.hu i).mono (hS.u_zero i) hy0 hS.M_pos.le hyM
  have h3 : u i M ≤ Bnd u M :=
    Finset.single_le_sum (f := fun j => u j M)
      (fun j _ => (hS.hu j).nonneg (hS.u_zero j) hS.M_pos.le) (Finset.mem_univ i)
  have h2 := hu i
  simp only [ub, max_eq_left hy0] at h2 ⊢
  calc l i * u i y ≤ 1 * u i y := mul_le_mul_of_nonneg_right (Δ_le_one hl i) h2
    _ ≤ Bnd u M := by linarith

variable [IsProbabilityMeasure μ]

/-- Realisation of a tie split with the uniform variable of ER. -/
theorem realize (hS : Setting μ X M u) {U : Ω → ℝ} (hER : ER μ X U) {l : Fin n → ℝ}
    (hl : l ∈ Δ (Fin n)) {w : Finset (Fin n) → Fin n → ℝ} (hw : ∀ S, Adm S (w S)) :
    ∃ A : Fin n → Set Ω, (∀ i, MeasurableSet (A i)) ∧ (∀ ω, ∃! i, ω ∈ A i) ∧
      (∀ i ω, ω ∈ A i → 0 < X ω → Vmax u l X ω = l i * u i (X ω)) ∧
      ∀ i, ∫ ω, (A i).indicator (Vmax u l X) ω ∂μ =
        ∑ S, w S i * ∫ ω, (E u X l S).indicator (Vmax u l X) ω ∂μ := by
  classical
  have hUm : Measurable U := hER.1
  have hmap := hER.2.2
  let A : Fin n → Set Ω := fun i =>
    {ω | U ω ∈ Ico (0:ℝ) 1 ∧ lo u l w i (X ω) ≤ U ω ∧ U ω < hi u l w i (X ω)} ∪
      {ω | U ω ∉ Ico (0:ℝ) 1 ∧ ω ∈ EqEuT2aFull.A u l X i}
  have hPn : ∀ j x, 0 ≤ Pw u l w j x := fun j x => (hw _).1 j
  have hPs : ∀ x, ∑ j, Pw u l w j x = 1 := fun x => (hw _).2.2 (Ms_nonempty l x)
  have hlo_m : ∀ i, Measurable (lo u l w i) := fun i =>
    Finset.measurable_sum _ fun j _ => Pw_meas hS l w j
  have hhi_m : ∀ i, Measurable (hi u l w i) := fun i =>
    Finset.measurable_sum _ fun j _ => Pw_meas hS l w j
  have hlo0 : ∀ i x, 0 ≤ lo u l w i x := fun i x => Finset.sum_nonneg fun j _ => hPn j x
  have hlohi : ∀ i x, lo u l w i x ≤ hi u l w i x := fun i x => by
    rw [hi_eq]; linarith [hPn i x]
  have hhi1 : ∀ i x, hi u l w i x ≤ 1 := fun i x => by
    rw [← hPs x]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hPn j x)
  refine ⟨A, fun i => ?_, fun ω => ?_, fun i ω hω hx => ?_, fun i => ?_⟩
  · exact ((hUm measurableSet_Ico).inter ((measurableSet_le ((hlo_m i).comp hS.X_meas) hUm).inter
      (measurableSet_lt hUm ((hhi_m i).comp hS.X_meas)))).union
      ((hUm measurableSet_Ico).compl.inter (A_meas hS l i))
  · by_cases hU : U ω ∈ Ico (0:ℝ) 1
    · obtain ⟨i, hi', huniq⟩ := interval_part (fun j => Pw u l w j (X ω)) (fun j => hPn j _)
        (hPs _) hU.1 hU.2
      refine ⟨i, Or.inl ⟨hU, hi'⟩, fun j hj => ?_⟩
      rcases hj with hj | hj
      · exact huniq j hj.2
      · exact absurd hU hj.1
    · obtain ⟨i, hi', huniq⟩ := A_part (u := u) (X := X) l ω
      refine ⟨i, Or.inr ⟨hU, hi'⟩, fun j hj => ?_⟩
      rcases hj with hj | hj
      · exact absurd hj.1 hU
      · exact huniq j hj.2
  · rcases hω with ⟨_, hlo, hhi⟩ | ⟨_, hA⟩
    · have hpos : 0 < Pw u l w i (X ω) := by
        rw [hi_eq] at hhi; linarith
      have hmem : i ∈ Ms u l (X ω) := by
        by_contra hni
        have h0 : Pw u l w i (X ω) = 0 := (hw (Ms u l (X ω))).2.1 i hni
        linarith
      rw [Vmax_eq_vm hS, ← mem_Ms.1 hmem, ub_eq hS]
    · exact A_win hA
  · -- U ∈ [0,1) almost surely
    have hnull : μ {ω | U ω ∉ Ico (0:ℝ) 1} = 0 := by
      have he : {ω | U ω ∉ Ico (0:ℝ) 1} = U ⁻¹' (Ico (0:ℝ) 1)ᶜ := rfl
      rw [he, ← Measure.map_apply hUm measurableSet_Ico.compl, hmap,
        Measure.restrict_apply measurableSet_Ico.compl]
      refine measure_mono_null (fun t ht => ?_) (Real.volume_singleton (a := 1))
      obtain ⟨h1, h2⟩ := ht
      have h1' : ¬ (0 ≤ t ∧ t < 1) := h1
      have h2' : 0 ≤ t ∧ t ≤ 1 := h2
      show t = 1
      by_contra hne
      exact h1' ⟨h2'.1, lt_of_le_of_ne h2'.2 hne⟩
    let hV : ℝ → ℝ := fun x => vm u l (max 0 (min x M))
    have hVX : ∀ ω, hV (X ω) = Vmax u l X ω := fun ω => by
      simp only [hV, min_eq_left (hS.X_le ω), max_eq_right (hS.X_nonneg ω), Vmax_eq_vm hS]
    have hVm : Measurable hV :=
      (vm_meas hS l).comp (measurable_const.max (measurable_id.min measurable_const))
    have hVb : ∀ x, |hV x| ≤ Bnd u M := fun x =>
      vm_bound hS hl (le_max_left _ _) (max_le hS.M_pos.le (min_le_right _ _))
    have hae : (A i).indicator (Vmax u l X) =ᵐ[μ]
        {ω | lo u l w i (X ω) ≤ U ω ∧ U ω < hi u l w i (X ω)}.indicator (fun ω => hV (X ω)) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
      have hU : U ω ∈ Ico (0:ℝ) 1 := not_not.1 hω
      have hiff : ω ∈ A i ↔ (lo u l w i (X ω) ≤ U ω ∧ U ω < hi u l w i (X ω)) := by
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact h
          · exact absurd hU h
        · intro h
          exact Or.inl ⟨hU, h⟩
      by_cases h : lo u l w i (X ω) ≤ U ω ∧ U ω < hi u l w i (X ω)
      · rw [Set.indicator_of_mem (hiff.2 h),
          Set.indicator_of_mem (show ω ∈ {ω | lo u l w i (X ω) ≤ U ω ∧
            U ω < hi u l w i (X ω)} from h), hVX]
      · rw [Set.indicator_of_notMem (fun h' => h (hiff.1 h')),
          Set.indicator_of_notMem (show ω ∉ {ω | lo u l w i (X ω) ≤ U ω ∧
            U ω < hi u l w i (X ω)} from h)]
    rw [integral_congr_ae hae, indep_Ico hS.X_meas hER hV (lo u l w i) (hi u l w i) hVm
      (hlo_m i) (hhi_m i) hVb (hlo0 i) (hlohi i) (hhi1 i)]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun S _ => (IE_int hS hl S).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hVX]
    rw [hi_eq, add_sub_cancel_left]
    simp only [Pw]
    rw [Fintype.sum_eq_single (Ms u l (X ω))]
    · rw [Set.indicator_of_mem (show ω ∈ E u X l (Ms u l (X ω)) from rfl), mul_comm]
    · intro S hS'
      rw [Set.indicator_of_notMem (fun h => hS' h.symm), mul_zero]

/-- A measurable partition supported on maximisers with balanced budgets is a competitive
equilibrium (Proposition eq:eu:S4 from t2a, repackaged as `IsCE`; same argument as `ce_of_fg`). -/
theorem ce_of_partition (hS : Setting μ X M u) {ξ : Fin n → Ω → ℝ} {l : Fin n → ℝ}
    (hl : l ∈ Δ (Fin n)) (A : Fin n → Set Ω) (hAm : ∀ i, MeasurableSet (A i))
    (hpart : ∀ ω, ∃! i, ω ∈ A i)
    (hwin : ∀ i ω, ω ∈ A i → 0 < X ω → Vmax u l X ω = l i * u i (X ω))
    (hb : ∀ i, (∫ ω, (A i).indicator (Vmax u l X) ω ∂μ) =
      ∫ ω, Vmax u l X ω * (ξ i ω / X ω) ∂μ) :
    IsCE μ X u ξ (fun i => J X (A i)) (Q μ X (Vmax u l X)) := by
  have h := EqEuS4.equilibrium μ X ξ u l A M hS.M_pos hS.X_meas hS.X_nonneg hS.X_le
    hS.X_pos hl.1 hl.2 hS.u_zero (fun i => (hS.hu i).1)
    (fun i => (hS.hu i).chord (hS.u_zero i)) hAm hpart hwin hb
  dsimp only at h
  obtain ⟨hP, hac, hsum, hi⟩ := h
  refine ⟨⟨fun i => (hi i).1, fun i => Eventually.of_forall fun ω => ((hi i).2.1 ω).1,
    Eventually.of_forall hsum⟩, ⟨hP, hac⟩, fun i => ⟨(hi i).2.2.1.le, ?_⟩⟩
  intro Y hY hYae hbud
  let Y' : Ω → ℝ := fun ω => max 0 (min (Y ω) (X ω))
  have hY'm : Measurable Y' := measurable_const.max (hY.min hS.X_meas)
  have hYY : Y' =ᵐ[μ] Y := by
    filter_upwards [hYae] with ω h
    simp only [Y']
    rw [min_eq_left h.2, max_eq_right h.1]
  have h1 : (∫ ω, Y' ω ∂(Q μ X (Vmax u l X))) = ∫ ω, Y ω ∂(Q μ X (Vmax u l X)) :=
    integral_congr_ae (hac.ae_le hYY)
  have h2 : (∫ ω, u i (Y' ω) ∂μ) = ∫ ω, u i (Y ω) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hYY] with ω h
    rw [h]
  rw [← h2]
  exact (hi i).2.2.2 Y' hY'm (fun ω => le_max_left _ _)
    (fun ω => max_le (hS.X_nonneg ω) (min_le_right _ _)) (h1 ▸ hbud)

/-- **eq:eu:T2b.** Under ER and (Hu) for every agent (atoms of X, also at 0, and coinciding
utilities allowed), for every `n ≥ 2` and every `ξ ∈ 𝒜_n(X)` there are `λ ∈ Δ_n` and a measurable
partition `(A_i)` of Ω with `A_i ∩ {X > 0} ⊆ {λ_i u_i(X) = V_λ(X)}` such that
`(X 1_{A_1}, …, X 1_{A_n}, Q^λ)` is a competitive equilibrium. -/
theorem T2b (n : ℕ) [NeZero n] (_hn : 2 ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hXm : Measurable X) (hX : ∀ ω, 0 ≤ X ω) (hbdd : ∃ M, ∀ ω, X ω ≤ M)
    (hpos : μ {ω | 0 < X ω} ≠ 0) (U : Ω → ℝ) (hER : ER μ X U)
    (u : Fin n → ℝ → ℝ) (hu0 : ∀ i, u i 0 = 0) (hHu : ∀ i, Hu (u i))
    (ξ : Fin n → Ω → ℝ) (hξ : Alloc μ X ξ) :
    ∃ l ∈ Δ (Fin n), ∃ A : Fin n → Set Ω,
      (∀ i, MeasurableSet (A i)) ∧ (∀ ω, ∃! i, ω ∈ A i) ∧
      (∀ i ω, ω ∈ A i → 0 < X ω → l i * u i (X ω) = Vmax u l X ω) ∧
      IsCE μ X u ξ (fun i => J X (A i)) (Q μ X (Vmax u l X)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hS : Setting μ X (max M 1) u :=
    { X_meas := hXm, X_nonneg := hX, X_le := fun ω => (hM ω).trans (le_max_left _ _),
      M_pos := lt_of_lt_of_le one_pos (le_max_right _ _), X_pos := hpos,
      u_zero := hu0, hu := hHu }
  -- Kakutani: some λ with g(λ) ∈ F(λ)
  obtain ⟨l, hl, hgF⟩ := EqEuT2b.balance_kakutani (F μ X u) (g μ X u ξ)
    (g_maps hS hξ) (g_cont hS hξ) (fun l hl => F_sub hS hl) (fun l _ => F_convex l)
    (fun l _ => F_nonempty l) (F_closed hS) (fun l _ => F_zero hS)
  obtain ⟨w, hw, hgw⟩ := hgF
  -- realise the tie split with U
  obtain ⟨A, hAm, hpart, hwin, hbud⟩ := realize hS hER hl hw
  have hb : ∀ i, (∫ ω, (A i).indicator (Vmax u l X) ω ∂μ) =
      ∫ ω, Vmax u l X ω * (ξ i ω / X ω) ∂μ := by
    intro i
    have hgi := congrFun hgw i
    rw [g_eq hS hl] at hgi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mass] at hgi
    have hc := (c_pos hS hl).ne'
    rw [hbud i]
    rw [div_eq_iff hc] at hgi
    rw [hgi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    field_simp
  refine ⟨l, hl, A, hAm, hpart, fun i ω h hx => (hwin i ω h hx).symm, ?_⟩
  exact ce_of_partition hS hl A hAm hpart hwin hb

#print axioms indep_Ico
#print axioms realize
#print axioms ce_of_partition
#print axioms T2b

end EqEuT2bFull
