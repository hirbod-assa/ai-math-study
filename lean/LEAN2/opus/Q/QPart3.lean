/-
eq:ups:Q, module 6: part (iii) (and the H-RDU remark), plus the bundled statement.

(iii) Under ER, for distortion agents (u_i = id) with strictly concave weighting functions w_i,
every Pareto optimum is a jackpot allocation.  -> `part_iii`
Proof (proof file): with ER build `T = (T1, V)` such that law(X, T1, V) = law(X, Y) ⊗ Unif[0,1]
(Mathlib randomisation lemma for the kernel `condDistrib Y X ×ₖ const Unif`), and the jackpot
`Z_i = X 1{C_i ≤ V < C_{i+1}}` with `C_i = Σ_{j<i} T1_j / X`.  Then `S_{Z_i}(t) = E[Y_i/X; X > t]`,
so (QCX) `ρ_{w_i}(Z_i) ≥ ρ_{w_i}(Y_i)`, strictly if `P(0 < Y_i < X) > 0`.  Pareto optimality
forces `Y_i ∈ {0, X}` a.s. for every i, which gives the partition of a jackpot allocation.
-/
import QParts
import QCX

open MeasureTheory ProbabilityTheory Set Filter EqBase
open scoped ENNReal

namespace EqUpsQFull

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### realising a kernel from the uniform variable -/

theorem transfer_kernel {β : Type*} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X U : Ω → ℝ} (hX : Measurable X) (hER : ER μ X U) (κ : Kernel ℝ β) [IsMarkovKernel κ] :
    ∃ T : Ω → β, Measurable T ∧ μ.map (fun ω => (X ω, T ω)) = (μ.map X) ⊗ₘ κ := by
  obtain ⟨hU, hind, hlaw⟩ := hER
  obtain ⟨f, hf, hfκ⟩ := κ.exists_measurable_map_eq_unitInterval
  set p : ℝ → unitInterval := Set.projIcc (0:ℝ) 1 zero_le_one
  have hp : Measurable p := continuous_projIcc.measurable
  set φ : ℝ × ℝ → ℝ × β := fun q => (q.1, f q.1 (p q.2))
  have hφ : Measurable φ :=
    measurable_fst.prodMk (hf.comp (measurable_fst.prodMk (hp.comp measurable_snd)))
  refine ⟨fun ω => f (X ω) (p (U ω)), hf.comp (hX.prodMk (hp.comp hU)), ?_⟩
  have hXU : μ.map (fun ω => (X ω, U ω)) = (μ.map X).prod (volume.restrict (Icc (0:ℝ) 1)) := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable).mp hind
  have h1 : μ.map (fun ω => (X ω, f (X ω) (p (U ω)))) =
      ((μ.map X).prod (volume.restrict (Icc (0:ℝ) 1))).map φ := by
    rw [← hXU, Measure.map_map hφ (hX.prodMk hU)]
    rfl
  rw [h1]
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.prod_apply (hφ hs), Measure.compProd_apply hs]
  refine lintegral_congr fun x => ?_
  have hmeas : MeasurableSet (Prod.mk x ⁻¹' (φ ⁻¹' s)) := measurable_prodMk_left (hφ hs)
  rw [restrict_Icc_eq_map, Measure.map_apply measurable_subtype_coe hmeas]
  have e : Subtype.val ⁻¹' (Prod.mk x ⁻¹' (φ ⁻¹' s)) = f x ⁻¹' (Prod.mk x ⁻¹' s) := by
    ext t
    simp only [mem_preimage, φ, p, Set.projIcc_val]
  rw [e, ← Measure.map_apply (hf.of_uncurry_left (x := x)) (measurable_prodMk_left hs), hfκ x]

/-- the law of `(X, T)` for `T` realising `condDistrib Y X ×ₖ const Unif` -/
theorem law_T {β : Type*} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → ℝ} (hX : Measurable X) {Y : Ω → β} (hY : Measurable Y)
    {T : Ω → β × unitInterval} (hT : Measurable T)
    (hlaw : μ.map (fun ω => (X ω, T ω)) =
      (μ.map X) ⊗ₘ (condDistrib Y X μ ×ₖ Kernel.const ℝ (volume : Measure unitInterval)))
    {S : Set (ℝ × (β × unitInterval))} (hS : MeasurableSet S) :
    μ ((fun ω => (X ω, T ω)) ⁻¹' S) =
      ∫⁻ ω, (volume : Measure unitInterval) {u | (X ω, (Y ω, u)) ∈ S} ∂μ := by
  set S' : Set ((ℝ × β) × unitInterval) := {q | (q.1.1, (q.1.2, q.2)) ∈ S}
  have hS' : MeasurableSet S' :=
    hS.preimage ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hg : Measurable fun q : ℝ × β => (volume : Measure unitInterval) (Prod.mk q ⁻¹' S') :=
    measurable_measure_prodMk_left hS'
  rw [← Measure.map_apply (hX.prodMk hT) hS, hlaw, Measure.compProd_apply hS]
  have e1 : ∀ x, (condDistrib Y X μ ×ₖ Kernel.const ℝ (volume : Measure unitInterval)) x
      (Prod.mk x ⁻¹' S) = ∫⁻ y, (volume : Measure unitInterval) (Prod.mk (x, y) ⁻¹' S')
        ∂(condDistrib Y X μ x) := by
    intro x
    rw [Kernel.prod_apply' _ _ _ (measurable_prodMk_left hS)]
    rfl
  simp_rw [e1]
  rw [← Measure.lintegral_compProd hg, compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
    lintegral_map hg (hX.prodMk hY)]
  rfl

/-! ### cut points of the jackpot -/

section cuts
variable {n : ℕ}

noncomputable def rr (x : ℝ) (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then y ⟨k, h⟩ / x else 0

noncomputable def CC (x : ℝ) (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, rr x y j

lemma meas_rr (k : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => rr p.1 p.2 k := by
  unfold rr
  split_ifs with h
  · exact ((measurable_pi_apply _).comp measurable_snd).div measurable_fst
  · exact measurable_const

lemma meas_CC (k : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => CC p.1 p.2 k :=
  Finset.measurable_sum _ fun j _ => meas_rr j

lemma rr_nonneg {x : ℝ} {y : Fin n → ℝ} (hx : 0 ≤ x) (hy : ∀ i, 0 ≤ y i) (k : ℕ) :
    0 ≤ rr x y k := by
  unfold rr; split_ifs
  · exact div_nonneg (hy _) hx
  · exact le_rfl

lemma CC_mono {x : ℝ} {y : Fin n → ℝ} (hx : 0 ≤ x) (hy : ∀ i, 0 ≤ y i) {k l : ℕ} (h : k ≤ l) :
    CC x y k ≤ CC x y l :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ => rr_nonneg hx hy j

lemma CC_zero (x : ℝ) (y : Fin n → ℝ) : CC x y 0 = 0 := by simp [CC]

lemma CC_n {x : ℝ} {y : Fin n → ℝ} (hx : 0 < x) (hy : ∑ i, y i = x) : CC x y n = 1 := by
  unfold CC
  rw [← Fin.sum_univ_eq_sum_range (fun k => rr x y k)]
  have : ∀ i : Fin n, rr x y i.val = y i / x := fun i => by simp [rr, i.isLt]
  simp_rw [this, ← Finset.sum_div, hy]
  exact div_self hx.ne'

lemma CC_succ (x : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    CC x y (i.val + 1) = CC x y i.val + y i / x := by
  unfold CC
  rw [Finset.sum_range_succ]
  simp [rr, i.isLt]

lemma CC_le_one {x : ℝ} {y : Fin n → ℝ} (hx : 0 < x) (hy0 : ∀ i, 0 ≤ y i) (hy : ∑ i, y i = x)
    {k : ℕ} (hk : k ≤ n) : CC x y k ≤ 1 := by
  rw [← CC_n hx hy]; exact CC_mono hx.le hy0 hk

/-- exactly one agent wins: `Σ_i x 1{C_i ≤ u < C_{i+1}} = x` for `u ∈ [0,1)` -/
lemma jackpot_sum {x : ℝ} {y : Fin n → ℝ} (hx : 0 ≤ x) (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∑ i, y i = x) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∑ i : Fin n, (if CC x y i.val ≤ u ∧ u < CC x y (i.val + 1) then x else 0) = x := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  rw [Fin.sum_univ_eq_sum_range (fun k => if CC x y k ≤ u ∧ u < CC x y (k + 1) then x else 0)]
  have hterm : ∀ k, (if CC x y k ≤ u ∧ u < CC x y (k + 1) then x else 0) =
      (if CC x y k ≤ u then x else 0) - (if CC x y (k+1) ≤ u then x else 0) := by
    intro k
    have hm := CC_mono hpos.le hy0 (Nat.le_succ k)
    by_cases h1 : CC x y k ≤ u
    · by_cases h2 : CC x y (k+1) ≤ u
      · simp [h1, h2, not_lt.mpr h2]
      · simp [h1, h2, not_le.mp h2]
    · have h2 : ¬ CC x y (k+1) ≤ u := fun h => h1 (hm.trans h)
      simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_range_sub', CC_zero, CC_n hpos hy]
  simp [hu0, not_le.mpr hu1]

end cuts

/-- `volume {u ∈ [0,1] : a ≤ u < b} = b - a` -/
lemma vol_Ico_I {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (volume : Measure unitInterval) {u | a ≤ (u:ℝ) ∧ (u:ℝ) < b} = ENNReal.ofReal (b - a) := by
  rw [unitInterval.volume_apply]
  have : Subtype.val '' {u : unitInterval | a ≤ (u:ℝ) ∧ (u:ℝ) < b} = Ico a b := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx
      exact ⟨⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩, hx, rfl⟩
  rw [this, Real.volume_Ico]

/-! ### jackpot from a.s. all-or-nothing payoffs -/

theorem jackpot_of_ae {n : ℕ} (hn : 0 < n) {X : Ω → ℝ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc X Y)
    (h0 : ∀ i, μ {ω | 0 < Y i ω ∧ Y i ω < X ω} = 0) : IsJackpot μ X Y := by
  set i0 : Fin n := ⟨0, hn⟩
  set Good := {ω | ∀ i, Y i ω = 0 ∨ Y i ω = X ω}
  have hGood : MeasurableSet Good := by
    have : Good = ⋂ i, ({ω | Y i ω = 0} ∪ {ω | Y i ω = X ω}) := by
      ext ω; simp [Good, mem_iInter]
    rw [this]
    have hXm : Measurable X := by
      have : X = fun ω => ∑ i, Y i ω := funext fun ω => (hY.2.2 ω).symm
      rw [this]; exact Finset.measurable_sum _ fun i _ => hY.1 i
    exact MeasurableSet.iInter fun i =>
      (measurableSet_eq_fun (hY.1 i) measurable_const).union (measurableSet_eq_fun (hY.1 i) hXm)
  have hGae : ∀ᵐ ω ∂μ, ω ∈ Good := by
    have hsub : Goodᶜ ⊆ ⋃ i, {ω | 0 < Y i ω ∧ Y i ω < X ω} := by
      intro ω hω
      simp only [Good, mem_compl_iff, mem_ofPred_eq, not_forall, not_or] at hω
      obtain ⟨i, h1, h2⟩ := hω
      exact mem_iUnion.mpr ⟨i, lt_of_le_of_ne (hY.2.1 i ω) (Ne.symm h1),
        lt_of_le_of_ne (alloc_le hY i ω) h2⟩
    rw [ae_iff]
    exact measure_mono_null (fun ω hω => hsub hω) (measure_iUnion_null h0)
  have hpair : ∀ ω, ∀ i j, i ≠ j → Y i ω + Y j ω ≤ X ω := by
    intro ω i j hij
    rw [← hY.2.2 ω]
    calc Y i ω + Y j ω = ∑ k ∈ {i, j}, Y k ω := (Finset.sum_pair (f := fun k => Y k ω) hij).symm
      _ ≤ ∑ k, Y k ω := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ => hY.2.1 k ω
  set B : Fin n → Set Ω := fun i => Good ∩ {ω | Y i ω ≠ 0}
  set A : Fin n → Set Ω := fun i => if i = i0 then (⋃ j ∈ {j | j ≠ i0}, B j)ᶜ else B i
  have hBm : ∀ i, MeasurableSet (B i) := fun i =>
    hGood.inter (measurableSet_eq_fun (hY.1 i) measurable_const).compl
  -- two different `B`'s are disjoint
  have hBdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro ω ⟨hg, hi⟩ ⟨_, hj⟩
    have hi' : Y i ω = X ω := (hg i).resolve_left hi
    have hj' : Y j ω = X ω := (hg j).resolve_left hj
    have := hpair ω i j hij
    have hX0 : X ω ≠ 0 := hi' ▸ hi
    have hX : 0 ≤ X ω := hi' ▸ hY.2.1 i ω
    have : 0 < X ω := lt_of_le_of_ne hX (Ne.symm hX0)
    linarith
  refine ⟨A, fun i => ?_, ?_, ?_, fun i => ?_⟩
  · simp only [A]; split_ifs
    · exact (MeasurableSet.biUnion (to_countable _) fun j _ => hBm j).compl
    · exact hBm i
  · intro i j hij
    simp only [A]
    split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · rw [disjoint_comm]
      exact Set.disjoint_compl_right_iff_subset.mpr (subset_biUnion_of_mem (u := B) hj)
    · exact Set.disjoint_compl_right_iff_subset.mpr (subset_biUnion_of_mem (u := B) hi)
    · exact hBdisj i j hij
  · ext ω
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h : ω ∈ (⋃ j ∈ {j | j ≠ i0}, B j)
    · obtain ⟨j, hj, hω⟩ := mem_iUnion₂.mp h
      exact ⟨j, by simp only [A, if_neg hj]; exact hω⟩
    · exact ⟨i0, by simp only [A, if_pos rfl]; exact h⟩
  · filter_upwards [hGae] with ω hg
    by_cases hi : i = i0
    · subst hi
      simp only [A, if_pos rfl]
      by_cases h : ω ∈ (⋃ j ∈ {j | j ≠ i0}, B j)
      · obtain ⟨j, hj, hω⟩ := mem_iUnion₂.mp h
        rw [indicator_of_notMem (show ω ∉ (⋃ j ∈ {j | j ≠ i0}, B j)ᶜ from fun hc => hc h)]
        have hj' : Y j ω = X ω := (hω.1 j).resolve_left hω.2
        have := hpair ω i0 j (Ne.symm hj)
        have := hY.2.1 i0 ω
        linarith
      · rw [indicator_of_mem (show ω ∈ (⋃ j ∈ {j | j ≠ i0}, B j)ᶜ from h)]
        have hz : ∀ j, j ≠ i0 → Y j ω = 0 := by
          intro j hj
          by_contra hne
          exact h (mem_iUnion₂.mpr ⟨j, hj, hg, hne⟩)
        rw [← hY.2.2 ω, Finset.sum_eq_single i0 (fun j _ hj => hz j hj) (by simp)]
    · simp only [A, if_neg hi]
      by_cases hz : Y i ω = 0
      · rw [indicator_of_notMem (show ω ∉ B i from fun hc => hc.2 hz), hz]
      · rw [indicator_of_mem (show ω ∈ B i from ⟨hg, hz⟩)]
        exact (hg i).resolve_left hz

/-! ### Part (iii) -/

/-- **Theorem eq:ups:Q (iii).** Under ER, for distortion agents (`u_i = id`) with strictly concave
weighting functions `w_i`, every Pareto optimal allocation of a bounded `X` is a jackpot
allocation. -/
theorem part_iii {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ → ℝ) (hw : ∀ i, IsWeight (w i))
    (hwc : ∀ i, StrictConcaveOn ℝ (Icc 0 1) (w i)) {X U : Ω → ℝ} (hX : Measurable X) {M : ℝ}
    (hXM : ∀ ω, X ω ≤ M) (hER : ER μ X U) (Y : Fin n → Ω → ℝ)
    (hPO : IsPOr μ w (fun _ => id) X Y) : IsJackpot μ X Y := by
  have hY := hPO.1
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hXM' : ∀ ω, X ω ≤ M' := fun ω => (hXM ω).trans (le_max_left _ _)
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => by
    rw [← hY.2.2 ω]; exact Finset.sum_nonneg fun i _ => hY.2.1 i ω
  set Yv : Ω → (Fin n → ℝ) := fun ω i => Y i ω
  have hYv : Measurable Yv := measurable_pi_iff.mpr hY.1
  -- the randomisation
  obtain ⟨T, hT, hlaw⟩ := transfer_kernel hX hER
    (condDistrib Yv X μ ×ₖ Kernel.const ℝ (volume : Measure unitInterval))
  set T1 : Ω → (Fin n → ℝ) := fun ω => (T ω).1
  set V : Ω → ℝ := fun ω => ((T ω).2 : ℝ)
  have hT1 : Measurable T1 := measurable_fst.comp hT
  have hV : Measurable V := measurable_subtype_coe.comp (measurable_snd.comp hT)
  -- raw jackpot
  set Zr : Fin n → Ω → ℝ := fun i ω =>
    if CC (X ω) (T1 ω) i.val ≤ V ω ∧ V ω < CC (X ω) (T1 ω) (i.val + 1) then X ω else 0
  have hZrm : ∀ i, Measurable (Zr i) := by
    intro i
    refine Measurable.ite ?_ hX measurable_const
    exact (measurableSet_le ((meas_CC i.val).comp (hX.prodMk hT1)) hV).inter
      (measurableSet_lt hV ((meas_CC (i.val+1)).comp (hX.prodMk hT1)))
  set Good := {ω | ∑ i, Zr i ω = X ω}
  have hGood : MeasurableSet Good := measurableSet_eq_fun
    (Finset.measurable_sum _ fun i _ => hZrm i) hX
  -- `Good` has full measure
  have hGae : ∀ᵐ ω ∂μ, ω ∈ Good := by
    set Sb : Set (ℝ × ((Fin n → ℝ) × unitInterval)) := {q | ∑ i : Fin n,
      (if CC q.1 q.2.1 i.val ≤ (q.2.2 : ℝ) ∧ (q.2.2 : ℝ) < CC q.1 q.2.1 (i.val + 1) then q.1 else 0)
        ≠ q.1}
    have hSb : MeasurableSet Sb := by
      refine (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => ?_) measurable_fst).compl
      refine Measurable.ite ?_ measurable_fst measurable_const
      have h1 : Measurable fun q : ℝ × ((Fin n → ℝ) × unitInterval) => CC q.1 q.2.1 i.val :=
        (meas_CC i.val).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h2 : Measurable fun q : ℝ × ((Fin n → ℝ) × unitInterval) => CC q.1 q.2.1 (i.val+1) :=
        (meas_CC (i.val+1)).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h3 : Measurable fun q : ℝ × ((Fin n → ℝ) × unitInterval) => (q.2.2 : ℝ) :=
        measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
      exact (measurableSet_le h1 h3).inter (measurableSet_lt h3 h2)
    have hnull : μ ((fun ω => (X ω, T ω)) ⁻¹' Sb) = 0 := by
      rw [law_T hX hYv hT hlaw hSb]
      refine (lintegral_congr (g := fun _ => (0:ℝ≥0∞)) fun ω => ?_).trans lintegral_zero
      refine measure_mono_null (t := {u : unitInterval | (u : ℝ) = 1}) ?_ ?_
      · intro u hu
        by_contra h1
        have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 h1
        exact hu (jackpot_sum (hX0 ω) (fun i => hY.2.1 i ω) (hY.2.2 ω) u.2.1 hu1)
      · rw [unitInterval.volume_apply]
        refine measure_mono_null (t := {(1:ℝ)}) ?_ (Real.volume_singleton)
        rintro x ⟨u, hu, rfl⟩; exact hu
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hnull
    exact hω
  set Z : Fin n → Ω → ℝ := fun i ω => if ω ∈ Good then Zr i ω else Y i ω
  have hZ : IsAlloc X Z := by
    refine ⟨fun i => Measurable.ite hGood (hZrm i) (hY.1 i), fun i ω => ?_, fun ω => ?_⟩
    · simp only [Z]; split_ifs
      · simp only [Zr]; split_ifs
        · exact hX0 ω
        · exact le_rfl
      · exact hY.2.1 i ω
    · simp only [Z]
      by_cases h : ω ∈ Good
      · simp only [if_pos h]; exact h
      · simp only [if_neg h]; exact hY.2.2 ω
  have hZae : ∀ i, Z i =ᵐ[μ] Zr i := fun i => by
    filter_upwards [hGae] with ω hω
    simp only [Z, if_pos hω]
  -- survival function of the jackpot payoff
  set R : Fin n → Ω → ℝ := fun i ω => Y i ω / X ω
  have hRm : ∀ i, Measurable (R i) := fun i => (hY.1 i).div hX
  have hR0 : ∀ i ω, 0 ≤ R i ω := fun i ω => div_nonneg (hY.2.1 i ω) (hX0 ω)
  have hR1 : ∀ i ω, R i ω ≤ 1 := fun i ω => by
    rcases (hX0 ω).eq_or_lt with h | h
    · simp [R, ← h]
    · exact (div_le_one h).mpr (alloc_le hY i ω)
  have hA : ∀ i, (fun ω => X ω * R i ω) = Y i := fun i => by
    funext ω
    rcases (hX0 ω).eq_or_lt with h | h
    · have : Y i ω = 0 := le_antisymm (h ▸ alloc_le hY i ω) (hY.2.1 i ω)
      simp [R, ← h, this]
    · simp only [R]; field_simp
  have hSZ : ∀ i, ∀ t ∈ Icc (0:ℝ) M', surv μ (Z i) t = ∫ ω in {ω | t < X ω}, R i ω ∂μ := by
    intro i t ht
    have e1 : surv μ (Z i) t = surv μ (Zr i) t := by
      unfold surv
      refine measureReal_congr ?_
      filter_upwards [hZae i] with ω hω
      change (t < Z i ω) = (t < Zr i ω)
      rw [hω]
    set St : Set (ℝ × ((Fin n → ℝ) × unitInterval)) := {q | t < q.1 ∧
      CC q.1 q.2.1 i.val ≤ (q.2.2 : ℝ) ∧ (q.2.2 : ℝ) < CC q.1 q.2.1 (i.val + 1)}
    have hSt : MeasurableSet St := by
      have h1 : Measurable fun q : ℝ × ((Fin n → ℝ) × unitInterval) => CC q.1 q.2.1 i.val :=
        (meas_CC i.val).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h2 : Measurable fun q : ℝ × ((Fin n → ℝ) × unitInterval) => CC q.1 q.2.1 (i.val+1) :=
        (meas_CC (i.val+1)).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h3 : Measurable fun q : ℝ × ((Fin n → ℝ) × unitInterval) => (q.2.2 : ℝ) :=
        measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_le h1 h3).inter (measurableSet_lt h3 h2))
    have e2 : {ω | t < Zr i ω} = (fun ω => (X ω, T ω)) ⁻¹' St := by
      ext ω
      simp only [Zr, mem_ofPred_eq, mem_preimage, St]
      split_ifs with h
      · exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
      · exact ⟨fun h' => absurd h' (not_lt.mpr ht.1), fun h' => absurd h'.2 h⟩
    have e3 : ∀ ω, (volume : Measure unitInterval) {u | (X ω, (Yv ω, u)) ∈ St} =
        {ω | t < X ω}.indicator (fun ω => ENNReal.ofReal (R i ω)) ω := by
      intro ω
      by_cases hx : t < X ω
      · have hxp : 0 < X ω := lt_of_le_of_lt ht.1 hx
        rw [indicator_of_mem (show ω ∈ {ω | t < X ω} from hx)]
        have hy0 : ∀ j, 0 ≤ Yv ω j := fun j => hY.2.1 j ω
        have hsum : ∑ j, Yv ω j = X ω := hY.2.2 ω
        have hC0 : 0 ≤ CC (X ω) (Yv ω) i.val := by
          rw [← CC_zero (X ω) (Yv ω)]; exact CC_mono hxp.le hy0 (Nat.zero_le _)
        have hC1 : CC (X ω) (Yv ω) (i.val + 1) ≤ 1 := CC_le_one hxp hy0 hsum i.isLt
        have hC01 := CC_mono (x := X ω) (y := Yv ω) hxp.le hy0 (Nat.le_succ i.val)
        have : {u : unitInterval | (X ω, (Yv ω, u)) ∈ St} =
            {u : unitInterval | CC (X ω) (Yv ω) i.val ≤ (u:ℝ) ∧
              (u:ℝ) < CC (X ω) (Yv ω) (i.val + 1)} := by
          ext u; simp only [St, mem_ofPred_eq]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
        rw [this, vol_Ico_I hC0 hC01 hC1, CC_succ]
        congr 1; simp [R, Yv]
      · rw [indicator_of_notMem (show ω ∉ {ω | t < X ω} from hx)]
        have : {u : unitInterval | (X ω, (Yv ω, u)) ∈ St} = ∅ := by
          ext u; simp only [St, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => hx h.1
        rw [this, measure_empty]
    have hmt : MeasurableSet {ω | t < X ω} := measurableSet_lt measurable_const hX
    have hint : Integrable ({ω | t < X ω}.indicator (R i)) μ :=
      (integrable_of_bounded (hRm i) (hR0 i) (hR1 i)).indicator hmt
    rw [e1]
    unfold surv
    rw [e2, measureReal_def, law_T hX hYv hT hlaw hSt]
    simp_rw [e3]
    rw [← integral_indicator hmt]
    have h4 : ∫⁻ ω, {ω | t < X ω}.indicator (fun ω => ENNReal.ofReal (R i ω)) ω ∂μ =
        ENNReal.ofReal (∫ ω, {ω | t < X ω}.indicator (R i) ω ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω => indicator_nonneg (fun ω _ => hR0 i ω) ω)]
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ {ω | t < X ω}
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]
    rw [h4, ENNReal.toReal_ofReal (integral_nonneg fun ω => indicator_nonneg
      (fun ω _ => hR0 i ω) ω)]
  have hZM : ∀ i ω, Z i ω ≤ M' := fun i ω => (alloc_le hZ i ω).trans (hXM' ω)
  -- utilities are ρ_w
  have hrd : ∀ {V : Fin n → Ω → ℝ}, IsAlloc X V → ∀ i,
      rdu μ (w i) id (V i) = rho μ (w i) (V i) := fun hV i =>
    choq_eq_rho (hw i) (fun ω => hV.2.1 i ω)
  have hle : ∀ i, rdu μ (w i) id (Y i) ≤ rdu μ (w i) id (Z i) := by
    intro i
    rw [hrd hY, hrd hZ, ← hA i]
    exact cx_le (hw i) (hwc i).concaveOn hX (hRm i) hX0 hM' hXM' (hR0 i) (hR1 i) (hZM i) (hSZ i)
  have hzero : ∀ i, μ {ω | 0 < Y i ω ∧ Y i ω < X ω} = 0 := by
    intro i
    by_contra hne
    have hpos : 0 < μ.real {ω | 0 < X ω ∧ 0 < R i ω ∧ R i ω < 1} := by
      have e : {ω | 0 < X ω ∧ 0 < R i ω ∧ R i ω < 1} = {ω | 0 < Y i ω ∧ Y i ω < X ω} := by
        ext ω; simp only [mem_ofPred_eq, R]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨(div_pos_iff_of_pos_right h1).mp h2, (div_lt_one h1).mp h3⟩
        · rintro ⟨h1, h2⟩
          have h0 : 0 < X ω := lt_trans h1 h2
          exact ⟨h0, div_pos h1 h0, (div_lt_one h0).mpr h2⟩
      rw [e, measureReal_def]
      exact ENNReal.toReal_pos hne (measure_ne_top _ _)
    have hlt : rdu μ (w i) id (Y i) < rdu μ (w i) id (Z i) := by
      rw [hrd hY, hrd hZ, ← hA i]
      exact cx_lt (hw i) (hwc i) hX (hRm i) hX0 hM' hXM' (hR0 i) (hR1 i) (hZM i) (hSZ i) hpos
    exact hPO.2 ⟨Z, hZ, hle, i, hlt⟩
  exact jackpot_of_ae hn hY hzero

#print axioms transfer_kernel
#print axioms jackpot_of_ae
#print axioms part_iii

end EqUpsQFull
