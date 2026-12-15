/-
eq:ups:C1 (iii) made generic (opus/C1, follow-up): the dent argument of `seg_not_mem` for an
arbitrary weighting function `w`, given a pointwise certificate `CoreProp` (the analogue of
`G3_core`), and the constant-path allocations `path_memG` for arbitrary `w`.
X ∈ {1,2}, P(X = 2) = 4/5, two distortion agents with weighting function w.
  Q1 = F(v1) = (w(9/10) + w(0), w(9/10) + w(0)),   v1 = (1/2, 1, 0)  (A,B,C) = (1/10, 4/5, 0)
  Q2 = F(v2) = (w(1/5+B2) + w(0), w(4/5) + w(4/5-B2)),  v2 = (1, 5 B2/4, 0)  (A,B,C) = (1/5, B2, 0)
-/
import C1iiiK

open MeasureTheory Set EqBase ProbabilityTheory

namespace EqUpsC1

/-- weighted pointwise utility `l1 F_1 + l2 F_2` in the coordinates `A, B, C` -/
noncomputable def Gw (w : ℝ → ℝ) (l1 l2 A B C : ℝ) : ℝ :=
  l1 * (w (A + B) + w C) + l2 * (w (1 - A - C) + w (4/5 - B))

/-- the pointwise certificate: `Gw ≥ m` on the polytope, equality only at `(1/10,4/5,0)`, `(1/5,B2,0)` -/
def CoreProp (w : ℝ → ℝ) (l1 l2 m B2 : ℝ) : Prop :=
  ∀ A B C : ℝ, 0 ≤ A → A ≤ 1/5 → 0 ≤ C → C ≤ B → B ≤ 4/5 →
    m ≤ Gw w l1 l2 A B C ∧ (Gw w l1 l2 A B C ≤ m →
      (A = 1/10 ∧ B = 4/5 ∧ C = 0) ∨ (A = 1/5 ∧ B = B2 ∧ C = 0))

/-- end point `F(v1)` -/
noncomputable def Q1 (w : ℝ → ℝ) : Fin 2 → ℝ := ![w (9/10) + w 0, w (9/10) + w 0]
/-- end point `F(v2)` -/
noncomputable def Q2 (w : ℝ → ℝ) (B2 : ℝ) : Fin 2 → ℝ :=
  ![w (1/5 + B2) + w 0, w (4/5) + w (4/5 - B2)]

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X U : Ω → ℝ}

lemma rho_split_fwdG {w : ℝ → ℝ} (hw : IsWeight w) {W : Ω → ℝ} (hW : ∀ ω, W ω ≤ 2) :
    rho μ w W = (∫ s in (0:ℝ)..1, w (surv μ W s)) + ∫ s in (0:ℝ)..1, w (surv μ W (1 + s)) := by
  rw [rho_eq_interval hw.zero (by norm_num) hW]
  have hint := fun a b => (wsurv_antitone (μ := μ) hw W).intervalIntegrable
    (μ := volume) (a := a) (b := b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 2)]
  congr 1
  rw [intervalIntegral.integral_comp_add_left (fun t => w (surv μ W t)) (1:ℝ)]
  norm_num

/-- `ρ_w(W) = ∫_0^1 w(S_W(1-s)) ds + ∫_0^1 w(S_W(2-s)) ds` for `W ≤ 2` -/
lemma rho_split_revG {w : ℝ → ℝ} (hw : IsWeight w) {W : Ω → ℝ} (hW : ∀ ω, W ω ≤ 2) :
    rho μ w W = (∫ s in (0:ℝ)..1, w (surv μ W (1 - s))) +
      ∫ s in (0:ℝ)..1, w (surv μ W (2 - s)) := by
  rw [rho_eq_interval hw.zero (by norm_num) hW]
  have hint := fun a b => (wsurv_antitone (μ := μ) hw W).intervalIntegrable
    (μ := volume) (a := a) (b := b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 2),
    intervalIntegral.integral_comp_sub_left (fun t => w (surv μ W t)) (1:ℝ),
    intervalIntegral.integral_comp_sub_left (fun t => w (surv μ W t)) (2:ℝ)]
  norm_num

theorem path_memG {w : ℝ → ℝ} (hw : IsWeight w) (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) (hU : Measurable U)
    (hunif : ∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t) (hind : IndepFun U X μ)
    {ta tb tc : ℝ} (hta : ta ∈ Icc (0:ℝ) 1) (htb : tb ∈ Icc (0:ℝ) 1) (htc : tc ∈ Icc (0:ℝ) 1)
    (hcb : tc ≤ tb) :
    (![w (ta * (1/5) + tb * (4/5)) + w (tc * (4/5)),
      w ((1/5 - ta * (1/5)) + (4/5 - tc * (4/5))) + w (4/5 - tb * (4/5))] : Fin 2 → ℝ)
      ∈ UPS (n := 2) μ w X := by
  have hp1 := probE1 hX hX12 hP2
  have mU : ∀ t : ℝ, MeasurableSet {ω | U ω ≤ t} := fun t => measurableSet_le hU measurable_const
  have hZm : Measurable (zP X U ta tb tc) := by
    unfold zP
    exact Measurable.ite (mE1 hX) (Measurable.ite (mU ta) measurable_const measurable_const)
      ((Measurable.ite (mU tb) measurable_const measurable_const).add
        (Measurable.ite (mU tc) measurable_const measurable_const))
  -- case facts about zP
  have z1 : ∀ ω, X ω = 1 → zP X U ta tb tc ω = if U ω ≤ ta then 1 else 0 := fun ω h => by
    unfold zP; rw [if_pos h]
  have z2 : ∀ ω, X ω = 2 → zP X U ta tb tc ω =
      (if U ω ≤ tb then 1 else 0) + (if U ω ≤ tc then 1 else 0) := fun ω h => by
    unfold zP; rw [if_neg (by rw [h]; norm_num)]
  refine ⟨![zP X U ta tb tc, fun ω => X ω - zP X U ta tb tc ω],
    ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩, fun i => ?_⟩
  · fin_cases i
    · exact hZm
    · exact hX.sub hZm
  · fin_cases i
    · show 0 ≤ zP X U ta tb tc ω
      rcases hX12 ω with h | h
      · rw [z1 ω h]; split_ifs <;> norm_num
      · rw [z2 ω h]; split_ifs <;> norm_num
    · show 0 ≤ X ω - zP X U ta tb tc ω
      rcases hX12 ω with h | h
      · rw [z1 ω h, h]; split_ifs <;> norm_num
      · rw [z2 ω h, h]; split_ifs <;> norm_num
  · simp [Fin.sum_univ_two]
  · fin_cases i
    · show w (ta * (1/5) + tb * (4/5)) + w (tc * (4/5)) = rho μ w (zP X U ta tb tc)
      rw [rho_two_level (μ := μ) hw
        (E1 := ({ω | U ω ≤ ta} ∩ {ω | X ω = 1}) ∪ ({ω | U ω ≤ tb} ∩ {ω | X ω = 2}))
        (E2 := {ω | U ω ≤ tc} ∩ {ω | X ω = 2}) (d1 := 1) (d2 := 1) zero_le_one zero_le_one]
      · rw [union_real (mU tb) hX, ind_event hunif hind 1 hta, ind_event hunif hind 2 htb,
          ind_event hunif hind 2 htc, hp1, hP2]
        ring
      · rintro ω ⟨h1, h2⟩
        simp only [mem_setOf_eq] at h1 h2
        rw [z2 ω h2, if_pos (le_trans h1 hcb), if_pos h1]
      · rintro ω h1 h2
        simp only [mem_union, mem_inter_iff, mem_setOf_eq, not_and] at h1 h2
        rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · rw [z1 ω a2, if_pos a1]
        · rw [z2 ω a2, if_pos a1, if_neg (fun h => h2 h a2)]; norm_num
      · intro ω h
        simp only [mem_union, mem_inter_iff, mem_setOf_eq, not_or, not_and] at h
        rcases hX12 ω with hx | hx
        · rw [z1 ω hx, if_neg (fun a => h.1 a hx)]
        · rw [z2 ω hx, if_neg (fun a => h.2 a hx),
            if_neg (fun a => h.2 (le_trans a hcb) hx)]; norm_num
      · rintro ω ⟨h1, h2⟩
        exact Or.inr ⟨le_trans h1 hcb, h2⟩
    · show w ((1/5 - ta * (1/5)) + (4/5 - tc * (4/5))) + w (4/5 - tb * (4/5)) =
        rho μ w (fun ω => X ω - zP X U ta tb tc ω)
      rw [rho_two_level (μ := μ) hw
        (E1 := ({ω | U ω ≤ ta}ᶜ ∩ {ω | X ω = 1}) ∪ ({ω | U ω ≤ tc}ᶜ ∩ {ω | X ω = 2}))
        (E2 := {ω | U ω ≤ tb}ᶜ ∩ {ω | X ω = 2}) (d1 := 1) (d2 := 1) zero_le_one zero_le_one]
      · rw [union_real (mU tc).compl hX, real_compl_inter (mU ta) (mE1 hX),
          real_compl_inter (mU tc) (mE2 hX), real_compl_inter (mU tb) (mE2 hX),
          ind_event hunif hind 1 hta, ind_event hunif hind 2 htb,
          ind_event hunif hind 2 htc, hp1, hP2]
        ring
      · rintro ω ⟨h1, h2⟩
        simp only [mem_compl_iff, mem_setOf_eq, not_le] at h1 h2
        show X ω - zP X U ta tb tc ω = 1 + 1
        rw [z2 ω h2, h2, if_neg (by linarith), if_neg (by linarith)]; norm_num
      · rintro ω h1 h2
        simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq, not_le, not_and,
          not_lt] at h1 h2
        show X ω - zP X U ta tb tc ω = 1
        rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · rw [z1 ω a2, a2, if_neg (by linarith)]; norm_num
        · rw [z2 ω a2, a2, if_pos (not_lt.mp (fun hc => h2 hc a2)), if_neg (by linarith)]; norm_num
      · intro ω h
        simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq, not_le, not_or,
          not_and, not_lt] at h
        show X ω - zP X U ta tb tc ω = 0
        rcases hX12 ω with hx | hx
        · rw [z1 ω hx, hx, if_pos (not_lt.mp (fun hc => h.1 hc hx))]; norm_num
        · have hu : U ω ≤ tc := not_lt.mp (fun hc => h.2 hc hx)
          rw [z2 ω hx, hx, if_pos (le_trans hu hcb), if_pos hu]; norm_num
      · rintro ω ⟨h1, h2⟩
        simp only [mem_compl_iff, mem_setOf_eq, not_le] at h1 h2
        refine Or.inr ⟨?_, h2⟩
        simp only [mem_compl_iff, mem_setOf_eq, not_le]
        linarith

theorem seg_not_memG {w : ℝ → ℝ} (hw : IsWeight w) {l1 l2 m B2 : ℝ}
    (hcore : CoreProp w l1 l2 m B2) (hB2 : B2 < 4/5)
    (hm1 : l1 * (w (9/10) + w 0) + l2 * (w (9/10) + w 0) = m)
    (hm2 : l1 * (w (1/5 + B2) + w 0) + l2 * (w (4/5) + w (4/5 - B2)) = m)
    (hQ : w (9/10) + w 0 ≠ w (1/5 + B2) + w 0)
    (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    θ • Q1 w + (1 - θ) • Q2 w B2 ∉ UPS (n := 2) μ w X := by
  rintro ⟨Y, ⟨hm, hn, hs⟩, hu⟩
  have hsum : ∀ ω, (Y 0) ω + Y 1 ω = X ω := fun ω => by simpa [Fin.sum_univ_two] using hs ω
  have hZm : Measurable (Y 0) := hm 0
  have hZ0 : ∀ ω, 0 ≤ (Y 0) ω := hn 0
  have hZX : ∀ ω, (Y 0) ω ≤ X ω := fun ω => by linarith [hn 1 ω, hsum ω]
  have hX2 : ∀ ω, X ω ≤ 2 := fun ω => by rcases hX12 ω with h | h <;> linarith
  have hY1 : Y 1 = fun ω => X ω - (Y 0) ω := funext fun ω => by linarith [hsum ω]
  have u0 : θ * (w (9/10) + w 0) + (1 - θ) * (w (1/5 + B2) + w 0) = rho μ w (Y 0) := by
    have := hu 0
    simp only [Q1, Q2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
    exact this
  have u1 : θ * (w (9/10) + w 0) + (1 - θ) * (w (4/5) + w (4/5 - B2)) =
      rho μ w (fun ω => X ω - Y 0 ω) := by
    have := hu 1; rw [hY1] at this
    simp only [Q1, Q2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.head_cons] at this
    exact this
  -- the four layer functions
  have hW2 : ∀ ω, (fun ω => X ω - Y 0 ω) ω ≤ 2 := fun ω => by
    show X ω - (Y 0) ω ≤ 2; linarith [hX2 ω, hZ0 ω]
  have hZ2 : ∀ ω, (Y 0) ω ≤ 2 := fun ω => le_trans (hZX ω) (hX2 ω)
  have aZ := wsurv_antitone (μ := μ) hw (Y 0)
  have aW := wsurv_antitone (μ := μ) hw (fun ω => X ω - Y 0 ω)
  have i1 : IntervalIntegrable (fun s => w (surv μ (Y 0) s)) volume 0 1 := aZ.intervalIntegrable
  have m3 : Antitone (fun s : ℝ => w (surv μ (Y 0) (1 + s))) :=
    fun a b hab => aZ (by linarith : 1 + a ≤ 1 + b)
  have m2 : Monotone (fun s : ℝ => w (surv μ (fun ω => X ω - Y 0 ω) (1 - s))) :=
    fun a b hab => aW (by linarith : 1 - b ≤ 1 - a)
  have m4 : Monotone (fun s : ℝ => w (surv μ (fun ω => X ω - Y 0 ω) (2 - s))) :=
    fun a b hab => aW (by linarith : 2 - b ≤ 2 - a)
  have i3 : IntervalIntegrable (fun s => w (surv μ (Y 0) (1 + s))) volume 0 1 :=
    m3.intervalIntegrable
  have i2 : IntervalIntegrable (fun s => w (surv μ (fun ω => X ω - Y 0 ω) (1 - s))) volume 0 1 :=
    m2.intervalIntegrable
  have i4 : IntervalIntegrable (fun s => w (surv μ (fun ω => X ω - Y 0 ω) (2 - s))) volume 0 1 :=
    m4.intervalIntegrable
  have U1 := rho_split_fwdG (μ := μ) hw (W := Y 0) hZ2
  have U2 := rho_split_revG (μ := μ) hw (W := fun ω => X ω - Y 0 ω) hW2
  -- the weighted integrand
  set I : ℝ → ℝ := fun s => l1 * w (surv μ (Y 0) s) + l1 * w (surv μ (Y 0) (1 + s)) +
    l2 * w (surv μ (fun ω => X ω - Y 0 ω) (1 - s)) + l2 * w (surv μ (fun ω => X ω - Y 0 ω) (2 - s)) with hIdef
  have j1 : IntervalIntegrable (fun s => l1 * w (surv μ (Y 0) s)) volume 0 1 := i1.const_mul l1
  have j3 : IntervalIntegrable (fun s => l1 * w (surv μ (Y 0) (1 + s))) volume 0 1 :=
    i3.const_mul l1
  have j2 : IntervalIntegrable (fun s => l2 * w (surv μ (fun ω => X ω - Y 0 ω) (1 - s)))
    volume 0 1 := i2.const_mul l2
  have j4 : IntervalIntegrable (fun s => l2 * w (surv μ (fun ω => X ω - Y 0 ω) (2 - s)))
    volume 0 1 := i4.const_mul l2
  have j13 : IntervalIntegrable (fun s => l1 * w (surv μ (Y 0) s) +
    l1 * w (surv μ (Y 0) (1 + s))) volume 0 1 := j1.add j3
  have j132 : IntervalIntegrable (fun s => l1 * w (surv μ (Y 0) s) +
    l1 * w (surv μ (Y 0) (1 + s)) + l2 * w (surv μ (fun ω => X ω - Y 0 ω) (1 - s)))
    volume 0 1 := j13.add j2
  have iI : IntervalIntegrable I volume 0 1 := j132.add j4
  have hIint : ∫ s in (0:ℝ)..1, I s = m := by
    simp only [hIdef]
    rw [intervalIntegral.integral_add j132 j4, intervalIntegral.integral_add j13 j2,
      intervalIntegral.integral_add j1 j3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linear_combination (-l1) * U1 - l2 * U2 - l1 * u0 - l2 * u1 + θ * hm1 + (1 - θ) * hm2
  -- a.e. on (0,1], the integrand is G3 at (A,B,C)
  have hIG : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) 1 →
      I s = Gw w l1 l2 (segA μ X (Y 0) s) (segB μ X (Y 0) s) (segC μ X (Y 0) s) := by
    filter_upwards [surv_W1 hX hX12 hP2 hZm hZ0 hZX, surv_W2 hX hX12 hP2 hZm hZ0 hZX]
      with s h1 h2 hs
    simp only [hIdef, Gw]
    rw [surv_Z hX hX12 hZm hZX s, surv_Z1 hX hX12 hZm hZX hs.1.le, h1, h2 hs.2]
    ring
  have hB := seg_bounds hX hX12 hP2 hZm hZ0 hZX
  have hGm : ∀ s, m ≤ Gw w l1 l2 (segA μ X (Y 0) s) (segB μ X (Y 0) s) (segC μ X (Y 0) s) :=
    fun s => (hcore _ _ _ (hB s).1 (hB s).2.1 (hB s).2.2.1 (hB s).2.2.2.1 (hB s).2.2.2.2).1
  -- hence I = m a.e. on (0,1]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun s => I s - m := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hIG] with s h hs
    rw [Pi.zero_apply, h hs]; linarith [hGm s]
  have hzero : ∫ s in (0:ℝ)..1, (I s - m) = 0 := by
    rw [intervalIntegral.integral_sub iI intervalIntegrable_const, hIint]; simp
  have hint : IntegrableOn (fun s => I s - m) (Ioc (0:ℝ) 1) :=
    (iI.sub intervalIntegrable_const).1
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_eq_zero_iff_of_nonneg_ae hnn hint] at hzero
  have hpts : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0:ℝ) 1 →
      (segA μ X (Y 0) s = 1/10 ∧ segB μ X (Y 0) s = 4/5 ∧ segC μ X (Y 0) s = 0) ∨
      (segA μ X (Y 0) s = 1/5 ∧ segB μ X (Y 0) s = B2 ∧ segC μ X (Y 0) s = 0) := by
    have := (ae_restrict_iff' measurableSet_Ioc).mp hzero
    filter_upwards [this, hIG] with s h0 h hs
    have e := h0 hs
    simp only [Pi.zero_apply] at e
    exact (hcore _ _ _ (hB s).1 (hB s).2.1 (hB s).2.2.1 (hB s).2.2.2.1 (hB s).2.2.2.2).2
      (by rw [← h hs]; linarith)
  -- U_1 as an integral of w(A+B) + w(C)
  have hU1 : rho μ w (Y 0) = ∫ s in (0:ℝ)..1, (w (surv μ (Y 0) s) + w (surv μ (Y 0) (1 + s))) := by
    rw [U1, intervalIntegral.integral_add i1 i3]
  have hU1' : ∀ s ∈ Ioc (0:ℝ) 1, w (surv μ (Y 0) s) + w (surv μ (Y 0) (1 + s)) =
      w (segA μ X (Y 0) s + segB μ X (Y 0) s) + w (segC μ X (Y 0) s) := fun s hs => by
    rw [surv_Z hX hX12 hZm hZX s, surv_Z1 hX hX12 hZm hZX hs.1.le]
  by_cases hex : ∃ t, segA μ X (Y 0) t = 1/10 ∧ segB μ X (Y 0) t = 4/5
  · -- only the first point occurs: U_1 = Q1_1, so θ = 1 (generic)
    obtain ⟨t, ht1, ht2⟩ := hex
    have hc : ∫ s in (0:ℝ)..1, (w (surv μ (Y 0) s) + w (surv μ (Y 0) (1 + s))) =
        ∫ s in (0:ℝ)..1, (w (9/10) + w 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le zero_le_one]
      filter_upwards [hpts] with s h hs
      rw [hU1' s hs]
      rcases h hs with ⟨a1, b1, c1⟩ | ⟨a2, b2, c2⟩
      · rw [a1, b1, c1]; norm_num
      · exfalso
        rcases le_total t s with hts | hst
        · have := segA_anti (μ := μ) (X := X) (Z := Y 0) hts; linarith
        · have := segB_anti (μ := μ) (X := X) (Z := Y 0) hst; linarith
    rw [hU1, hc] at u0
    rw [intervalIntegral.integral_const] at u0
    simp only [smul_eq_mul, sub_zero, one_mul] at u0
    have e : (1 - θ) * ((w (1/5 + B2) + w 0) - (w (9/10) + w 0)) = 0 := by
      linear_combination u0
    rcases mul_eq_zero.mp e with h | h
    · linarith
    · exact hQ (by linarith)
  · -- only the second point occurs: U_1 = Q2_1, so θ = 0
    have hc : ∫ s in (0:ℝ)..1, (w (surv μ (Y 0) s) + w (surv μ (Y 0) (1 + s))) =
        ∫ s in (0:ℝ)..1, (w (1/5 + B2) + w 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le zero_le_one]
      filter_upwards [hpts] with s h hs
      rw [hU1' s hs]
      rcases h hs with ⟨a1, b1, c1⟩ | ⟨a2, b2, c2⟩
      · exact absurd ⟨s, a1, b1⟩ hex
      · rw [a2, b2, c2]
    rw [hU1, hc] at u0
    rw [intervalIntegral.integral_const] at u0
    simp only [smul_eq_mul, sub_zero, one_mul] at u0
    have e : θ * ((w (9/10) + w 0) - (w (1/5 + B2) + w 0)) = 0 := by
      linear_combination u0
    rcases mul_eq_zero.mp e with h | h
    · linarith
    · exact hQ (by linarith)


end

end EqUpsC1

#print axioms EqUpsC1.seg_not_memG
#print axioms EqUpsC1.path_memG
