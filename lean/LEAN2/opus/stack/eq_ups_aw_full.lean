/-
eq:ups:aw (Corollary "allocation-wise criterion"), APPROACH/claims/eq.tex l.284; proof
APPROACH/proofs/eq.tex, "Proof of Corollary eq:ups:aw".

Statement checked: if for some `c` every agent `j ≠ c` has `P(Y_j > 0) ≤ γ(w)`, then
`Σ_i λ_i ρ_w(Y_i) ≤ h(λ)`; more generally (localised version of the proof): with
`O = {at least two non-centre agents are positive}`, `Z = 1 - Y_c` and
`σ_j = P(Y_j > 0, Oᶜ) + E[(Y_j/Z) 1_{O ∩ {Z > 0}}]`, if `σ_j ≤ γ` for every `j ≠ c` with
`P(Y_j > 0, O) > 0`, then `Σ_i λ_i ρ_w(Y_i) ≤ h(λ)`.  (`σ_j ≤ P(Y_j > 0)`, so the localised version
contains the simple one.)

Lean: `IsWeight w`, `IsConcEnv w wb`, `IsGreatest (gammaSet w wb) γ` (EqBase), `λ ≥ 0`,
`hlam lam w = H(λ_1 w, …, λ_n w) = h(λ)` (sSup over `Δ_n`).  No atomlessness and no continuity of `w`
are needed (the bound holds on every probability space).
Proof: `c` at the bottom, the others share `[Y_c, 1)` (`StackCore.covN`); a non-centre agent `j`
covers level `s < 1` with probability `E[(Y_j/Z) 1{Y_c ≤ s}] ≤ σ_j`.  If `P(Y_j > 0, O) > 0`, its
coverage is `≤ γ`, so `w̄ = w` there and `ρ_w(Y_j) ≤ ∫ w̄(S_{Y_j}) ≤ ∫ w̄(coverage) = ∫ w(coverage)`;
if `P(Y_j > 0, O) = 0`, then a.s. `Y_j ∈ {0, Z}` and its coverage is the top-piece coverage
`P(1 - Y_j ≤ s)`, exact (`StackBlock.top_exact`).  The coverage vector lies in `Δ_n`, so the
integrand is `≤ h(λ)`.  (This replaces the conditional jackpot of the written proof: the rotation
average of the block gives the same coverage `E[(Y_j/Z) 1{Y_c ≤ s}]` directly.)
-/
import eq_ups_centre_full

open MeasureTheory Set Filter EqBase StackMajor StackBlock StackCore EqUpsCentreFull

namespace EqUpsAwFull

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `O`: at least two non-centre agents are positive -/
def Oset {n : ℕ} (c : Fin n) (Y : Fin n → Ω → ℝ) : Set Ω :=
  {ω | ∃ j k, j ≠ c ∧ k ≠ c ∧ j ≠ k ∧ 0 < Y j ω ∧ 0 < Y k ω}

/-- integrand of `σ_j` -/
noncomputable def sigF {n : ℕ} (c : Fin n) (Y : Fin n → Ω → ℝ) (j : Fin n) (ω : Ω) : ℝ :=
  (if 0 < Y j ω ∧ ω ∉ Oset c Y then 1 else 0) +
    (if ω ∈ Oset c Y ∧ 0 < 1 - Y c ω then Y j ω / (1 - Y c ω) else 0)

/-- `σ_j = P(Y_j > 0, Oᶜ) + E[(Y_j/Z) 1_{O ∩ {Z>0}}]`, `Z = 1 - Y_c` -/
noncomputable def sigma (μ : Measure Ω) {n : ℕ} (c : Fin n) (Y : Fin n → Ω → ℝ) (j : Fin n) : ℝ :=
  μ.real {ω | 0 < Y j ω ∧ ω ∉ Oset c Y} +
    ∫ ω, (if ω ∈ Oset c Y ∧ 0 < 1 - Y c ω then Y j ω / (1 - Y c ω) else 0) ∂μ

section
variable {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) (c : Fin n)
include hY

lemma Oset_meas : MeasurableSet (Oset c Y) := by
  have e : Oset c Y = ⋃ j, ⋃ k, ({_ω : Ω | j ≠ c ∧ k ≠ c ∧ j ≠ k} ∩
      ({ω | 0 < Y j ω} ∩ {ω | 0 < Y k ω})) := by
    ext ω; simp [Oset, and_assoc]
  rw [e]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const (hY.1 j)).inter (measurableSet_lt measurable_const (hY.1 k)))

lemma ratio_le {j : Fin n} (hjc : j ≠ c) (ω : Ω) : Y j ω ≤ 1 - Y c ω := by
  have := alloc_le_one hY {c, j} ω; rw [Finset.sum_pair (Ne.symm hjc)] at this; linarith

lemma sigF_meas (j : Fin n) : Measurable (sigF c Y j) := by
  have hO := Oset_meas hY c
  unfold sigF
  refine Measurable.add (Measurable.ite ((measurableSet_lt measurable_const (hY.1 j)).inter hO.compl)
    measurable_const measurable_const) (Measurable.ite (hO.inter (measurableSet_lt measurable_const
      (measurable_const.sub (hY.1 c)))) ((hY.1 j).div (measurable_const.sub (hY.1 c))) measurable_const)

lemma sigF_mem {j : Fin n} (hjc : j ≠ c) (ω : Ω) : 0 ≤ sigF c Y j ω ∧ sigF c Y j ω ≤ 1 := by
  have hr := ratio_le hY c hjc ω
  have h0 := hY.2.1 j ω
  unfold sigF
  by_cases hO : ω ∈ Oset c Y
  · have : ¬ (0 < Y j ω ∧ ω ∉ Oset c Y) := fun h => h.2 hO
    simp only [this, if_false, zero_add]
    split_ifs with h
    · exact ⟨div_nonneg h0 h.2.le, (div_le_one h.2).2 hr⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · simp only [hO, false_and, if_false, add_zero]
    split_ifs <;> norm_num

lemma sigma_eq (j : Fin n) (hjc : j ≠ c) : sigma μ c Y j = ∫ ω, sigF c Y j ω ∂μ := by
  have hO := Oset_meas hY c
  have hm1 : MeasurableSet {ω | 0 < Y j ω ∧ ω ∉ Oset c Y} :=
    (measurableSet_lt measurable_const (hY.1 j)).inter hO.compl
  have i2 : Integrable (fun ω => if ω ∈ Oset c Y ∧ 0 < 1 - Y c ω then Y j ω / (1 - Y c ω) else 0) μ :=
    Integrable.of_bound (Measurable.ite (hO.inter (measurableSet_lt measurable_const
      (measurable_const.sub (hY.1 c)))) ((hY.1 j).div (measurable_const.sub (hY.1 c)))
        measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        split_ifs with h
        · rw [abs_of_nonneg (div_nonneg (hY.2.1 j ω) h.2.le)]
          exact (div_le_one h.2).2 (ratio_le hY c hjc ω)
        · simp)
  have e1 : (fun ω => if 0 < Y j ω ∧ ω ∉ Oset c Y then (1:ℝ) else 0) =
      {ω | 0 < Y j ω ∧ ω ∉ Oset c Y}.indicator (fun _ => 1) := by
    ext ω; simp [Set.indicator]
  unfold sigma sigF
  rw [integral_add _ i2, e1, integral_indicator_const _ hm1, smul_eq_mul, mul_one]
  rw [e1]; exact (integrable_const (1:ℝ)).indicator hm1

/-- `σ_j ≤ P(Y_j > 0)` -/
lemma sigma_le (j : Fin n) (hjc : j ≠ c) : sigma μ c Y j ≤ μ.real {ω | 0 < Y j ω} := by
  rw [sigma_eq hY c j hjc]
  have hm : MeasurableSet {ω | 0 < Y j ω} := measurableSet_lt measurable_const (hY.1 j)
  rw [← mul_one (μ.real _), ← smul_eq_mul, ← integral_indicator_const _ hm]
  refine integral_mono (Integrable.of_bound (sigF_meas hY c j).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sigF_mem hY c hjc ω).1]; exact (sigF_mem hY c hjc ω).2))
    ((integrable_const (1:ℝ)).indicator hm) fun ω => ?_
  by_cases hj : 0 < Y j ω
  · simp only [Set.indicator, mem_ofPred_eq, hj, if_true]; exact (sigF_mem hY c hjc ω).2
  · have h0 : Y j ω = 0 := le_antisymm (not_lt.1 hj) (hY.2.1 j ω)
    simp [Set.indicator, hj, sigF, h0]

/-- the coverage of a non-centre agent is at most `σ_j` -/
lemma cov_le_sigma {j : Fin n} (hjc : j ≠ c) (s : ℝ) :
    bc μ (Y c) (fun _ => 1) (Y j) s ≤ sigma μ c Y j := by
  rw [sigma_eq hY c j hjc]
  have hb := blockN hY hjc
  refine integral_mono (Integrable.of_bound (measurable_bcF hb s).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bcF_mem hb s ω).1]; exact (bcF_mem hb s ω).2))
    (Integrable.of_bound (sigF_meas hY c j).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sigF_mem hY c hjc ω).1]; exact (sigF_mem hY c hjc ω).2))
    fun ω => ?_
  have hr := ratio_le hY c hjc ω
  have h0 := hY.2.1 j ω
  have hs0 := (sigF_mem hY c hjc ω).1
  simp only [bcF]
  split_ifs with hs
  · have hZ : 0 < 1 - Y c ω := by linarith [hs.1, hs.2]
    by_cases hO : ω ∈ Oset c Y
    · have : sigF c Y j ω = Y j ω / (1 - Y c ω) := by simp [sigF, hO, hZ]
      rw [this]
    · by_cases hj : 0 < Y j ω
      · have : sigF c Y j ω = 1 := by simp [sigF, hO, hj]
        rw [this]; exact (div_le_one hZ).2 hr
      · have : Y j ω = 0 := le_antisymm (not_lt.1 hj) h0
        rw [this, zero_div]; exact hs0
  · exact hs0

/-- an agent that is positive only off `O` covers level `s < 1` with the top-piece probability -/
lemma cov_good {j : Fin n} (hjc : j ≠ c) (hgood : μ {ω | 0 < Y j ω ∧ ω ∈ Oset c Y} = 0)
    {s : ℝ} (hs : s < 1) : bc μ (Y c) (fun _ => 1) (Y j) s = μ.real {ω | 1 - Y j ω ≤ s} := by
  have hae : ∀ᵐ ω ∂μ, ω ∉ {ω | 0 < Y j ω ∧ ω ∈ Oset c Y} :=
    measure_eq_zero_iff_ae_notMem.1 hgood
  have hm : MeasurableSet {ω | 1 - Y j ω ≤ s} :=
    measurableSet_le (measurable_const.sub (hY.1 j)) measurable_const
  unfold bc
  rw [← mul_one (μ.real _), ← smul_eq_mul, ← integral_indicator_const _ hm]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  simp only [mem_ofPred_eq, not_and] at hω
  simp only [bcF, Set.indicator, mem_ofPred_eq]
  by_cases hj : 0 < Y j ω
  · have hnO := hω hj
    have hk : ∀ k, k ≠ c → k ≠ j → Y k ω = 0 := fun k hkc hkj => by
      by_contra hne
      exact hnO ⟨j, k, hjc, hkc, Ne.symm hkj, hj, lt_of_le_of_ne (hY.2.1 k ω) (Ne.symm hne)⟩
    have hsum : Y j ω = 1 - Y c ω := by
      have := split2 (fun i => Y i ω) (Ne.symm hjc)
      rw [hY.2.2 ω] at this
      have hz : ∑ i ∈ (Finset.univ.erase c).erase j, Y i ω = 0 :=
        Finset.sum_eq_zero fun i hi => hk i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
          (Finset.ne_of_mem_erase hi)
      linarith
    have hZ : 0 < 1 - Y c ω := by linarith
    by_cases h : 1 - Y j ω ≤ s
    · rw [if_pos ⟨by linarith, hs⟩, if_pos h, hsum, div_self hZ.ne']
    · rw [if_neg (fun h' => h (by linarith [h'.1])), if_neg h]
  · have h0 : Y j ω = 0 := le_antisymm (not_lt.1 hj) (hY.2.1 j ω)
    have : ¬ (1 - Y j ω ≤ s) := by rw [h0]; linarith
    rw [if_neg this, h0, zero_div]; split_ifs <;> rfl

/-- **localised allocation-wise criterion** -/
theorem aw_local (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) {w wb : ℝ → ℝ} (hw : IsWeight w)
    (hwb : IsConcEnv w wb) {γ : ℝ} (hγ : IsGreatest (gammaSet w wb) γ)
    (hloc : ∀ j, j ≠ c → 0 < μ.real {ω | 0 < Y j ω ∧ ω ∈ Oset c Y} → sigma μ c Y j ≤ γ) :
    ∑ i, lam i * rho μ w (Y i) ≤ hlam lam w := by
  set u : Fin n → ℝ → ℝ := fun i x => lam i * w x with hu
  have hbdd : BddAbove (Hset u) := Hset_bdd fun i => bdd_smul (w_bdd hw) _
  have key : ∀ i, lam i * rho μ w (Y i) ≤ ∫ s, u i (covN μ c Y i s) ∂lev ∧
      Integrable (fun s => u i (covN μ c Y i s)) lev := by
    intro i
    by_cases hic : i = c
    · subst hic
      have e : (fun s => u i (covN μ i Y i s)) = fun s => lam i * w (surv μ (Y i) s) := by
        ext s; simp [u, covN]
      rw [e, integral_const_mul, rho_eq_lev hw.zero (alloc_one hY i)]
      exact ⟨le_rfl, (integrable_wsurv hw _).const_mul _⟩
    have e : (fun s => u i (covN μ c Y i s)) =
        fun s => lam i * w (bc μ (Y c) (fun _ => 1) (Y i) s) := by
      ext s; simp [u, covN, hic]
    rw [e, integral_const_mul, rho_eq_lev hw.zero (alloc_one hY i)]
    have hb := blockN hY hic
    by_cases hbad : 0 < μ.real {ω | 0 < Y i ω ∧ ω ∈ Oset c Y}
    · have hσ := hloc i hic hbad
      have heq : ∀ s, w (bc μ (Y c) (fun _ => 1) (Y i) s) = wb (bc μ (Y c) (fun _ => 1) (Y i) s) :=
        fun s => hγ.1.2 _ ⟨(bc_mem hb s).1, (cov_le_sigma hY c hic s).trans hσ⟩
      simp only [heq]
      obtain ⟨i1, i2, i3⟩ := block_major (μ := μ) hb hwb.1
      exact ⟨mul_le_mul_of_nonneg_left ((integral_mono (integrable_wsurv hw _) i2
        fun s => hwb.2.1 _ (surv_mem s)).trans i3) (hlam0 i), i1.const_mul _⟩
    · have hgood : μ {ω | 0 < Y i ω ∧ ω ∈ Oset c Y} = 0 := by
        have h0 : μ.real {ω | 0 < Y i ω ∧ ω ∈ Oset c Y} = 0 :=
          le_antisymm (not_lt.1 hbad) measureReal_nonneg
        rwa [measureReal_eq_zero_iff (measure_ne_top _ _)] at h0
      have hae0 : (fun s => w (bc μ (Y c) (fun _ => 1) (Y i) s)) =ᵐ[lev]
          fun s => w (μ.real {ω | 1 - Y i ω ≤ s}) := by
        filter_upwards [mem_lev_lt_one] with s hs
        rw [cov_good hY c hic hgood hs.2]
      have hae : (fun s => lam i * w (bc μ (Y c) (fun _ => 1) (Y i) s)) =ᵐ[lev]
          fun s => lam i * w (μ.real {ω | 1 - Y i ω ≤ s}) := by
        filter_upwards [hae0] with s hs
        rw [hs]
      have hmono : Monotone fun s => w (μ.real {ω | 1 - Y i ω ≤ s}) := fun a b hab =>
        hw.mono (top_mem _ a) (top_mem _ b) (measureReal_mono (fun ω (h : 1 - Y i ω ≤ a) =>
          (show 1 - Y i ω ≤ b by linarith)) (measure_ne_top _ _))
      have hint : Integrable (fun s => lam i * w (μ.real {ω | 1 - Y i ω ≤ s})) lev :=
        (Integrable.of_bound hmono.measurable.aestronglyMeasurable 1
          (Eventually.of_forall fun s => by
            have := w_mem hw (top_mem (μ := μ) (Y i) s)
            rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])).const_mul _
      rw [integral_congr_ae hae0, top_exact hw.zero (hY.1 i) (alloc_one hY i)]
      exact ⟨le_of_eq (by rw [rho_eq_lev hw.zero (alloc_one hY i)]), hint.congr hae.symm⟩
  exact integrate_bound u (covN μ c Y) _ (fun i => (key i).1) (fun i => (key i).2)
    (by filter_upwards [mem_lev_lt_one] with s hs
        exact le_Hval hbdd (covN_simplex hY c hs.2))

end

/-- **eq:ups:aw, full statement.** -/
theorem eq_ups_aw_full {n : ℕ} (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) {w wb : ℝ → ℝ}
    (hw : IsWeight w) (hwb : IsConcEnv w wb) {γ : ℝ} (hγ : IsGreatest (gammaSet w wb) γ)
    {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    -- the criterion as stated
    ((∃ c, ∀ j, j ≠ c → μ.real {ω | 0 < Y j ω} ≤ γ) → ∑ i, lam i * rho μ w (Y i) ≤ hlam lam w) ∧
    -- the localised version of the proof
    (∀ c, (∀ j, j ≠ c → 0 < μ.real {ω | 0 < Y j ω ∧ ω ∈ Oset c Y} → sigma μ c Y j ≤ γ) →
      ∑ i, lam i * rho μ w (Y i) ≤ hlam lam w) ∧
    -- σ_j ≤ P(Y_j > 0), so the localised version contains the simple one
    (∀ c j, j ≠ c → sigma μ c Y j ≤ μ.real {ω | 0 < Y j ω}) := by
  refine ⟨fun ⟨c, hc⟩ => aw_local hY c lam hlam0 hw hwb hγ fun j hjc _ =>
      (sigma_le hY c j hjc).trans (hc j hjc),
    fun c hloc => aw_local hY c lam hlam0 hw hwb hγ hloc, fun c j hjc => sigma_le hY c j hjc⟩

end EqUpsAwFull

#print axioms EqUpsAwFull.eq_ups_aw_full
