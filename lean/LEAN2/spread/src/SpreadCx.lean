/-
dep:spread:thm, the "External result (classical)" of the proof (module `SpreadCx`).

(a) Statement proved here: for every coupling π of two copies of the law with quantile
function Q (assumption (D) in quantile form, finite mean),
  ES_q(counter-monotone sum Q(U)+Q(1−U)) ≤ ES_q(X_1+X_2 under π).
This removes the hypothesis `hcx` of the earlier conditional version.

(b) Definitions: `VaR`, `ES`, `Couplings`, `sumLaw`, `lawQ`, `HypD`, `counterCoupling`
are those of `SpreadCoupling` (faithful to APPROACH/claims/dep.tex l. 15, l. 98).
`psi α β x = (x−β)_+ − (α−x)_+` is an auxiliary dual potential.

(c) Route (differs from the document, which cites the classical convex-order result):
  1. Quantile representation: the law of v ↦ VaR_v(ν) under U uniform is ν
     (`EqUniformLaw.quantile_map`, wave5/B infrastructure). Hence the
     Rockafellar–Uryasev identity at t₀ = VaR_q(ν):
       ∫_q^1 VaR_v(ν) dv = (1−q)t₀ + ∫ (z−t₀)_+ dν.
  2. Duality bound: for α ≤ β, α+β = t, (x+y−t)_+ ≥ psi(x) + psi(y) pointwise, so
     E(X_1+X_2−t)_+ ≥ 2 E psi(X), which depends on the marginal only.
  3. With α = Q(m) (or α = β = t/2 when t < 2Q(m)) this gives, for every t,
     (1−q)t + E(X_1+X_2−t)_+ ≥ 2∫_0^m Q + 2∫_c^1 Q = (1−q)·ES_q(counter-monotone sum).
  The proof is specific to this setting (two copies of one law with convex,
  non-decreasing Q), which is all the claim needs; it is not the general
  convex-order theorem.
-/
import SpreadCoupling
import EqUniformLaw

open Set MeasureTheory ProbabilityTheory Filter

namespace Spread

/-! ### Generic facts on VaR as a function of the level -/

lemma VaR_bdd {ν : Measure ℝ} [IsProbabilityMeasure ν] {q : ℝ} (hq : 0 < q) :
    BddBelow {x : ℝ | q ≤ ν.real (Iic x)} := by
  obtain ⟨a, ha⟩ := eventually_atBot.1
    ((tendsto_order.1 (tendsto_cdf_atBot (μ := ν))).2 q hq)
  refine ⟨a, fun y hy => ?_⟩
  by_contra hya; push Not at hya
  have := ha y hya.le
  rw [cdf_eq_real] at this
  exact absurd hy (not_le.2 this)

lemma VaR_nonempty {ν : Measure ℝ} [IsProbabilityMeasure ν] {q : ℝ} (hq1 : q < 1) :
    {x : ℝ | q ≤ ν.real (Iic x)}.Nonempty := by
  obtain ⟨a, ha⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_cdf_atTop (μ := ν))).1 q hq1)
  exact ⟨a, by have := ha a le_rfl; rw [cdf_eq_real] at this; exact this.le⟩

lemma VaR_mono_level {ν : Measure ℝ} [IsProbabilityMeasure ν] {v v' : ℝ} (hv : 0 < v)
    (hvv : v ≤ v') (hv' : v' < 1) : VaR v ν ≤ VaR v' ν :=
  csInf_le_csInf (VaR_bdd hv) (VaR_nonempty hv') fun _ hx => le_trans hvv hx

/-- For every coupling, `v ↦ VaR_v(X_1+X_2)` is integrable on `[q,1]`. -/
theorem VaR_sum_intervalIntegrable {Q : ℝ → ℝ} (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {π : Measure (ℝ × ℝ)} (hπ : π ∈ Couplings (lawQ Q)) :
    IntervalIntegrable (fun v => VaR v (sumLaw π)) volume q 1 := by
  have := sumLaw_prob hπ.1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hq1.le]
  have hQ : IntervalIntegrable Q volume q 1 := Q_ii h hq0.le hq1.le le_rfl
  have h1 := (Q_ii h (a := (1 + q) / 2) (b := 1) (by linarith) (by linarith) le_rfl).comp_add_right
    (1 / 2)
  have h2 := h1.comp_mul_left (c := 1 / 2)
  have e1 : ((1 + q) / 2 - 1 / 2) / (1 / 2 : ℝ) = q := by ring
  have e2 : (1 - 1 / 2) / (1 / 2 : ℝ) = 1 := by norm_num
  rw [e1, e2] at h2
  have e3 : (fun x : ℝ => (fun x => Q (x + 1 / 2)) (1 / 2 * x)) = fun v => Q ((1 + v) / 2) := by
    funext v; simp only; congr 1; ring
  rw [e3] at h2
  have hg : IntegrableOn (fun v => |Q v + Q 0| + |2 * Q ((1 + v) / 2)|) (Ioo q 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hq1.le]
    exact (hQ.add intervalIntegrable_const).abs.add (h2.const_mul 2).abs
  refine hg.mono' ?_ ?_
  · refine (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo ?_).aestronglyMeasurable
    intro x hx y hy hxy
    exact VaR_mono_level (by linarith [hx.1]) hxy hy.2
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
    have hl := le_VaR_sum h hπ hv'
    have hu := VaR_sum_le h hπ hv'
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (Q v + Q 0), abs_nonneg (2 * Q ((1 + v) / 2))]
    · linarith [le_abs_self (2 * Q ((1 + v) / 2)), abs_nonneg (Q v + Q 0)]

/-! ### Quantile representation and the Rockafellar–Uryasev identity -/

lemma VaR_ae_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (fun v => EqUniformLaw.quantile ν v) =ᵐ[unif] fun v => VaR v ν := by
  refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
  simp only [EqUniformLaw.quantile, if_pos hv, VaR]
  congr 1; ext x; simp only [mem_ofPred_eq, cdf_eq_real]

lemma map_VaR (ν : Measure ℝ) [IsProbabilityMeasure ν] : unif.map (fun v => VaR v ν) = ν := by
  rw [← Measure.map_congr (VaR_ae_quantile ν)]
  exact EqUniformLaw.quantile_map ν

lemma VaR_aemeas (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    AEMeasurable (fun v => VaR v ν) unif :=
  (EqUniformLaw.measurable_quantile ν).aemeasurable.congr (VaR_ae_quantile ν)

/-- Rockafellar–Uryasev at `t₀ = VaR_q(ν)`. -/
theorem RU_identity (ν : Measure ℝ) [IsProbabilityMeasure ν] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hi : IntervalIntegrable (fun v => VaR v ν) volume q 1) :
    ∫ v in q..1, VaR v ν = (1 - q) * VaR q ν + ∫ z, max (z - VaR q ν) 0 ∂ν := by
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = VaR q ν := ⟨_, rfl⟩
  rw [← ht0]
  have e1 : ∫ z, max (z - t0) 0 ∂ν = ∫ v in (0:ℝ)..1, max (VaR v ν - t0) 0 := by
    conv_lhs => rw [← map_VaR ν]
    have hc : Continuous fun z : ℝ => max (z - t0) 0 := by fun_prop
    rw [integral_map (VaR_aemeas ν) hc.aestronglyMeasurable, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    rfl
  have h0 : EqOn (fun v => max (VaR v ν - t0) 0) (fun _ => (0:ℝ)) (Ioo 0 q) := by
    intro v hv
    have := VaR_mono_level (ν := ν) hv.1 hv.2.le hq1
    simp only; rw [ht0] ; exact max_eq_right (by linarith)
  have h1 : EqOn (fun v => max (VaR v ν - t0) 0) (fun v => VaR v ν - t0) (Ioo q 1) := by
    intro v hv
    have := VaR_mono_level (ν := ν) hq0 hv.1.le hv.2
    simp only; rw [ht0]; exact max_eq_left (by linarith)
  have ii0 : IntervalIntegrable (fun v => max (VaR v ν - t0) 0) volume 0 q := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hq0.le]
    exact (integrableOn_zero).congr_fun (fun v hv => (h0 hv).symm) measurableSet_Ioo
  have ii1 : IntervalIntegrable (fun v => max (VaR v ν - t0) 0) volume q 1 := by
    have := hi.sub (intervalIntegrable_const (c := t0))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hq1.le] at this ⊢
    exact this.congr_fun (fun v hv => (h1 hv).symm) measurableSet_Ioo
  rw [e1, ← intervalIntegral.integral_add_adjacent_intervals ii0 ii1,
    intervalIntegral.integral_congr_Ioo_of_le hq0.le h0,
    intervalIntegral.integral_congr_Ioo_of_le hq1.le h1, intervalIntegral.integral_zero,
    intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

/-! ### The dual potential -/

/-- `psi α β x = (x − β)_+ − (α − x)_+`. -/
noncomputable def psi (α β x : ℝ) : ℝ := max (x - β) 0 - max (α - x) 0

lemma psi_feasible {α β t : ℝ} (hab : α ≤ β) (ht : α + β = t) (x y : ℝ) :
    psi α β x + psi α β y ≤ max (x + y - t) 0 := by
  unfold psi
  rcases le_total (x - β) 0 with h1 | h1 <;> rcases le_total (α - x) 0 with h2 | h2 <;>
  rcases le_total (y - β) 0 with h3 | h3 <;> rcases le_total (α - y) 0 with h4 | h4 <;>
  simp only [max_eq_left, max_eq_right, h1, h2, h3, h4] <;>
  first
  | exact le_max_of_le_right (by linarith)
  | exact le_max_of_le_left (by linarith)

lemma psi_cont (α β : ℝ) : Continuous (psi α β) := by unfold psi; fun_prop

lemma psi_bound (α β x : ℝ) : |psi α β x| ≤ |x| + (|α| + |β|) := by
  unfold psi
  rw [abs_le]
  constructor
  · have := le_max_right (x - β) 0
    have := max_le (show α - x ≤ |x| + |α| by linarith [neg_abs_le x, le_abs_self α])
      (show (0:ℝ) ≤ |x| + |α| by positivity)
    linarith [abs_nonneg β]
  · have := max_le (show x - β ≤ |x| + |β| by linarith [le_abs_self x, neg_abs_le β])
      (show (0:ℝ) ≤ |x| + |β| by positivity)
    have := le_max_right (α - x) 0
    linarith [abs_nonneg α]

/-! ### Integrals against `lawQ Q` -/

section Integrals
variable {Q : ℝ → ℝ}

lemma Qh_integrable (h : HypD Q) : Integrable (Qh Q) unif :=
  h.integ.congr_fun (fun _ hu => (Qh_eq hu).symm) measurableSet_Ioo

lemma comp_Qh_integrable (h : HypD Q) {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (hb : ∀ x, |f x| ≤ |x| + K) : Integrable (fun u => f (Qh Q u)) unif := by
  refine ((Qh_integrable h).abs.add (integrable_const K)).mono'
    (hf.measurable.comp (Qh_meas h)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  exact hb _

lemma integrable_lawQ (h : HypD Q) {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (hb : ∀ x, |f x| ≤ |x| + K) : Integrable f (lawQ Q) := by
  rw [lawQ_eq, integrable_map_measure hf.aestronglyMeasurable (Qh_meas h).aemeasurable]
  exact comp_Qh_integrable h hf hb

lemma integral_lawQ (h : HypD Q) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(lawQ Q) = ∫ u in (0:ℝ)..1, f (Q u) := by
  rw [lawQ_eq, integral_map (Qh_meas h).aemeasurable hf.aestronglyMeasurable,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => by simp only [Qh_eq hu])

lemma comp_Q_ii (h : HypD Q) {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (hb : ∀ x, |f x| ≤ |x| + K) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun u => f (Q u)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have : IntegrableOn (fun u => f (Qh Q u)) (Ioo 0 1) := comp_Qh_integrable h hf hb
  exact (this.mono_set (Ioo_subset_Ioo ha hb1)).congr_fun
    (fun u hu => by
      show f (Qh Q u) = f (Q u)
      rw [Qh_eq (show u ∈ Ioo (0:ℝ) 1 from ⟨by linarith [hu.1], by linarith [hu.2]⟩)])
    measurableSet_Ioo

lemma integrable_comp_fst {π : Measure (ℝ × ℝ)} {μ : Measure ℝ} (hπ : π ∈ Couplings μ)
    {f : ℝ → ℝ} (hf : Integrable f μ) : Integrable (fun z => f z.1) π := by
  rw [← hπ.2.1] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).1 hf

lemma integrable_comp_snd {π : Measure (ℝ × ℝ)} {μ : Measure ℝ} (hπ : π ∈ Couplings μ)
    {f : ℝ → ℝ} (hf : Integrable f μ) : Integrable (fun z => f z.2) π := by
  rw [← hπ.2.2] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).1 hf

lemma integral_comp_fst {π : Measure (ℝ × ℝ)} {μ : Measure ℝ} (hπ : π ∈ Couplings μ)
    {f : ℝ → ℝ} (hf : Continuous f) : ∫ z, f z.1 ∂π = ∫ x, f x ∂μ := by
  rw [← hπ.2.1, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

lemma integral_comp_snd {π : Measure (ℝ × ℝ)} {μ : Measure ℝ} (hπ : π ∈ Couplings μ)
    {f : ℝ → ℝ} (hf : Continuous f) : ∫ z, f z.2 ∂π = ∫ x, f x ∂μ := by
  rw [← hπ.2.2, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

/-- Stop-loss lower bound through the dual potential. -/
lemma stoploss_ge (h : HypD Q) {π : Measure (ℝ × ℝ)} (hπ : π ∈ Couplings (lawQ Q))
    {α β t : ℝ} (hab : α ≤ β) (ht : α + β = t) :
    2 * ∫ u in (0:ℝ)..1, psi α β (Q u) ≤ ∫ z, max (z - t) 0 ∂(sumLaw π) := by
  have := hπ.1
  have hK : ∀ x, |psi α β x| ≤ |x| + (|α| + |β|) := psi_bound α β
  have hI := integrable_lawQ h (psi_cont α β) hK
  have hI1 := integrable_comp_fst hπ hI
  have hI2 := integrable_comp_snd hπ hI
  have hA : Integrable (fun x : ℝ => |x|) (lawQ Q) :=
    integrable_lawQ h continuous_abs (K := 0) (fun x => by simp)
  have hR : Integrable (fun z : ℝ × ℝ => max (z.1 + z.2 - t) 0) π := by
    refine (((integrable_comp_fst hπ hA).add (integrable_comp_snd hπ hA)).add
      (integrable_const |t|)).mono' (by fun_prop : Continuous fun z : ℝ × ℝ =>
        max (z.1 + z.2 - t) 0).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith [le_abs_self z.1, le_abs_self z.2, neg_abs_le t]
    · positivity
  rw [sumLaw, integral_map (by fun_prop : Measurable fun z : ℝ × ℝ => z.1 + z.2).aemeasurable
    (by fun_prop : Continuous fun z : ℝ => max (z - t) 0).aestronglyMeasurable]
  have hmono : ∫ z, (psi α β z.1 + psi α β z.2) ∂π ≤ ∫ z, max (z.1 + z.2 - t) 0 ∂π :=
    integral_mono (hI1.add hI2) hR fun z => psi_feasible hab ht z.1 z.2
  rw [integral_add hI1 hI2, integral_comp_fst hπ (psi_cont α β),
    integral_comp_snd hπ (psi_cont α β), integral_lawQ h (psi_cont α β)] at hmono
  linarith

/-- Lower bound on `∫_0^1 psi(Q)` by pieces on `[0,m]`, `[m,c]`, `[c,1]`. -/
lemma psi_integral_ge (h : HypD Q) {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hαm : α ≤ Q ((1 - q) / 2)) (hψ : ∀ x ≤ Q ((1 - q) / 2), x - α ≤ psi α β x) :
    ((∫ u in (0:ℝ)..((1 - q) / 2), Q u) - (1 - q) / 2 * α) +
      ((∫ u in ((1 + q) / 2)..1, Q u) - (1 - q) / 2 * β) ≤ ∫ u in (0:ℝ)..1, psi α β (Q u) := by
  set m := (1 - q) / 2 with hm
  set c := (1 + q) / 2 with hc
  have hm0 : 0 < m := by rw [hm]; linarith
  have hmc : m ≤ c := by rw [hm, hc]; linarith
  have hc1 : c < 1 := by rw [hc]; linarith
  have hK : ∀ x, |psi α β x| ≤ |x| + (|α| + |β|) := psi_bound α β
  have ii := fun a b (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) =>
    comp_Q_ii h (psi_cont α β) hK ha hab hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (ii 0 m le_rfl hm0.le (by linarith))
    (ii m 1 hm0.le (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (b := c) (ii m c hm0.le hmc (by linarith))
    (ii c 1 (by linarith) hc1.le le_rfl)]
  have hmem : ∀ u, u ∈ Ioo (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 := fun u hu => ⟨hu.1.le, hu.2⟩
  have hmI : m ∈ Ico (0:ℝ) 1 := ⟨hm0.le, by linarith⟩
  -- piece [0,m]
  have p1 : (∫ u in (0:ℝ)..m, Q u) - m * α ≤ ∫ u in (0:ℝ)..m, psi α β (Q u) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hm0.le
      ((Q_ii h le_rfl hm0.le (by linarith)).sub intervalIntegrable_const)
      (ii 0 m le_rfl hm0.le (by linarith)) (fun u hu => hψ (Q u)
        (h.mono (hmem u ⟨hu.1, by linarith [hu.2]⟩) hmI hu.2.le))
    rw [intervalIntegral.integral_sub (Q_ii h le_rfl hm0.le (by linarith))
      intervalIntegrable_const, intervalIntegral.integral_const] at this
    simp only [smul_eq_mul, sub_zero] at this
    linarith
  -- piece [m,c]
  have p2 : (0:ℝ) ≤ ∫ u in m..c, psi α β (Q u) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hmc intervalIntegrable_const
      (ii m c hm0.le hmc (by linarith)) (fun u hu => by
        have hQ : Q m ≤ Q u := h.mono hmI (hmem u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          hu.1.le
        show (0:ℝ) ≤ psi α β (Q u)
        unfold psi
        rw [max_eq_right (by linarith : α - Q u ≤ 0)]
        simp)
    simpa using this
  -- piece [c,1]
  have p3 : (∫ u in c..1, Q u) - m * β ≤ ∫ u in c..1, psi α β (Q u) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hc1.le
      ((Q_ii h (by linarith) hc1.le le_rfl).sub intervalIntegrable_const)
      (ii c 1 (by linarith) hc1.le le_rfl) (fun u hu => by
        have hQ : Q m ≤ Q u := h.mono hmI (hmem u ⟨by linarith [hu.1], hu.2⟩)
          (by linarith [hu.1])
        show Q u - β ≤ psi α β (Q u)
        unfold psi
        rw [max_eq_right (by linarith : α - Q u ≤ 0)]
        simp only [sub_zero]; exact le_max_left _ _)
    rw [intervalIntegral.integral_sub (Q_ii h (by linarith) hc1.le le_rfl)
      intervalIntegrable_const, intervalIntegral.integral_const] at this
    simp only [smul_eq_mul] at this
    have e : (1 - c) = m := by rw [hm, hc]; ring
    rw [e] at this
    linarith
  linarith

/-- **The classical external result, proved in this setting**: the counter-monotonic
coupling minimises `ES_q` of the sum over all couplings. -/
theorem counter_ES_min (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {π : Measure (ℝ × ℝ)} (hπ : π ∈ Couplings (lawQ Q)) :
    ES q (sumLaw (counterCoupling Q)) ≤ ES q (sumLaw π) := by
  have := sumLaw_prob hπ.1
  rw [counter_eq, ES_counter h hq0 hq1, ES]
  apply mul_le_mul_of_nonneg_left _ (by rw [one_div_nonneg]; linarith)
  rw [RU_identity (sumLaw π) hq0 hq1 (VaR_sum_intervalIntegrable h hq0 hq1 hπ)]
  set t := VaR q (sumLaw π)
  set m := (1 - q) / 2 with hm
  -- choose the dual potential
  obtain ⟨α, β, hab, ht, hαm, hψ⟩ : ∃ α β : ℝ, α ≤ β ∧ α + β = t ∧ α ≤ Q m ∧
      ∀ x ≤ Q m, x - α ≤ psi α β x := by
    by_cases ht2 : 2 * Q m ≤ t
    · refine ⟨Q m, t - Q m, by linarith, by ring, le_rfl, fun x hx => ?_⟩
      unfold psi
      rw [max_eq_left (by linarith : (0:ℝ) ≤ Q m - x)]
      linarith [le_max_right (x - (t - Q m)) 0]
    · push Not at ht2
      refine ⟨t / 2, t / 2, le_rfl, by ring, by linarith, fun x _ => ?_⟩
      unfold psi
      rcases le_total x (t / 2) with h1 | h1
      · rw [max_eq_right (by linarith : x - t / 2 ≤ 0), max_eq_left (by linarith : 0 ≤ t / 2 - x)]
        linarith
      · rw [max_eq_left (by linarith : 0 ≤ x - t / 2), max_eq_right (by linarith : t / 2 - x ≤ 0)]
        linarith
  have hs := stoploss_ge h hπ hab ht
  have hp := psi_integral_ge h hq0 hq1 hαm hψ
  rw [← hm] at hp
  have e : (1 - q) = 2 * m := by rw [hm]; ring
  rw [e]
  nlinarith

end Integrals

end Spread
