/-
dep:spread:thm, coupling semantics (module `SpreadCoupling`).

(a) Statement in words: see `SpreadAnalytic`. This module defines VaR, ES,
couplings and the two spreads exactly as in APPROACH/claims/dep.tex (l. 15
and l. 98) and identifies the spreads with the closed forms of Lemma
depP:spread:L1.

(b) Lean definitions against the document.
  * `unif` = Lebesgue measure restricted to (0,1): the law of U uniform on (0,1).
  * `lawQ Q` = law of Q(U): the law with quantile function Q (every law on ℝ is the
    law of its quantile function evaluated at a uniform variable).
  * `VaR q ν` = inf{x : ν(−∞,x] ≥ q}   -- document: VaR_q(X) = inf{x : P(X ≤ x) ≥ q}.
  * `ES q ν`  = (1/(1−q)) ∫_q^1 VaR_v(ν) dv  -- document: ES_q(X) = (1/(1−q)) ∫_q^1 VaR_v(X) dv.
  * `Couplings μ` = probability measures on ℝ×ℝ with both marginals μ
    (= all joint laws of (X_1, X_2) with X_1, X_2 ~ μ).
  * `sumLaw π` = law of X_1 + X_2 under π.
  * `SpVaR q μ` = sup VaR_q(X_1+X_2) − inf VaR_q(X_1+X_2) over couplings.
  * `SpES q μ`  = 2 ES_q(X_1) − inf ES_q(X_1+X_2) over couplings.
  * `HypD Q`: Q convex and non-decreasing on [0,1), and Q integrable on (0,1)
    (finite mean). The document's assumption (D) is "Q convex and strictly
    increasing on [0,1) with Q(0) = Q(0+) finite"; non-decreasing replaces strictly
    increasing (weaker hypothesis), and Q(0) = Q(0+) is automatic for a convex
    non-decreasing function on [0,1). (D) is the document's own reformulation of
    "non-increasing density on its support".

(c) Differences: the law is given through its quantile function Q (as in the
document's proof); suprema and infima are real `sSup`/`sInf` of the sets of values,
and every set used is shown non-empty and bounded where needed.
-/
import SpreadAnalytic
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntegrableOn

open Set MeasureTheory ProbabilityTheory Filter Topology

namespace Spread

/-- Law of a uniform variable on `(0,1)`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif, Real.volume_Ioo]⟩

/-- `VaR_q(ν) = inf{x : ν(−∞,x] ≥ q}`. -/
noncomputable def VaR (q : ℝ) (ν : Measure ℝ) : ℝ := sInf {x : ℝ | q ≤ ν.real (Iic x)}

/-- `ES_q(ν) = (1/(1−q)) ∫_q^1 VaR_v(ν) dv`. -/
noncomputable def ES (q : ℝ) (ν : Measure ℝ) : ℝ := 1 / (1 - q) * ∫ v in q..1, VaR v ν

/-- Couplings of two copies of `μ`. -/
def Couplings (μ : Measure ℝ) : Set (Measure (ℝ × ℝ)) :=
  {π | IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = μ}

/-- Law of `X_1 + X_2`. -/
noncomputable def sumLaw (π : Measure (ℝ × ℝ)) : Measure ℝ := π.map (fun z => z.1 + z.2)

/-- The VaR spread. -/
noncomputable def SpVaR (q : ℝ) (μ : Measure ℝ) : ℝ :=
  sSup ((fun π => VaR q (sumLaw π)) '' Couplings μ) - sInf ((fun π => VaR q (sumLaw π)) '' Couplings μ)

/-- The ES spread. -/
noncomputable def SpES (q : ℝ) (μ : Measure ℝ) : ℝ :=
  2 * ES q μ - sInf ((fun π => ES q (sumLaw π)) '' Couplings μ)

/-- The law with quantile function `Q`: the law of `Q(U)`. -/
noncomputable def lawQ (Q : ℝ → ℝ) : Measure ℝ := unif.map Q

/-- Assumption (D) in quantile form, plus finite mean. -/
structure HypD (Q : ℝ → ℝ) : Prop where
  conv : ConvexOn ℝ (Ico 0 1) Q
  mono : MonotoneOn Q (Ico 0 1)
  integ : IntegrableOn Q (Ioo 0 1)

/-! ### Generic facts on VaR -/

lemma VaR_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {q x : ℝ} (hq : 0 < q)
    (h : q ≤ ν.real (Iic x)) : VaR q ν ≤ x := by
  unfold VaR
  apply csInf_le _ (show x ∈ {x : ℝ | q ≤ ν.real (Iic x)} from h)
  obtain ⟨a, ha⟩ := eventually_atBot.1 ((tendsto_order.1 (tendsto_cdf_atBot (μ := ν))).2 q hq)
  refine ⟨a, fun y hy => ?_⟩
  by_contra hya; push Not at hya
  have := ha y hya.le
  simp only [mem_ofPred_eq] at hy
  rw [cdf_eq_real] at this; linarith

lemma le_VaR {ν : Measure ℝ} [IsProbabilityMeasure ν] {q y : ℝ} (hq1 : q < 1)
    (h : ∀ x < y, ν.real (Iic x) < q) : y ≤ VaR q ν := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((tendsto_order.1 (tendsto_cdf_atTop (μ := ν))).1 q hq1)
  apply le_csInf ⟨a, by have := ha a le_rfl; rw [cdf_eq_real] at this; exact this.le⟩
  intro x hx
  by_contra hxy; push Not at hxy
  have := h x hxy; simp only [mem_ofPred_eq] at hx; linarith

/-! ### The uniform law -/

lemma unif_real (s : Set ℝ) : unif.real s = (volume (s ∩ Ioo 0 1)).toReal := by
  simp [unif, measureReal_def, Measure.restrict_apply' measurableSet_Ioo]

lemma unif_real_le {s : Set ℝ} {a b : ℝ} (hab : a ≤ b) (h : s ∩ Ioo 0 1 ⊆ Icc a b) :
    unif.real s ≤ b - a := by
  rw [unif_real]
  have := measure_mono (μ := volume) h
  rw [Real.volume_Icc] at this
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
  rwa [ENNReal.toReal_ofReal (by linarith)] at this

lemma le_unif_real {s : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : Ioo a b ⊆ s) : b - a ≤ unif.real s := by
  rw [unif_real]
  have hsub : Ioo a b ⊆ s ∩ Ioo 0 1 := fun u hu => ⟨h hu, by linarith [hu.1], by linarith [hu.2]⟩
  have := measure_mono (μ := volume) hsub
  rw [Real.volume_Ioo] at this
  have hfin : volume (s ∩ Ioo (0:ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono inter_subset_right)
  have := ENNReal.toReal_mono hfin this
  rwa [ENNReal.toReal_ofReal (by linarith)] at this

/-! ### Continuity helpers -/

lemma exists_left {f : ℝ → ℝ} {v t lo : ℝ} (hlo : lo < v) (hc : ContinuousAt f v)
    (ht : t < f v) : ∃ v' ∈ Ioo lo v, t < f v' := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds ht))
  refine ⟨max ((lo + v) / 2) (v - ε / 2), ⟨?_, ?_⟩, hball ?_⟩
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · apply max_lt <;> linarith
  · rw [Real.dist_eq, abs_lt]; constructor
    · have := le_max_right ((lo + v) / 2) (v - ε / 2); linarith
    · have := max_lt (show (lo + v) / 2 < v by linarith) (show v - ε / 2 < v by linarith); linarith

lemma exists_right {f : ℝ → ℝ} {v t hi : ℝ} (hhi : v < hi) (hc : ContinuousAt f v)
    (ht : t < f v) : ∃ v' ∈ Ioo v hi, t < f v' := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds ht))
  refine ⟨min ((v + hi) / 2) (v + ε / 2), ⟨?_, ?_⟩, hball ?_⟩
  · apply lt_min <;> linarith
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · rw [Real.dist_eq, abs_lt]; constructor
    · have := lt_min (show v < (v + hi) / 2 by linarith) (show v < v + ε / 2 by linarith); linarith
    · have := min_le_right ((v + hi) / 2) (v + ε / 2); linarith

/-! ### The law `lawQ Q` -/

section Law
variable {Q : ℝ → ℝ}

lemma HypD.cont (h : HypD Q) : ContinuousOn Q (Ioo 0 1) := by
  have := h.conv.continuousOn_interior; rwa [interior_Ico] at this

lemma HypD.contAt (h : HypD Q) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : ContinuousAt Q v :=
  h.cont.continuousAt (Ioo_mem_nhds hv.1 hv.2)

open Classical in
/-- A measurable version of `Q`, equal to `Q` on `(0,1)`. -/
noncomputable def Qh (Q : ℝ → ℝ) : ℝ → ℝ := (Ioo (0:ℝ) 1).piecewise Q (fun _ => 0)

lemma Qh_meas (h : HypD Q) : Measurable (Qh Q) := by
  classical
  exact ContinuousOn.measurable_piecewise h.cont continuousOn_const measurableSet_Ioo

lemma Qh_eq {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : Qh Q u = Q u := by
  classical
  simp [Qh, Set.piecewise_eq_of_mem _ _ _ hu]

lemma lawQ_eq : lawQ Q = unif.map (Qh Q) :=
  Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono fun _ hu => (Qh_eq hu).symm)

lemma lawQ_prob (h : HypD Q) : IsProbabilityMeasure (lawQ Q) := by
  unfold lawQ; infer_instance

lemma lawQ_real (h : HypD Q) {s : Set ℝ} (hs : MeasurableSet s) :
    (lawQ Q).real s = unif.real (Qh Q ⁻¹' s) := by
  rw [lawQ_eq, measureReal_def, Measure.map_apply (Qh_meas h) hs, measureReal_def]

lemma mono_mem {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : u ∈ Ico (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩

/-- `P(Q(U) ≤ Q(v)) ≥ v`. -/
lemma lawQ_ge (h : HypD Q) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : v ≤ (lawQ Q).real (Iic (Q v)) := by
  rw [lawQ_real h measurableSet_Iic]
  have := le_unif_real (s := Qh Q ⁻¹' Iic (Q v)) le_rfl hv.1.le hv.2.le (fun u hu => by
    simp only [mem_preimage, mem_Iic]
    rw [Qh_eq ⟨hu.1, hu.2.trans hv.2⟩]
    exact h.mono (mono_mem ⟨hu.1, hu.2.trans hv.2⟩) (mono_mem hv) hu.2.le)
  simpa using this

/-- `P(Q(U) ≤ t) < v` when `t < Q(v)`. -/
lemma lawQ_lt (h : HypD Q) {v t : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (ht : t < Q v) :
    (lawQ Q).real (Iic t) < v := by
  obtain ⟨v', hv', htv'⟩ := exists_left hv.1 (h.contAt hv) ht
  rw [lawQ_real h measurableSet_Iic]
  have := unif_real_le (s := Qh Q ⁻¹' Iic t) hv'.1.le (fun u hu => by
    obtain ⟨hu1, hu2⟩ := hu
    simp only [mem_preimage, mem_Iic] at hu1
    rw [Qh_eq hu2] at hu1
    refine ⟨hu2.1.le, ?_⟩
    by_contra hlt; push Not at hlt
    have := h.mono (mono_mem ⟨hv'.1, hv'.2.trans hv.2⟩) (mono_mem hu2) hlt.le
    linarith)
  linarith [hv'.2]

/-- `VaR_v(Q(U)) = Q(v)`. -/
lemma VaR_lawQ (h : HypD Q) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : VaR v (lawQ Q) = Q v := by
  have := lawQ_prob h
  exact le_antisymm (VaR_le hv.1 (lawQ_ge h hv)) (le_VaR hv.2 fun x hx => lawQ_lt h hv hx)

end Law

/-! ### Couplings: general bounds -/

section Coupling
variable {Q : ℝ → ℝ}

lemma meas_sum_le (t : ℝ) : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ≤ t} :=
  measurableSet_le (by fun_prop) measurable_const

lemma sumLaw_real (π : Measure (ℝ × ℝ)) (t : ℝ) :
    (sumLaw π).real (Iic t) = π.real {z | z.1 + z.2 ≤ t} := by
  rw [sumLaw, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, measureReal_def]
  rfl

lemma sumLaw_prob {π : Measure (ℝ × ℝ)} (hπ : IsProbabilityMeasure π) :
    IsProbabilityMeasure (sumLaw π) := by
  unfold sumLaw; infer_instance

lemma fst_real {π : Measure (ℝ × ℝ)} {μ : Measure ℝ} (hπ : π ∈ Couplings μ) {s : Set ℝ}
    (hs : MeasurableSet s) : π.real (Prod.fst ⁻¹' s) = μ.real s := by
  rw [← hπ.2.1]; simp only [measureReal_def]; rw [Measure.map_apply measurable_fst hs]

lemma snd_real {π : Measure (ℝ × ℝ)} {μ : Measure ℝ} (hπ : π ∈ Couplings μ) {s : Set ℝ}
    (hs : MeasurableSet s) : π.real (Prod.snd ⁻¹' s) = μ.real s := by
  rw [← hπ.2.2]; simp only [measureReal_def]; rw [Measure.map_apply measurable_snd hs]

/-- Union bound: under every coupling, `P(X_1+X_2 ≤ 2Q((1+v)/2)) ≥ v`. -/
lemma sum_cdf_ge (h : HypD Q) {π : Measure (ℝ × ℝ)} (hπ : π ∈ Couplings (lawQ Q)) {v : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) : v ≤ (sumLaw π).real (Iic (2 * Q ((1 + v) / 2))) := by
  have := hπ.1
  obtain ⟨w, hw'⟩ : ∃ w, w = (1 + v) / 2 := ⟨_, rfl⟩
  rw [← hw']
  have hw : w ∈ Ioo (0:ℝ) 1 := ⟨by rw [hw']; linarith [hv.1], by rw [hw']; linarith [hv.2]⟩
  have htail : (lawQ Q).real (Ioi (Q w)) ≤ 1 - w := by
    rw [lawQ_real h measurableSet_Ioi]
    apply unif_real_le hw.2.le
    rintro u ⟨hu1, hu2⟩
    simp only [mem_preimage, mem_Ioi] at hu1
    rw [Qh_eq hu2] at hu1
    refine ⟨?_, hu2.2.le⟩
    by_contra hlt; push Not at hlt
    have := h.mono (mono_mem hu2) (mono_mem hw) hlt.le; linarith
  rw [sumLaw_real]
  have hsub : {z : ℝ × ℝ | z.1 + z.2 ≤ 2 * Q w}ᶜ ⊆
      Prod.fst ⁻¹' Ioi (Q w) ∪ Prod.snd ⁻¹' Ioi (Q w) := by
    intro z hz
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hz
    by_contra hn
    simp only [mem_union, mem_preimage, mem_Ioi, not_or, not_lt] at hn
    linarith [hn.1, hn.2]
  have h1 := measureReal_mono (μ := π) hsub
  have h2 := measureReal_union_le (μ := π) (Prod.fst ⁻¹' Ioi (Q w)) (Prod.snd ⁻¹' Ioi (Q w))
  rw [fst_real hπ measurableSet_Ioi, snd_real hπ measurableSet_Ioi] at h2
  have hc := measureReal_compl (μ := π) (meas_sum_le (2 * Q w))
  rw [probReal_univ] at hc
  linarith

/-- Lower bound: under every coupling, `P(X_1+X_2 ≤ x) < v` for `x < Q(v) + Q(0)`. -/
lemma sum_cdf_lt (h : HypD Q) {π : Measure (ℝ × ℝ)} (hπ : π ∈ Couplings (lawQ Q)) {v x : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) (hx : x < Q v + Q 0) : (sumLaw π).real (Iic x) < v := by
  have := hπ.1
  rw [sumLaw_real]
  have hsub : {z : ℝ × ℝ | z.1 + z.2 ≤ x} ⊆
      Prod.fst ⁻¹' Iic (x - Q 0) ∪ Prod.snd ⁻¹' Iio (Q 0) := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    by_contra hn
    simp only [mem_union, mem_preimage, mem_Iic, mem_Iio, not_or, not_le, not_lt] at hn
    linarith [hn.1, hn.2]
  have h1 := measureReal_mono (μ := π) hsub
  have h2 := measureReal_union_le (μ := π) (Prod.fst ⁻¹' Iic (x - Q 0)) (Prod.snd ⁻¹' Iio (Q 0))
  rw [fst_real hπ measurableSet_Iic, snd_real hπ measurableSet_Iio] at h2
  have h3 := lawQ_lt h hv (by linarith : x - Q 0 < Q v)
  have h4 : (lawQ Q).real (Iio (Q 0)) ≤ 0 := by
    rw [lawQ_real h measurableSet_Iio]
    have := unif_real_le (s := Qh Q ⁻¹' Iio (Q 0)) (le_refl (0:ℝ)) (fun u hu => by
      obtain ⟨hu1, hu2⟩ := hu
      simp only [mem_preimage, mem_Iio] at hu1
      rw [Qh_eq hu2] at hu1
      have := h.mono ⟨le_rfl, zero_lt_one⟩ (mono_mem hu2) hu2.1.le
      exact absurd hu1 (not_lt.2 this))
    simpa using this
  linarith

/-- Every coupling: `VaR_v(X_1+X_2) ≤ 2Q((1+v)/2)`. -/
lemma VaR_sum_le (h : HypD Q) {π : Measure (ℝ × ℝ)} (hπ : π ∈ Couplings (lawQ Q)) {v : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) : VaR v (sumLaw π) ≤ 2 * Q ((1 + v) / 2) := by
  have := sumLaw_prob hπ.1
  exact VaR_le hv.1 (sum_cdf_ge h hπ hv)

/-- Every coupling: `Q(v) + Q(0) ≤ VaR_v(X_1+X_2)`. -/
lemma le_VaR_sum (h : HypD Q) {π : Measure (ℝ × ℝ)} (hπ : π ∈ Couplings (lawQ Q)) {v : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) : Q v + Q 0 ≤ VaR v (sumLaw π) := by
  have := sumLaw_prob hπ.1
  exact le_VaR hv.2 fun x hx => sum_cdf_lt h hπ hv hx

/-! ### Couplings built from measure-preserving maps of `(0,1)` -/

open Classical in
/-- Reflection of `(x,y)` onto itself, identity elsewhere. -/
noncomputable def refl (x y : ℝ) (u : ℝ) : ℝ := if u ∈ Ioo x y then x + y - u else u

lemma refl_meas (x y : ℝ) : Measurable (refl x y) := by
  classical
  exact Measurable.ite measurableSet_Ioo (measurable_const.sub measurable_id) measurable_id

lemma refl_of_mem {x y u : ℝ} (hu : u ∈ Ioo x y) : refl x y u = x + y - u := by
  classical
  simp [refl, hu]

lemma refl_of_not_mem {x y u : ℝ} (hu : u ∉ Ioo x y) : refl x y u = u := by
  classical
  simp only [refl]; rw [if_neg hu]

lemma refl_mem {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    refl x y u ∈ Ioo (0:ℝ) 1 := by
  by_cases h : u ∈ Ioo x y
  · rw [refl_of_mem h]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rw [refl_of_not_mem h]; exact hu

lemma refl_mp {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) : unif.map (refl x y) = unif := by
  ext s hs
  rw [Measure.map_apply (refl_meas x y) hs, unif, Measure.restrict_apply' measurableSet_Ioo,
    Measure.restrict_apply' measurableSet_Ioo]
  rw [← measure_inter_add_sdiff (refl x y ⁻¹' s ∩ Ioo 0 1) (measurableSet_Ioo (a := x) (b := y)),
    ← measure_inter_add_sdiff (s ∩ Ioo 0 1) (measurableSet_Ioo (a := x) (b := y))]
  congr 1
  · have e1 : refl x y ⁻¹' s ∩ Ioo 0 1 ∩ Ioo x y = (fun u => (x + y) - u) ⁻¹' (s ∩ Ioo x y) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [refl_of_mem h3] at h1
        exact ⟨h1, by linarith [h3.2], by linarith [h3.1]⟩
      · rintro ⟨h1, h2, h3⟩
        have h4 : u ∈ Ioo x y := ⟨by linarith, by linarith⟩
        refine ⟨⟨by rw [refl_of_mem h4]; exact h1, by linarith, by linarith⟩, h4.1, h4.2⟩
    have e2 : s ∩ Ioo 0 1 ∩ Ioo x y = s ∩ Ioo x y := by
      ext u
      simp only [mem_inter_iff, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith [h3.1], by linarith [h3.2]⟩, h3⟩
    rw [e1, e2, (volume.measurePreserving_sub_left (x + y)).measure_preimage
      (hs.inter measurableSet_Ioo).nullMeasurableSet]
  · congr 1
    ext u
    simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [refl_of_not_mem h3] at h1; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [← refl_of_not_mem h3] at h1; exact ⟨⟨h1, h2⟩, h3⟩

/-- The coupling `(Q(U), Q(T(U)))`. -/
noncomputable def cpl (Q : ℝ → ℝ) (T : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  unif.map (fun u => (Qh Q u, Qh Q (T u)))

lemma cpl_mem (h : HypD Q) {T : ℝ → ℝ} (hT : Measurable T) (hmp : unif.map T = unif) :
    cpl Q T ∈ Couplings (lawQ Q) := by
  have hm : Measurable (fun u => (Qh Q u, Qh Q (T u))) :=
    (Qh_meas h).prodMk ((Qh_meas h).comp hT)
  refine ⟨by unfold cpl; infer_instance, ?_, ?_⟩
  · rw [cpl, Measure.map_map measurable_fst hm]
    exact lawQ_eq.symm
  · rw [cpl, Measure.map_map measurable_snd hm]
    change unif.map (Qh Q ∘ T) = _
    rw [← Measure.map_map (Qh_meas h) hT, hmp, lawQ_eq]

lemma cpl_sum_real (h : HypD Q) {T : ℝ → ℝ} (hT : Measurable T) (t : ℝ) :
    (sumLaw (cpl Q T)).real (Iic t) = unif.real {u | Qh Q u + Qh Q (T u) ≤ t} := by
  have hm : Measurable (fun u => (Qh Q u, Qh Q (T u))) :=
    (Qh_meas h).prodMk ((Qh_meas h).comp hT)
  rw [sumLaw, cpl, Measure.map_map (by fun_prop) hm, measureReal_def,
    Measure.map_apply ((by fun_prop : Measurable fun z : ℝ × ℝ => z.1 + z.2).comp hm)
      measurableSet_Iic, measureReal_def]
  rfl

/-- Mixing construction: a coupling with `VaR_q ≥ 2Q((1+q−η)/2)`. -/
lemma sup_construction (h : HypD Q) {q η : ℝ} (hq1 : q < 1) (hη0 : 0 < η) (hηq : η < q) :
    2 * Q ((1 + q - η) / 2) ≤ VaR q (sumLaw (cpl Q (refl (q - η) 1))) := by
  have hπ := cpl_mem h (refl_meas (q - η) 1) (refl_mp (by linarith) le_rfl)
  have := sumLaw_prob hπ.1
  apply le_VaR hq1
  intro t ht
  rw [cpl_sum_real h (refl_meas _ _)]
  have := unif_real_le (s := {u | Qh Q u + Qh Q (refl (q - η) 1 u) ≤ t}) (a := 0) (b := q - η)
    (by linarith) (fun u hu => by
      obtain ⟨hu1, hu2⟩ := hu
      simp only [mem_ofPred_eq] at hu1
      refine ⟨hu2.1.le, ?_⟩
      by_contra hlt; push Not at hlt
      have hmem : u ∈ Ioo (q - η) 1 := ⟨hlt, hu2.2⟩
      rw [refl_of_mem hmem, Qh_eq hu2, Qh_eq ⟨by linarith [hmem.2], by linarith [hmem.1]⟩] at hu1
      have hy : q - η + 1 - u ∈ Ico (0:ℝ) 1 := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have hc := h.conv.2 (mono_mem hu2) hy (show (0:ℝ) ≤ 1 / 2 by norm_num)
        (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num : (1:ℝ) / 2 + 1 / 2 = 1)
      simp only [smul_eq_mul] at hc
      have e : 1 / 2 * u + 1 / 2 * (q - η + 1 - u) = (1 + q - η) / 2 := by ring
      rw [e] at hc
      linarith)
  linarith

/-- Counter-monotone construction on `(0,q)`: a coupling with `VaR_q ≤ Q(0) + Q(q)`. -/
lemma inf_construction (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    VaR q (sumLaw (cpl Q (refl 0 q))) ≤ Q q + Q 0 := by
  have hπ := cpl_mem h (refl_meas 0 q) (refl_mp le_rfl hq1.le)
  have := sumLaw_prob hπ.1
  apply VaR_le hq0
  rw [cpl_sum_real h (refl_meas _ _)]
  have := le_unif_real (s := {u | Qh Q u + Qh Q (refl 0 q u) ≤ Q q + Q 0}) le_rfl hq0.le hq1.le
    (fun u hu => by
      simp only [mem_ofPred_eq]
      have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
      rw [refl_of_mem hu, Qh_eq hu', Qh_eq ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      have h0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
      have hqm : q ∈ Ico (0:ℝ) 1 := ⟨hq0.le, hq1⟩
      have hA : (0:ℝ) ≤ 1 - u / q := by rw [sub_nonneg, div_le_one hq0]; exact hu.2.le
      have hB : (0:ℝ) ≤ u / q := div_nonneg hu.1.le hq0.le
      have ha := h.conv.2 h0 hqm hA hB (by ring : 1 - u / q + u / q = 1)
      have hb := h.conv.2 h0 hqm hB hA (by ring : u / q + (1 - u / q) = 1)
      simp only [smul_eq_mul] at ha hb
      have e1 : (1 - u / q) * 0 + u / q * q = u := by field_simp; ring
      have e2 : u / q * 0 + (1 - u / q) * q = 0 + q - u := by field_simp; ring
      rw [e1] at ha; rw [e2] at hb
      linarith)
  simpa using this

/-! ### The VaR spread -/

theorem sup_VaR_eq (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    sSup ((fun π => VaR q (sumLaw π)) '' Couplings (lawQ Q)) = 2 * Q ((1 + q) / 2) := by
  have hmem : ∀ η, 0 < η → η < q → cpl Q (refl (q - η) 1) ∈ Couplings (lawQ Q) := fun η h0 h1 =>
    cpl_mem h (refl_meas _ _) (refl_mp (by linarith) le_rfl)
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, ⟨_, hmem (q / 2) (by linarith) (by linarith), rfl⟩⟩
  · rintro a ⟨π, hπ, rfl⟩
    exact VaR_sum_le h hπ ⟨hq0, hq1⟩
  · intro w hw
    have hc : (1 + q) / 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨c', hc', hwc⟩ := exists_left (lo := (1 + q) / 2 - q / 2) (by linarith) (h.contAt hc)
      (by linarith : w / 2 < Q ((1 + q) / 2))
    have hη0 : 0 < 1 + q - 2 * c' := by linarith [hc'.2]
    have hηq : 1 + q - 2 * c' < q := by linarith [hc'.1]
    refine ⟨_, ⟨_, hmem _ hη0 hηq, rfl⟩, ?_⟩
    have := sup_construction h hq1 hη0 hηq
    have e : (1 + q - (1 + q - 2 * c')) / 2 = c' := by ring
    rw [e] at this
    simp only
    linarith

theorem inf_VaR_eq (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    sInf ((fun π => VaR q (sumLaw π)) '' Couplings (lawQ Q)) = Q q + Q 0 := by
  have hmem := cpl_mem h (refl_meas 0 q) (refl_mp le_rfl hq1.le)
  apply IsLeast.csInf_eq
  refine ⟨⟨_, hmem, le_antisymm (inf_construction h hq0 hq1) (le_VaR_sum h hmem ⟨hq0, hq1⟩)⟩, ?_⟩
  rintro a ⟨π, hπ, rfl⟩
  exact le_VaR_sum h hπ ⟨hq0, hq1⟩

/-- **Closed form of the VaR spread** (Lemma L1, first formula). -/
theorem SpVaR_eq (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    SpVaR q (lawQ Q) = spVaRf Q q := by
  rw [SpVaR, sup_VaR_eq h hq0 hq1, inf_VaR_eq h hq0 hq1, spVaRf]; ring

end Coupling

/-! ### The ES spread -/

section ESsec
variable {Q : ℝ → ℝ}

lemma Q_ii (h : HypD Q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable Q volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
  exact h.integ.mono_set (Ioo_subset_Ioo ha hb)

/-- `ES_q(X_1) = (1/(1−q)) ∫_q^1 Q`. -/
lemma ES_lawQ (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ES q (lawQ Q) = 1 / (1 - q) * ∫ v in q..1, Q v := by
  unfold ES; congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hq1.le
  intro v hv; exact VaR_lawQ h ⟨by linarith [hv.1], hv.2⟩

/-- The counter-monotonic coupling `(Q(U), Q(1−U))`. -/
noncomputable def counterCoupling (Q : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  unif.map (fun u => (Q u, Q (1 - u)))

lemma counter_eq : counterCoupling Q = cpl Q (refl 0 1) := by
  apply Measure.map_congr
  refine (ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_
  show (Q u, Q (1 - u)) = (Qh Q u, Qh Q (refl 0 1 u))
  rw [refl_of_mem hu, Qh_eq hu, Qh_eq ⟨by linarith [hu.2], by linarith [hu.1]⟩, zero_add]

lemma S_eq {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : Qh Q u + Qh Q (refl 0 1 u) = Q u + Q (1 - u) := by
  rw [refl_of_mem hu, Qh_eq hu, Qh_eq ⟨by linarith [hu.2], by linarith [hu.1]⟩, zero_add]

lemma g_conv (h : HypD Q) : ConvexOn ℝ (Ioo 0 1) (fun u => Q u + Q (1 - u)) := by
  refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := h.conv.2 (mono_mem hx) (mono_mem hy) ha hb hab
  have hx' : 1 - x ∈ Ico (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Ico (0:ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h2 := h.conv.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  have e : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linear_combination (-1:ℝ) * hab
  rw [e]; linarith

lemma g_symm (u : ℝ) : Q (1 - u) + Q (1 - (1 - u)) = Q u + Q (1 - u) := by
  rw [sub_sub_cancel, add_comm]

lemma g_le (h : HypD Q) {w z : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hz : z ∈ Icc w (1 - w)) :
    Q z + Q (1 - z) ≤ Q w + Q (1 - w) := by
  have hw' : 1 - w ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have := (g_conv h).le_max_of_mem_Icc hw hw' hz
  rw [g_symm, max_self] at this
  exact this

lemma g_contAt (h : HypD Q) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun u => Q u + Q (1 - u)) w := by
  have hw' : 1 - w ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have h2 : ContinuousAt (fun u => Q (1 - u)) w :=
    ContinuousAt.comp (g := Q) (f := fun u => 1 - u) (h.contAt hw') (by fun_prop)
  exact (h.contAt hw).add h2

/-- Quantile of the counter-monotonic sum: `VaR_v(Q(U)+Q(1−U)) = g((1−v)/2)`. -/
lemma VaR_counter (h : HypD Q) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    VaR v (sumLaw (cpl Q (refl 0 1))) = Q ((1 - v) / 2) + Q (1 - (1 - v) / 2) := by
  have hπ := cpl_mem h (refl_meas 0 1) (refl_mp le_rfl le_rfl)
  have := sumLaw_prob hπ.1
  obtain ⟨w, hw'⟩ : ∃ w, w = (1 - v) / 2 := ⟨_, rfl⟩
  rw [← hw']
  have hw : w ∈ Ioo (0:ℝ) 1 := ⟨by rw [hw']; linarith [hv.2], by rw [hw']; linarith [hv.1]⟩
  have hw2 : w < 1 / 2 := by rw [hw']; linarith [hv.1]
  apply le_antisymm
  · apply VaR_le hv.1
    rw [cpl_sum_real h (refl_meas _ _)]
    have := le_unif_real (s := {u | Qh Q u + Qh Q (refl 0 1 u) ≤ Q w + Q (1 - w)})
      (a := w) (b := 1 - w) hw.1.le (by linarith) (by linarith [hw.1]) (fun u hu => by
        have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.1, hw.1], by linarith [hu.2, hw.1]⟩
        simp only [mem_ofPred_eq]
        rw [S_eq hu']
        exact g_le h hw ⟨hu.1.le, hu.2.le⟩)
    have e : 1 - w - w = v := by rw [hw']; ring
    linarith
  · apply le_VaR hv.2
    intro t ht
    obtain ⟨w', hw'', htw'⟩ := exists_right hw2 (g_contAt h hw) ht
    rw [cpl_sum_real h (refl_meas _ _)]
    have := unif_real_le (s := {u | Qh Q u + Qh Q (refl 0 1 u) ≤ t}) (a := w') (b := 1 - w')
      (by linarith [hw''.2]) (fun u hu => by
        obtain ⟨hu1, hu2⟩ := hu
        simp only [mem_ofPred_eq] at hu1
        rw [S_eq hu2] at hu1
        constructor
        · by_contra hlt; push Not at hlt
          have := g_le h hu2 (z := w') ⟨hlt.le, by linarith [hw''.2]⟩
          linarith
        · by_contra hlt; push Not at hlt
          have hu3 : 1 - u ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu2.2], by linarith [hu2.1]⟩
          have := g_le h hu3 (z := w') ⟨by linarith, by linarith [hw''.2]⟩
          rw [g_symm] at this
          linarith)
    have : 1 - w' - w' < v := by rw [hw'] at hw''; linarith [hw''.1]
    linarith

/-- `ES_q` of the counter-monotonic sum. -/
lemma ES_counter (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ES q (sumLaw (cpl Q (refl 0 1))) =
      1 / (1 - q) * (2 * ((∫ u in (0:ℝ)..((1 - q) / 2), Q u) + ∫ u in ((1 + q) / 2)..1, Q u)) := by
  unfold ES; congr 1
  rw [intervalIntegral.integral_congr_Ioo_of_le hq1.le (g := fun v =>
    (fun u => Q u + Q (1 - u)) ((-1 / 2) * v + 1 / 2)) (fun v hv => by
      rw [VaR_counter h ⟨by linarith [hv.1], hv.2⟩]
      simp only
      congr 1 <;> congr 1 <;> ring)]
  rw [intervalIntegral.integral_comp_mul_add (fun u => Q u + Q (1 - u)) (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hb1 : (-1 / 2 : ℝ) * q + 1 / 2 = (1 - q) / 2 := by ring
  have hb2 : (-1 / 2 : ℝ) * 1 + 1 / 2 = 0 := by norm_num
  rw [hb1, hb2, intervalIntegral.integral_symm]
  have hi1 : IntervalIntegrable Q volume 0 ((1 - q) / 2) := Q_ii h le_rfl (by linarith) (by linarith)
  have hi2 : IntervalIntegrable (fun u => Q (1 - u)) volume 0 ((1 - q) / 2) := by
    have := (Q_ii h (a := (1 + q) / 2) (b := 1) (by linarith) (by linarith) le_rfl).comp_sub_left 1
    have e1 : (1:ℝ) - (1 + q) / 2 = (1 - q) / 2 := by ring
    rw [e1, sub_self] at this
    exact this.symm
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_comp_sub_left]
  have e2 : (1:ℝ) - (1 - q) / 2 = (1 + q) / 2 := by ring
  rw [e2, sub_zero]
  simp only [smul_eq_mul]
  ring

/-- `2 ES_q(X_1) − ES_q(counter-monotone sum)` equals the closed form of Lemma L1. -/
lemma ES_gap (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    2 * ES q (lawQ Q) - ES q (sumLaw (cpl Q (refl 0 1))) = spESf Q q := by
  rw [ES_lawQ h hq0 hq1, ES_counter h hq0 hq1, spESf]
  have hm0 : 0 < (1 - q) / 2 := by linarith
  have hshift : IntervalIntegrable (fun v => Q (q + v)) volume 0 ((1 - q) / 2) := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [uIcc_of_le hm0.le] at hx hy
    exact h.mono ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  rw [intervalIntegral.integral_sub hshift (Q_ii h le_rfl hm0.le (by linarith)),
    intervalIntegral.integral_comp_add_left]
  have e1 : q + (1 - q) / 2 = (1 + q) / 2 := by ring
  rw [add_zero, e1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 + q) / 2)
    (Q_ii h hq0.le (by linarith) (by linarith)) (Q_ii h (by linarith) (by linarith) le_rfl)]
  field_simp
  ring

/-- Lower bound for every ES value (whatever the integrability). -/
lemma ES_sum_lower (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {π : Measure (ℝ × ℝ)}
    (hπ : π ∈ Couplings (lawQ Q)) :
    min (1 / (1 - q) * ∫ v in q..1, (Q v + Q 0)) 0 ≤ ES q (sumLaw π) := by
  unfold ES
  by_cases hi : IntervalIntegrable (fun v => VaR v (sumLaw π)) volume q 1
  · apply (min_le_left _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by rw [one_div_nonneg]; linarith)
    apply intervalIntegral.integral_mono_on_of_le_Ioo hq1.le
      ((Q_ii h hq0.le hq1.le le_rfl).add intervalIntegrable_const) hi
    intro v hv
    exact le_VaR_sum h hπ ⟨by linarith [hv.1], hv.2⟩
  · rw [intervalIntegral.integral_undef hi, mul_zero]; exact min_le_right _ _

/-- Unconditional half: `Sp^ES ≥` closed form (the counter-monotone coupling is a coupling). -/
theorem spESf_le_SpES (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    spESf Q q ≤ SpES q (lawQ Q) := by
  rw [← ES_gap h hq0 hq1, SpES]
  have hmem := cpl_mem h (refl_meas 0 1) (refl_mp le_rfl le_rfl)
  have : sInf ((fun π => ES q (sumLaw π)) '' Couplings (lawQ Q)) ≤ ES q (sumLaw (cpl Q (refl 0 1))) :=
    csInf_le ⟨_, by rintro a ⟨π, hπ, rfl⟩; exact ES_sum_lower h hq0 hq1 hπ⟩ ⟨_, hmem, rfl⟩
  linarith

/-- Conditional half: if the counter-monotone coupling minimises `ES_q` over all couplings
(the classical external result), then `Sp^ES ≤` closed form. -/
theorem SpES_le_spESf (h : HypD Q) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcx : ∀ π ∈ Couplings (lawQ Q), ES q (sumLaw (counterCoupling Q)) ≤ ES q (sumLaw π)) :
    SpES q (lawQ Q) ≤ spESf Q q := by
  rw [← ES_gap h hq0 hq1, SpES]
  have hmem := cpl_mem h (refl_meas 0 1) (refl_mp le_rfl le_rfl)
  have : ES q (sumLaw (cpl Q (refl 0 1))) ≤ sInf ((fun π => ES q (sumLaw π)) '' Couplings (lawQ Q)) := by
    apply le_csInf (Set.Nonempty.image _ ⟨_, hmem⟩)
    rintro a ⟨π, hπ, rfl⟩
    rw [← counter_eq]; exact hcx π hπ
  linarith

lemma counter_mem (h : HypD Q) : counterCoupling Q ∈ Couplings (lawQ Q) := by
  rw [counter_eq]; exact cpl_mem h (refl_meas 0 1) (refl_mp le_rfl le_rfl)

end ESsec

end Spread
