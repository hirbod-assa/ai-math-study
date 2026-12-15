/-
eq:ups:two (opus worker), part (b): two RDU agents with concave nondecreasing utilities,
u_i(0) = 0, arbitrary weighting functions, constant wealth x, ER.
Route (no Lyapunov theorem, no rearrangement): every allocation (Y, x - Y) has a copy
(q(U), x - q(U)) with q antitone (a quantile function built from the survival function of Y);
mixing quantile functions, concavity of u_i, monotonicity, comonotone superadditivity and
positive homogeneity of ρ_w give K(x) convex; Lemma eqP:ups:sep gives λ-optimality.
-/
import EqUpsTwoLayer
open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace EqUpsTwoOpus
open EqUpsTwo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The set of utility vectors of allocations for functionals `U1`, `U2`. -/
def utilSet (U1 U2 : (Ω → ℝ) → ℝ) (x : ℝ) : Set (ℝ × ℝ) :=
  {v | ∃ Y1 Y2 : Ω → ℝ, IsAlloc x Y1 Y2 ∧ v = (U1 Y1, U2 Y2)}

/-- Lemma eqP:ups:sep applied to allocations: if `K` is convex, every Pareto optimum is
`λ`-optimal for some `λ ∈ ℝ²₊ \ {0}`. -/
theorem po_lamopt (U1 U2 : (Ω → ℝ) → ℝ) (x : ℝ) (hK : Convex ℝ (lowerSet2 (utilSet U1 U2 x)))
    {Y1 Y2 : Ω → ℝ} (hPO : IsPO U1 U2 x Y1 Y2) :
    ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ (l1 ≠ 0 ∨ l2 ≠ 0) ∧ IsLamOpt U1 U2 x l1 l2 Y1 Y2 := by
  obtain ⟨hA, hnd⟩ := hPO
  obtain ⟨l1, l2, h1, h2, h12, hsep⟩ := sep_lower (utilSet U1 U2 x) hK (U1 Y1, U2 Y2)
    ⟨Y1, Y2, hA, rfl⟩ (by
      rintro v ⟨Z1, Z2, hZ, rfl⟩ ⟨e1, e2⟩
      exact hnd ⟨Z1, Z2, hZ, e1.le, e2.le, Or.inl e1⟩)
  exact ⟨l1, l2, h1, h2, h12, hA, fun Z1 Z2 hZ => hsep _ ⟨Z1, Z2, hZ, rfl⟩⟩

section rho
variable (P : Measure Ω) [IsProbabilityMeasure P]

lemma rho_integrableOn {w : ℝ → ℝ} (hw : IsWeighting w) (X : Ω → ℝ) {B : ℝ}
    (hB : ∀ ω, X ω ≤ B) : IntegrableOn (fun t => w (surv P X t)) (Ioi 0) :=
  integrableOn_Ioi_of_antitone (comp_anti P hw X) B
    (fun t ht => by rw [surv_eq_zero P hB ht, hw.2.2.1])

lemma rho_mono {w : ℝ → ℝ} (hw : IsWeighting w) {X X' : Ω → ℝ} (hXX : ∀ ω, X ω ≤ X' ω)
    {B : ℝ} (hB : ∀ ω, X' ω ≤ B) : rho w P X ≤ rho w P X' := by
  unfold rho
  refine setIntegral_mono (rho_integrableOn P hw X (fun ω => (hXX ω).trans (hB ω)))
    (rho_integrableOn P hw X' hB) fun t => ?_
  exact hw.1 (surv_mem P X t) (surv_mem P X' t)
    (measureReal_mono (fun ω hω => lt_of_lt_of_le hω (hXX ω)) (measure_ne_top P _))

lemma rho_smul (w : ℝ → ℝ) (X : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    rho w P (fun ω => c * X ω) = c * rho w P X := by
  unfold rho
  have hset : ∀ t, {ω | t < c * X ω} = {ω | c⁻¹ * t < X ω} := by
    intro t
    ext ω
    simp only [mem_setOf_eq]
    rw [inv_mul_lt_iff₀ hc]
  simp_rw [hset]
  rw [integral_comp_mul_left_Ioi (fun s => w (P.real {ω | s < X ω})) 0 (inv_pos.2 hc),
    mul_zero, inv_inv, smul_eq_mul]

end rho

/-! ## Comonotone superadditivity -/

/-- Measure-level step: the super-level sets add up (one-dimensional Brunn–Minkowski for
initial segments). -/
lemma meas_superadd {G G1 G2 : ℝ → ℝ} (hG : Antitone G) (hG1 : Antitone G1) (hG2 : Antitone G2)
    {B : ℝ} (hB1 : ∀ t, B ≤ t → G1 t = 0) (hB2 : ∀ t, B ≤ t → G2 t = 0)
    (hmin : ∀ t1 t2, min (G1 t1) (G2 t2) ≤ G (t1 + t2))
    (hge1 : ∀ t, G1 t ≤ G t) (hge2 : ∀ t, G2 t ≤ G t) {v : ℝ} (hv : 0 < v) :
    volume ({t | v < G1 t} ∩ Ioi 0) + volume ({t | v < G2 t} ∩ Ioi 0) ≤
      volume ({t | v < G t} ∩ Ioi 0) := by
  have hbd : ∀ (F : ℝ → ℝ), (∀ t, B ≤ t → F t = 0) →
      BddAbove (insert 0 ({t | v < F t} ∩ Ioi 0)) := by
    intro F hF
    refine ⟨max B 0, ?_⟩
    rintro y (rfl | ⟨hy, _⟩)
    · exact le_max_right _ _
    · by_contra h
      have : B ≤ y := le_trans (le_max_left _ _) (le_of_lt (not_le.1 h))
      have := hF y this
      simp only [mem_setOf_eq] at hy
      linarith
  set a1 := sSup (insert 0 ({t | v < G1 t} ∩ Ioi 0)) with ha1
  set a2 := sSup (insert 0 ({t | v < G2 t} ∩ Ioi 0)) with ha2
  have hb1 := hbd G1 hB1
  have hb2 := hbd G2 hB2
  have ha1n : 0 ≤ a1 := le_csSup hb1 (mem_insert _ _)
  have ha2n : 0 ≤ a2 := le_csSup hb2 (mem_insert _ _)
  have hs1 : {t | v < G1 t} ∩ Ioi 0 ⊆ Ioc 0 a1 := fun t ht =>
    ⟨ht.2, le_csSup hb1 (mem_insert_of_mem _ ht)⟩
  have hs2 : {t | v < G2 t} ∩ Ioi 0 ⊆ Ioc 0 a2 := fun t ht =>
    ⟨ht.2, le_csSup hb2 (mem_insert_of_mem _ ht)⟩
  have hIoo : Ioo 0 (a1 + a2) ⊆ {t | v < G t} ∩ Ioi 0 := by
    rintro t ⟨ht0, ht⟩
    refine ⟨?_, ht0⟩
    simp only [mem_setOf_eq]
    by_cases h2 : t < a2
    · obtain ⟨t2, hm, htt⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) h2
      rcases hm with rfl | ⟨hv2, _⟩
      · linarith
      · exact lt_of_lt_of_le hv2 ((hG2 htt.le).trans (hge2 t))
    by_cases h1 : t < a1
    · obtain ⟨t1, hm, htt⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) h1
      rcases hm with rfl | ⟨hv1, _⟩
      · linarith
      · exact lt_of_lt_of_le hv1 ((hG1 htt.le).trans (hge1 t))
    push Not at h1 h2
    have ha1p : 0 < a1 := by linarith
    have ha2p : 0 < a2 := by linarith
    set δ := (a1 + a2 - t) / 2 with hδ
    have hδp : 0 < δ := by rw [hδ]; linarith
    obtain ⟨t1, hm1, htt1⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _)
      (show max (a1 - δ) 0 < a1 from max_lt (by linarith) ha1p)
    obtain ⟨t2, hm2, htt2⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _)
      (show max (a2 - δ) 0 < a2 from max_lt (by linarith) ha2p)
    rcases hm1 with rfl | ⟨hv1, _⟩
    · linarith [le_max_right (a1 - δ) 0]
    rcases hm2 with rfl | ⟨hv2, _⟩
    · linarith [le_max_right (a2 - δ) 0]
    have hlt : t < t1 + t2 := by linarith [le_max_left (a1 - δ) 0, le_max_left (a2 - δ) 0]
    exact lt_of_lt_of_le (lt_min hv1 hv2) ((hmin t1 t2).trans (hG hlt.le))
  calc volume ({t | v < G1 t} ∩ Ioi 0) + volume ({t | v < G2 t} ∩ Ioi 0)
      ≤ volume (Ioc 0 a1) + volume (Ioc 0 a2) := add_le_add (measure_mono hs1) (measure_mono hs2)
    _ = volume (Ioo 0 (a1 + a2)) := by
        rw [Real.volume_Ioc, Real.volume_Ioc, Real.volume_Ioo, sub_zero, sub_zero, sub_zero,
          ENNReal.ofReal_add ha1n ha2n]
    _ ≤ _ := measure_mono hIoo

/-- Integral-level comonotone superadditivity, via the layer-cake formula. -/
theorem integral_superadd {G G1 G2 : ℝ → ℝ} (hG : Antitone G) (hG1 : Antitone G1)
    (hG2 : Antitone G2) {B : ℝ} (hB : ∀ t, B ≤ t → G t = 0) (hB1 : ∀ t, B ≤ t → G1 t = 0)
    (hB2 : ∀ t, B ≤ t → G2 t = 0) (h1nn : ∀ t, 0 ≤ G1 t) (h2nn : ∀ t, 0 ≤ G2 t)
    (hmin : ∀ t1 t2, min (G1 t1) (G2 t2) ≤ G (t1 + t2))
    (hge1 : ∀ t, G1 t ≤ G t) (hge2 : ∀ t, G2 t ≤ G t) :
    (∫ t in Ioi 0, G1 t) + (∫ t in Ioi 0, G2 t) ≤ ∫ t in Ioi 0, G t := by
  have hnn : ∀ t, 0 ≤ G t := fun t => (h1nn t).trans (hge1 t)
  have hi : IntegrableOn G (Ioi 0) := integrableOn_Ioi_of_antitone hG B hB
  have hi1 : IntegrableOn G1 (Ioi 0) := integrableOn_Ioi_of_antitone hG1 B hB1
  have hi2 : IntegrableOn G2 (Ioi 0) := integrableOn_Ioi_of_antitone hG2 B hB2
  have L : ∀ f : ℝ → ℝ, Antitone f → (∀ t, 0 ≤ f t) →
      ∫⁻ t, ENNReal.ofReal (f t) ∂(volume.restrict (Ioi (0:ℝ))) = ∫⁻ v in Ioi 0, (volume.restrict (Ioi (0:ℝ))) {t | v < f t} :=
    fun f hf hfn => lintegral_eq_lintegral_meas_lt (volume.restrict (Ioi (0:ℝ))) (Eventually.of_forall hfn)
      hf.measurable.aemeasurable
  have hmeas : ∀ f : ℝ → ℝ, Measurable (fun v => (volume.restrict (Ioi (0:ℝ))) {t | v < f t}) := fun f =>
    Antitone.measurable (fun v v' hvv => measure_mono (fun t ht => lt_of_le_of_lt hvv ht))
  have hle : ∫⁻ t, ENNReal.ofReal (G1 t) ∂(volume.restrict (Ioi (0:ℝ))) + ∫⁻ t, ENNReal.ofReal (G2 t) ∂(volume.restrict (Ioi (0:ℝ))) ≤
      ∫⁻ t, ENNReal.ofReal (G t) ∂(volume.restrict (Ioi (0:ℝ))) := by
    rw [L G1 hG1 h1nn, L G2 hG2 h2nn, L G hG hnn, ← lintegral_add_left (hmeas G1)]
    refine setLIntegral_mono (hmeas G) fun v hv => ?_
    simp only [Measure.restrict_apply' measurableSet_Ioi]
    exact meas_superadd hG hG1 hG2 hB1 hB2 hmin hge1 hge2 hv
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h1nn) hi1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h2nn) hi2.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hi.aestronglyMeasurable,
    ← ENNReal.toReal_add (hi1.lintegral_lt_top).ne (hi2.lintegral_lt_top).ne]
  exact ENNReal.toReal_mono (hi.lintegral_lt_top).ne hle

/-- Comonotone superadditivity of `ρ_w`: if the upper level sets of `X1` and `X2` are nested,
then `ρ_w(X1) + ρ_w(X2) ≤ ρ_w(X1 + X2)`. -/
theorem rho_superadd (P : Measure Ω) [IsProbabilityMeasure P] {w : ℝ → ℝ} (hw : IsWeighting w)
    {X1 X2 : Ω → ℝ} (h2 : ∀ ω, 0 ≤ X2 ω) (h1 : ∀ ω, 0 ≤ X1 ω) {B : ℝ}
    (hB : 0 ≤ B) (hB1 : ∀ ω, X1 ω ≤ B) (hB2 : ∀ ω, X2 ω ≤ B)
    (hco : ∀ t1 t2, {ω | t1 < X1 ω} ⊆ {ω | t2 < X2 ω} ∨ {ω | t2 < X2 ω} ⊆ {ω | t1 < X1 ω}) :
    rho w P X1 + rho w P X2 ≤ rho w P (fun ω => X1 ω + X2 ω) := by
  unfold rho
  show (∫ t in Ioi 0, w (surv P X1 t)) + (∫ t in Ioi 0, w (surv P X2 t)) ≤
    ∫ t in Ioi 0, w (surv P (fun ω => X1 ω + X2 ω) t)
  have hwmono : ∀ {s s' : Set Ω}, s ⊆ s' → w (P.real s) ≤ w (P.real s') := by
    intro s s' hss
    exact hw.1 ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩
      (measureReal_mono hss (measure_ne_top P _))
  refine integral_superadd (B := B + B) (comp_anti P hw (fun ω => X1 ω + X2 ω))
    (comp_anti P hw X1) (comp_anti P hw X2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht
    show w (surv P _ t) = 0
    rw [surv_eq_zero P (fun ω => add_le_add (hB1 ω) (hB2 ω)) ht, hw.2.2.1]
  · intro t ht
    show w (surv P _ t) = 0
    rw [surv_eq_zero P hB1 (by linarith), hw.2.2.1]
  · intro t ht
    show w (surv P _ t) = 0
    rw [surv_eq_zero P hB2 (by linarith), hw.2.2.1]
  · intro t; exact (hw.2.1 (surv_mem P X1 t)).1
  · intro t; exact (hw.2.1 (surv_mem P X2 t)).1
  · intro t1 t2
    rcases hco t1 t2 with h | h
    · refine (min_le_left _ _).trans (hwmono fun ω hω => ?_)
      have := h hω
      simp only [mem_setOf_eq] at hω this ⊢
      linarith
    · refine (min_le_right _ _).trans (hwmono fun ω hω => ?_)
      have := h hω
      simp only [mem_setOf_eq] at hω this ⊢
      linarith
  · intro t
    refine hwmono fun ω hω => ?_
    simp only [mem_setOf_eq] at hω ⊢
    linarith [h2 ω]
  · intro t
    refine hwmono fun ω hω => ?_
    simp only [mem_setOf_eq] at hω ⊢
    linarith [h1 ω]

lemma nested_anti {k1 k2 : ℝ → ℝ} (h1 : Antitone k1) (h2 : Antitone k2) (U : Ω → ℝ)
    (t1 t2 : ℝ) :
    {ω | t1 < k1 (U ω)} ⊆ {ω | t2 < k2 (U ω)} ∨ {ω | t2 < k2 (U ω)} ⊆ {ω | t1 < k1 (U ω)} := by
  by_contra h
  push Not at h
  obtain ⟨h1', h2'⟩ := h
  obtain ⟨ω, hω1, hω2⟩ := not_subset.1 h1'
  obtain ⟨ω', hω'2, hω'1⟩ := not_subset.1 h2'
  simp only [mem_setOf_eq] at hω1 hω2 hω'1 hω'2
  rcases le_total (U ω) (U ω') with h | h
  · exact hω2 (lt_of_lt_of_le hω'2 (h2 h))
  · exact hω'1 (lt_of_lt_of_le hω1 (h1 h))

lemma nested_mono {k1 k2 : ℝ → ℝ} (h1 : Monotone k1) (h2 : Monotone k2) (U : Ω → ℝ)
    (t1 t2 : ℝ) :
    {ω | t1 < k1 (U ω)} ⊆ {ω | t2 < k2 (U ω)} ∨ {ω | t2 < k2 (U ω)} ⊆ {ω | t1 < k1 (U ω)} := by
  by_contra h
  push Not at h
  obtain ⟨h1', h2'⟩ := h
  obtain ⟨ω, hω1, hω2⟩ := not_subset.1 h1'
  obtain ⟨ω', hω'2, hω'1⟩ := not_subset.1 h2'
  simp only [mem_setOf_eq] at hω1 hω2 hω'1 hω'2
  rcases le_total (U ω) (U ω') with h | h
  · exact hω'1 (lt_of_lt_of_le hω1 (h1 h))
  · exact hω2 (lt_of_lt_of_le hω'2 (h2 h))

/-! ## Quantile realisation and law invariance -/

section quantile
variable (P : Measure Ω) [IsProbabilityMeasure P]

/-- Every allocation share `0 ≤ Y ≤ x` has a copy `q(U)` with `q` antitone. -/
theorem quantile_realization {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : P.map U = volume.restrict (Icc (0:ℝ) 1)) {x : ℝ} (hx : 0 < x) {Y : Ω → ℝ}
    (hY : Measurable Y) (h0 : ∀ ω, 0 ≤ Y ω) (hxY : ∀ ω, Y ω ≤ x) :
    ∃ q : ℝ → ℝ, Antitone q ∧ (∀ u, 0 ≤ q u ∧ q u ≤ x) ∧
      P.map (fun ω => q (U ω)) = P.map Y := by
  set Sset : ℝ → Set ℝ := fun u => insert 0 {t | t ∈ Ico 0 x ∧ u < surv P Y t} with hSset
  set q : ℝ → ℝ := fun u => sSup (Sset u) with hq
  have hbdd : ∀ u, BddAbove (Sset u) := by
    intro u
    refine ⟨x, ?_⟩
    rintro y (rfl | ⟨⟨_, hy⟩, _⟩)
    · exact hx.le
    · exact hy.le
  have hq0 : ∀ u, 0 ≤ q u := fun u => le_csSup (hbdd u) (mem_insert _ _)
  have hqx : ∀ u, q u ≤ x := fun u => csSup_le (insert_nonempty _ _) (by
    rintro y (rfl | ⟨⟨_, hy⟩, _⟩)
    · exact hx.le
    · exact hy.le)
  have hanti : Antitone q := by
    intro u u' huu
    refine csSup_le_csSup (hbdd u) (insert_nonempty _ _) ?_
    exact insert_subset_insert fun t ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_lt huu h2⟩
  have key : ∀ t ∈ Ico 0 x, ∀ u, t < q u ↔ u < surv P Y t := by
    intro t ht u
    constructor
    · intro h
      obtain ⟨a, ha, hta⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) h
      rcases ha with rfl | ⟨_, hua⟩
      · linarith [ht.1]
      · exact lt_of_lt_of_le hua (surv_anti P Y hta.le)
    · intro h
      obtain ⟨ε, hε, hεs⟩ := surv_right_cont P Y t u h
      set t' := min (t + ε) ((t + x) / 2) with ht'
      have h1 : t < t' := lt_min (by linarith) (by linarith [ht.2])
      have h2 : t' < x := lt_of_le_of_lt (min_le_right _ _) (by linarith [ht.2])
      have h3 : u < surv P Y t' := lt_of_lt_of_le hεs (surv_anti P Y (min_le_left _ _))
      exact lt_of_lt_of_le h1 (le_csSup (hbdd u)
        (mem_insert_of_mem _ ⟨⟨by linarith [ht.1], h2⟩, h3⟩))
  refine ⟨q, hanti, fun u => ⟨hq0 u, hqx u⟩, ?_⟩
  have hqU : Measurable (fun ω => q (U ω)) := hanti.measurable.comp hU
  have hIoi : ∀ a, P.map (fun ω => q (U ω)) (Ioi a) = P.map Y (Ioi a) := by
    intro a
    rw [Measure.map_apply hqU measurableSet_Ioi, Measure.map_apply hY measurableSet_Ioi]
    show P {ω | a < q (U ω)} = P {ω | a < Y ω}
    by_cases ha0 : a < 0
    · have e1 : {ω | a < q (U ω)} = univ := eq_univ_of_forall fun ω =>
        lt_of_lt_of_le ha0 (hq0 _)
      have e2 : {ω | a < Y ω} = univ := eq_univ_of_forall fun ω => lt_of_lt_of_le ha0 (h0 ω)
      rw [e1, e2]
    by_cases hax : x ≤ a
    · have e1 : {ω | a < q (U ω)} = ∅ := eq_empty_of_forall_notMem fun ω h =>
        absurd (lt_of_lt_of_le h (hqx _)) (not_lt.2 hax)
      have e2 : {ω | a < Y ω} = ∅ := eq_empty_of_forall_notMem fun ω h =>
        absurd (lt_of_lt_of_le h (hxY ω)) (not_lt.2 hax)
      rw [e1, e2]
    have hamem : a ∈ Ico 0 x := ⟨not_lt.1 ha0, not_le.1 hax⟩
    have e1 : {ω | a < q (U ω)} = U ⁻¹' Iio (surv P Y a) := by
      ext ω
      simp only [mem_setOf_eq, mem_preimage, mem_Iio]
      exact key a hamem (U ω)
    rw [e1]
    have hr := prob_Iio P hU hUlaw (surv_nonneg P Y a) (surv_le_one P Y a)
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    exact hr
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, hIoi a]

/-- Law invariance of the RDU functional. -/
lemma rduU_eq_of_map {w u : ℝ → ℝ} (hu : MonotoneOn u (Ici 0)) {Y Y' : Ω → ℝ}
    (hY : Measurable Y) (hY' : Measurable Y') (h0 : ∀ ω, 0 ≤ Y ω) (h0' : ∀ ω, 0 ≤ Y' ω)
    (hlaw : P.map Y = P.map Y') : rduU w u P Y = rduU w u P Y' := by
  unfold rduU rho
  congr 1
  funext t
  congr 1
  set D : Set ℝ := {y | 0 ≤ y ∧ t < u y} with hD
  have hDm : MeasurableSet D := by
    refine Set.OrdConnected.measurableSet ⟨fun a ha b hb z hz => ?_⟩
    exact ⟨ha.1.trans hz.1, lt_of_lt_of_le ha.2 (hu ha.1 (ha.1.trans hz.1) hz.1)⟩
  have e : ∀ Z : Ω → ℝ, (∀ ω, 0 ≤ Z ω) → {ω | t < u (Z ω)} = Z ⁻¹' D := by
    intro Z hZ
    ext ω
    simp only [mem_setOf_eq, mem_preimage, hD]
    exact ⟨fun h => ⟨hZ ω, h⟩, fun h => h.2⟩
  rw [e Y h0, e Y' h0', measureReal_def, measureReal_def, ← Measure.map_apply hY hDm,
    ← Measure.map_apply hY' hDm, hlaw]

end quantile

/-! ## Part (b) -/

lemma u_nonneg {u : ℝ → ℝ} (hm : MonotoneOn u (Ici 0)) (h0 : u 0 = 0) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ u y := by
  have := hm (mem_Ici.2 (le_refl (0:ℝ))) hy hy
  rwa [h0] at this

/-- Part (b), convexity of `K(x)`. -/
theorem K_convex (P : Measure Ω) [IsProbabilityMeasure P] (hER : ER P) {x : ℝ} (hx : 0 < x)
    {w1 w2 u1 u2 : ℝ → ℝ} (hw1 : IsWeighting w1) (hw2 : IsWeighting w2)
    (hu1c : ConcaveOn ℝ (Ici 0) u1) (hu1m : MonotoneOn u1 (Ici 0)) (hu10 : u1 0 = 0)
    (hu2c : ConcaveOn ℝ (Ici 0) u2) (hu2m : MonotoneOn u2 (Ici 0)) (hu20 : u2 0 = 0) :
    Convex ℝ (KSet (rduSet P x w1 w2 u1 u2)) := by
  obtain ⟨U, hU, hUlaw⟩ := hER
  intro v hv v' hv' a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_smul, zero_add, one_smul]; exact hv'
  rcases hb.eq_or_lt with rfl | hb'
  · have ha1 : a = 1 := by linarith
    rw [ha1, zero_smul, add_zero, one_smul]; exact hv
  obtain ⟨k, ⟨Y1, Y2, hY, rfl⟩, hk1, hk2⟩ := hv
  obtain ⟨k', ⟨Z1, Z2, hZ, rfl⟩, hk1', hk2'⟩ := hv'
  have hY1x : ∀ ω, Y1 ω ≤ x := fun ω => by linarith [hY.2.2.2.2 ω, hY.2.2.2.1 ω]
  have hZ1x : ∀ ω, Z1 ω ≤ x := fun ω => by linarith [hZ.2.2.2.2 ω, hZ.2.2.2.1 ω]
  obtain ⟨qY, hqYa, hqYr, hqYl⟩ := quantile_realization P hU hUlaw hx hY.1 hY.2.2.1 hY1x
  obtain ⟨qZ, hqZa, hqZr, hqZl⟩ := quantile_realization P hU hUlaw hx hZ.1 hZ.2.2.1 hZ1x
  set qM : ℝ → ℝ := fun p => a * qY p + b * qZ p with hqM
  have hqMr : ∀ p, 0 ≤ qM p ∧ qM p ≤ x := by
    intro p
    have h1 := hqYr p; have h2 := hqZr p
    constructor
    · simp only [hqM]; exact add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1)
    · simp only [hqM]; nlinarith
  set M1 : Ω → ℝ := fun ω => qM (U ω) with hM1
  set M2 : Ω → ℝ := fun ω => x - qM (U ω) with hM2
  have hqYm : Measurable (fun ω => qY (U ω)) := hqYa.measurable.comp hU
  have hqZm : Measurable (fun ω => qZ (U ω)) := hqZa.measurable.comp hU
  have hM1m : Measurable M1 := (hqYm.const_mul a).add (hqZm.const_mul b)
  have hMalloc : IsAlloc x M1 M2 := ⟨hM1m, measurable_const.sub hM1m,
    fun ω => (hqMr _).1, fun ω => by simp only [hM2]; linarith [(hqMr (U ω)).2],
    fun ω => by simp only [hM1, hM2]; ring⟩
  -- laws of the copies
  have hY2eq : Y2 = fun ω => x - Y1 ω := funext fun ω => by linarith [hY.2.2.2.2 ω]
  have hZ2eq : Z2 = fun ω => x - Z1 ω := funext fun ω => by linarith [hZ.2.2.2.2 ω]
  have hrefl : Measurable (fun y : ℝ => x - y) := measurable_const.sub measurable_id
  have lawY2 : P.map (fun ω => x - qY (U ω)) = P.map Y2 := by
    rw [hY2eq]
    have e1 : (fun ω => x - qY (U ω)) = (fun y => x - y) ∘ (fun ω => qY (U ω)) := rfl
    have e2 : (fun ω => x - Y1 ω) = (fun y => x - y) ∘ Y1 := rfl
    rw [e1, e2, ← Measure.map_map hrefl hqYm, ← Measure.map_map hrefl hY.1, hqYl]
  have lawZ2 : P.map (fun ω => x - qZ (U ω)) = P.map Z2 := by
    rw [hZ2eq]
    have e1 : (fun ω => x - qZ (U ω)) = (fun y => x - y) ∘ (fun ω => qZ (U ω)) := rfl
    have e2 : (fun ω => x - Z1 ω) = (fun y => x - y) ∘ Z1 := rfl
    rw [e1, e2, ← Measure.map_map hrefl hqZm, ← Measure.map_map hrefl hZ.1, hqZl]
  have inv1Y : rduU w1 u1 P (fun ω => qY (U ω)) = rduU w1 u1 P Y1 :=
    rduU_eq_of_map P hu1m hqYm hY.1 (fun ω => (hqYr _).1) hY.2.2.1 hqYl
  have inv1Z : rduU w1 u1 P (fun ω => qZ (U ω)) = rduU w1 u1 P Z1 :=
    rduU_eq_of_map P hu1m hqZm hZ.1 (fun ω => (hqZr _).1) hZ.2.2.1 hqZl
  have inv2Y : rduU w2 u2 P (fun ω => x - qY (U ω)) = rduU w2 u2 P Y2 :=
    rduU_eq_of_map P hu2m (measurable_const.sub hqYm) hY.2.1
      (fun ω => by linarith [(hqYr (U ω)).2]) hY.2.2.2.1 lawY2
  have inv2Z : rduU w2 u2 P (fun ω => x - qZ (U ω)) = rduU w2 u2 P Z2 :=
    rduU_eq_of_map P hu2m (measurable_const.sub hqZm) hZ.2.1
      (fun ω => by linarith [(hqZr (U ω)).2]) hZ.2.2.2.1 lawZ2
  -- agent 1
  have hu1x : 0 ≤ u1 x := u_nonneg hu1m hu10 hx.le
  have hu1le : ∀ y, 0 ≤ y → y ≤ x → u1 y ≤ u1 x := fun y hy hyx => hu1m hy hx.le hyx
  have A1 : a * rduU w1 u1 P Y1 + b * rduU w1 u1 P Z1 ≤ rduU w1 u1 P M1 := by
    rw [← inv1Y, ← inv1Z]
    unfold rduU
    rw [← rho_smul P w1 _ ha', ← rho_smul P w1 _ hb']
    refine le_trans (rho_superadd P hw1 (B := u1 x)
      (fun ω => mul_nonneg hb (u_nonneg hu1m hu10 (hqZr _).1))
      (fun ω => mul_nonneg ha (u_nonneg hu1m hu10 (hqYr _).1)) hu1x
      (fun ω => ?_) (fun ω => ?_) ?_) ?_
    · exact (mul_le_of_le_one_left (u_nonneg hu1m hu10 (hqYr _).1) (by linarith)).trans
        (hu1le _ (hqYr _).1 (hqYr _).2)
    · exact (mul_le_of_le_one_left (u_nonneg hu1m hu10 (hqZr _).1) (by linarith)).trans
        (hu1le _ (hqZr _).1 (hqZr _).2)
    · refine nested_anti (k1 := fun p => a * u1 (qY p)) (k2 := fun p => b * u1 (qZ p)) ?_ ?_ U
      · intro p p' hpp
        exact mul_le_mul_of_nonneg_left (hu1m (hqYr _).1 (hqYr _).1 (hqYa hpp)) ha
      · intro p p' hpp
        exact mul_le_mul_of_nonneg_left (hu1m (hqZr _).1 (hqZr _).1 (hqZa hpp)) hb
    · refine rho_mono P hw1 (B := u1 x) (fun ω => ?_) (fun ω => hu1le _ (hqMr _).1 (hqMr _).2)
      have := hu1c.2 (show qY (U ω) ∈ Ici (0:ℝ) from (hqYr _).1)
        (show qZ (U ω) ∈ Ici (0:ℝ) from (hqZr _).1) ha hb hab
      simpa only [smul_eq_mul] using this
  -- agent 2
  have hu2x : 0 ≤ u2 x := u_nonneg hu2m hu20 hx.le
  have hu2le : ∀ y, 0 ≤ y → y ≤ x → u2 y ≤ u2 x := fun y hy hyx => hu2m hy hx.le hyx
  have hY2r : ∀ p, 0 ≤ x - qY p ∧ x - qY p ≤ x := fun p =>
    ⟨by linarith [(hqYr p).2], by linarith [(hqYr p).1]⟩
  have hZ2r : ∀ p, 0 ≤ x - qZ p ∧ x - qZ p ≤ x := fun p =>
    ⟨by linarith [(hqZr p).2], by linarith [(hqZr p).1]⟩
  have A2 : a * rduU w2 u2 P Y2 + b * rduU w2 u2 P Z2 ≤ rduU w2 u2 P M2 := by
    rw [← inv2Y, ← inv2Z]
    unfold rduU
    rw [← rho_smul P w2 _ ha', ← rho_smul P w2 _ hb']
    refine le_trans (rho_superadd P hw2 (B := u2 x)
      (fun ω => mul_nonneg hb (u_nonneg hu2m hu20 (hZ2r _).1))
      (fun ω => mul_nonneg ha (u_nonneg hu2m hu20 (hY2r _).1)) hu2x
      (fun ω => ?_) (fun ω => ?_) ?_) ?_
    · exact (mul_le_of_le_one_left (u_nonneg hu2m hu20 (hY2r _).1) (by linarith)).trans
        (hu2le _ (hY2r _).1 (hY2r _).2)
    · exact (mul_le_of_le_one_left (u_nonneg hu2m hu20 (hZ2r _).1) (by linarith)).trans
        (hu2le _ (hZ2r _).1 (hZ2r _).2)
    · refine nested_mono (k1 := fun p => a * u2 (x - qY p))
        (k2 := fun p => b * u2 (x - qZ p)) ?_ ?_ U
      · intro p p' hpp
        exact mul_le_mul_of_nonneg_left (hu2m (hY2r _).1 (hY2r _).1
          (by linarith [hqYa hpp])) ha
      · intro p p' hpp
        exact mul_le_mul_of_nonneg_left (hu2m (hZ2r _).1 (hZ2r _).1
          (by linarith [hqZa hpp])) hb
    · refine rho_mono P hw2 (B := u2 x) (fun ω => ?_)
        (fun ω => hu2le _ (by simp only [hM2]; linarith [(hqMr (U ω)).2])
          (by simp only [hM2]; linarith [(hqMr (U ω)).1]))
      have := hu2c.2 (show x - qY (U ω) ∈ Ici (0:ℝ) from (hY2r _).1)
        (show x - qZ (U ω) ∈ Ici (0:ℝ) from (hZ2r _).1) ha hb hab
      simp only [smul_eq_mul] at this
      have e : a * (x - qY (U ω)) + b * (x - qZ (U ω)) = x - qM (U ω) := by
        simp only [hqM]
        have : x = a * x + b * x := by rw [← add_mul, hab, one_mul]
        linarith
      rw [e] at this
      exact this
  refine ⟨(rduU w1 u1 P M1, rduU w2 u2 P M2), ⟨M1, M2, hMalloc, rfl⟩, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hk1 ha, mul_le_mul_of_nonneg_left hk1' hb]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hk2 ha, mul_le_mul_of_nonneg_left hk2' hb]

/-- Part (b): for RDU agents with concave nondecreasing continuous `u_i`, `u_i(0)=0`, and
arbitrary weighting functions, `K(x)` is convex and every Pareto optimum is `λ`-optimal for
some `λ ∈ ℝ²₊ \ {0}`. (Continuity of `u_i` is not used.) -/
theorem part_b (P : Measure Ω) [IsProbabilityMeasure P] (hER : ER P) {x : ℝ} (hx : 0 < x)
    {w1 w2 u1 u2 : ℝ → ℝ} (hw1 : IsWeighting w1) (hw2 : IsWeighting w2)
    (hu1c : ConcaveOn ℝ (Ici 0) u1) (hu1m : MonotoneOn u1 (Ici 0)) (hu10 : u1 0 = 0)
    (hu2c : ConcaveOn ℝ (Ici 0) u2) (hu2m : MonotoneOn u2 (Ici 0)) (hu20 : u2 0 = 0) :
    Convex ℝ (KSet (rduSet P x w1 w2 u1 u2)) ∧
      ∀ Y1 Y2 : Ω → ℝ, IsPO (rduU w1 u1 P) (rduU w2 u2 P) x Y1 Y2 →
        ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ (l1 ≠ 0 ∨ l2 ≠ 0) ∧
          IsLamOpt (rduU w1 u1 P) (rduU w2 u2 P) x l1 l2 Y1 Y2 := by
  have hK := K_convex P hER hx hw1 hw2 hu1c hu1m hu10 hu2c hu2m hu20
  exact ⟨hK, fun Y1 Y2 hPO => po_lamopt _ _ x hK hPO⟩

#print axioms po_lamopt
#print axioms rho_superadd
#print axioms quantile_realization
#print axioms rduU_eq_of_map
#print axioms K_convex
#print axioms part_b

end EqUpsTwoOpus
