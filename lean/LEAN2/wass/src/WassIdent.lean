/-
# WassIdent — the identification "pointwise supremum of the quantiles over the ball = root"
(definition of `G_ε` in rm:wass, for `F_0 = Exp(1)`)

(a) Statement (APPROACH/claims/rm.tex, Definitions of Section rm:wass): `G_ε` is the law whose
quantile function is the pointwise supremum, over the Wasserstein-1 ball of radius `ε` around `F_0`,
of the quantile functions of its members; "its quantile `q` at level `a ∈ [0,1)` solves
`∫_a^1 (q − F_0^{-1}(u))_+ du = ε`". Checked here for `F_0 = Exp(1)` at every level `α ∈ (0,1)`:
`ident_exp : IsLUB {quantile G α | G ∈ Ball E1 ε} (qexp ε α)` and `sSup_eq`, where `qexp ε α` is the
unique root of the defining equation (WassExp.qexp_solves / qexp_unique). Hence `WassExp.Gexp ε`
(the law whose quantile function is `qexp ε`) is the document's `G_ε`.

(b) Lean definitions against the document.
* `E1 = (uniform on (0,1)).map (u ↦ -log(1-u))`: the law `Exp(1)`; `cdf_E1`: its distribution
  function is `1 - e^{-x}` for `x ≥ 0` and `0` for `x < 0`.
* `Ball F ε = {G probability measure | ∫ |F(x) − G(x)| dx ≤ ε}` with `F, G` the distribution functions
  (the integral is a lintegral, so members have finite distance): the document's Wasserstein-1 ball.
* quantile of a member `G` at level `α ∈ (0,1)`: `EqUniformLaw.quantile G α = inf {x | α ≤ G(x)}`
  (left-continuous quantile; wave5 infrastructure).

(c) Differences. The level `α = 0` is excluded: the left-continuous quantile at level 0 is `-∞`
(junk value in Lean); at `α = 0` the document's root is the lower end `W(ε)` of the support, which is
`lim_{α↓0} qexp ε α` (`qexp` is continuous there) — not separately checked. Only `F_0 = Exp(1)` is
treated here (for `Exp(λ)` the defining equation scales, WassExpLam; for Pareto the defining equation
is checked in WassPareto, the supremum identification is not).
-/
import WassExp
import CdfTransform

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped ENNReal

namespace WassIdent

open WassExp

noncomputable def F0inv (u : ℝ) : ℝ := -log (1 - u)

lemma F0inv_meas : Measurable F0inv := by
  unfold F0inv; exact (measurable_log.comp (measurable_const.sub measurable_id)).neg

lemma F0inv_mono : MonotoneOn F0inv (Iio 1) := by
  intro u hu v hv huv
  simp only [mem_Iio] at hu hv
  unfold F0inv
  have := log_le_log (by linarith) (show 1 - v ≤ 1 - u by linarith)
  linarith

noncomputable abbrev unif : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

/-- the law `Exp(1)` -/
noncomputable def E1 : Measure ℝ := unif.map F0inv

instance : IsProbabilityMeasure E1 := by unfold E1; infer_instance

lemma cdf_E1 (x : ℝ) : cdf E1 x = if 0 ≤ x then 1 - exp (-x) else 0 := by
  rw [cdf_eq_real, E1, measureReal_def, Measure.map_apply F0inv_meas measurableSet_Iic,
    Measure.restrict_apply (F0inv_meas measurableSet_Iic)]
  split_ifs with hx
  · have : F0inv ⁻¹' Iic x ∩ Ioo 0 1 = Ioc 0 (1 - exp (-x)) ∪ ({0} ∩ Ioo 0 1) := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc, mem_union,
        mem_singleton_iff, F0inv]
      constructor
      · rintro ⟨h, hu0, hu1⟩
        left; refine ⟨hu0, ?_⟩
        have h1 : -x ≤ log (1 - u) := by linarith
        have := exp_le_exp.mpr h1; rw [exp_log (by linarith)] at this; linarith
      · rintro (⟨hu0, hu1⟩ | ⟨rfl, h, -⟩)
        · have hexp : 0 < exp (-x) := exp_pos _
          refine ⟨?_, hu0, by linarith⟩
          have : exp (-x) ≤ 1 - u := by linarith
          have := log_le_log hexp this; rw [log_exp] at this; linarith
        · exact absurd h (lt_irrefl 0)
    rw [this, show ({0} ∩ Ioo (0:ℝ) 1) = ∅ by ext; simp, union_empty, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by
        have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
        linarith)]
    ring
  · push Not at hx
    have : F0inv ⁻¹' Iic x ∩ Ioo 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false,
        iff_false, not_and, F0inv]
      intro h hu0 hu1
      have : log (1 - u) ≤ 0 := log_nonpos (by linarith) (by linarith)
      linarith
    rw [this]; simp

/-- the Wasserstein-1 ball, in distribution-function form -/
def Ball (F : Measure ℝ) (ε : ℝ) : Set (Measure ℝ) :=
  {G | IsProbabilityMeasure G ∧ ∫⁻ x, ENNReal.ofReal |cdf F x - cdf G x| ≤ ENNReal.ofReal ε}

/-- comonotone coupling: the distance between `E1` and the law of `g(U)` -/
lemma w1_eq {g : ℝ → ℝ} (hgm : Measurable g) (hg : MonotoneOn g (Ioo 0 1)) :
    ∫⁻ x, ENNReal.ofReal |cdf E1 x - cdf (unif.map g) x| =
      ∫⁻ u in Ioo 0 1, ENNReal.ofReal |F0inv u - g u| := by
  have key := CdfTransform.comonotone_W1_ae (P := unif) (V := id) measurable_id
    measurableSet_Ioo (s0 := 1/2) (by norm_num) (ae_restrict_mem measurableSet_Ioo)
    (F0inv_mono.mono (fun u hu => hu.2)) hg F0inv_meas hgm
  simp only [id] at key
  rw [key]
  congr 1; funext x
  rw [cdf_eq_real, cdf_eq_real, E1, measureReal_def, measureReal_def,
    Measure.map_apply F0inv_meas measurableSet_Iic, Measure.map_apply hgm measurableSet_Iic]
  rfl

lemma tail_bound {c : ℝ} {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal (∫ u in α..1, max (c + log (1 - u)) 0) =
      ∫⁻ u in Ioo α 1, ENNReal.ofReal (max (c + log (1 - u)) 0) := by
  rw [intervalIntegral.integral_of_le hα.2.le, integral_Ioc_eq_integral_Ioo]
  apply ofReal_integral_eq_lintegral_ofReal
  · refine (integrableOn_const (C := max c 0) (by simp [Real.volume_Ioo])).mono' ?_ ?_
    · exact ((measurable_const.add (measurable_log.comp (measurable_const.sub measurable_id))).max
        measurable_const).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (fun u hu => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      have : log (1 - u) ≤ 0 := log_nonpos (by linarith [hu.2]) (by linarith [hu.1, hα.1])
      exact max_le_max (by linarith) le_rfl
  · exact Eventually.of_forall (fun u => le_max_right _ _)

/-- the defining integral is strictly larger at a larger argument above the benchmark quantile -/
lemma I_lt {ε α c q : ℝ} (hε : 0 < ε) (hα : α ∈ Ioo (0:ℝ) 1) (hq : q = qexp ε α) (hcq : q < c) :
    ε < ∫ u in α..1, max (c + log (1 - u)) 0 := by
  set s := 1 - α with hs
  have hs0 : 0 < s := by rw [hs]; linarith [hα.2]
  have hs1 : s ≤ 1 := by rw [hs]; linarith [hα.1]
  have hαs : α = 1 - s := by rw [hs]; ring
  have hqL : log (1 / s) ≤ q := by
    rw [hq]; unfold qexp; rw [← hs]; linarith [W_nonneg (ε / s)]
  have hc := RMWassParts.exp_defining_integral hs0 hs1 (hqL.trans hcq.le)
  rw [hαs, hc]
  have hw := RMWassParts.exp_defining_equation_w (s := s) (w := c - log (1 / s)) hs0
  rw [show log (1 / s) + (c - log (1 / s)) = c by ring] at hw
  rw [hw]
  have hqe : q - log (1 / s) = W (ε / s) := by rw [hq]; unfold qexp; rw [← hs]; ring
  have hlt : gW (q - log (1 / s)) < gW (c - log (1 / s)) :=
    gW_strictMonoOn (show q - log (1 / s) ∈ Ici 0 from mem_Ici.mpr (by linarith))
      (show c - log (1 / s) ∈ Ici 0 from mem_Ici.mpr (by linarith)) (by linarith)
  rw [hqe, gW_W (by positivity)] at hlt
  have : ε = s * (ε / s) := by field_simp
  unfold gW at hlt
  nlinarith

/-- **upper bound**: every member's quantile at `α` is at most the root. -/
theorem quantile_le_root {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Ioo (0:ℝ) 1) {G : Measure ℝ}
    (hG : G ∈ Ball E1 ε) : EqUniformLaw.quantile G α ≤ qexp ε α := by
  obtain ⟨hGp, hGd⟩ := hG
  set c := EqUniformLaw.quantile G α with hc
  have hmap := EqUniformLaw.quantile_map G
  have hW := w1_eq (EqUniformLaw.measurable_quantile G) (CdfTransform.quantile_monotoneOn G)
  rw [hmap] at hW
  rw [hW] at hGd
  have hlow : ∫⁻ u in Ioo α 1, ENNReal.ofReal (max (c + log (1 - u)) 0) ≤
      ∫⁻ u in Ioo 0 1, ENNReal.ofReal |F0inv u - EqUniformLaw.quantile G u| := by
    calc ∫⁻ u in Ioo α 1, ENNReal.ofReal (max (c + log (1 - u)) 0)
        ≤ ∫⁻ u in Ioo α 1, ENNReal.ofReal |F0inv u - EqUniformLaw.quantile G u| := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro u hu
          apply ENNReal.ofReal_le_ofReal
          have hu0 : u ∈ Ioo (0:ℝ) 1 := ⟨hα.1.trans hu.1, hu.2⟩
          have hq : c ≤ EqUniformLaw.quantile G u :=
            CdfTransform.quantile_monotoneOn G hα hu0 hu.1.le
          apply max_le
          · unfold F0inv; rw [abs_sub_comm]; exact (by linarith : c + log (1 - u) ≤
              EqUniformLaw.quantile G u - -log (1 - u)).trans (le_abs_self _)
          · exact abs_nonneg _
      _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_left hα.1.le)
  rw [← tail_bound hα] at hlow
  have hI : ∫ u in α..1, max (c + log (1 - u)) 0 ≤ ε := by
    have := (hlow.trans hGd)
    rwa [ENNReal.ofReal_le_ofReal_iff hε.le] at this
  by_contra hcon; push Not at hcon
  have := I_lt hε hα rfl hcon
  linarith

/-- **lower bound**: every number below the root is exceeded by some member's quantile. -/
theorem exists_quantile_gt {ε α b : ℝ} (hε : 0 < ε) (hα : α ∈ Ioo (0:ℝ) 1) (hb : b < qexp ε α) :
    ∃ G ∈ Ball E1 ε, b < EqUniformLaw.quantile G α := by
  set q := qexp ε α with hq
  set q2 := (b + q) / 2 with hq2
  have hbq2 : b < q2 := by rw [hq2]; linarith
  have hq2q : q2 < q := by rw [hq2]; linarith
  -- J(α) < ε
  set J : ℝ → ℝ := fun β => ∫ u in β..1, max (q2 + log (1 - u)) 0 with hJ
  have hJα : J α < ε := by
    set s := 1 - α with hs
    have hs0 : 0 < s := by rw [hs]; linarith [hα.2]
    have hs1 : s ≤ 1 := by rw [hs]; linarith [hα.1]
    have hαs : α = 1 - s := by rw [hs]; ring
    by_cases hL : log (1 / s) ≤ q2
    · simp only [hJ]
      rw [hαs, RMWassParts.exp_defining_integral hs0 hs1 hL]
      have hw := RMWassParts.exp_defining_equation_w (s := s) (w := q2 - log (1 / s)) hs0
      rw [show log (1 / s) + (q2 - log (1 / s)) = q2 by ring] at hw
      rw [hw]
      have hqe : q - log (1 / s) = W (ε / s) := by rw [hq]; unfold qexp; rw [← hs]; ring
      have hlt : gW (q2 - log (1 / s)) < gW (q - log (1 / s)) :=
        gW_strictMonoOn (show q2 - log (1 / s) ∈ Ici 0 from mem_Ici.mpr (by linarith))
          (show q - log (1 / s) ∈ Ici 0 from mem_Ici.mpr (by linarith)) (by linarith)
      rw [hqe, gW_W (by positivity)] at hlt
      unfold gW at hlt
      have : s * (ε / s) = ε := by field_simp
      nlinarith
    · push Not at hL
      have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (1:ℝ) := by rw [ae_iff]; simp
      simp only [hJ]
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
      · simp; exact hε
      filter_upwards [hne] with u hu1 hu
      rw [uIoc_of_le hα.2.le] at hu
      have h : 0 < 1 - u := by
        rcases hu.2.lt_or_eq with h' | h'
        · linarith
        · exact absurd h' hu1
      apply max_eq_right
      have : log (1 - u) ≤ log s := log_le_log h (by rw [hs]; linarith [hu.1])
      rw [one_div, log_inv] at hL; linarith
  -- choose β < α with J β < ε
  set M := max q2 0 with hM
  set δ := min (α / 2) ((ε - J α) / (M + 1)) with hδ
  have hM0 : 0 ≤ M := le_max_right _ _
  have hδ0 : 0 < δ := lt_min (by linarith [hα.1]) (div_pos (by linarith) (by linarith))
  set β := α - δ with hβ
  have hβ0 : 0 < β := by
    have : δ ≤ α / 2 := min_le_left _ _
    rw [hβ]; linarith [hα.1]
  have hβα : β < α := by rw [hβ]; linarith
  have hfint : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a ≤ b →
      IntervalIntegrable (fun u => max (q2 + log (1 - u)) 0) volume a b := by
    intro a b ha hb hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (integrableOn_const (C := M) (by simp [Real.volume_Icc])).mono' ?_ ?_
    · exact ((measurable_const.add (measurable_log.comp (measurable_const.sub measurable_id))).max
        measurable_const).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (fun u hu => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      rcases (show (0:ℝ) ≤ 1 - u by linarith [hu.2]).lt_or_eq with h | h
      · have : log (1 - u) ≤ 0 := log_nonpos h.le (by linarith [hu.1])
        exact max_le_max (by linarith) le_rfl
      · rw [← h, log_zero, add_zero]
  have hJβ : J β < ε := by
    simp only [hJ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfint β α hβ0.le hα.2.le hβα.le)
      (hfint α 1 hα.1.le le_rfl hα.2.le)]
    have h1 : ∫ u in β..α, max (q2 + log (1 - u)) 0 ≤ (α - β) * M := by
      calc ∫ u in β..α, max (q2 + log (1 - u)) 0 ≤ ∫ u in β..α, M :=
            intervalIntegral.integral_mono_on hβα.le (hfint β α hβ0.le hα.2.le hβα.le)
              intervalIntegrable_const (fun u hu => by
                have : log (1 - u) ≤ 0 := log_nonpos (by linarith [hu.2, hα.2])
                  (by linarith [hu.1, hβ0])
                exact max_le_max (by linarith) le_rfl)
        _ = (α - β) * M := by simp
    have h2 : (α - β) * M < ε - J α := by
      have hd : α - β = δ := by rw [hβ]; ring
      rw [hd]
      have : δ ≤ (ε - J α) / (M + 1) := min_le_right _ _
      have hpos : 0 < ε - J α := by linarith
      calc δ * M ≤ (ε - J α) / (M + 1) * M := mul_le_mul_of_nonneg_right this hM0
        _ < ε - J α := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    have : J α = ∫ u in α..1, max (q2 + log (1 - u)) 0 := rfl
    linarith
  -- the competitor
  set g : ℝ → ℝ := fun u => if u ≤ β then F0inv u else max (F0inv u) q2 with hg
  have hgm : Measurable g :=
    Measurable.ite measurableSet_Iic F0inv_meas (F0inv_meas.max measurable_const)
  have hgmono : MonotoneOn g (Ioo 0 1) := by
    intro u hu v hv huv
    have hF := F0inv_mono (show u ∈ Iio 1 from hu.2) (show v ∈ Iio 1 from hv.2) huv
    simp only [hg]
    split_ifs with h1 h2 h2
    · exact hF
    · exact hF.trans (le_max_left _ _)
    · exact absurd (huv.trans h2) h1
    · exact max_le_max hF le_rfl
  refine ⟨unif.map g, ⟨inferInstance, ?_⟩, ?_⟩
  · rw [w1_eq hgm hgmono]
    have hpt : ∀ u ∈ Ioo (0:ℝ) 1, ENNReal.ofReal |F0inv u - g u| =
        (Ioo β 1).indicator (fun u => ENNReal.ofReal (max (q2 + log (1 - u)) 0)) u := by
      intro u hu
      by_cases h : u ≤ β
      · have : u ∉ Ioo β 1 := fun h' => absurd h'.1 (not_lt.mpr h)
        rw [indicator_of_notMem this]; simp [hg, h]
      · have hm : u ∈ Ioo β 1 := ⟨not_le.mp h, hu.2⟩
        rw [indicator_of_mem hm]
        simp only [hg, if_neg h]
        congr 1
        unfold F0inv
        rcases le_total (-log (1 - u)) q2 with h' | h'
        · rw [max_eq_right h', abs_sub_comm, abs_of_nonneg (by linarith),
            max_eq_left (by linarith)]; ring
        · rw [max_eq_left h', sub_self, abs_zero, max_eq_right (by linarith)]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt, ← lintegral_indicator measurableSet_Ioo,
      indicator_indicator, show Ioo (0:ℝ) 1 ∩ Ioo β 1 = Ioo β 1 by
        ext u; simp only [mem_inter_iff, mem_Ioo]; constructor
        · rintro ⟨_, h⟩; exact h
        · rintro h; exact ⟨⟨hβ0.trans h.1, h.2⟩, h⟩,
      lintegral_indicator measurableSet_Ioo]
    rw [← tail_bound (c := q2) ⟨hβ0, hβα.trans hα.2⟩]
    exact ENNReal.ofReal_le_ofReal hJβ.le
  · by_contra hcon; push Not at hcon
    have hcdf := (EqUniformLaw.quantile_le (unif.map g) hα).mp hcon
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hgm measurableSet_Iic,
      Measure.restrict_apply (hgm measurableSet_Iic)] at hcdf
    have hsub : g ⁻¹' Iic b ∩ Ioo 0 1 ⊆ Ioc 0 β := by
      intro u hu
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo] at hu
      refine ⟨hu.2.1, ?_⟩
      by_contra h
      have : g u = max (F0inv u) q2 := by simp [hg, h]
      rw [this] at hu
      linarith [le_max_right (F0inv u) q2, hu.1]
    have hle := measure_mono (μ := volume) hsub
    rw [Real.volume_Ioc] at hle
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    linarith

/-- **Identification.** For `F_0 = Exp(1)`, `ε > 0`, `α ∈ (0,1)`: the supremum of the quantiles at
level `α` of the members of the Wasserstein-1 ball is the root `qexp ε α` of the defining equation. -/
theorem ident_exp {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Ioo (0:ℝ) 1) :
    IsLUB {y | ∃ G ∈ Ball E1 ε, EqUniformLaw.quantile G α = y} (qexp ε α) := by
  constructor
  · rintro y ⟨G, hG, rfl⟩; exact quantile_le_root hε hα hG
  · intro b hb
    by_contra hcon; push Not at hcon
    obtain ⟨G, hG, hlt⟩ := exists_quantile_gt hε hα hcon
    exact absurd (hb ⟨G, hG, rfl⟩) (not_le.mpr hlt)

theorem sSup_eq {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Ioo (0:ℝ) 1) :
    sSup {y | ∃ G ∈ Ball E1 ε, EqUniformLaw.quantile G α = y} = qexp ε α :=
  (ident_exp hε hα).csSup_eq ⟨_, E1, ⟨inferInstance, by simp⟩, rfl⟩

end WassIdent

#print axioms WassIdent.ident_exp
#print axioms WassIdent.sSup_eq
#print axioms WassIdent.cdf_E1
