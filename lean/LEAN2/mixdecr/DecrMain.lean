/-
DecrMain (mixdecr, 11 Dec 2026): Theorem dep:mix:decr (APPROACH/claims/dep.tex), assembled.

(a) Statement in words: "Let G have a non-increasing density and essential infimum 0.
  (i) If the support is unbounded, Delta_n/b_n -> 1.
  (ii) If K_inf < inf, then Delta_n = b_n + o(1), so limsup_n Delta_n <= K_inf/mu, and the constant 1
       in front of K_inf/mu cannot be improved.
  (iii) If Gbar is regularly varying with index -beta, with beta > 2, or beta = 2 and K_inf < inf,
       then Delta_n ~ (n mu)^2 Gbar(n mu)/((beta-1) mu)."
  Proof in the document: depP:mix, subsubsection "Non-increasing densities" (APPROACH/proofs/dep.tex).

(b) Lean definitions against the document.
  * W, Delta, b, surv (= Gbar), Kinf (= K_inf, in [0,inf]), mean (= mu), LossLaw (law on [0,inf) with
    finite mean mu > 0), couplings on an atomless probability space (P, `EqAtomless.Atomless P`): all
    from MixWeakA (dep:mix:weak), unchanged.
  * `DecrDensity G f` (DecrBase): G = Leb.withDensity(ofReal ∘ f), f >= 0 measurable, f = 0 on
    (-inf,0], f non-increasing on (0,inf): "G has a non-increasing density" for a law on [0,inf).
  * `EssInfZero G`: G([0,eta]) > 0 for every eta > 0 ("essential infimum 0").
  * `Unbdd G`: Gbar(x) > 0 for every x ("the support is unbounded").
  * `RegVar G beta` (DecrRV): Gbar(l x)/Gbar(x) -> l^(-beta) for every l > 0.
  * "Delta_n ~ a_n" is `Tendsto (Delta_n / a_n) atTop (𝓝 1)`; "Delta_n = b_n + o(1)" is
    `Tendsto (Delta_n - b_n) atTop (𝓝 0)`; limsups are in [0,inf] (ENNReal.ofReal), as in MixWeakA.
  * "The constant 1 cannot be improved" (`part_ii_sharp`): for every kappa < 1 there is a law
    satisfying all hypotheses of (ii) (the Lomax law with index 2, `Lom`) with
    limsup Delta_n > kappa * K_inf/mu, on every atomless space. No (E1) is needed for this.
  * External results, as explicit hypotheses (verdict CONDITIONAL):
    - `HypE1` (DecrCoupling) = the document's (E1) at m = n, in joint-law form; used for (i), (iii)
      and the unbounded-support half of (ii);
    - `HypE1open` = the document's Lemma depP:mix:decr-lem-atomCM with w = 0 (densities
      non-increasing on the OPEN interval (a,b), possibly unbounded near a); the document derives it
      from (E1) and (E2); it is used only for (ii) when the support is bounded (to get G itself
      n-completely mixable for n >= x_sup/mu) and it implies `HypE1` (`hypE1_of_open`).
    - (E3) (Karamata) is NOT assumed: it is proved for the monotone tail in DecrRV (`karamata`).
    DecrAtom.lean proves `HypE1open` from the document's (E1) and (E2) (`hypE1open_of`), so the final
    form `dep_mix_decr_E12` (DecrAtom) assumes exactly (E1) and (E2), as the document does.

(c) Differences from the document:
  * (iii) is proved for every beta > 1 (`part_iii_gen`), which is the document's Lemma
    depP:mix:decr-cor-RV; the claim's case distinction (beta > 2, or beta = 2 and K_inf < inf) is then
    a special case (`part_iii`); the extra condition K_inf < inf is not used.
  * (ii): "limsup Delta_n <= K_inf/mu" is proved with the document's stronger
    "limsup Delta_n = limsup b_n"; the sharpness example uses Delta_n >= b_n -> 1 (not the closed form
    Delta_n = 2n - 2 sqrt(n(n-1)), which is not formalised).
  * The essential-infimum hypothesis is carried in every statement but not used (it follows from the
    other hypotheses).
-/
import DecrRatio
import DecrLomax
import DecrRV

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal

namespace MixDecr
open MixWeak MixEng

variable {G : Measure ℝ} {f : ℝ → ℝ}

/-- essential infimum `0` -/
def EssInfZero (G : Measure ℝ) : Prop := ∀ η : ℝ, 0 < η → 0 < G (Icc 0 η)

/-- the document's Lemma depP:mix:decr-lem-atomCM with `w = 0` (derived there from (E1) and (E2)) -/
def HypE1open : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a b : ℝ) (p : ℝ → ℝ), a < b → (∀ x, 0 ≤ p x) → Measurable p →
    AntitoneOn p (Ioo a b) → (∀ x, x ∉ Ioo a b → p x = 0) →
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (p x)) →
    a + (b - a) / n ≤ ∫ x, x ∂(volume.withDensity fun x => ENNReal.ofReal (p x)) →
    ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun z => z i) = volume.withDensity fun x => ENNReal.ofReal (p x)) ∧
      ∀ᵐ z ∂π, ∑ i, z i = n * ∫ x, x ∂(volume.withDensity fun x => ENNReal.ofReal (p x))

theorem hypE1_of_open (h : HypE1open) : HypE1 := by
  intro n hn a b p hab hp0 hpm hanti hzero hprob hmean
  set p' := (Ioo a b).indicator p
  have heq : (volume.withDensity fun x => ENNReal.ofReal (p' x)) =
      volume.withDensity fun x => ENNReal.ofReal (p x) := by
    refine withDensity_congr_ae ?_
    filter_upwards [((countable_singleton a).union (countable_singleton b)).ae_notMem volume]
      with x hx
    simp only [mem_union, mem_singleton_iff, not_or] at hx
    by_cases hx' : x ∈ Ioo a b
    · simp [p', indicator_of_mem hx']
    · rw [show p' x = 0 from indicator_of_notMem hx' _]
      have : x ∉ Icc a b := fun h' =>
        hx' ⟨lt_of_le_of_ne h'.1 (Ne.symm hx.1), lt_of_le_of_ne h'.2 hx.2⟩
      rw [hzero x this]
  rw [← heq] at hprob hmean ⊢
  exact h n hn a b p' hab (fun x => indicator_nonneg (fun y _ => hp0 y) x)
    (hpm.indicator measurableSet_Ioo)
    (fun x hx y hy hxy => by
      simp only [p', indicator_of_mem hx, indicator_of_mem hy]
      exact hanti (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)
    (fun x hx => indicator_of_notMem hx _) hprob hmean

/-- a joint law with marginals `G` and floor `s` gives `W_n ≥ s` -/
theorem W_ge_of_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) {n : ℕ} {π : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure π] (hm : ∀ i, π.map (fun z => z i) = G) {s : ℝ}
    (hs : ∀ᵐ z ∂π, s ≤ ∑ i, z i) : s ≤ W P G n := by
  obtain ⟨Z, hZ, hmap⟩ := AtomlessUniform.realise_atomless ha π
  refine le_W hG n ⟨fun i ω => Z ω i, fun i => ⟨(measurable_pi_apply i).comp hZ, ?_⟩, ?_⟩
  · show Measure.map ((fun z : Fin n → ℝ => z i) ∘ Z) P = G
    rw [← Measure.map_map (measurable_pi_apply i) hZ, hmap, hm i]
  · rw [← hmap] at hs; exact ae_of_ae_map hZ.aemeasurable hs

/-- bounded support: `Δ_n = b_n = 0` for all large `n` (assuming `HypE1open`) -/
theorem bdd_case {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) (hf : DecrDensity G f) (hE : HypE1open)
    {x0 : ℝ} (hx0 : surv G x0 = 0) : ∀ᶠ n : ℕ in atTop, Delta P G n = 0 ∧ b G n = 0 := by
  have := hG.prob
  have hμ := hG.pos
  have hs0 : surv G 0 = 1 := by rw [surv_eq hG, cdf_zero hG hf]; ring
  have hx0pos : 0 < x0 := by
    by_contra h
    have := surv_antitone hG (not_lt.1 h)
    rw [hs0, hx0] at this; linarith
  have hfz : ∀ z, x0 < z → f z = 0 := by
    intro z hz
    by_contra h
    have hfz : 0 < f z := lt_of_le_of_ne (hf.nonneg z) (Ne.symm h)
    have h1 := int_ge hG hf hx0pos.le hz.le
    have h2 := cdf_sub hG hf x0 z
    have h3 := surv_nonneg (G := G) z
    rw [surv_eq hG] at hx0 h3
    nlinarith
  set p := (Ioo 0 x0).indicator f
  have hGp : G = volume.withDensity fun x => ENNReal.ofReal (p x) := by
    rw [hf.eq]
    refine withDensity_congr_ae ?_
    filter_upwards [(countable_singleton x0).ae_notMem volume] with x hx
    have hx' : x ≠ x0 := hx
    by_cases h1 : x ∈ Ioo 0 x0
    · simp [p, indicator_of_mem h1]
    · rw [show p x = 0 from indicator_of_notMem h1 _]
      rcases le_or_gt x 0 with h2 | h2
      · rw [hf.zero x h2]
      · have : x0 < x := lt_of_le_of_ne (not_lt.1 fun h3 => h1 ⟨h2, h3⟩) (Ne.symm hx')
        rw [hfz x this]
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ⌈x0 / mean G⌉₊] with n hn hn'
  have hnx : x0 ≤ n * mean G := by
    have := Nat.ceil_le.1 hn'; rwa [div_le_iff₀ hμ] at this
  have hprob : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (p x)) := by
    rw [← hGp]; exact hG.prob
  have hmean : ∫ x, x ∂(volume.withDensity fun x => ENNReal.ofReal (p x)) = mean G := by
    rw [← hGp]; rfl
  have h0n : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨π, hπp, hπm, hπs⟩ := hE n hn 0 x0 p hx0pos
    (fun x => indicator_nonneg (fun y _ => hf.nonneg y) x) (hf.meas.indicator measurableSet_Ioo)
    (fun x hx y hy hxy => by
      simp only [p, indicator_of_mem hx, indicator_of_mem hy]
      exact hf.anti (mem_Ioi.2 hx.1) (mem_Ioi.2 hy.1) hxy)
    (fun x hx => indicator_of_notMem hx _) hprob
    (by rw [hmean, zero_add, sub_zero, div_le_iff₀ h0n]; linarith)
  rw [← hGp] at hπm
  rw [hmean] at hπs
  have hW := W_ge_of_joint ha hG hπm (s := n * mean G) (hπs.mono fun z hz => hz.symm.le)
  have h1 := b_le_Delta ha hG n
  have h2 := b_nonneg (G := G) n
  have h3 : Delta P G n ≤ 0 := by unfold Delta; linarith
  exact ⟨by linarith, by linarith⟩

/-- `Δ_n/b_n → 1` and `b_n` eventually bounded give `Δ_n - b_n → 0` -/
theorem additive_of_ratio (d bb : ℕ → ℝ) (M : ℝ) (hb : ∀ᶠ n in atTop, 0 < bb n ∧ bb n ≤ M)
    (hr : Tendsto (fun n => d n / bb n) atTop (𝓝 1)) : Tendsto (fun n => d n - bb n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hr ⊢
  intro ε hε
  have hm : 0 < |M| + 1 := by positivity
  filter_upwards [hb, hr (ε / (|M| + 1)) (div_pos hε hm)] with n hn hnear
  rw [Real.dist_eq, sub_zero]
  rw [Real.dist_eq, lt_div_iff₀ hm] at hnear
  have he : d n - bb n = (d n / bb n - 1) * bb n := by field_simp [hn.1.ne']
  rw [he, abs_mul, abs_of_pos hn.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) (abs_nonneg _)) hnear

/-- `K_∞ < ∞` gives `K'` and `x0` with `x² Ḡ(x) ≤ K'` for `x ≥ x0` (as in MixWeakB) -/
theorem tail_bound_of_Kinf' (hK : Kinf G < ⊤) :
    ∃ K' x0 : ℝ, 0 ≤ K' ∧ ∀ x, x0 ≤ x → x ^ 2 * surv G x ≤ K' := by
  set c := Kinf G + 1
  have hc : Kinf G < c := ENNReal.lt_add_right hK.ne one_ne_zero
  have hct : c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hK.ne, ENNReal.one_ne_top⟩
  have hev := eventually_lt_of_limsup_lt hc (by isBoundedDefault)
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 hev
  refine ⟨c.toReal, x0, ENNReal.toReal_nonneg, fun x hx => ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hct).1 (hx0 x hx).le

/-- `b_n ≤ K'/μ` for large `n` when `K_∞ < ∞` -/
theorem b_bdd (hG : LossLaw G) (hK : Kinf G < ⊤) : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, b G n ≤ M := by
  obtain ⟨K', x0, hK0, hK'⟩ := tail_bound_of_Kinf' hK
  have hμ := hG.pos
  refine ⟨K' / mean G, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈max x0 1 / mean G⌉₊] with n hn1 hn
  have hnx : max x0 1 ≤ n * mean G := by
    have := Nat.ceil_le.1 hn; rwa [div_le_iff₀ hμ] at this
  have hpos : 0 < (n : ℝ) * mean G := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hnx)
  have hs := stop_le hG hpos (K := K') (fun x hx =>
    hK' x ((le_max_left _ _).trans (hnx.trans (le_of_lt hx))))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold b
  calc (n : ℝ) * ∫ x, max (x - n * mean G) 0 ∂G ≤ n * (K' / (n * mean G)) :=
        mul_le_mul_of_nonneg_left hs hn0.le
    _ = K' / mean G := by field_simp

/-- **Part (i)** (assuming (E1)). -/
theorem part_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) (hf : DecrDensity G f) (_hinf : EssInfZero G)
    (hE1 : HypE1) (hu : Unbdd G) : Tendsto (fun n : ℕ => Delta P G n / b G n) atTop (𝓝 1) :=
  ratio ha hG hf hu hE1

/-- **Part (ii), first half** (assuming `HypE1open`): `Δ_n = b_n + o(1)`. -/
theorem part_ii_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) (hf : DecrDensity G f) (_hinf : EssInfZero G)
    (hE : HypE1open) (hK : Kinf G < ⊤) :
    Tendsto (fun n : ℕ => Delta P G n - b G n) atTop (𝓝 0) := by
  by_cases hu : Unbdd G
  · obtain ⟨M, hM⟩ := b_bdd hG hK
    refine additive_of_ratio _ _ M ?_ (ratio ha hG hf hu (hypE1_of_open hE))
    filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
    exact ⟨b_pos hG hf hu hn1, hn⟩
  · simp only [Unbdd, not_forall, not_lt] at hu
    obtain ⟨x0, hx0⟩ := hu
    have hx0' : surv G x0 = 0 := le_antisymm hx0 (surv_nonneg x0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [bdd_case ha hG hf hE hx0'] with n hn
    rw [hn.1, hn.2, sub_zero]

/-- **Part (ii), second half** (assuming `HypE1open`):
`limsup Δ_n = limsup b_n ≤ K_∞/μ` (in `[0,∞]`). -/
theorem part_ii_limsup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) (hf : DecrDensity G f) (hinf : EssInfZero G)
    (hE : HypE1open) (hK : Kinf G < ⊤) :
    limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop =
      limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop ∧
    limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop ≤ Kinf G / ENNReal.ofReal (mean G) := by
  have hadd := part_ii_add ha hG hf hinf hE hK
  have hle : limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop ≤
      limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Delta P G n) ≤ ENNReal.ofReal (b G n) + ε := by
      filter_upwards [hadd.eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε))] with n hn
      calc ENNReal.ofReal (Delta P G n) ≤ ENNReal.ofReal (b G n + ε) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (b G n) + ε := by
            rw [ENNReal.ofReal_add (b_nonneg n) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
    calc limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop
        ≤ limsup (fun n : ℕ => ENNReal.ofReal (b G n) + ε) atTop := limsup_le_limsup hev
      _ = limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop + ε :=
          limsup_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)
  have hge : limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop ≤
      limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop :=
    limsup_le_limsup (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (b_le_Delta ha hG n))
  have heq := le_antisymm hle hge
  exact ⟨heq, heq ▸ limsup_b_le hG⟩

/-- the Lomax law with index 2: `limsup Δ_n ≥ K_∞/μ = 1` (no (E1) needed) -/
theorem Lom_limsup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) :
    Kinf Lom / ENNReal.ofReal (mean Lom) ≤
      limsup (fun n : ℕ => ENNReal.ofReal (Delta P Lom n)) atTop := by
  rw [Lom_Kinf, Lom_mean, ENNReal.ofReal_one, div_one]
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (b Lom n)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) / (1 + n)) atTop (𝓝 1) :=
      (tendsto_natCast_div_add_atTop (1 : ℝ)).congr fun n => by rw [add_comm]
    have h2 := (ENNReal.continuous_ofReal.tendsto 1).comp h
    rw [ENNReal.ofReal_one] at h2
    exact h2.congr fun n => by simp [Lom_b]
  rw [← hb.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun n =>
    ENNReal.ofReal_le_ofReal (b_le_Delta ha Lom_loss n))

/-- **Part (ii), sharpness**: the constant `1` in front of `K_∞/μ` cannot be improved. For every
`κ < 1` the Lomax law with index 2 satisfies all hypotheses of (ii) and has
`limsup Δ_n > κ K_∞/μ` on every atomless probability space. -/
theorem part_ii_sharp (κ : ℝ≥0∞) (hκ : κ < 1) :
    ∃ (G : Measure ℝ) (f : ℝ → ℝ), LossLaw G ∧ DecrDensity G f ∧ EssInfZero G ∧
      0 < Kinf G ∧ Kinf G < ⊤ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
        EqAtomless.Atomless P →
        ¬ limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop ≤
          κ * (Kinf G / ENNReal.ofReal (mean G)) := by
  refine ⟨Lom, fL, Lom_loss, Lom_decr, fun η hη => Lom_essinf hη, by rw [Lom_Kinf]; exact one_pos,
    by rw [Lom_Kinf]; exact ENNReal.one_lt_top, fun P _ ha h => ?_⟩
  have h1 := Lom_limsup (P := P) ha
  rw [Lom_Kinf, Lom_mean, ENNReal.ofReal_one, div_one] at h1 h
  rw [mul_one] at h
  exact absurd (h1.trans h) (not_le.2 hκ)

/-- **Part (iii)** for every `β > 1` (assuming (E1)). -/
theorem part_iii_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) (hf : DecrDensity G f) (hE1 : HypE1) {β : ℝ}
    (hβ : 1 < β) (hrv : RegVar G β) :
    Tendsto (fun n : ℕ => Delta P G n /
      ((n * mean G) ^ 2 * surv G (n * mean G) / ((β - 1) * mean G))) atTop (𝓝 1) := by
  have hμ := hG.pos
  have hu := unbdd_of_RV hG hrv
  have hr := ratio ha hG hf hu hE1
  have hk := (karamata hG hβ hrv).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hμ)
  have hk2 := hk.const_mul (β - 1)
  rw [show (β - 1) * (1 / (β - 1)) = 1 by field_simp] at hk2
  have hprod := hr.mul hk2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb := b_pos hG hf hu hn
  have hs := hu (n * mean G)
  have hβ1 : (0 : ℝ) < β - 1 := by linarith
  simp only [Function.comp]
  have hbe : b G n = n * ∫ x, max (x - n * mean G) 0 ∂G := rfl
  rw [hbe] at hb ⊢
  have hI : (∫ x, max (x - n * mean G) 0 ∂G) ≠ 0 := by
    intro h; rw [h, mul_zero] at hb; exact lt_irrefl _ hb
  field_simp

/-- **Part (iii)** as stated in the claim (assuming (E1)). -/
theorem part_iii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) (hf : DecrDensity G f) (_hinf : EssInfZero G)
    (hE1 : HypE1) {β : ℝ} (hβ : 2 < β ∨ (β = 2 ∧ Kinf G < ⊤)) (hrv : RegVar G β) :
    Tendsto (fun n : ℕ => Delta P G n /
      ((n * mean G) ^ 2 * surv G (n * mean G) / ((β - 1) * mean G))) atTop (𝓝 1) :=
  part_iii_gen ha hG hf hE1 (by rcases hβ with h | ⟨h, _⟩ <;> linarith) hrv

/-- **Theorem dep:mix:decr**, all parts, assuming `HypE1open` (which implies (E1)). -/
theorem dep_mix_decr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hE : HypE1open) (hG : LossLaw G) (hf : DecrDensity G f)
    (hinf : EssInfZero G) :
    (Unbdd G → Tendsto (fun n : ℕ => Delta P G n / b G n) atTop (𝓝 1)) ∧
    (Kinf G < ⊤ → Tendsto (fun n : ℕ => Delta P G n - b G n) atTop (𝓝 0) ∧
      limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop ≤
        Kinf G / ENNReal.ofReal (mean G)) ∧
    (∀ β : ℝ, (2 < β ∨ (β = 2 ∧ Kinf G < ⊤)) → RegVar G β →
      Tendsto (fun n : ℕ => Delta P G n /
        ((n * mean G) ^ 2 * surv G (n * mean G) / ((β - 1) * mean G))) atTop (𝓝 1)) :=
  ⟨fun hu => part_i ha hG hf hinf (hypE1_of_open hE) hu,
   fun hK => ⟨part_ii_add ha hG hf hinf hE hK, (part_ii_limsup ha hG hf hinf hE hK).2⟩,
   fun _ hβ hrv => part_iii ha hG hf hinf (hypE1_of_open hE) hβ hrv⟩

end MixDecr

#print axioms MixDecr.hypE1_of_open
#print axioms MixDecr.part_i
#print axioms MixDecr.part_ii_add
#print axioms MixDecr.part_ii_limsup
#print axioms MixDecr.part_ii_sharp
#print axioms MixDecr.part_iii_gen
#print axioms MixDecr.part_iii
#print axioms MixDecr.dep_mix_decr
