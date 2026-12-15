/-
dep:mix:S, case (N2): the reduction of a density to atoms, measure-theoretic part
(haiku/mixS2, 11 Dec 2026).

(a) Statement in words (APPROACH/proofs/dep.tex, Lemma depP:mix:sharp-lem-four, "Reduction of a
  density to atoms"): if G has a non-zero absolutely continuous part and eps > 0, there are
  rho > 0, c > 0, r in (0, c/4), delta in (0, min(r, eps)] and a Borel set Xi in (0, r) with
  Leb(Xi) >= r/2 such that the four points c-xi-delta, c-xi, c+xi, c+xi+delta lie in the set
  E = {f >= rho} (f a density of the a.c. part) for every xi in Xi, and (part (i)) the measure
  A = (rho/4) sum_T T_#(Leb|Xi) (sum over the four maps T) satisfies A <= G.

  This file proves exactly that: `n2_reduction`. The remaining parts (ii)-(v) of the lemma are
  elementary bookkeeping on A_xi = a(delta_{c-xi-delta} + ... ) and are not formalised here, and
  the use of the lemma (mixture over xi of the main estimate) is NOT formalised (see progress.txt).

(b) Lean definitions against the document:
  * (N2) "G has a non-zero absolutely continuous part": `¬ (G.rnDeriv volume =ᵐ[volume] 0)`, the
    same formula as in MixSMain.lean; f = `G.rnDeriv volume`, and `volume.withDensity f ≤ G`
    (Mathlib `withDensity_rnDeriv_le`) is the document's "G >= f Leb".
  * G is a law on [0, inf): only `G (Iio 0) = 0` and `IsFiniteMeasure G` are used.
  * rho is an extended nonnegative real with 0 < rho < inf; E is a measurable subset of (0, inf)
    with `∀ x ∈ E, rho ≤ f x` (document: E = {t > 0 : f(t) >= rho}, here a measurable subset of it).
  * Xi is `{ξ ∈ Ioo 0 r | c + ξ ∈ E ∧ c + ξ + δ ∈ E ∧ c - ξ ∈ E ∧ c - ξ - δ ∈ E}` (document's Xi).
  * T_#(Leb|Xi) is `Measure.map T (volume.restrict Xi)`.

(c) Differences: the density point c is obtained from Mathlib's Besicovitch/Lebesgue density
  theorem with the explicit ratio 31/32 instead of "Leb([c-2r,c+2r] \ E) <= r/8" chosen directly;
  the conclusion Leb([c-2r,c+2r] \ E) <= r/8 is the same.
-/
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MixS

/-- (N2) gives a level `ρ` and a set `E ⊆ (0,∞)` of positive Lebesgue measure on which the
density of the absolutely continuous part is at least `ρ`; moreover `ρ Leb|_E ≤ G`. -/
theorem n2_level_set (G : Measure ℝ) [IsFiniteMeasure G] (hneg : G (Iio 0) = 0)
    (hN2 : ¬ (G.rnDeriv volume =ᵐ[volume] 0)) :
    ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ρ ≠ ⊤ ∧ ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioi 0 ∧ volume E ≠ 0 ∧
      ρ • volume.restrict E ≤ G := by
  set f := G.rnDeriv volume with hf
  have hfm : Measurable f := Measure.measurable_rnDeriv G volume
  have hle : volume.withDensity f ≤ G := Measure.withDensity_rnDeriv_le G volume
  -- the set where f ≠ 0 has positive measure
  have hpos : volume {x | f x ≠ 0} ≠ 0 := by
    intro h0
    apply hN2
    rw [Filter.EventuallyEq, ae_iff]
    simpa using h0
  -- some level set {n⁻¹ < f} has positive measure
  have hcover : {x | f x ≠ 0} ⊆ ⋃ n : ℕ, {x | (n : ℝ≥0∞)⁻¹ < f x} := by
    intro x hx
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
    exact mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, volume {x | (n : ℝ≥0∞)⁻¹ < f x} ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hpos (measure_mono_null hcover (measure_iUnion_null hc))
  set ρ : ℝ≥0∞ := (n : ℝ≥0∞)⁻¹ with hρ
  set S : Set ℝ := {x | ρ < f x} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hfm
  -- n ≠ 0, since {⊤ < f} is empty
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hn
    have : S = ∅ := by
      ext x; simp [hS, hρ]
    rw [this, measure_empty]
  have hρpos : 0 < ρ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  have hρtop : ρ ≠ ⊤ := by
    rw [hρ]; exact ENNReal.inv_ne_top.2 (by exact_mod_cast hn0)
  -- ρ Leb|_S ≤ G
  have hSle : ∀ B : Set ℝ, MeasurableSet B → ρ * volume (B ∩ S) ≤ G B := by
    intro B hB
    calc ρ * volume (B ∩ S) = ∫⁻ _ in B ∩ S, ρ ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in B ∩ S, f x ∂volume :=
          setLIntegral_mono hfm (fun x hx => (hx.2 : ρ < f x).le)
      _ = volume.withDensity f (B ∩ S) := (withDensity_apply _ (hB.inter hSm)).symm
      _ ≤ G (B ∩ S) := hle _
      _ ≤ G B := measure_mono inter_subset_left
  -- S ∩ (-∞, 0) is null
  have hneg0 : volume (Iio 0 ∩ S) = 0 := by
    have h1 := hSle (Iio 0) measurableSet_Iio
    rw [hneg] at h1
    have h2 : ρ * volume (Iio 0 ∩ S) = 0 := le_antisymm h1 (by simp)
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hρpos.ne'
    · exact h
  set E : Set ℝ := S ∩ Ioi 0 with hE
  have hEm : MeasurableSet E := hSm.inter measurableSet_Ioi
  have hEne : volume E ≠ 0 := by
    intro h0
    apply hn
    have hsub : S ⊆ (Iio 0 ∩ S) ∪ {0} ∪ E := by
      intro x hx
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inl (Or.inl ⟨h, hx⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨hx, h⟩
    refine measure_mono_null hsub ?_
    refine measure_union_null (measure_union_null hneg0 ?_) h0
    exact Real.volume_singleton
  refine ⟨ρ, hρpos, hρtop, E, hEm, inter_subset_right, hEne, ?_⟩
  rw [Measure.le_iff]
  intro B hB
  rw [Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
  calc ρ * volume (B ∩ E) ≤ ρ * volume (B ∩ S) :=
        mul_le_mul' le_rfl (measure_mono (inter_subset_inter_right _ inter_subset_left))
    _ ≤ G B := hSle B hB

/-- a Lebesgue density point of `E ⊆ (0,∞)` with an explicit neighbourhood:
`Leb([c-2r, c+2r] \ E) ≤ r/8` and `0 < r < c/4`. -/
theorem exists_density_ball {E : Set ℝ} (hE : MeasurableSet E) (hE0 : volume E ≠ 0)
    (hEpos : E ⊆ Ioi 0) :
    ∃ c ∈ E, ∃ r : ℝ, 0 < r ∧ r < c / 4 ∧
      volume (Icc (c - 2 * r) (c + 2 * r) \ E) ≤ ENNReal.ofReal (r / 8) := by
  have hae := Besicovitch.ae_tendsto_measure_inter_div volume E
  have hmem : ∀ᵐ x ∂volume.restrict E, x ∈ E := ae_restrict_mem hE
  have hne : volume.restrict E ≠ 0 := by
    rwa [Ne, Measure.restrict_eq_zero]
  have : (ae (volume.restrict E)).NeBot := ae_neBot.2 hne
  obtain ⟨c, hc, hcE⟩ := (hae.and hmem).exists
  have hc0 : 0 < c := hEpos hcE
  have hlt : ENNReal.ofReal (31 / 32) < 1 := ENNReal.ofReal_lt_one.2 (by norm_num)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ENNReal.ofReal (31 / 32) <
      volume (E ∩ Metric.closedBall c s) / volume (Metric.closedBall c s) :=
    hc (Ioi_mem_nhds hlt)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu0 : (0 : ℝ) < u := hu
  set s : ℝ := min (u / 2) (c / 4) with hs
  have hspos : 0 < s := lt_min (by linarith) (by linarith)
  have hsu : s ∈ Ioo (0 : ℝ) u := ⟨hspos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hratio : ENNReal.ofReal (31 / 32) <
      volume (E ∩ Metric.closedBall c s) / volume (Metric.closedBall c s) := hsub hsu
  have hsc : s ≤ c / 4 := min_le_right _ _
  refine ⟨c, hcE, s / 2, by linarith, by linarith, ?_⟩
  have hball : Metric.closedBall c s = Icc (c - 2 * (s / 2)) (c + 2 * (s / 2)) := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
  have hvol : volume (Metric.closedBall c s) = ENNReal.ofReal (2 * s) := Real.volume_closedBall c s
  rw [← hball]
  have hBne : volume (Metric.closedBall c s) ≠ 0 := by
    rw [hvol, Ne, ENNReal.ofReal_eq_zero]; linarith
  have hBtop : volume (Metric.closedBall c s) ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have h1 : ENNReal.ofReal (31 / 32) * volume (Metric.closedBall c s)
      < volume (E ∩ Metric.closedBall c s) := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hBne) (Or.inl hBtop)] at hratio
  rw [inter_comm] at h1
  have hsplit : volume (Metric.closedBall c s ∩ E) + volume (Metric.closedBall c s \ E)
      = volume (Metric.closedBall c s) := measure_inter_add_sdiff _ hE
  set X := volume (Metric.closedBall c s ∩ E) with hX
  set Y := volume (Metric.closedBall c s \ E) with hY
  have hXt : X ≠ ⊤ := ne_top_of_le_ne_top hBtop (hsplit ▸ le_self_add)
  have hYt : Y ≠ ⊤ := ne_top_of_le_ne_top hBtop (hsplit ▸ le_add_self)
  have hr1 : X.toReal + Y.toReal = 2 * s := by
    rw [← ENNReal.toReal_add hXt hYt, hsplit, hvol, ENNReal.toReal_ofReal (by linarith)]
  have hr2 : 31 / 32 * (2 * s) < X.toReal := by
    have := ENNReal.toReal_strict_mono hXt h1
    rwa [hvol, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by positivity)] at this
  rw [ENNReal.le_ofReal_iff_toReal_le hYt (by positivity)]
  linarith

/-- the set of good parameters `Ξ` (document: Lemma depP:mix:sharp-lem-four) -/
def xiSet (E : Set ℝ) (c r δ : ℝ) : Set ℝ :=
  {ξ ∈ Ioo 0 r | c + ξ ∈ E ∧ c + ξ + δ ∈ E ∧ c - ξ ∈ E ∧ c - ξ - δ ∈ E}

/-- `Leb(Ξ) ≥ r/2` (the four isometries each lose at most `r/8`) -/
theorem xi_large {E : Set ℝ} (hE : MeasurableSet E) {c r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ ≤ r) (hball : volume (Icc (c - 2 * r) (c + 2 * r) \ E) ≤ ENNReal.ofReal (r / 8)) :
    ENNReal.ofReal (r / 2) ≤ volume (xiSet E c r δ) := by
  set D := Icc (c - 2 * r) (c + 2 * r) \ E with hD
  have hDm : MeasurableSet D := measurableSet_Icc.diff hE
  set Ξ := xiSet E c r δ with hΞ
  have h1 : volume ((fun ξ => c + ξ) ⁻¹' D) = volume D := measure_preimage_add _ _ _
  have h2 : volume ((fun ξ => (c + δ) + ξ) ⁻¹' D) = volume D := measure_preimage_add _ _ _
  have h3 : volume ((fun ξ => c - ξ) ⁻¹' D) = volume D :=
    (Measure.measurePreserving_sub_left volume c).measure_preimage hDm.nullMeasurableSet
  have h4 : volume ((fun ξ => (c - δ) - ξ) ⁻¹' D) = volume D :=
    (Measure.measurePreserving_sub_left volume (c - δ)).measure_preimage hDm.nullMeasurableSet
  have hcov : Ioo 0 r ⊆ Ξ ∪ (((fun ξ => c + ξ) ⁻¹' D ∪ (fun ξ => (c + δ) + ξ) ⁻¹' D) ∪
      ((fun ξ => c - ξ) ⁻¹' D ∪ (fun ξ => (c - δ) - ξ) ⁻¹' D)) := by
    intro ξ hξ
    obtain ⟨h0, hr'⟩ := hξ
    by_cases ha : c + ξ ∈ E
    · by_cases hb : c + ξ + δ ∈ E
      · by_cases hc : c - ξ ∈ E
        · by_cases hd : c - ξ - δ ∈ E
          · exact Or.inl ⟨⟨h0, hr'⟩, ha, hb, hc, hd⟩
          · refine Or.inr (Or.inr (Or.inr ?_))
            simp only [mem_preimage, hD, Set.mem_sdiff, mem_Icc]
            refine ⟨⟨by linarith, by linarith⟩, ?_⟩
            rwa [show c - δ - ξ = c - ξ - δ by ring]
        · refine Or.inr (Or.inr (Or.inl ?_))
          simp only [mem_preimage, hD, Set.mem_sdiff, mem_Icc]
          exact ⟨⟨by linarith, by linarith⟩, hc⟩
      · refine Or.inr (Or.inl (Or.inr ?_))
        simp only [mem_preimage, hD, Set.mem_sdiff, mem_Icc]
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rwa [show c + δ + ξ = c + ξ + δ by ring]
    · refine Or.inr (Or.inl (Or.inl ?_))
      simp only [mem_preimage, hD, Set.mem_sdiff, mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ha⟩
  set q := ENNReal.ofReal (r / 8) with hq
  have hmain : ENNReal.ofReal r ≤ volume Ξ + ((q + q) + (q + q)) := by
    calc ENNReal.ofReal r = volume (Ioo (0 : ℝ) r) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (Ξ ∪ (((fun ξ => c + ξ) ⁻¹' D ∪ (fun ξ => (c + δ) + ξ) ⁻¹' D) ∪
          ((fun ξ => c - ξ) ⁻¹' D ∪ (fun ξ => (c - δ) - ξ) ⁻¹' D))) := measure_mono hcov
      _ ≤ volume Ξ + (((volume ((fun ξ => c + ξ) ⁻¹' D) + volume ((fun ξ => (c + δ) + ξ) ⁻¹' D))
          + (volume ((fun ξ => c - ξ) ⁻¹' D) + volume ((fun ξ => (c - δ) - ξ) ⁻¹' D)))) := by
          refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
          refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
          · exact measure_union_le _ _
          · exact measure_union_le _ _
      _ ≤ volume Ξ + ((q + q) + (q + q)) := by
          rw [h1, h2, h3, h4]
          gcongr
  have hsplit : ENNReal.ofReal r = ENNReal.ofReal (r / 2) + ((q + q) + (q + q)) := by
    rw [hq]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hsplit] at hmain
  have hqt : (q + q) + (q + q) ≠ ⊤ := by simp [hq]
  exact ENNReal.le_of_add_le_add_right hqt hmain

/-- push-forward of `Leb|_X` by a measure-preserving map sending `X` into `E` is `≤ Leb|_E` -/
theorem map_restrict_le {T : ℝ → ℝ} (hT : MeasurePreserving T volume volume) {X E : Set ℝ}
    (hE : MeasurableSet E) (hX : X ⊆ T ⁻¹' E) :
    Measure.map T (volume.restrict X) ≤ volume.restrict E := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply hT.measurable hs, Measure.restrict_apply (hT.measurable hs),
    Measure.restrict_apply hs]
  calc volume (T ⁻¹' s ∩ X) ≤ volume (T ⁻¹' (s ∩ E)) :=
        measure_mono (fun x hx => ⟨hx.1, hX hx.2⟩)
    _ = volume (s ∩ E) := hT.measure_preimage (hs.inter hE).nullMeasurableSet

/-- the measure `A = (ρ/4) Σ_T T_#(Leb|_Ξ)` of Lemma depP:mix:sharp-lem-four -/
noncomputable def Ameas (ρ : ℝ≥0∞) (E : Set ℝ) (c r δ : ℝ) : Measure ℝ :=
  (ρ / 4) • (Measure.map (fun ξ => c + ξ) (volume.restrict (xiSet E c r δ)) +
    Measure.map (fun ξ => (c + δ) + ξ) (volume.restrict (xiSet E c r δ)) +
    Measure.map (fun ξ => c - ξ) (volume.restrict (xiSet E c r δ)) +
    Measure.map (fun ξ => (c - δ) - ξ) (volume.restrict (xiSet E c r δ)))

/-- part (i): `A ≤ ρ Leb|_E` -/
theorem Ameas_le (ρ : ℝ≥0∞) {E : Set ℝ} (hE : MeasurableSet E) (c r δ : ℝ) :
    Ameas ρ E c r δ ≤ ρ • volume.restrict E := by
  have k1 := map_restrict_le (measurePreserving_add_left volume c) hE
    (X := xiSet E c r δ) (fun ξ hξ => hξ.2.1)
  have k2 := map_restrict_le (measurePreserving_add_left volume (c + δ)) hE
    (X := xiSet E c r δ) (fun ξ hξ => by
      show c + δ + ξ ∈ E
      rw [show c + δ + ξ = c + ξ + δ by ring]; exact hξ.2.2.1)
  have k3 := map_restrict_le (Measure.measurePreserving_sub_left volume c) hE
    (X := xiSet E c r δ) (fun ξ hξ => hξ.2.2.2.1)
  have k4 := map_restrict_le (Measure.measurePreserving_sub_left volume (c - δ)) hE
    (X := xiSet E c r δ) (fun ξ hξ => by
      show c - δ - ξ ∈ E
      rw [show c - δ - ξ = c - ξ - δ by ring]; exact hξ.2.2.2.2)
  rw [Measure.le_iff]
  intro s hs
  rw [Ameas, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.add_apply, Measure.add_apply, Measure.add_apply]
  have e1 := (Measure.le_iff.1 k1) s hs
  have e2 := (Measure.le_iff.1 k2) s hs
  have e3 := (Measure.le_iff.1 k3) s hs
  have e4 := (Measure.le_iff.1 k4) s hs
  calc ρ / 4 * (_ + _ + _ + _) ≤ ρ / 4 * (4 * volume.restrict E s) := by
        gcongr
        calc _ ≤ volume.restrict E s + volume.restrict E s + volume.restrict E s
              + volume.restrict E s := by gcongr
          _ = 4 * volume.restrict E s := by ring
    _ = ρ * volume.restrict E s := by
        rw [← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

/-- **Reduction of a density to atoms (Lemma depP:mix:sharp-lem-four, the measure-theoretic
part: choice of `ρ, c, r, δ, Ξ`, `Leb(Ξ) ≥ r/2`, and part (i) `A ≤ G`).** -/
theorem n2_reduction (G : Measure ℝ) [IsFiniteMeasure G] (hneg : G (Iio 0) = 0)
    (hN2 : ¬ (G.rnDeriv volume =ᵐ[volume] 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ρ ≠ ⊤ ∧ ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioi 0 ∧
      ∃ c r δ : ℝ, 0 < c ∧ 0 < r ∧ r < c / 4 ∧ 0 < δ ∧ δ ≤ r ∧ δ ≤ ε ∧
        ENNReal.ofReal (r / 2) ≤ volume (xiSet E c r δ) ∧
        (∀ ξ ∈ xiSet E c r δ, c - ξ - δ ∈ E ∧ c - ξ ∈ E ∧ c + ξ ∈ E ∧ c + ξ + δ ∈ E) ∧
        Ameas ρ E c r δ ≤ ρ • volume.restrict E ∧ ρ • volume.restrict E ≤ G ∧
        Ameas ρ E c r δ ≤ G := by
  obtain ⟨ρ, hρ0, hρt, E, hEm, hEpos, hE0, hEG⟩ := n2_level_set G hneg hN2
  obtain ⟨c, hcE, r, hr, hrc, hball⟩ := exists_density_ball hEm hE0 hEpos
  have hc0 : 0 < c := hEpos hcE
  set δ := min r ε with hδ
  have hδ0 : 0 < δ := lt_min hr hε
  have hAle := Ameas_le ρ hEm c r δ
  refine ⟨ρ, hρ0, hρt, E, hEm, hEpos, c, r, δ, hc0, hr, hrc, hδ0, min_le_left _ _,
    min_le_right _ _, xi_large hEm hr hδ0 (min_le_left _ _) hball,
    fun ξ hξ => ⟨hξ.2.2.2.2, hξ.2.2.2.1, hξ.2.1, hξ.2.2.1⟩, hAle, hEG, hAle.trans hEG⟩

end MixS

#print axioms MixS.n2_reduction
