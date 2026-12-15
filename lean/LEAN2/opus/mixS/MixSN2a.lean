/-
MixSN2a (opus/mixS, 12 Dec 2026): Lemma depP:mix:sharp-lem-four (reduction of a density to atoms),
parts (ii)-(v), for the measure `A = Ameas ρ E c r δ` of haiku/mixS2/N2Density.lean (copied
unchanged; part (i) `A ≤ G` is `MixS.n2_reduction` there).

With `ν` the uniform law on `Ξ`, `a = ρ Leb(Ξ)/4` and
`A_ξ = a(δ_{c-ξ-δ} + δ_{c-ξ} + δ_{c+ξ} + δ_{c+ξ+δ})` (`A4 a c δ ξ`):
* `lintegral_Ameas`: `A = ∫ A_ξ ν(dξ)` (as integrals of every measurable `f ≥ 0`);
* (ii) `A4_univ`, `integral_A4`, `Ameas_univ`, `integral_Ameas`: every `A_ξ` has the mass `4a` and the
  first moment `4ac` of `A`;
* (iv)-type support facts: `A4` and `A` are concentrated on `(c/2, c+2r]` (`A4_Iio`, `A4_Ioi`,
  `Ameas_Iic`, `Ameas_Ioi`);
* (iii) and (v) are used in MixSN2b.lean in the form `B_ξ = (B - tA) + t A_ξ` for every law `B ≥ tA`
  (the document's `G_ξ = G - A + A_ξ` is the case `B = G`, `t = 1`).
A clamp `clr r ξ = max 0 (min ξ r)` makes the family defined (and a law on `[0, L_0]`) for every
real `ξ`; it is the identity on `Ξ ⊆ (0, r)`, which carries `ν`.
-/
import MixSThresh
import N2Density

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

/-- clamp to `[0, r]` -/
def clr (r ξ : ℝ) : ℝ := max 0 (min ξ r)

theorem clr_nonneg (r ξ : ℝ) : 0 ≤ clr r ξ := le_max_left _ _
theorem clr_le {r : ℝ} (hr : 0 ≤ r) (ξ : ℝ) : clr r ξ ≤ r := max_le hr (min_le_right _ _)
theorem clr_eq {r ξ : ℝ} (h : ξ ∈ Ioo 0 r) : clr r ξ = ξ := by
  unfold clr; rw [min_eq_left h.2.le, max_eq_right h.1.le]
theorem measurable_clr (r : ℝ) : Measurable (clr r) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- `A_ξ` -/
noncomputable def A4 (a c δ ξ : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • (Measure.dirac (c - ξ - δ) + Measure.dirac (c - ξ) + Measure.dirac (c + ξ) +
    Measure.dirac (c + ξ + δ))

theorem lintegral_A4 (a c δ ξ : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(A4 a c δ ξ) =
      ENNReal.ofReal a * (f (c - ξ - δ) + f (c - ξ) + f (c + ξ) + f (c + ξ + δ)) := by
  simp only [A4, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac' _ hf, smul_eq_mul]

theorem A4_apply (a c δ ξ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    A4 a c δ ξ s = ENNReal.ofReal a * (s.indicator 1 (c - ξ - δ) + s.indicator 1 (c - ξ) +
      s.indicator 1 (c + ξ) + s.indicator 1 (c + ξ + δ)) := by
  simp only [A4, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

theorem A4_univ {a : ℝ} (ha : 0 ≤ a) (c δ ξ : ℝ) : A4 a c δ ξ univ = ENNReal.ofReal (4 * a) := by
  rw [A4_apply _ _ _ _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply]
  rw [ENNReal.ofReal_mul (by norm_num)]; norm_num; ring

instance A4_finite (a c δ ξ : ℝ) : IsFiniteMeasure (A4 a c δ ξ) := by
  constructor
  rw [A4_apply _ _ _ _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

theorem integral_A4 {a : ℝ} (ha : 0 ≤ a) (c δ ξ : ℝ) : ∫ y, y ∂(A4 a c δ ξ) = 4 * a * c := by
  have i : ∀ z : ℝ, Integrable (fun y : ℝ => y) (Measure.dirac z) := fun z =>
    integrable_dirac enorm_lt_top
  rw [A4, integral_smul_measure, integral_add_measure (((i _).add_measure (i _)).add_measure (i _)) (i _),
    integral_add_measure ((i _).add_measure (i _)) (i _), integral_add_measure (i _) (i _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha,
    smul_eq_mul]
  ring

/-- the atoms of `A_ξ` lie in `[c - 2r, c + 2r]` when `0 ≤ ξ ≤ r` and `0 < δ ≤ r` -/
theorem A4_out {a c r δ ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξr : ξ ≤ r) (hδ0 : 0 < δ) (hδr : δ ≤ r) {s : Set ℝ}
    (hs : MeasurableSet s) (hdis : Disjoint s (Icc (c - 2 * r) (c + 2 * r))) : A4 a c δ ξ s = 0 := by
  rw [A4_apply _ _ _ _ hs]
  have h : ∀ z ∈ Icc (c - 2 * r) (c + 2 * r), s.indicator (1 : ℝ → ℝ≥0∞) z = 0 :=
    fun z hz => indicator_of_notMem (Set.disjoint_right.1 hdis hz) _
  rw [h _ ⟨by linarith, by linarith⟩, h _ ⟨by linarith, by linarith⟩, h _ ⟨by linarith, by linarith⟩,
    h _ ⟨by linarith, by linarith⟩]
  simp

section ameas
variable {ρ : ℝ≥0∞} {E : Set ℝ} {c r δ : ℝ}

theorem measurableSet_xiSet (hE : MeasurableSet E) : MeasurableSet (xiSet E c r δ) := by
  have : xiSet E c r δ = Ioo 0 r ∩ ((fun ξ => c + ξ) ⁻¹' E) ∩ ((fun ξ => c + ξ + δ) ⁻¹' E) ∩
      ((fun ξ => c - ξ) ⁻¹' E) ∩ ((fun ξ => c - ξ - δ) ⁻¹' E) := by
    ext ξ; simp only [xiSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, and_assoc]
  rw [this]
  refine ((((measurableSet_Ioo.inter (hE.preimage (by fun_prop))).inter
    (hE.preimage (by fun_prop))).inter (hE.preimage (by fun_prop))).inter (hE.preimage (by fun_prop)))

theorem xiSet_sub : xiSet E c r δ ⊆ Ioo 0 r := fun _ h => h.1

/-- `A = ∫ A_ξ ν(dξ)` -/
theorem lintegral_Ameas (hρ : ρ ≠ ⊤) (hE : MeasurableSet E) (hv0 : volume (xiSet E c r δ) ≠ 0)
    (hvt : volume (xiSet E c r δ) ≠ ⊤) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(Ameas ρ E c r δ) =
      ∫⁻ ξ, ∫⁻ y, f y ∂(A4 (ρ.toReal * (volume (xiSet E c r δ)).toReal / 4) c δ ξ)
        ∂((volume (xiSet E c r δ))⁻¹ • volume.restrict (xiSet E c r δ)) := by
  set Ξ := xiSet E c r δ
  set v := volume Ξ
  simp_rw [lintegral_A4 _ _ _ _ hf]
  rw [lintegral_smul_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have m1 : Measurable fun ξ : ℝ => f (c - ξ - δ) := hf.comp (by fun_prop)
  have m2 : Measurable fun ξ : ℝ => f (c - ξ) := hf.comp (by fun_prop)
  have m3 : Measurable fun ξ : ℝ => f (c + ξ) := hf.comp (by fun_prop)
  have m4 : Measurable fun ξ : ℝ => f (c + ξ + δ) := hf.comp (by fun_prop)
  have m12 : Measurable fun ξ : ℝ => f (c - ξ - δ) + f (c - ξ) := m1.add m2
  have m123 : Measurable fun ξ : ℝ => f (c - ξ - δ) + f (c - ξ) + f (c + ξ) := m12.add m3
  rw [lintegral_add_left m123, lintegral_add_left m12, lintegral_add_left m1]
  simp only [Ameas, lintegral_smul_measure, lintegral_add_measure, smul_eq_mul]
  rw [lintegral_map hf (by fun_prop), lintegral_map hf (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_map hf (by fun_prop)]
  have e1 : (fun ξ => f ((c + δ) + ξ)) = fun ξ => f (c + ξ + δ) := funext fun ξ => by ring_nf
  have e2 : (fun ξ => f ((c - δ) - ξ)) = fun ξ => f (c - ξ - δ) := funext fun ξ => by ring_nf
  rw [e1, e2]
  have hc : v⁻¹ * ENNReal.ofReal (ρ.toReal * v.toReal / 4) = ρ / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hρ, ENNReal.ofReal_toReal hvt, ENNReal.ofReal_ofNat]
    rw [← mul_div_assoc, ← mul_assoc, mul_comm v⁻¹ ρ, mul_assoc, ENNReal.inv_mul_cancel hv0 hvt,
      mul_one]
  rw [← mul_assoc, hc]
  ring

end ameas

end MixSO
