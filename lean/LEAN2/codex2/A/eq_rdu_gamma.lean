/-
eq:rdu:gamma. The claim gives the constant-wealth existence criterion
and asserts uniqueness at large b_1 even with arbitrary pointwise prices.
This file refutes the arbitrary-price extension under reference-a.s.
endowment clearing. Use beta=gamma=1/2, b_1=3/4 and b_2=1/4, with w
linear on [0,1/2], flat up to 3/4, then the identity. Events A and {z}
have respective probabilities 1/2 and 0, as on the atomless Lebesgue
model checked in eq:rdu:sing. The price is (P+delta_z)/2. Demands equal
endowments, with both zero at z. Utility is the layer integral using
weak survival on (0,1], which agrees a.e. with strict survival. The
absolute-continuity version of the criterion is outside this check.

Added by Claude (wave 4, 11 Dec): `utility_eq_rho` shows that the weak-survival utility above equals
the document's distortion functional EqBase.rho (strict survival, integral over (0,inf)) for every
payoff <= 1, and `lebesgue_instance` instantiates the counterexample on the atomless probability
space (0,1) with Lebesgue measure (EqAtomless.Atomless proved via EqUniformLaw.atomless_of_uniform),
z = 2, A = (0,1/2), stated with EqBase.rho, and also records P(xi_1 < 1) > 0 (hypothesis of (b)).
The endowments are xi_i = Y_i: xi_i >= 0 everywhere, xi_1 + xi_2 = 1 P-a.s., but = 0 at the P-null
point z that carries half of Q. With endowments adding to 1 everywhere the counterexample disappears
(eq_rdu_sing_fix.lean proves Q << P in that model).
-/
import Mathlib
import EqBase
import EqAtomless
import EqUniformLaw
open MeasureTheory Set Filter
open scoped ENNReal
namespace EqRduGamma

noncomputable def w (p : ℝ) : ℝ := min (3/2*p) (max (3/4) p)
noncomputable def envelope (p : ℝ) : ℝ := min (3/2*p) ((1+p)/2)
def contact (f : ℝ → ℝ) (p : ℝ) : Prop := ∀ s ∈ Icc 0 p, w s = f s

private theorem w_small {p : ℝ} (hp : p ≤ 1/2) : w p = 3/2*p :=
  min_eq_left ((by linarith : 3/2*p ≤ 3/4).trans (le_max_left _ _))

private theorem env_small {p : ℝ} (hp : p ≤ 1/2) : envelope p = 3/2*p :=
  min_eq_left (by linarith)

private theorem env_large {p : ℝ} (hp : 1/2 ≤ p) : envelope p = (1+p)/2 :=
  min_eq_right (by linarith)

private theorem w_bound {p : ℝ} (hp : p ≤ 1) : w p ≤ envelope p := by
  apply le_min (min_le_left _ _)
  by_cases h : p ≤ 1/2
  · change w p ≤ _
    rw [w_small h]
    linarith
  · exact (min_le_right _ _).trans (max_le (by linarith) (by linarith))

theorem shape :
    Continuous w ∧ Monotone w ∧ w 0 = 0 ∧ w 1 = 1 ∧
    ConcaveOn ℝ (Icc 0 1) envelope ∧
    (∀ p ∈ Icc 0 1, w p ≤ envelope p) ∧
    (∀ f : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) f →
      (∀ p ∈ Icc 0 1, w p ≤ f p) → ∀ p ∈ Icc 0 1, envelope p ≤ f p) ∧
    contact envelope (1/2) ∧ (∀ p ∈ Ioo (1/2) 1, w p < envelope p) ∧
    (∀ p ∈ Icc (1/2) 1, envelope p = (1+p)/2) ∧
    (∀ b ∈ Ico 0 (1/2), ¬ ∃ k c : ℝ, ∀ p ∈ Icc b 1, envelope p = k*p+c) := by
  have hc : ConcaveOn ℝ (Icc 0 1) envelope := by
    change ConcaveOn ℝ (Icc 0 1) ((fun p : ℝ => 3/2*p) ⊓ (fun p => (1+p)/2))
    apply ConcaveOn.inf <;> refine ⟨convex_Icc _ _,fun x _ y _ a b _ _ _ => ?_⟩ <;>
      simp only [smul_eq_mul] <;> nlinarith
  refine ⟨by unfold w; fun_prop,fun a b hab => min_le_min (by linarith)
    (max_le_max le_rfl hab),by norm_num [w],by norm_num [w],hc,
    fun p hp => w_bound hp.2,?_,fun p hp => (w_small hp.2).trans (env_small hp.2).symm,
    ?_,fun p hp => env_large hp.1,?_⟩
  · intro f hf hm p hp
    by_cases h : p ≤ 1/2
    · simpa only [w_small h,env_small h] using hm p hp
    · let c := 2*p-1
      have h0 : 0 ≤ c := by dsimp [c]; linarith
      have h1 : 0 ≤ 1-c := by dsimp [c]; linarith [hp.2]
      have hconc := hf.2 (show (1/2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
        (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) h1 h0
        (show 1-c+c=1 by ring)
      have hhalf := hm (1/2) (by constructor <;> norm_num)
      have hone := hm 1 (by constructor <;> norm_num)
      norm_num [w] at hhalf hone
      simp only [smul_eq_mul,mul_one] at hconc
      rw [show (1-c)*(1/2)+c=p by dsimp [c]; ring] at hconc
      rw [env_large (by linarith)]
      nlinarith [mul_nonneg h1 (sub_nonneg.mpr hhalf),mul_nonneg h0 (sub_nonneg.mpr hone)]
  · intro p hp
    rw [env_large hp.1.le]
    exact (min_le_right _ _).trans_lt (max_lt (by linarith [hp.1]) (by linarith [hp.2]))
  · rintro b hb ⟨k,c,h⟩
    have h₁ := h 1 ⟨by linarith [hb.2],le_rfl⟩
    have h₂ := h (1/2) ⟨hb.2.le,by norm_num⟩
    have h₃ := h b ⟨le_rfl,by linarith [hb.2]⟩
    rw [env_large (by norm_num)] at h₁
    rw [env_small le_rfl] at h₂
    rw [env_small hb.2.le] at h₃
    have hk : k = 1/2 := by linarith
    have hc' : c = 1/2 := by linarith
    rw [hk,hc'] at h₃
    linarith [hb.2]

noncomputable def utility {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, w (P.real {x | t ≤ Y x})

private theorem integral_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (hb : ∀ x, 0 ≤ Z x ∧ Z x ≤ 1) :
    (∫ x, Z x ∂P) = ∫ t in Ioc (0 : ℝ) 1, P.real {x | t ≤ Z x} :=
  hZ.integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun x => (hb x).1)
    (Eventually.of_forall fun x => (hb x).2)

private theorem int_step (v₀ v₁ : ℝ) :
    (∫ t in Ioc (0 : ℝ) 1, if t ≤ 1/2 then v₀ else v₁) = (v₀+v₁)/2 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hν : ν univ = 1 := by norm_num [ν,Real.volume_Ioc]
  let : IsProbabilityMeasure ν := ⟨hν⟩
  have hleft : ν.real (Iic (1/2 : ℝ)) = 1/2 := by
    change (volume.restrict (Ioc 0 1)).real (Iic (1/2)) = _
    rw [measureReal_restrict_apply measurableSet_Iic]
    have he : Iic (1/2 : ℝ) ∩ Ioc 0 1 = Ioc 0 (1/2 : ℝ) := by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans (by norm_num)⟩⟩
    rw [he,measureReal_def,Real.volume_Ioc]
    norm_num
  have hright : ν.real (Iic (1/2 : ℝ))ᶜ = 1/2 := by
    have hh := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iic (a := (1/2 : ℝ)))
    rw [hleft] at hh
    rw [show ν.real univ = 1 by simp] at hh
    linarith
  change (∫ t, if t ≤ 1/2 then v₀ else v₁ ∂ν) = _
  rw [show (fun t : ℝ => if t ≤ 1/2 then v₀ else v₁) =
      fun t => (Iic (1/2 : ℝ)).indicator (fun _ => v₀) t +
        (Iic (1/2 : ℝ))ᶜ.indicator (fun _ => v₁) t by
    funext t
    by_cases ht : t ∈ Iic (1/2 : ℝ)
    · rw [ite_eq_left (show t ≤ (1/2 : ℝ) from ht),indicator_of_mem ht,indicator_of_notMem (notMem_compl_iff.mpr ht),add_zero]
    · rw [ite_eq_right (show ¬ t ≤ (1/2 : ℝ) from ht),indicator_of_notMem ht,indicator_of_mem ht,zero_add]]
  rw [integral_add ((integrable_const v₀).indicator measurableSet_Iic)
    ((integrable_const v₁).indicator measurableSet_Iic.compl),
    integral_indicator_const _ measurableSet_Iic,
    integral_indicator_const _ measurableSet_Iic.compl,hleft,hright]
  simp [smul_eq_mul]
  ring

private theorem hbound {B : Type*} [MeasurableSpace B] (f : B → ℝ) (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
      (μ : Measure B) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)

theorem singular_large_endowment {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (z : Ω) (hz : P {z} = 0)
    (A : Set Ω) (hA : MeasurableSet A) (hPA : P.real A = 1/2) :
    ∃ (Q : Measure Ω) (Y₁ Y₂ : Ω → ℝ),
      IsProbabilityMeasure Q ∧ ¬ Q ≪ P ∧
      (∀ᵐ x ∂P, Y₁ x + Y₂ x = 1) ∧
      (∫ x, Y₁ x ∂P) = 3/4 ∧ (∫ x, Y₂ x ∂P) = 1/4 ∧
      ∀ Y ∈ ({Y₁,Y₂} : Set (Ω → ℝ)), Measurable Y ∧
        (∀ x, 0 ≤ Y x ∧ Y x ≤ 1) ∧
        ∀ Z : Ω → ℝ, Measurable Z → (∀ x, 0 ≤ Z x ∧ Z x ≤ 1) →
          (∫ x, Z x ∂Q) ≤ (∫ x, Y x ∂Q) → utility P Z ≤ utility P Y := by
  classical
  let Q : Measure Ω := (2 : ℝ≥0∞)⁻¹ • (P + Measure.dirac z)
  let Y₁ (x : Ω) : ℝ := if x = z then 0 else if x ∈ A then 1 else 1/2
  let Y₂ (x : Ω) : ℝ := if x = z then 0 else if x ∈ A then 0 else 1/2
  have hQ : Q univ = 1 := by
    simp [Q]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_inv]
  let : IsProbabilityMeasure Q := ⟨hQ⟩
  have hza : ∀ᵐ x ∂P, x ≠ z := by simpa [ae_iff] using hz
  have hAc : P.real Aᶜ = 1/2 := by
    have hh := measureReal_add_measureReal_compl (μ := P) hA
    rw [hPA] at hh
    simp at hh
    linarith
  have hb₁ (x) : 0 ≤ Y₁ x ∧ Y₁ x ≤ 1 := by unfold Y₁; split <;> (try split) <;> norm_num
  have hb₂ (x) : 0 ≤ Y₂ x ∧ Y₂ x ≤ 1 := by unfold Y₂; split <;> (try split) <;> norm_num
  have hm₁ : Measurable Y₁ :=
    Measurable.ite (measurableSet_singleton z) measurable_const
      (Measurable.ite hA measurable_const measurable_const)
  have hm₂ : Measurable Y₂ :=
    Measurable.ite (measurableSet_singleton z) measurable_const
      (Measurable.ite hA measurable_const measurable_const)
  have htail₁ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      P.real {x | t ≤ Y₁ x} = if t ≤ 1/2 then 1 else 1/2 := by
    by_cases h : t ≤ 1/2
    · rw [ite_eq_left h,← (show P.real univ = 1 by simp)]
      apply measureReal_congr
      filter_upwards [hza] with x hx
      by_cases ha : x ∈ A <;> simp [Y₁,hx,ha,ht.2,div_eq_mul_inv] <;> linarith [ht.1]
    · rw [ite_eq_right h,← hPA]
      apply measureReal_congr
      filter_upwards [hza] with x hx
      by_cases ha : x ∈ A <;> simp [Y₁,hx,ha,ht.2,div_eq_mul_inv] <;> linarith [ht.1]
  have htail₂ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      P.real {x | t ≤ Y₂ x} = if t ≤ 1/2 then 1/2 else 0 := by
    by_cases h : t ≤ 1/2
    · rw [ite_eq_left h,← hAc]
      apply measureReal_congr
      filter_upwards [hza] with x hx
      by_cases ha : x ∈ A <;> simp [Y₂,hx,ha,not_le.mpr ht.1,div_eq_mul_inv] <;> linarith [ht.1]
    · rw [ite_eq_right h,← measureReal_empty (μ := P)]
      apply measureReal_congr
      filter_upwards [hza] with x hx
      by_cases ha : x ∈ A <;> simp [Y₂,hx,ha,not_le.mpr ht.1,div_eq_mul_inv] <;> linarith [ht.1]
  have he₁ : (∫ x, Y₁ x ∂P) = 3/4 := by
    rw [integral_of_tail P (hbound _ hm₁ hb₁ P) hb₁,
      setIntegral_congr_fun measurableSet_Ioc htail₁,int_step]
    norm_num
  have he₂ : (∫ x, Y₂ x ∂P) = 1/4 := by
    rw [integral_of_tail P (hbound _ hm₂ hb₂ P) hb₂,
      setIntegral_congr_fun measurableSet_Ioc htail₂,int_step]
    norm_num
  have hu₁ : utility P Y₁ = 7/8 := by
    unfold utility
    calc
      _ = ∫ t in Ioc (0 : ℝ) 1, if t ≤ 1/2 then (1 : ℝ) else 3/4 := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        rw [htail₁ t ht]
        split <;> norm_num [w]
      _ = _ := by rw [int_step]; norm_num
  have hu₂ : utility P Y₂ = 3/8 := by
    unfold utility
    calc
      _ = ∫ t in Ioc (0 : ℝ) 1, if t ≤ 1/2 then (3/4 : ℝ) else 0 := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        rw [htail₂ t ht]
        split <;> norm_num [w]
      _ = _ := by rw [int_step]; norm_num
  have hcost (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
      (∫ x, f x ∂Q) = (2 : ℝ)⁻¹ * ((∫ x, f x ∂P) + f z) := by
    dsimp [Q]
    rw [integral_smul_measure,integral_add_measure (hbound f hf hb P)
      (hbound f hf hb (Measure.dirac z)),integral_dirac]
    simp
  have hdom (Z : Ω → ℝ) (hZ : Measurable Z) (hb : ∀ x, 0 ≤ Z x ∧ Z x ≤ 1) :
      utility P Z ≤ envelope (∫ x, Z x ∂P) := by
    let ν : Measure ℝ := volume.restrict (Ioc 0 1)
    have hν : ν univ = 1 := by norm_num [ν,Real.volume_Ioc]
    let : IsProbabilityMeasure ν := ⟨hν⟩
    let s (t : ℝ) := P.real {x | t ≤ Z x}
    have hs (t) : 0 ≤ s t ∧ s t ≤ 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
    have hm : Measurable s := Antitone.measurable fun _ _ hab =>
      measureReal_mono (fun _ hx => hab.trans hx)
    have hsi : Integrable s ν := hbound s hm hs ν
    have hw (t) : 0 ≤ w (s t) ∧ w (s t) ≤ 1 := by
      refine ⟨le_min (by linarith [(hs t).1]) ((by norm_num : (0 : ℝ) ≤ 3/4).trans
        (le_max_left _ _)),?_⟩
      exact (w_bound (hs t).2).trans ((min_le_right _ _).trans (by linarith [(hs t).2]))
    have hwi : Integrable (w ∘ s) ν := hbound _ (shape.1.measurable.comp hm) hw ν
    have he := integral_of_tail P (hbound Z hZ hb P) hb
    change (∫ t, w (s t) ∂ν) ≤ _
    rw [envelope,le_min_iff]
    constructor
    · calc
        _ ≤ ∫ t, (3/2 : ℝ) * s t ∂ν :=
          integral_mono hwi (hsi.const_mul _) (fun t => min_le_left _ _)
        _ = _ := by rw [integral_const_mul,he]
    · calc
        _ ≤ ∫ t, (1+s t)/2 ∂ν := integral_mono hwi
          (((integrable_const (1 : ℝ)).add hsi).div_const 2)
          (fun t => (w_bound (hs t).2).trans (min_le_right _ _))
        _ = _ := by
          simp_rw [div_eq_mul_inv,integral_mul_const,
            integral_add (integrable_const _) hsi]
          rw [he]
          simp [s,ν]
  have hmono : Monotone envelope := fun a b hab => min_le_min (by linarith) (by linarith)
  refine ⟨Q,Y₁,Y₂,inferInstance,?_,?_,he₁,he₂,?_⟩
  · intro h
    have hh := h hz
    simp [Q,hz] at hh
  · filter_upwards [hza] with x hx
    by_cases h : x ∈ A <;> norm_num [Y₁,Y₂,hx,h]
  · intro Y hY
    have opt (Y : Ω → ℝ) (hm : Measurable Y) (hb : ∀ x, 0 ≤ Y x ∧ Y x ≤ 1)
        (hyz : Y z = 0) (hyu : utility P Y = envelope (∫ x, Y x ∂P)) :
        ∀ Z : Ω → ℝ, Measurable Z → (∀ x, 0 ≤ Z x ∧ Z x ≤ 1) →
          (∫ x, Z x ∂Q) ≤ (∫ x, Y x ∂Q) → utility P Z ≤ utility P Y := by
      intro Z hZ hZb h
      rw [hcost Z hZ hZb,hcost Y hm hb,hyz] at h
      rw [hyu]
      exact (hdom Z hZ hZb).trans (hmono (by linarith [(hZb z).1]))
    rcases (show Y = Y₁ ∨ Y = Y₂ by simpa using hY) with rfl | rfl
    · exact ⟨hm₁,hb₁,opt _ hm₁ hb₁ (by simp [Y₁]) (by rw [hu₁,he₁]; norm_num [envelope])⟩
    · exact ⟨hm₂,hb₂,opt _ hm₂ hb₂ (by simp [Y₂]) (by rw [hu₂,he₂]; norm_num [envelope])⟩

#print axioms shape
#print axioms singular_large_endowment

/-- the weak-survival utility used above is the document's distortion functional -/
theorem utility_eq_rho {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY1 : ∀ x, Y x ≤ 1) : utility P Y = EqBase.rho P w Y := by
  rw [EqBase.rho_eq_interval (by norm_num [w]) zero_le_one hY1,
    intervalIntegral.integral_of_le zero_le_one]
  unfold utility
  apply integral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt P (volume.restrict (Ioc (0:ℝ) 1)) Y] with t ht
  show w (P.real {x | t ≤ Y x}) = w (P.real {x | t < Y x})
  rw [measureReal_def, measureReal_def]
  exact congrArg (fun m => w m.toReal) ht

/-- the counterexample to the arbitrary-price clause of (b), on Lebesgue measure on (0,1) -/
theorem lebesgue_instance :
    let P : Measure ℝ := volume.restrict (Ioo 0 1)
    IsProbabilityMeasure P ∧ EqAtomless.Atomless P ∧
    ∃ (Q : Measure ℝ) (Y₁ Y₂ : ℝ → ℝ), IsProbabilityMeasure Q ∧ ¬ Q ≪ P ∧
      (∀ᵐ x ∂P, Y₁ x + Y₂ x = 1) ∧ (∫ x, Y₁ x ∂P) = 3/4 ∧ (∫ x, Y₂ x ∂P) = 1/4 ∧
      0 < P.real {x | Y₁ x < 1} ∧
      ∀ Y ∈ ({Y₁,Y₂} : Set (ℝ → ℝ)), Measurable Y ∧ (∀ x, 0 ≤ Y x ∧ Y x ≤ 1) ∧
        ∀ Z : ℝ → ℝ, Measurable Z → (∀ x, 0 ≤ Z x ∧ Z x ≤ 1) →
          (∫ x, Z x ∂Q) ≤ (∫ x, Y x ∂Q) → EqBase.rho P w Z ≤ EqBase.rho P w Y := by
  intro P
  haveI hP : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Ioo]⟩
  have ha : EqAtomless.Atomless P :=
    EqUniformLaw.atomless_of_uniform id measurable_id (by simp [P, Measure.map_id])
  have hz : P {2} = 0 := by simp [P]
  have hA : P.real (Ioo 0 (1/2)) = 1/2 := by
    simp only [P, measureReal_def, Measure.restrict_apply measurableSet_Ioo, Set.Ioo_inter_Ioo,
      Real.volume_Ioo]
    norm_num
  obtain ⟨Q, Y₁, Y₂, hQ, hnac, hcl, h1, h2, hopt⟩ :=
    singular_large_endowment P 2 hz (Ioo 0 (1/2)) measurableSet_Ioo hA
  refine ⟨hP, ha, Q, Y₁, Y₂, hQ, hnac, hcl, h1, h2, ?_, ?_⟩
  · obtain ⟨_, hb, _⟩ := hopt Y₁ (by simp)
    by_contra hcon
    have h0 : P {x | Y₁ x < 1} = 0 := by
      have := le_antisymm (not_lt.mp hcon) measureReal_nonneg
      rwa [measureReal_eq_zero_iff] at this
    have hae : Y₁ =ᵐ[P] fun _ => (1:ℝ) := by
      have h' : ∀ᵐ x ∂P, ¬ Y₁ x < 1 := by rw [ae_iff]; simpa using h0
      filter_upwards [h'] with x hx
      exact le_antisymm (hb x).2 (not_lt.mp hx)
    rw [integral_congr_ae hae] at h1
    simp at h1
    norm_num at h1
  · intro Y hY
    obtain ⟨hm, hb, ho⟩ := hopt Y hY
    refine ⟨hm, hb, fun Z hZ hZb hc => ?_⟩
    rw [← utility_eq_rho P Z (fun x => (hZb x).2), ← utility_eq_rho P Y (fun x => (hb x).2)]
    exact ho Z hZ hZb hc

#print axioms utility_eq_rho
#print axioms lebesgue_instance
end EqRduGamma
