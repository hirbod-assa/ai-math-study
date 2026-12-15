/-
eq:ups:two (opus worker), part (c): Pareto optima of two distortion agents with continuous
weighting functions at constant wealth x, under ER; the jackpot criterion; existence of a
non-jackpot Pareto optimum.
-/
import EqUpsTwoRDU
open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace EqUpsTwoOpus
open EqUpsTwo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `φ_λ(s) = λ1 w1(s) + λ2 w2(1-s)`. -/
def phiL (w1 w2 : ℝ → ℝ) (l1 l2 s : ℝ) : ℝ := l1 * w1 s + l2 * w2 (1 - s)

/-- The set of maximisers of `f` on `M`. -/
def argmaxOn (f : ℝ → ℝ) (M : Set ℝ) : Set ℝ := {s | s ∈ M ∧ ∀ s' ∈ M, f s' ≤ f s}

/-- `M_λ = argmax_{s ∈ [0,1]} φ_λ(s)`. -/
def Mlam (w1 w2 : ℝ → ℝ) (l1 l2 : ℝ) : Set ℝ := argmaxOn (phiL w1 w2 l1 l2) (Icc 0 1)

/-- `M^(1) = argmax {w2(1-s) : s ∈ M_(1,0)}`. -/
def Mone (w1 w2 : ℝ → ℝ) : Set ℝ := argmaxOn (fun s => w2 (1 - s)) (Mlam w1 w2 1 0)

/-- `M^(2) = argmax {w1(s) : s ∈ M_(0,1)}`. -/
def Mtwo (w1 w2 : ℝ → ℝ) : Set ℝ := argmaxOn w1 (Mlam w1 w2 0 1)

/-! ## Elementary facts -/

lemma argmaxOn_compact {f : ℝ → ℝ} {M : Set ℝ} (hM : IsCompact M) (hne : M.Nonempty)
    (hf : ContinuousOn f M) : IsCompact (argmaxOn f M) ∧ (argmaxOn f M).Nonempty := by
  obtain ⟨s0, hs0, hmax⟩ := hM.exists_isMaxOn hne hf
  have heq : argmaxOn f M = M ∩ f ⁻¹' Ici (f s0) := by
    ext s
    simp only [argmaxOn, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici]
    constructor
    · rintro ⟨hs, h⟩; exact ⟨hs, h s0 hs0⟩
    · rintro ⟨hs, h⟩; exact ⟨hs, fun s' hs' => (hmax hs').trans h⟩
  refine ⟨?_, ⟨s0, hs0, fun s' hs' => hmax hs'⟩⟩
  rw [heq]
  exact hM.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hM.isClosed isClosed_Ici)
    inter_subset_left

lemma w2_cont {w2 : ℝ → ℝ} (hc2 : ContinuousOn w2 (Icc 0 1)) :
    ContinuousOn (fun s => w2 (1 - s)) (Icc 0 1) :=
  hc2.comp (continuousOn_const.sub continuousOn_id) fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩

lemma phiL_cont {w1 w2 : ℝ → ℝ} (hc1 : ContinuousOn w1 (Icc 0 1))
    (hc2 : ContinuousOn w2 (Icc 0 1)) (l1 l2 : ℝ) :
    ContinuousOn (phiL w1 w2 l1 l2) (Icc 0 1) :=
  (continuousOn_const.mul hc1).add (continuousOn_const.mul (w2_cont hc2))

lemma Mlam_props {w1 w2 : ℝ → ℝ} (hc1 : ContinuousOn w1 (Icc 0 1))
    (hc2 : ContinuousOn w2 (Icc 0 1)) (l1 l2 : ℝ) :
    IsCompact (Mlam w1 w2 l1 l2) ∧ (Mlam w1 w2 l1 l2).Nonempty :=
  argmaxOn_compact isCompact_Icc ⟨0, left_mem_Icc.2 zero_le_one⟩ (phiL_cont hc1 hc2 l1 l2)

lemma Mone_nonempty {w1 w2 : ℝ → ℝ} (hc1 : ContinuousOn w1 (Icc 0 1))
    (hc2 : ContinuousOn w2 (Icc 0 1)) : (Mone w1 w2).Nonempty :=
  (argmaxOn_compact (Mlam_props hc1 hc2 1 0).1 (Mlam_props hc1 hc2 1 0).2
    ((w2_cont hc2).mono fun s hs => hs.1)).2

lemma Mtwo_nonempty {w1 w2 : ℝ → ℝ} (hc1 : ContinuousOn w1 (Icc 0 1))
    (hc2 : ContinuousOn w2 (Icc 0 1)) : (Mtwo w1 w2).Nonempty :=
  (argmaxOn_compact (Mlam_props hc1 hc2 0 1).1 (Mlam_props hc1 hc2 0 1).2
    (hc1.mono fun s hs => hs.1)).2

lemma Mlam_scale (w1 w2 : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (l1 l2 : ℝ) :
    Mlam w1 w2 (c * l1) (c * l2) = Mlam w1 w2 l1 l2 := by
  have e : ∀ s, phiL w1 w2 (c * l1) (c * l2) s = c * phiL w1 w2 l1 l2 s := fun s => by
    simp only [phiL]; ring
  ext s
  simp only [Mlam, argmaxOn, mem_setOf_eq, e]
  constructor
  · rintro ⟨hs, h⟩; exact ⟨hs, fun s' hs' => le_of_mul_le_mul_left (h s' hs') hc⟩
  · rintro ⟨hs, h⟩; exact ⟨hs, fun s' hs' => mul_le_mul_of_nonneg_left (h s' hs') hc.le⟩

lemma phiL_10 (w1 w2 : ℝ → ℝ) (s : ℝ) : phiL w1 w2 1 0 s = w1 s := by simp [phiL]

lemma phiL_01 (w1 w2 : ℝ → ℝ) (s : ℝ) : phiL w1 w2 0 1 s = w2 (1 - s) := by simp [phiL]

/-- Integral of a function bounded a.e. by `m` on `(0,x]`, with the equality case. -/
lemma int_ae_bound {g : ℝ → ℝ} {x m : ℝ} (hx : 0 < x) (hg : IntegrableOn g (Ioc 0 x))
    (hle : ∀ᵐ t ∂(volume.restrict (Ioc 0 x)), g t ≤ m) :
    ∫ t in Ioc 0 x, g t ≤ x * m ∧
      (∫ t in Ioc 0 x, g t = x * m ↔ ∀ᵐ t ∂(volume.restrict (Ioc 0 x)), g t = m) := by
  have hconst : ∫ _ in Ioc 0 x, m = x * m := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hx.le, smul_eq_mul]
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] fun t => m - g t :=
    hle.mono fun t ht => by show (0:ℝ) ≤ m - g t; linarith
  have hI : Integrable (fun t => m - g t) (volume.restrict (Ioc 0 x)) :=
    (integrable_const m).sub hg
  have hsub : ∫ t in Ioc 0 x, (m - g t) = x * m - ∫ t in Ioc 0 x, g t := by
    rw [integral_sub (integrable_const m) hg, hconst]
  have hnn : 0 ≤ ∫ t in Ioc 0 x, (m - g t) := MeasureTheory.integral_nonneg_of_ae hpos
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hz : ∫ t in Ioc 0 x, (m - g t) = 0 := by rw [hsub, h]; ring
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hpos hI).1 hz] with t ht
    simp only [Pi.zero_apply] at ht
    linarith
  · rw [← hconst]
    exact integral_congr_ae h

lemma restrict_Ico_eq (x : ℝ) :
    (volume.restrict (Ico (0:ℝ) x)) = volume.restrict (Ioc 0 x) :=
  Measure.restrict_congr_set Ico_ae_eq_Ioc

lemma exists_of_ae_Ico {p : ℝ → Prop} {x a b : ℝ}
    (h : ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), p t) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ x) : ∃ t ∈ Ioo a b, p t := by
  by_contra hcon
  push Not at hcon
  have h1 : (volume.restrict (Ico (0:ℝ) x)) {t | ¬ p t} = 0 := ae_iff.1 h
  have h3 := measure_mono_null (fun t ht => hcon t ht : Ioo a b ⊆ {t | ¬ p t}) h1
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.2 (show Ioo a b ⊆ Ico 0 x from fun t ht => ⟨ha.trans ht.1.le, ht.2.trans_le hb⟩),
    Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at h3
  linarith

section main
variable (P : Measure Ω) [IsProbabilityMeasure P]

/-- Weighted utility of an allocation, bound by `x · max φ_λ`, with the equality case. -/
lemma wval {w1 w2 : ℝ → ℝ} (hw1 : IsWeighting w1) (hw2 : IsWeighting w2) {x : ℝ} (hx : 0 < x)
    {l1 l2 : ℝ} {Y1 Y2 : Ω → ℝ} (hA : IsAlloc x Y1 Y2) {s0 : ℝ}
    (hs0 : s0 ∈ Mlam w1 w2 l1 l2) :
    l1 * rho w1 P Y1 + l2 * rho w2 P Y2 ≤ x * phiL w1 w2 l1 l2 s0 ∧
      (l1 * rho w1 P Y1 + l2 * rho w2 P Y2 = x * phiL w1 w2 l1 l2 s0 ↔
        ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mlam w1 w2 l1 l2) := by
  have hint : IntegrableOn (fun t => phiL w1 w2 l1 l2 (surv P Y1 t)) (Ioc 0 x) :=
    ((integrableOn_w P hw1 Y1 x).const_mul l1).add ((integrableOn_w2 P hw2 Y1 x).const_mul l2)
  have hval : l1 * rho w1 P Y1 + l2 * rho w2 P Y2 =
      ∫ t in Ioc 0 x, phiL w1 w2 l1 l2 (surv P Y1 t) := by
    rw [layer1 P hw1 hx hA, layer2 P hw2 hx hA, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrableOn_w P hw1 Y1 x).const_mul l1)
        ((integrableOn_w2 P hw2 Y1 x).const_mul l2)]
    rfl
  have hb := int_ae_bound hx hint (Eventually.of_forall fun t => hs0.2 _ (surv_mem P Y1 t))
  rw [hval, restrict_Ico_eq]
  refine ⟨hb.1, hb.2.trans ⟨fun h => h.mono fun t ht => ?_, fun h => h.mono fun t ht => ?_⟩⟩
  · exact ⟨surv_mem P Y1 t, fun s' hs' => (hs0.2 s' hs').trans ht.symm.le⟩
  · exact le_antisymm (hs0.2 _ (surv_mem P Y1 t)) (ht.2 s0 hs0.1)

/-- Each jackpot utility vector `x · (w1(s), w2(1-s))` is attained (ER). -/
lemma jackpot_point (hER : ER P) {w1 w2 : ℝ → ℝ} (hw1 : IsWeighting w1) (hw2 : IsWeighting w2)
    {x : ℝ} (hx : 0 < x) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ Z1 Z2 : Ω → ℝ, IsAlloc x Z1 Z2 ∧ rho w1 P Z1 = x * w1 s ∧ rho w2 P Z2 = x * w2 (1 - s) := by
  obtain ⟨U, hU, hUlaw⟩ := hER
  have := reverse_inclusion P hU hUlaw hx hw1 hw2 (w1 s, w2 (1 - s))
    (subset_convexHull ℝ _ ⟨s, hs, rfl⟩)
  obtain ⟨Z1, Z2, h1, h2, h3, h4, h5, h6⟩ := this
  simp only [Prod.mk.injEq] at h6
  exact ⟨Z1, Z2, ⟨h1, h2, h3, h4, h5⟩, h6.1.symm, h6.2.symm⟩

/-- An a.e. statement on `[0,x)` yields a point of `[0,x)` where it holds. -/
lemma exists_pt {x : ℝ} (hx : 0 < x) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), p t) : ∃ t, p t := by
  obtain ⟨t, _, ht⟩ := exists_of_ae_Ico h le_rfl hx le_rfl
  exact ⟨t, ht⟩

/-- Agent-1 integral under an a.e. bound on `w1 ∘ S`. -/
lemma agent1_bound {w1 : ℝ → ℝ} (hw1 : IsWeighting w1) {x : ℝ} (hx : 0 < x)
    {Y1 Y2 : Ω → ℝ} (hA : IsAlloc x Y1 Y2) {m : ℝ}
    (hle : ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), w1 (surv P Y1 t) ≤ m) :
    rho w1 P Y1 ≤ x * m ∧ (rho w1 P Y1 = x * m ↔
      ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), w1 (surv P Y1 t) = m) := by
  rw [layer1 P hw1 hx hA, restrict_Ico_eq]
  rw [restrict_Ico_eq] at hle
  exact int_ae_bound hx (integrableOn_w P hw1 Y1 x) hle

lemma agent2_bound {w2 : ℝ → ℝ} (hw2 : IsWeighting w2) {x : ℝ} (hx : 0 < x)
    {Y1 Y2 : Ω → ℝ} (hA : IsAlloc x Y1 Y2) {m : ℝ}
    (hle : ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), w2 (1 - surv P Y1 t) ≤ m) :
    rho w2 P Y2 ≤ x * m ∧ (rho w2 P Y2 = x * m ↔
      ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), w2 (1 - surv P Y1 t) = m) := by
  rw [layer2 P hw2 hx hA, restrict_Ico_eq]
  rw [restrict_Ico_eq] at hle
  exact int_ae_bound hx (integrableOn_w2 P hw2 Y1 x) hle

/-- Part (c)(i): characterisation of Pareto optima. -/
theorem po_iff (hER : ER P) {x : ℝ} (hx : 0 < x) {w1 w2 : ℝ → ℝ} (hw1 : IsWeighting w1)
    (hw2 : IsWeighting w2) (hc1 : ContinuousOn w1 (Icc 0 1)) (hc2 : ContinuousOn w2 (Icc 0 1))
    {Y1 Y2 : Ω → ℝ} (hA : IsAlloc x Y1 Y2) :
    IsPO (rho w1 P) (rho w2 P) x Y1 Y2 ↔
      (∃ l1 l2 : ℝ, 0 < l1 ∧ 0 < l2 ∧
          ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mlam w1 w2 l1 l2) ∨
      (∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mone w1 w2) ∨
      (∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mtwo w1 w2) := by
  constructor
  · intro hPO
    have hK : Convex ℝ (lowerSet2 (utilSet (rho w1 P) (rho w2 P) x)) := by
      have : utilSet (rho w1 P) (rho w2 P) x = equpsSet P x w1 w2 := (equpsSet_eq P x w1 w2).symm
      rw [this]
      exact lowerSet2_convex (part_a P hER hx hw1 hw2).2
    obtain ⟨l1, l2, hl1, hl2, hl12, -, hopt⟩ := po_lamopt _ _ x hK hPO
    -- S ∈ M_λ a.e.
    have hSM : ∀ {a b : ℝ}, (∀ Z1 Z2 : Ω → ℝ, IsAlloc x Z1 Z2 →
        a * rho w1 P Z1 + b * rho w2 P Z2 ≤ a * rho w1 P Y1 + b * rho w2 P Y2) →
        ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mlam w1 w2 a b := by
      intro a b hab
      obtain ⟨s0, hs0⟩ := (Mlam_props hc1 hc2 a b).2
      obtain ⟨Z1, Z2, hZ, e1, e2⟩ := jackpot_point P hER hw1 hw2 hx hs0.1
      have h1 := hab Z1 Z2 hZ
      have h2 := wval P hw1 hw2 hx hA hs0
      refine h2.2.1 (le_antisymm h2.1 ?_)
      rw [e1, e2] at h1
      simp only [phiL] at h1 ⊢
      linarith
    have hS := hSM hopt
    rcases lt_or_eq_of_le hl1 with hl1p | hl1z
    · rcases lt_or_eq_of_le hl2 with hl2p | hl2z
      · exact Or.inl ⟨l1, l2, hl1p, hl2p, hS⟩
      · -- λ = (l1, 0)
        right; left
        have e : Mlam w1 w2 l1 0 = Mlam w1 w2 1 0 := by
          have := Mlam_scale w1 w2 hl1p 1 0
          simpa using this
        rw [← hl2z, e] at hS
        obtain ⟨s1, hs1M, hs1max⟩ := Mone_nonempty hc1 hc2
        obtain ⟨Z1, Z2, hZ, e1, e2⟩ := jackpot_point P hER hw1 hw2 hx hs1M.1
        have hU1 : rho w1 P Y1 = x * w1 s1 := by
          have := (wval P hw1 hw2 hx hA hs1M).2.2 hS
          simpa [phiL] using this
        have hb2 := agent2_bound P hw2 hx hA (m := w2 (1 - s1))
          (hS.mono fun t ht => hs1max _ ht)
        have hU2 : rho w2 P Y2 = x * w2 (1 - s1) := by
          by_contra hne
          have hlt : rho w2 P Y2 < rho w2 P Z2 := by
            rw [e2]; exact lt_of_le_of_ne hb2.1 hne
          exact hPO.2 ⟨Z1, Z2, hZ, by rw [e1, hU1], hlt.le, Or.inr hlt⟩
        filter_upwards [hS, hb2.2.1 hU2] with t ht1 ht2
        exact ⟨ht1, fun s' hs' => (hs1max s' hs').trans ht2.symm.le⟩
    · -- λ = (0, l2)
      have hl2p : 0 < l2 := by
        rcases hl12 with h | h
        · exact absurd hl1z.symm h
        · exact lt_of_le_of_ne hl2 (Ne.symm h)
      right; right
      have e : Mlam w1 w2 0 l2 = Mlam w1 w2 0 1 := by
        have := Mlam_scale w1 w2 hl2p 0 1
        simpa using this
      rw [← hl1z, e] at hS
      obtain ⟨s1, hs1M, hs1max⟩ := Mtwo_nonempty hc1 hc2
      obtain ⟨Z1, Z2, hZ, e1, e2⟩ := jackpot_point P hER hw1 hw2 hx hs1M.1
      have hU2 : rho w2 P Y2 = x * w2 (1 - s1) := by
        have := (wval P hw1 hw2 hx hA hs1M).2.2 hS
        simpa [phiL] using this
      have hb1 := agent1_bound P hw1 hx hA (m := w1 s1) (hS.mono fun t ht => hs1max _ ht)
      have hU1 : rho w1 P Y1 = x * w1 s1 := by
        by_contra hne
        have hlt : rho w1 P Y1 < rho w1 P Z1 := by
          rw [e1]; exact lt_of_le_of_ne hb1.1 hne
        exact hPO.2 ⟨Z1, Z2, hZ, hlt.le, by rw [e2, hU2], Or.inl hlt⟩
      filter_upwards [hS, hb1.2.1 hU1] with t ht1 ht2
      exact ⟨ht1, fun s' hs' => (hs1max s' hs').trans ht2.symm.le⟩
  · rintro (⟨l1, l2, hl1, hl2, hS⟩ | hS | hS)
    · refine ⟨hA, ?_⟩
      rintro ⟨Z1, Z2, hZ, h1, h2, hstrict⟩
      obtain ⟨t0, ht0⟩ := exists_pt hx hS
      have hY := (wval P hw1 hw2 hx hA ht0).2.2 hS
      have hZb := (wval P hw1 hw2 hx hZ ht0).1
      rcases hstrict with h | h
      · nlinarith [mul_lt_mul_of_pos_left h hl1, mul_le_mul_of_nonneg_left h2 hl2.le]
      · nlinarith [mul_lt_mul_of_pos_left h hl2, mul_le_mul_of_nonneg_left h1 hl1.le]
    · refine ⟨hA, ?_⟩
      rintro ⟨Z1, Z2, hZ, h1, h2, hstrict⟩
      obtain ⟨t0, s0M, s0max⟩ := exists_pt hx hS
      set s0 := surv P Y1 t0
      have hSlam : ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mlam w1 w2 1 0 :=
        hS.mono fun t ht => ht.1
      have hY1 : rho w1 P Y1 = x * w1 s0 := by
        have := (wval P hw1 hw2 hx hA s0M).2.2 hSlam
        simpa [phiL] using this
      have hY2 : rho w2 P Y2 = x * w2 (1 - s0) := by
        refine (agent2_bound P hw2 hx hA (m := w2 (1 - s0))
          (hS.mono fun t ht => s0max _ ht.1)).2.2 ?_
        exact hS.mono fun t ht => le_antisymm (s0max _ ht.1) (ht.2 _ s0M)
      have hZ1 := (wval P hw1 hw2 hx hZ s0M).1
      simp only [phiL, one_mul, zero_mul, add_zero] at hZ1
      have hZ1eq : rho w1 P Z1 = x * w1 s0 := le_antisymm hZ1 (hY1 ▸ h1)
      have hZS : ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Z1 t ∈ Mlam w1 w2 1 0 :=
        (wval P hw1 hw2 hx hZ s0M).2.1 (by simp only [phiL]; rw [hZ1eq]; ring)
      have hZ2 := (agent2_bound P hw2 hx hZ (m := w2 (1 - s0))
        (hZS.mono fun t ht => s0max _ ht)).1
      rcases hstrict with h | h <;> linarith
    · refine ⟨hA, ?_⟩
      rintro ⟨Z1, Z2, hZ, h1, h2, hstrict⟩
      obtain ⟨t0, s0M, s0max⟩ := exists_pt hx hS
      set s0 := surv P Y1 t0
      have hSlam : ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ Mlam w1 w2 0 1 :=
        hS.mono fun t ht => ht.1
      have hY2 : rho w2 P Y2 = x * w2 (1 - s0) := by
        have := (wval P hw1 hw2 hx hA s0M).2.2 hSlam
        simpa [phiL] using this
      have hY1 : rho w1 P Y1 = x * w1 s0 := by
        refine (agent1_bound P hw1 hx hA (m := w1 s0)
          (hS.mono fun t ht => s0max _ ht.1)).2.2 ?_
        exact hS.mono fun t ht => le_antisymm (s0max _ ht.1) (ht.2 _ s0M)
      have hZ2 := (wval P hw1 hw2 hx hZ s0M).1
      simp only [phiL, one_mul, zero_mul, zero_add] at hZ2
      have hZ2eq : rho w2 P Z2 = x * w2 (1 - s0) := le_antisymm hZ2 (hY2 ▸ h2)
      have hZS : ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Z1 t ∈ Mlam w1 w2 0 1 :=
        (wval P hw1 hw2 hx hZ s0M).2.1 (by simp only [phiL]; rw [hZ2eq]; ring)
      have hZ1 := (agent1_bound P hw1 hx hZ (m := w1 s0)
        (hZS.mono fun t ht => s0max _ ht)).1
      rcases hstrict with h | h <;> linarith

/-- Part (c)(ii): an allocation is a jackpot iff `S_Y` is constant on `[0,x)`. -/
theorem jackpot_iff {x : ℝ} (hx : 0 < x) {Y1 Y2 : Ω → ℝ} (hA : IsAlloc x Y1 Y2) :
    IsJackpot P x Y1 Y2 ↔ ∀ t ∈ Ico (0:ℝ) x, surv P Y1 t = surv P Y1 0 := by
  obtain ⟨hY1, hY2, h0, h0', hsum⟩ := hA
  have hY1x : ∀ ω, Y1 ω ≤ x := fun ω => by linarith [hsum ω, h0' ω]
  constructor
  · rintro ⟨A, hAm, h1, -⟩
    have key : ∀ t ∈ Ico (0:ℝ) x, surv P Y1 t = P.real A := by
      intro t ht
      have hset : ({ω | t < Y1 ω} : Set Ω) =ᵐ[P] A := by
        filter_upwards [h1] with ω hω
        change (t < Y1 ω) = (ω ∈ A)
        rw [hω]
        by_cases hωA : ω ∈ A
        · simp only [indicator_of_mem hωA, hωA, eq_iff_iff, iff_true]; exact ht.2
        · simp only [indicator_of_notMem hωA, hωA, eq_iff_iff, iff_false, not_lt]; exact ht.1
      simp only [surv, measureReal_def, measure_congr hset]
    intro t ht
    rw [key t ht, key 0 ⟨le_rfl, hx⟩]
  · intro hc
    set N : Set Ω := {ω | 0 < Y1 ω ∧ Y1 ω < x} with hN
    have hmeas : ∀ s : ℝ, MeasurableSet {ω | s < Y1 ω} := fun s =>
      measurableSet_lt measurable_const hY1
    have hD : ∀ n : ℕ, P ({ω | 0 < Y1 ω} \ {ω | x - x / ((n:ℝ) + 2) < Y1 ω}) = 0 := by
      intro n
      have hpos : 0 < x / ((n:ℝ) + 2) := by positivity
      have hle : x / ((n:ℝ) + 2) ≤ x := div_le_self hx.le (by linarith [n.cast_nonneg (α := ℝ)])
      have htn : x - x / ((n:ℝ) + 2) ∈ Ico (0:ℝ) x := ⟨by linarith, by linarith⟩
      have hsub : {ω | x - x / ((n:ℝ) + 2) < Y1 ω} ⊆ {ω | 0 < Y1 ω} := fun ω hω =>
        lt_of_le_of_lt htn.1 hω
      rw [measure_sdiff hsub (hmeas _).nullMeasurableSet (measure_ne_top P _)]
      have he := hc _ htn
      simp only [surv, measureReal_def] at he
      rw [(ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).1 he,
        tsub_self]
    have hN0 : P N = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hD)
      obtain ⟨h1, h2⟩ := hω
      have hd : 0 < x - Y1 ω := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (x / (x - Y1 ω))
      refine mem_iUnion.2 ⟨n, h1, ?_⟩
      simp only [mem_setOf_eq, not_lt]
      have hn2 : x / (x - Y1 ω) < (n:ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hd] at hn2
      have : x / ((n:ℝ) + 2) < x - Y1 ω := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    refine ⟨{ω | Y1 ω = x}, measurableSet_eq_fun hY1 measurable_const, ?_, ?_⟩
    · filter_upwards [hae] with ω hω
      have : Y1 ω = 0 ∨ Y1 ω = x := by
        by_contra h
        push Not at h
        exact hω ⟨lt_of_le_of_ne (h0 ω) (Ne.symm h.1), lt_of_le_of_ne (hY1x ω) h.2⟩
      rcases this with h | h
      · have hn : ω ∉ {ω | Y1 ω = x} := by simp only [mem_setOf_eq]; linarith
        rw [indicator_of_notMem hn, h]
      · have hm : ω ∈ {ω | Y1 ω = x} := h
        rw [indicator_of_mem hm, h]
    · filter_upwards [hae] with ω hω
      have : Y1 ω = 0 ∨ Y1 ω = x := by
        by_contra h
        push Not at h
        exact hω ⟨lt_of_le_of_ne (h0 ω) (Ne.symm h.1), lt_of_le_of_ne (hY1x ω) h.2⟩
      rcases this with h | h
      · have hm : ω ∈ ({ω | Y1 ω = x} : Set Ω)ᶜ := by
          simp only [mem_compl_iff, mem_setOf_eq]; linarith
        rw [indicator_of_mem hm]; linarith [hsum ω]
      · have hn : ω ∉ ({ω | Y1 ω = x} : Set Ω)ᶜ := by simp only [mem_compl_iff, not_not]; exact h
        rw [indicator_of_notMem hn]; linarith [hsum ω]

/-- An a.e. value in a set with at most one point makes the survival function constant. -/
lemma const_of_ae_sub {x : ℝ} (hx : 0 < x) {Y : Ω → ℝ} {M : Set ℝ}
    (hM : ∀ s ∈ M, ∀ s' ∈ M, s = s')
    (h : ∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y t ∈ M) :
    ∀ t ∈ Ico (0:ℝ) x, surv P Y t = surv P Y 0 := by
  obtain ⟨t0, _, ht0⟩ := exists_of_ae_Ico h le_rfl hx le_rfl
  have hall : ∀ t ∈ Ico (0:ℝ) x, surv P Y t = surv P Y t0 := by
    intro t ht
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨ε, hε, hεs⟩ := surv_right_cont P Y t _ hlt
      obtain ⟨t', ht', hM'⟩ := exists_of_ae_Ico h ht.1
        (lt_min (by linarith) ht.2 : t < min (t + ε) x) (min_le_right _ _)
      have e := hM _ hM' _ ht0
      have := surv_anti P Y (le_trans ht'.2.le (min_le_left _ _))
      linarith
    · obtain ⟨t', ht', hM'⟩ := exists_of_ae_Ico h ht.1 ht.2 le_rfl
      rw [← hM _ hM' _ ht0]
      exact surv_anti P Y ht'.1.le
  intro t ht
  rw [hall t ht, hall 0 ⟨le_rfl, hx⟩]

/-- A two-layer allocation with survival function `s'` on `[0,x/2)` and `s` on `[x/2,x)`. -/
lemma two_step (hER : ER P) {x : ℝ} (hx : 0 < x) {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hs' : s' ∈ Icc (0:ℝ) 1) (hlt : s < s') :
    ∃ Y1 Y2 : Ω → ℝ, IsAlloc x Y1 Y2 ∧ (∀ t ∈ Ico (0:ℝ) x, surv P Y1 t = s' ∨ surv P Y1 t = s) ∧
      surv P Y1 0 = s' ∧ surv P Y1 (x / 2) = s := by
  obtain ⟨U, hU, hUlaw⟩ := hER
  set Y1 : Ω → ℝ := fun ω => (if U ω < s' then x / 2 else 0) + (if U ω < s then x / 2 else 0)
    with hY1
  have hm : Measurable Y1 :=
    (Measurable.ite (measurableSet_lt hU measurable_const) measurable_const measurable_const).add
      (Measurable.ite (measurableSet_lt hU measurable_const) measurable_const measurable_const)
  have hY0 : ∀ ω, 0 ≤ Y1 ω := fun ω => by
    simp only [hY1]; split_ifs <;> linarith
  have hYx : ∀ ω, Y1 ω ≤ x := fun ω => by
    simp only [hY1]; split_ifs <;> linarith
  have low : ∀ t ∈ Ico (0:ℝ) (x / 2), surv P Y1 t = s' := by
    intro t ht
    have : {ω | t < Y1 ω} = U ⁻¹' Iio s' := by
      ext ω
      simp only [hY1, mem_setOf_eq, mem_preimage, mem_Iio]
      obtain ⟨ht1, ht2⟩ := ht
      split_ifs with h1 h2 <;> constructor <;> intro h <;> first | assumption | linarith
    rw [surv, this]
    exact prob_Iio P hU hUlaw hs'.1 hs'.2
  have high : ∀ t ∈ Ico (x / 2) x, surv P Y1 t = s := by
    intro t ht
    have : {ω | t < Y1 ω} = U ⁻¹' Iio s := by
      ext ω
      simp only [hY1, mem_setOf_eq, mem_preimage, mem_Iio]
      obtain ⟨ht1, ht2⟩ := ht
      split_ifs with h1 h2 <;> constructor <;> intro h <;> first | assumption | linarith
    rw [surv, this]
    exact prob_Iio P hU hUlaw hs.1 hs.2
  refine ⟨Y1, fun ω => x - Y1 ω, ⟨hm, measurable_const.sub hm, hY0,
    fun ω => by linarith [hYx ω], fun ω => by ring⟩, ?_, low 0 ⟨le_rfl, by linarith⟩,
    high (x / 2) ⟨le_rfl, by linarith⟩⟩
  intro t ht
  by_cases h : t < x / 2
  · exact Or.inl (low t ⟨ht.1, h⟩)
  · exact Or.inr (high t ⟨not_lt.1 h, ht.2⟩)

/-- Part (c)(iii): a non-jackpot Pareto optimum exists iff one of `M_λ` (`λ1 λ2 > 0`),
`M^(1)`, `M^(2)` has at least two points. -/
theorem nonjackpot_iff (hER : ER P) {x : ℝ} (hx : 0 < x) {w1 w2 : ℝ → ℝ}
    (hw1 : IsWeighting w1) (hw2 : IsWeighting w2) (hc1 : ContinuousOn w1 (Icc 0 1))
    (hc2 : ContinuousOn w2 (Icc 0 1)) :
    (∃ Y1 Y2 : Ω → ℝ, IsPO (rho w1 P) (rho w2 P) x Y1 Y2 ∧ ¬ IsJackpot P x Y1 Y2) ↔
      (∃ l1 l2 : ℝ, 0 < l1 ∧ 0 < l2 ∧
          ∃ s ∈ Mlam w1 w2 l1 l2, ∃ s' ∈ Mlam w1 w2 l1 l2, s ≠ s') ∨
      (∃ s ∈ Mone w1 w2, ∃ s' ∈ Mone w1 w2, s ≠ s') ∨
      (∃ s ∈ Mtwo w1 w2, ∃ s' ∈ Mtwo w1 w2, s ≠ s') := by
  constructor
  · rintro ⟨Y1, Y2, hPO, hnj⟩
    have hA := hPO.1
    have key : ∀ M : Set ℝ, (∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ M) →
        ∃ s ∈ M, ∃ s' ∈ M, s ≠ s' := by
      intro M hM
      by_contra hcon
      push Not at hcon
      exact hnj ((jackpot_iff P hx hA).2 (const_of_ae_sub P hx hcon hM))
    rcases (po_iff P hER hx hw1 hw2 hc1 hc2 hA).1 hPO with ⟨l1, l2, h1, h2, hS⟩ | hS | hS
    · exact Or.inl ⟨l1, l2, h1, h2, key _ hS⟩
    · exact Or.inr (Or.inl (key _ hS))
    · exact Or.inr (Or.inr (key _ hS))
  · intro h
    -- a set `M ⊆ [0,1]` with two points, such that `S ∈ M` everywhere on `[0,x)` gives a PO
    have build : ∀ M : Set ℝ, M ⊆ Icc 0 1 → (∃ s ∈ M, ∃ s' ∈ M, s ≠ s') →
        (∀ Y1 Y2 : Ω → ℝ, IsAlloc x Y1 Y2 →
          (∀ᵐ t ∂(volume.restrict (Ico (0:ℝ) x)), surv P Y1 t ∈ M) →
            IsPO (rho w1 P) (rho w2 P) x Y1 Y2) →
        ∃ Y1 Y2 : Ω → ℝ, IsPO (rho w1 P) (rho w2 P) x Y1 Y2 ∧ ¬ IsJackpot P x Y1 Y2 := by
      intro M hMsub ⟨s, hs, s', hs', hne⟩ hpo
      have main : ∀ a b, a ∈ M → b ∈ M → a < b →
          ∃ Y1 Y2 : Ω → ℝ, IsPO (rho w1 P) (rho w2 P) x Y1 Y2 ∧ ¬ IsJackpot P x Y1 Y2 := by
        intro a b ha hb hab
        obtain ⟨Y1, Y2, hA, hvals, h0, hhalf⟩ := two_step P hER hx (hMsub ha) (hMsub hb) hab
        refine ⟨Y1, Y2, hpo Y1 Y2 hA ?_, fun hj => ?_⟩
        · refine (ae_restrict_mem measurableSet_Ico).mono fun t ht => ?_
          rcases hvals t ht with e | e <;> rw [e]
          · exact hb
          · exact ha
        · have := (jackpot_iff P hx hA).1 hj (x / 2) ⟨by linarith, by linarith⟩
          rw [hhalf, h0] at this
          linarith
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact main s s' hs hs' hlt
      · exact main s' s hs' hs hlt
    rcases h with ⟨l1, l2, h1, h2, hM⟩ | hM | hM
    · exact build _ (fun s hs => hs.1) hM fun Y1 Y2 hA hS =>
        (po_iff P hER hx hw1 hw2 hc1 hc2 hA).2 (Or.inl ⟨l1, l2, h1, h2, hS⟩)
    · exact build _ (fun s hs => hs.1.1) hM fun Y1 Y2 hA hS =>
        (po_iff P hER hx hw1 hw2 hc1 hc2 hA).2 (Or.inr (Or.inl hS))
    · exact build _ (fun s hs => hs.1.1) hM fun Y1 Y2 hA hS =>
        (po_iff P hER hx hw1 hw2 hc1 hc2 hA).2 (Or.inr (Or.inr hS))

end main

#print axioms wval
#print axioms po_iff
#print axioms jackpot_iff
#print axioms const_of_ae_sub
#print axioms two_step
#print axioms nonjackpot_iff

end EqUpsTwoOpus
