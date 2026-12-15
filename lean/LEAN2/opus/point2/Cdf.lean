/-
dep:point:thm (opus/point2), module 10: the distribution-function isomorphism (fact (F1), mod 0).

For an atomless Borel probability measure `ρ` on `ℝ` carried by `(0,1)`:
`cdf ρ x = ρ(-∞,x)` carries `ρ` to `μ₀ = Leb|[0,1)`, and the monotone (hence measurable)
`cq ρ` satisfies `cq ρ (cdf ρ x) = x` for `ρ`-a.e. `x`.
-/
import PointSol
import CumMap
import Rotation
import Pairing
import Main

open MeasureTheory Set Filter

namespace DepPoint

/-- The distribution function `x ↦ ρ(-∞, x)`. -/
noncomputable def cdf (ρ : Measure ℝ) (x : ℝ) : ℝ := (ρ (Iio x)).toReal

/-- A monotone right inverse of the distribution function on `[0,1)`. -/
noncomputable def cq (ρ : Measure ℝ) (s : ℝ) : ℝ :=
  if s < 0 then 0 else if 1 ≤ s then 1 else sInf {x | s < cdf ρ x}

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

theorem cdf_nonneg (ρ : Measure ℝ) (x : ℝ) : 0 ≤ cdf ρ x := ENNReal.toReal_nonneg

theorem cdf_mono (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Monotone (cdf ρ) := by
  intro x y hxy
  unfold cdf
  exact ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono (Iio_subset_Iio hxy))

theorem cdf_le_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℝ) : cdf ρ x ≤ 1 := by
  unfold cdf
  have h : ρ (Iio x) ≤ 1 := prob_le_one
  have := ENNReal.toReal_mono ENNReal.one_ne_top h
  simpa using this

theorem ofReal_cdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℝ) :
    ENNReal.ofReal (cdf ρ x) = ρ (Iio x) := by
  unfold cdf
  rw [ENNReal.ofReal_toReal (measure_ne_top ρ _)]

theorem cdf_of_nonpos (hsup : ρ (Ioo 0 1)ᶜ = 0) {x : ℝ} (hx : x ≤ 0) : cdf ρ x = 0 := by
  have h0 : ρ (Iio x) = 0 := by
    apply measure_mono_null _ hsup
    intro z hz hz'
    have hz1 : z < x := hz
    have hz2 : 0 < z := hz'.1
    linarith
  unfold cdf
  rw [h0]
  simp

theorem cdf_of_one_le (hsup : ρ (Ioo 0 1)ᶜ = 0) {x : ℝ} (hx : 1 ≤ x) : cdf ρ x = 1 := by
  have h0 : ρ (Iio x)ᶜ = 0 := by
    apply measure_mono_null _ hsup
    intro z hz hz'
    have hz1 : ¬ z < x := hz
    have hz2 : z < 1 := hz'.2
    exact hz1 (lt_of_lt_of_le hz2 hx)
  have h1 : ρ (Iio x) + ρ (Iio x)ᶜ = ρ univ := measure_add_measure_compl measurableSet_Iio
  rw [h0, add_zero, measure_univ] at h1
  unfold cdf
  rw [h1]
  simp

/-- Left continuity: a bound on `cdf` to the left of `c` passes to `c`. -/
theorem cdf_le_of_left {c s : ℝ} (h : ∀ x, x < c → cdf ρ x ≤ s) : cdf ρ c ≤ s := by
  have hs0 : 0 ≤ s := (cdf_nonneg ρ (c - 1)).trans (h (c - 1) (by linarith))
  have hU : Iio c = ⋃ n : ℕ, Iio (c - 1 / ((n : ℝ) + 1)) := by
    ext x
    constructor
    · intro hx
      have hx' : x < c := hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0:ℝ) < c - x by linarith)
      exact mem_iUnion.2 ⟨n, by show x < c - 1 / ((n : ℝ) + 1); linarith⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      have hn' : x < c - 1 / ((n : ℝ) + 1) := hn
      have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      show x < c
      linarith
  have hm : Monotone fun n : ℕ => Iio (c - 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    apply Iio_subset_Iio
    have h1 : (0:ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
      linarith
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le h1 h2
    linarith
  have hle : ρ (Iio c) ≤ ENNReal.ofReal s := by
    rw [hU, hm.measure_iUnion]
    apply iSup_le
    intro n
    rw [← ofReal_cdf]
    exact ENNReal.ofReal_le_ofReal (h _ (by
      have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith))
  unfold cdf
  exact ENNReal.toReal_le_of_le_ofReal hs0 hle

/-- Right continuity (no atoms): a strict lower bound on `cdf` to the right of `c` passes to
`c`. -/
theorem le_cdf_of_right [NullSingletonClass ρ] {c s : ℝ} (h : ∀ x, c < x → s < cdf ρ x) : s ≤ cdf ρ c := by
  have hI : Iic c = ⋂ n : ℕ, Iio (c + 1 / ((n : ℝ) + 1)) := by
    ext x
    constructor
    · intro hx
      have hx' : x ≤ c := hx
      refine mem_iInter.2 fun n => ?_
      have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      show x < c + 1 / ((n : ℝ) + 1)
      linarith
    · intro hx
      show x ≤ c
      by_contra hlt
      have hlt' : c < x := not_le.1 hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0:ℝ) < x - c by linarith)
      have hxn : x < c + 1 / ((n : ℝ) + 1) := mem_iInter.1 hx n
      linarith
  have ha : Antitone fun n : ℕ => Iio (c + 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    apply Iio_subset_Iio
    have h1 : (0:ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
      linarith
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le h1 h2
    linarith
  have hge : ENNReal.ofReal s ≤ ρ (Iic c) := by
    rw [hI, ha.measure_iInter (fun n => measurableSet_Iio.nullMeasurableSet)
      ⟨0, measure_ne_top ρ _⟩]
    apply le_iInf
    intro n
    rw [← ofReal_cdf]
    exact ENNReal.ofReal_le_ofReal (h _ (by
      have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)).le
  have heq : ρ (Iic c) = ρ (Iio c) := measure_congr Iio_ae_eq_Iic.symm
  rw [heq] at hge
  unfold cdf
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ρ _)).1 hge

section Quantile

variable (hsup : ρ (Ioo 0 1)ᶜ = 0)
include hsup

theorem Uc_nonempty {s : ℝ} (hs : s < 1) : ({x | s < cdf ρ x} : Set ℝ).Nonempty :=
  ⟨1, by show s < cdf ρ 1; rw [cdf_of_one_le hsup le_rfl]; exact hs⟩

theorem Uc_zero_le {s : ℝ} (hs : 0 ≤ s) {x : ℝ} (hx : x ∈ {x | s < cdf ρ x}) : 0 ≤ x := by
  have hx' : s < cdf ρ x := hx
  by_contra hneg
  rw [cdf_of_nonpos hsup (not_le.1 hneg).le] at hx'
  linarith

theorem Uc_bddBelow {s : ℝ} (hs : 0 ≤ s) : BddBelow ({x | s < cdf ρ x} : Set ℝ) :=
  ⟨0, fun _ hx => Uc_zero_le hsup hs hx⟩

omit hsup in
theorem cq_eq {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : cq ρ s = sInf {x | s < cdf ρ x} := by
  unfold cq
  rw [if_neg (not_lt.2 hs), if_neg (not_le.2 hs')]

theorem cq_nonneg (s : ℝ) : 0 ≤ cq ρ s := by
  unfold cq
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · exact le_csInf (Uc_nonempty hsup (not_le.1 h2))
      (fun x hx => Uc_zero_le hsup (not_lt.1 h1) hx)

theorem cq_le_one (s : ℝ) : cq ρ s ≤ 1 := by
  unfold cq
  split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · exact csInf_le (Uc_bddBelow hsup (not_lt.1 h1))
      (by show s < cdf ρ 1; rw [cdf_of_one_le hsup le_rfl]; exact not_le.1 h2)

theorem cq_mono : Monotone (cq ρ) := by
  intro s s' hss'
  by_cases h1 : s < 0
  · have e0 : cq ρ s = 0 := by unfold cq; rw [if_pos h1]
    rw [e0]
    exact cq_nonneg hsup s'
  have h1' : ¬ s' < 0 := not_lt.2 ((not_lt.1 h1).trans hss')
  by_cases h2 : (1:ℝ) ≤ s
  · have h2' : (1:ℝ) ≤ s' := h2.trans hss'
    have e1 : cq ρ s = 1 := by unfold cq; rw [if_neg h1, if_pos h2]
    have e2 : cq ρ s' = 1 := by unfold cq; rw [if_neg h1', if_pos h2']
    exact le_of_eq (e1.trans e2.symm)
  by_cases h3 : (1:ℝ) ≤ s'
  · have e2 : cq ρ s' = 1 := by unfold cq; rw [if_neg h1', if_pos h3]
    rw [e2]
    exact cq_le_one hsup s
  · rw [cq_eq (not_lt.1 h1) (not_le.1 h2), cq_eq (not_lt.1 h1') (not_le.1 h3)]
    exact csInf_le_csInf (Uc_bddBelow hsup (not_lt.1 h1)) (Uc_nonempty hsup (not_le.1 h3))
      (fun x hx => lt_of_le_of_lt hss' hx)

theorem cq_measurable : Measurable (cq ρ) := (cq_mono hsup).measurable

theorem cdf_cq [NullSingletonClass ρ] {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : cdf ρ (cq ρ s) = s := by
  rw [cq_eq hs hs']
  have hne := Uc_nonempty hsup hs'
  have hbdd := Uc_bddBelow hsup hs
  apply le_antisymm
  · apply cdf_le_of_left
    intro x hx
    by_contra hlt
    have hmem : x ∈ {x | s < cdf ρ x} := not_le.1 hlt
    have := csInf_le hbdd hmem
    linarith
  · apply le_cdf_of_right
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hx
    have ha' : s < cdf ρ a := ha
    exact lt_of_lt_of_le ha' (cdf_mono ρ hax.le)

theorem cdf_preimage_Iic [NullSingletonClass ρ] {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    cdf ρ ⁻¹' Iic s = Iic (cq ρ s) := by
  ext x
  constructor
  · intro hx
    have hx' : cdf ρ x ≤ s := hx
    show x ≤ cq ρ s
    by_contra hlt
    have hlt' : cq ρ s < x := not_le.1 hlt
    rw [cq_eq hs hs'] at hlt'
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt (Uc_nonempty hsup hs') hlt'
    have ha' : s < cdf ρ a := ha
    have := cdf_mono ρ hax.le
    linarith
  · intro hx
    have hx' : x ≤ cq ρ s := hx
    show cdf ρ x ≤ s
    calc cdf ρ x ≤ cdf ρ (cq ρ s) := cdf_mono ρ hx'
      _ = s := cdf_cq hsup hs hs'

/-- The distribution function carries `ρ` to `Leb|[0,1)`. -/
theorem map_cdf [NullSingletonClass ρ] : Measure.map (cdf ρ) ρ = μ₀ := by
  have hm : Measurable (cdf ρ) := (cdf_mono ρ).measurable
  apply Measure.ext_of_Iic
  intro s
  unfold μ₀
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_le' s 0 with hs | hs
  · have e1 : cdf ρ ⁻¹' Iic s = ∅ := by
      ext x
      constructor
      · intro hx
        have hx' : cdf ρ x ≤ s := hx
        have := cdf_nonneg ρ x
        linarith
      · intro hx; exact absurd hx (notMem_empty x)
    have e2 : Iic s ∩ Ico (0:ℝ) 1 = ∅ := by
      ext x
      constructor
      · rintro ⟨hx1, hx2, _⟩
        have hx1' : x ≤ s := hx1
        linarith
      · intro hx; exact absurd hx (notMem_empty x)
    rw [e1, e2, measure_empty, measure_empty]
  rcases lt_or_le' s 1 with hs' | hs'
  · rw [cdf_preimage_Iic hsup hs hs']
    have e2 : Iic s ∩ Ico (0:ℝ) 1 = Icc 0 s := by
      ext x
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_le_of_lt h2 hs'⟩
    have heq : ρ (Iic (cq ρ s)) = ρ (Iio (cq ρ s)) := measure_congr Iio_ae_eq_Iic.symm
    rw [e2, Real.volume_Icc, sub_zero, heq, ← ofReal_cdf, cdf_cq hsup hs hs']
  · have e1 : cdf ρ ⁻¹' Iic s = univ := by
      ext x
      constructor
      · intro _; exact mem_univ x
      · intro _; exact (cdf_le_one ρ x).trans hs'
    have e2 : Iic s ∩ Ico (0:ℝ) 1 = Ico 0 1 := by
      ext x
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨h.2.le.trans hs', h⟩
    rw [e1, e2, measure_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

/-- `cq ρ` inverts `cdf ρ` almost everywhere. -/
theorem ae_cq_cdf [NullSingletonClass ρ] : ∀ᵐ x ∂ρ, cq ρ (cdf ρ x) = x := by
  have hm : Measurable (cdf ρ) := (cdf_mono ρ).measurable
  set E : Set ℝ := {1} ∪ cdf ρ '' range ((↑) : ℚ → ℝ) with hE
  have hEc : E.Countable := (countable_singleton 1).union ((countable_range _).image _)
  have hE0 : ρ (cdf ρ ⁻¹' E) = 0 := by
    rw [← Measure.map_apply hm hEc.measurableSet, map_cdf hsup]
    unfold μ₀
    rw [Measure.restrict_apply hEc.measurableSet]
    exact measure_mono_null inter_subset_left (hEc.measure_zero volume)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with x hx
  have hxE : cdf ρ x ∉ E := hx
  have hne : cdf ρ x ≠ 1 := fun h => hxE (Or.inl (by simp [h]))
  have hlt : cdf ρ x < 1 := lt_of_le_of_ne (cdf_le_one ρ x) hne
  have hs0 : 0 ≤ cdf ρ x := cdf_nonneg ρ x
  rw [cq_eq hs0 hlt]
  apply le_antisymm
  · by_contra h
    have h' : x < sInf {y | cdf ρ x < cdf ρ y} := not_le.1 h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h'
    have hqU : ¬ cdf ρ x < cdf ρ q := by
      intro hq
      have hmem : (q : ℝ) ∈ {y | cdf ρ x < cdf ρ y} := hq
      have := csInf_le (Uc_bddBelow hsup hs0) hmem
      linarith
    have h2 : cdf ρ x ≤ cdf ρ q := cdf_mono ρ hq1.le
    have h3 : cdf ρ q = cdf ρ x := le_antisymm (not_lt.1 hqU) h2
    exact hxE (Or.inr ⟨q, ⟨q, rfl⟩, h3⟩)
  · apply le_csInf (Uc_nonempty hsup hlt)
    intro y hy
    have hy' : cdf ρ x < cdf ρ y := hy
    by_contra h
    have := cdf_mono ρ (not_le.1 h).le
    linarith

end Quantile

end DepPoint
