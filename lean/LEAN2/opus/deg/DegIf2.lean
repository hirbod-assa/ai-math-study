import DegIf

/-!
# rm:prud:deg, "if" (continued): lattice and bounded variables

* `lattice_case_n` : lattice variables with `Π_X ≤ Π_Y` (stop-loss of order `n-1`): truncation at the
  top atom of `Y` and the polynomial shift of the origin (rm.tex Lemma rmP:prud:shift), then
  `core_refined_n`.
* `bdd_case_n` : bounded variables with `Π_X ≤ Π_Y` (`⌊kX⌋/k ≤ X`, `Y ≤ ⌈kY⌉/k`).
* `condG_cons_n` : `CondG` gives `≤_n`-consistency.
-/

open MeasureTheory Set Filter Finset RmPrudP2 RmPrudQ RmMain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lattice_case_n {n : ℕ} (hn : 3 ≤ n) {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P)
    (hl : LawInv P ρ) (hm : MonoRM ρ) (hc : CashRM ρ) (hG : CondG P n ρ) {X Y : Ω → ℝ}
    {a w0 : ℝ} {Kb : ℕ}
    (hw0 : 0 < w0) (hXm : Measurable X) (hYm : Measurable Y)
    (hXv : ∀ ω, ∃ i ≤ Kb, X ω = gz a w0 i) (hYv : ∀ ω, ∃ i ≤ Kb, Y ω = gz a w0 i)
    (hPi : ∀ t : ℝ, ∫ ω, (max (X ω - t) 0) ^ (n - 1) ∂P ≤ ∫ ω, (max (Y ω - t) 0) ^ (n - 1) ∂P) :
    ρ X ≤ ρ Y := by
  classical
  set f : ℕ → ℝ := fun i => P.real (X ⁻¹' {gz a w0 i})
  set g : ℕ → ℝ := fun i => P.real (Y ⁻¹' {gz a w0 i})
  have hXf : Realizes P a w0 Kb X f := ⟨hXm, hXv, fun _ _ => rfl⟩
  have hYg : Realizes P a w0 Kb Y g := ⟨hYm, hYv, fun _ _ => rfl⟩
  have hgs := real_sum hw0 hYg
  have hf0 : ∀ i, 0 ≤ f i := fun i => measureReal_nonneg
  have hg0 : ∀ i, 0 ≤ g i := fun i => measureReal_nonneg
  -- the top atom of Y
  set S := (range (Kb+1)).filter (fun i => 0 < g i)
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ∑ i ∈ range (Kb+1), g i = 0 := sum_eq_zero fun i hi => by
      have : i ∉ S := by rw [hne]; simp
      simp only [S, mem_filter, not_and, not_lt] at this
      exact le_antisymm (this hi) (hg0 i)
    linarith
  set Kp := S.max' hSne
  have hKpS : Kp ∈ S := max'_mem S hSne
  have hKpb : Kp ≤ Kb := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hKpS).1)
  have hθ : 0 < g Kp := (mem_filter.mp hKpS).2
  have hgz : ∀ i ≤ Kb, Kp < i → g i = 0 := by
    intro i hi hKi
    by_contra hne
    have : i ∈ S := mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hi), lt_of_le_of_ne (hg0 i) (Ne.symm hne)⟩
    have := le_max' S i this
    omega
  -- no X-mass above the top atom of Y
  set t := gz a w0 Kp
  have hfz : ∀ i ≤ Kb, Kp < i → f i = 0 := by
    intro i hi hKi
    have h1 := real_int hw0 hXf (fun x => (max (x - t) 0) ^ (n - 1))
    have h2 := real_int hw0 hYg (fun x => (max (x - t) 0) ^ (n - 1))
    have h3 := hPi t
    rw [h1, h2] at h3
    have hn1 : n - 1 ≠ 0 := by omega
    have hY0 : ∑ j ∈ range (Kb+1), g j * (max (gz a w0 j - t) 0) ^ (n - 1) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      by_cases hjk : j ≤ Kp
      · have : gz a w0 j - t ≤ 0 := by have := gz_le (a := a) hw0 hjk; simp only [t]; linarith
        rw [max_eq_right this, zero_pow hn1]; ring
      · rw [hgz j (Nat.lt_succ_iff.mp (mem_range.mp hj)) (by omega), zero_mul]
    rw [hY0] at h3
    have hpos : 0 < (max (gz a w0 i - t) 0) ^ (n - 1) := by
      have := gz_lt (a := a) hw0 hKi
      rw [max_eq_left (by simp only [t]; linarith)]
      have : 0 < gz a w0 i - t := by simp only [t]; linarith
      positivity
    have hsingle := single_le_sum (s := range (Kb+1))
      (f := fun j => f j * (max (gz a w0 j - t) 0) ^ (n - 1))
      (fun j _ => mul_nonneg (hf0 j) (pow_nonneg (le_max_right _ _) _))
      (mem_range.2 (Nat.lt_succ_of_le hi))
    have : f i * (max (gz a w0 i - t) 0) ^ (n - 1) ≤ 0 := by linarith
    have := hf0 i
    nlinarith
  -- truncation at the top atom
  have hnullX : ∀ᵐ ω ∂P, X ω ≤ t := by
    have hn' : P (⋃ i ∈ (range (Kb+1)).filter (fun i => Kp < i), X ⁻¹' {gz a w0 i}) = 0 := by
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1
        (hfz i (Nat.lt_succ_iff.mp (mem_range.mp hi1)) hi2)
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hn'
    simp only [Set.mem_setOf_eq, not_le] at hω
    obtain ⟨i, hi, he⟩ := hXv ω
    simp only [Set.mem_iUnion, mem_filter, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    refine ⟨i, ⟨mem_range.2 (Nat.lt_succ_of_le hi), ?_⟩, he⟩
    by_contra hle'
    push Not at hle'
    have := gz_le (a := a) hw0 hle'
    simp only [t] at hω; rw [he] at hω; linarith
  have hnullY : ∀ᵐ ω ∂P, Y ω ≤ t := by
    have hn' : P (⋃ i ∈ (range (Kb+1)).filter (fun i => Kp < i), Y ⁻¹' {gz a w0 i}) = 0 := by
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1
        (hgz i (Nat.lt_succ_iff.mp (mem_range.mp hi1)) hi2)
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hn'
    simp only [Set.mem_setOf_eq, not_le] at hω
    obtain ⟨i, hi, he⟩ := hYv ω
    simp only [Set.mem_iUnion, mem_filter, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    refine ⟨i, ⟨mem_range.2 (Nat.lt_succ_of_le hi), ?_⟩, he⟩
    by_contra hle'
    push Not at hle'
    have := gz_le (a := a) hw0 hle'
    simp only [t] at hω; rw [he] at hω; linarith
  set X2 : Ω → ℝ := fun ω => min (X ω) t
  set Y2 : Ω → ℝ := fun ω => min (Y ω) t
  have hX2e : X2 =ᵐ[P] X := by filter_upwards [hnullX] with ω h; simp only [X2]; exact min_eq_left h
  have hY2e : Y2 =ᵐ[P] Y := by filter_upwards [hnullY] with ω h; simp only [Y2]; exact min_eq_left h
  have hX2v : ∀ ω, ∃ i ≤ Kp, X2 ω = gz a w0 i := fun ω => by
    obtain ⟨i, hi, he⟩ := hXv ω
    by_cases h : i ≤ Kp
    · exact ⟨i, h, by simp only [X2]; rw [he, min_eq_left (gz_le hw0 h)]⟩
    · exact ⟨Kp, le_rfl, by
        simp only [X2]; rw [he, min_eq_right (gz_le hw0 (by omega))]⟩
  have hY2v : ∀ ω, ∃ i ≤ Kp, Y2 ω = gz a w0 i := fun ω => by
    obtain ⟨i, hi, he⟩ := hYv ω
    by_cases h : i ≤ Kp
    · exact ⟨i, h, by simp only [Y2]; rw [he, min_eq_left (gz_le hw0 h)]⟩
    · exact ⟨Kp, le_rfl, by
        simp only [Y2]; rw [he, min_eq_right (gz_le hw0 (by omega))]⟩
  have hX2m : Measurable X2 := hXm.min measurable_const
  have hY2m : Measurable Y2 := hYm.min measurable_const
  have hX2r : Realizes P a w0 Kp X2 (fun i => P.real (X2 ⁻¹' {gz a w0 i})) :=
    ⟨hX2m, hX2v, fun _ _ => rfl⟩
  have hY2r : Realizes P a w0 Kp Y2 (fun i => P.real (Y2 ⁻¹' {gz a w0 i})) :=
    ⟨hY2m, hY2v, fun _ _ => rfl⟩
  have hXr : Realizes P a w0 Kb X f := hXf
  have hρX : ρ X2 = ρ X := hl _ _ (real_bdd hX2r) (real_bdd hXr) (map_eq_of_ae hX2e)
  have hρY : ρ Y2 = ρ Y := hl _ _ (real_bdd hY2r) (real_bdd hYg) (map_eq_of_ae hY2e)
  have hPi2 : ∀ s : ℝ, ∫ ω, (max (X2 ω - s) 0) ^ (n - 1) ∂P ≤ ∫ ω, (max (Y2 ω - s) 0) ^ (n - 1) ∂P := by
    intro s
    have e1 : ∫ ω, (max (X2 ω - s) 0) ^ (n - 1) ∂P = ∫ ω, (max (X ω - s) 0) ^ (n - 1) ∂P :=
      integral_congr_ae (by filter_upwards [hX2e] with ω h; rw [h])
    have e2 : ∫ ω, (max (Y2 ω - s) 0) ^ (n - 1) ∂P = ∫ ω, (max (Y ω - s) 0) ^ (n - 1) ∂P :=
      integral_congr_ae (by filter_upwards [hY2e] with ω h; rw [h])
    rw [e1, e2]; exact hPi s
  -- an atom of X2
  have hs2 := real_sum hw0 hX2r
  obtain ⟨i0, hi0, hp0⟩ : ∃ i0 ≤ Kp, 0 < P.real (X2 ⁻¹' {gz a w0 i0}) := by
    by_contra hne
    push Not at hne
    have : ∑ i ∈ range (Kp+1), P.real (X2 ⁻¹' {gz a w0 i}) = 0 := sum_eq_zero fun i hi =>
      le_antisymm (hne i (Nat.lt_succ_iff.mp (mem_range.mp hi))) measureReal_nonneg
    linarith
  have hθ2 : 0 < P.real (Y2 ⁻¹' {gz a w0 Kp}) := by
    refine lt_of_lt_of_le hθ (measureReal_mono (fun ω hω => ?_))
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
    simp only [Y2, t]; rw [hω, min_self]
  rw [← hρX, ← hρY]
  -- the polynomial shift of the origin
  set f2 : ℕ → ℝ := fun i => P.real (X2 ⁻¹' {gz a w0 i})
  set g2 : ℕ → ℝ := fun i => P.real (Y2 ⁻¹' {gz a w0 i})
  have hQ : ∀ s : ℝ, 0 ≤ s →
      0 ≤ ∑ i ∈ range (Kp+1), (g2 i - f2 i) * (((i : ℕ) : ℝ) * w0 + s) ^ (n - 1) := by
    intro s hs
    have h1 := real_int hw0 hX2r (fun x => (max (x - (a - s)) 0) ^ (n - 1))
    have h2 := real_int hw0 hY2r (fun x => (max (x - (a - s)) 0) ^ (n - 1))
    have h3 := hPi2 (a - s)
    rw [h1, h2] at h3
    have e : ∀ i : ℕ, max (gz a w0 i - (a - s)) 0 = (i : ℝ) * w0 + s := fun i => by
      rw [max_eq_left]; · simp only [gz]; ring
      simp only [gz]; have : (0:ℝ) ≤ (i:ℝ) * w0 := by positivity
      linarith
    simp only [e] at h3
    have : ∑ i ∈ range (Kp+1), (g2 i - f2 i) * (((i : ℕ) : ℝ) * w0 + s) ^ (n - 1) =
        ∑ i ∈ range (Kp+1), g2 i * (((i : ℕ) : ℝ) * w0 + s) ^ (n - 1) -
          ∑ i ∈ range (Kp+1), f2 i * (((i : ℕ) : ℝ) * w0 + s) ^ (n - 1) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this]; linarith
  obtain ⟨r0, hr0⟩ := shift_moments (K := Kp) (n := n) (by omega) (fun i => g2 i - f2 i)
    (fun i => (i : ℝ) * w0) (by
      intro s hs; have := hQ s hs; simpa using this)
  set R : ℕ := ⌈r0 / w0⌉₊ with hR
  have hRw : r0 ≤ (R : ℝ) * w0 := by
    have : r0 / w0 ≤ R := Nat.le_ceil _
    rwa [div_le_iff₀ hw0] at this
  have hmoms : ∀ j : ℕ, j ≤ n - 1 →
      0 ≤ ∑ i ∈ range (Kp+1), (g2 i - f2 i) * (((i : ℕ) : ℝ) * w0 + (R : ℝ) * w0) ^ j := by
    intro j hj; exact hr0 ((R : ℝ) * w0) hRw j hj
  set a' : ℝ := a - R * w0 with ha'
  have hgz' : ∀ i : ℕ, gz a w0 i = gz a' w0 (i + R) := fun i => by
    simp only [gz, ha']; push_cast; ring
  have hX2v' : ∀ ω, ∃ i ≤ Kp + R, X2 ω = gz a' w0 i := fun ω => by
    obtain ⟨i, hi, he⟩ := hX2v ω
    exact ⟨i + R, by omega, by rw [he, hgz']⟩
  have hY2v' : ∀ ω, ∃ i ≤ Kp + R, Y2 ω = gz a' w0 i := fun ω => by
    obtain ⟨i, hi, he⟩ := hY2v ω
    exact ⟨i + R, by omega, by rw [he, hgz']⟩
  have hmom' : ∀ e : ℕ, 1 ≤ e → e ≤ n - 1 →
      ∫ ω, ((X2 ω - a') / w0) ^ e ∂P ≤ ∫ ω, ((Y2 ω - a') / w0) ^ e ∂P := by
    intro e he1 he2
    have h1 := real_int hw0 hX2r (fun x => ((x - a') / w0) ^ e)
    have h2 := real_int hw0 hY2r (fun x => ((x - a') / w0) ^ e)
    rw [h1, h2]
    have hid : ∀ i : ℕ, ((gz a w0 i - a') / w0) = ((i + R : ℕ) : ℝ) := fun i => by
      simp only [gz, ha']; push_cast; field_simp; ring
    simp only [hid]
    have hm1 := hmoms e he2
    have hpw : ∀ i : ℕ, (((i : ℕ) : ℝ) * w0 + (R : ℝ) * w0) ^ e = w0 ^ e * ((i + R : ℕ) : ℝ) ^ e :=
      fun i => by rw [← mul_pow]; congr 1; push_cast; ring
    simp only [hpw] at hm1
    have hw0e : 0 < w0 ^ e := pow_pos hw0 e
    have : 0 ≤ ∑ i ∈ range (Kp+1), (g2 i - f2 i) * ((i + R : ℕ) : ℝ) ^ e := by
      have e2 : ∑ i ∈ range (Kp+1), (g2 i - f2 i) * (w0 ^ e * ((i + R : ℕ) : ℝ) ^ e) =
          w0 ^ e * ∑ i ∈ range (Kp+1), (g2 i - f2 i) * ((i + R : ℕ) : ℝ) ^ e := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [e2] at hm1
      exact nonneg_of_mul_nonneg_right hm1 hw0e
    have e3 : ∑ i ∈ range (Kp+1), g2 i * ((i + R : ℕ) : ℝ) ^ e -
        ∑ i ∈ range (Kp+1), f2 i * ((i + R : ℕ) : ℝ) ^ e =
        ∑ i ∈ range (Kp+1), (g2 i - f2 i) * ((i + R : ℕ) : ℝ) ^ e := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    linarith
  have hp0' : 0 < P.real (X2 ⁻¹' {gz a' w0 (i0 + R)}) := by rw [← hgz']; exact hp0
  have hθ' : 0 < P.real (Y2 ⁻¹' {gz a' w0 (Kp + R)}) := by rw [← hgz']; exact hθ2
  exact core_refined_n hn ha hl hm hc hG hw0 hX2m hY2m hX2v' hY2v' hmom' hPi2
    (by omega) hp0' hθ'

end RmDeg
end

#print axioms RmDeg.lattice_case_n
