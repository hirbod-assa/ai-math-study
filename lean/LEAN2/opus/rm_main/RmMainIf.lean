import RmMainReg

/-!
# rm:prud:main, (b) ⇒ (a): (H) implies `≤_3`-consistency (convexity of `ρ` not used)

* `core_refined`: lattice variables `X, Y` (values `gz a w0 i`, `i ≤ Kp`, `Y` charges the top
  `gz a w0 Kp`, `X` charges `gz a w0 i0`) with `X ⪯ Y`: refine the grid to spacing `w0/r²`, take
  `δ = w0/r` (`regularise` + `path_bound`): `ρ X ≤ ρ Y + C/r` for every `r ≥ 1`.
* `lattice_case`: lattice variables with `X ⪯ Y`; truncation at the top atom of `Y`
  (a.s. no change, by the stop-loss inequality at that atom).
* `bdd_case`: bounded `X ⪯ Y`; `⌊nX⌋/n ≤ X`, `Y ≤ ⌈nY⌉/n` (rm.tex, last paragraph of
  Proposition rmP:prud:three:prop).
* `H_to_cons`: law invariance + monotone + cash additive + (H) on an atomless space ⇒ `≤_3`-consistent.
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmMain

theorem le_of_forall_nat_div {x y C : ℝ} (hC : 0 ≤ C) (h : ∀ r : ℕ, 1 ≤ r → x ≤ y + C / r) :
    x ≤ y := by
  refine le_of_forall_pos_lt_add fun e he => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (C / e)
  have hr0 : (0:ℝ) < r := lt_of_le_of_lt (div_nonneg hC he.le) hr
  have hr1 : 1 ≤ r := by
    have : 0 < r := by exact_mod_cast hr0
    omega
  have h1 := h r hr1
  have : C / r < e := by rw [div_lt_iff₀ hr0]; rw [div_lt_iff₀ he] at hr; linarith
  linarith

theorem le3_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Ω → ℝ}
    (h1 : Le3 P X Y) (h2 : Le3 P Y Z) : Le3 P X Z :=
  ⟨h1.1.trans h2.1, fun t => (h1.2 t).trans (h2.2 t)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem gz_refine (a w0 : ℝ) (N : ℕ) (hN : 0 < N) (i : ℕ) :
    gz a w0 i = gz a (w0 / N) (i * N) := by
  simp only [gz]; push_cast
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem core_refined {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) (hH : CondH P ρ) {X Y : Ω → ℝ} {a w0 : ℝ} {Kp i0 : ℕ}
    (hw0 : 0 < w0) (hXm : Measurable X) (hYm : Measurable Y)
    (hXv : ∀ ω, ∃ i ≤ Kp, X ω = gz a w0 i) (hYv : ∀ ω, ∃ i ≤ Kp, Y ω = gz a w0 i)
    (hle : Le3 P X Y) (hi0 : i0 ≤ Kp) (hp0 : 0 < P.real (X ⁻¹' {gz a w0 i0}))
    (hθ : 0 < P.real (Y ⁻¹' {gz a w0 Kp})) : ρ X ≤ ρ Y := by
  set p0 := P.real (X ⁻¹' {gz a w0 i0})
  set θ := P.real (Y ⁻¹' {gz a w0 Kp})
  set m := min p0 θ
  have hm0 : 0 < m := lt_min hp0 hθ
  refine le_of_forall_nat_div (C := w0 + w0 * (Kp + 1) / m) (by positivity) fun r hr => ?_
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  set N := r * r
  have hN : 0 < N := Nat.mul_pos hr hr
  set w := w0 / (N:ℝ)
  have hw : 0 < w := div_pos hw0 (by exact_mod_cast hN)
  have hXv' : ∀ ω, ∃ i ≤ Kp * N, X ω = gz a w i := fun ω => by
    obtain ⟨i, hi, h⟩ := hXv ω
    exact ⟨i * N, Nat.mul_le_mul_right N hi, by rw [h, gz_refine a w0 N hN]⟩
  have hYv' : ∀ ω, ∃ i ≤ Kp * N, Y ω = gz a w i := fun ω => by
    obtain ⟨i, hi, h⟩ := hYv ω
    exact ⟨i * N, Nat.mul_le_mul_right N hi, by rw [h, gz_refine a w0 N hN]⟩
  have hp0' : 0 < P.real (X ⁻¹' {gz a w (i0 * N)}) := by rw [← gz_refine a w0 N hN]; exact hp0
  have hθ' : 0 < P.real (Y ⁻¹' {gz a w (Kp * N)}) := by rw [← gz_refine a w0 N hN]; exact hθ
  obtain ⟨fh, gh, hf0, hg0, hfs, hgs, hS1, hS2, hfK, hgK, hgmin, hA, hB⟩ :=
    regularise (a := a) ha hw hl hm hc (Kp := Kp * N) (d := r) (i0 := i0 * N) hr hXm hYm hXv' hYv'
      hle (Nat.mul_le_mul_right N hi0) hp0' hθ'
  rw [← gz_refine a w0 N hN, ← gz_refine a w0 N hN] at hfK hgK hgmin
  set ε := min p0 (θ * r / (2 * (((Kp * N : ℕ) : ℝ) + r)))
  have hε0 : 0 < ε := lt_min hp0 (by positivity)
  have hpath := path_bound (a := a) ha hw hl hm hc hH hf0 hg0 hfs hgs hS1 hS2 hε0 hfK hgK
    (by intro i hi; have := hgmin i hi; push_cast at this ⊢; exact this) hA hB
  -- ε ≥ m / (2 (Kp r + 1))
  have hKr : (0:ℝ) < 2 * (Kp * r + 1) := by positivity
  have hεm : m / (2 * (Kp * r + 1)) ≤ ε := by
    refine le_min ?_ ?_
    · calc m / (2 * (Kp * r + 1)) ≤ m := by
            rw [div_le_iff₀ hKr]
            have : (1:ℝ) ≤ 2 * (Kp * r + 1) := by
              have : (0:ℝ) ≤ Kp * r := by positivity
              linarith
            nlinarith
        _ ≤ p0 := min_le_left _ _
    · have e : θ * r / (2 * (((Kp * N : ℕ) : ℝ) + r)) = θ / (2 * (Kp * r + 1)) := by
        simp only [N]; push_cast
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (min_le_right _ _) hKr.le
  have hmε : 0 < m / (2 * (Kp * r + 1)) := by positivity
  have hb1 : w / (2 * ε) ≤ w0 * (Kp + 1) / m / r := by
    calc w / (2 * ε) ≤ w / (2 * (m / (2 * (Kp * r + 1)))) := by
          apply div_le_div_of_nonneg_left hw.le (by positivity); linarith
      _ = w0 * (Kp * r + 1) / (m * (r * r)) := by
          simp only [w, N]; push_cast; field_simp
      _ ≤ w0 * ((Kp + 1) * r) / (m * (r * r)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hw0.le
          have : (1:ℝ) ≤ r := by exact_mod_cast hr
          linarith
      _ = w0 * (Kp + 1) / m / r := by field_simp
  have hb2 : (r:ℝ) * w = w0 / r := by simp only [w, N]; push_cast; field_simp
  have : (w0 + w0 * (Kp + 1) / m) / r = w0 / r + w0 * (Kp + 1) / m / r := by ring
  rw [this]
  linarith

theorem lattice_case {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) (hH : CondH P ρ) {X Y : Ω → ℝ} {a w0 : ℝ} {Kb : ℕ}
    (hw0 : 0 < w0) (hXm : Measurable X) (hYm : Measurable Y)
    (hXv : ∀ ω, ∃ i ≤ Kb, X ω = gz a w0 i) (hYv : ∀ ω, ∃ i ≤ Kb, Y ω = gz a w0 i)
    (hle : Le3 P X Y) : ρ X ≤ ρ Y := by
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
    have h1 := real_int hw0 hXf (fun x => (max (x - t) 0) ^ 2)
    have h2 := real_int hw0 hYg (fun x => (max (x - t) 0) ^ 2)
    have h3 := hle.2 t
    rw [h1, h2] at h3
    have hY0 : ∑ j ∈ range (Kb+1), g j * (max (gz a w0 j - t) 0) ^ 2 = 0 := by
      refine sum_eq_zero fun j hj => ?_
      by_cases hjk : j ≤ Kp
      · have : gz a w0 j - t ≤ 0 := by have := gz_le (a := a) hw0 hjk; simp only [t]; linarith
        rw [max_eq_right this]; ring
      · rw [hgz j (Nat.lt_succ_iff.mp (mem_range.mp hj)) (by omega), zero_mul]
    rw [hY0] at h3
    have hpos : 0 < (max (gz a w0 i - t) 0) ^ 2 := by
      have := gz_lt (a := a) hw0 hKi
      rw [max_eq_left (by simp only [t]; linarith)]
      have : 0 < gz a w0 i - t := by simp only [t]; linarith
      positivity
    have hsingle := single_le_sum (s := range (Kb+1))
      (f := fun j => f j * (max (gz a w0 j - t) 0) ^ 2)
      (fun j _ => mul_nonneg (hf0 j) (sq_nonneg _)) (mem_range.2 (Nat.lt_succ_of_le hi))
    have : f i * (max (gz a w0 i - t) 0) ^ 2 ≤ 0 := by linarith
    have := hf0 i
    nlinarith
  -- truncation at the top atom
  have hnullX : ∀ᵐ ω ∂P, X ω ≤ t := by
    have hn : P (⋃ i ∈ (range (Kb+1)).filter (fun i => Kp < i), X ⁻¹' {gz a w0 i}) = 0 := by
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1
        (hfz i (Nat.lt_succ_iff.mp (mem_range.mp hi1)) hi2)
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hn
    simp only [Set.mem_setOf_eq, not_le] at hω
    obtain ⟨i, hi, he⟩ := hXv ω
    simp only [Set.mem_iUnion, mem_filter, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
    refine ⟨i, ⟨mem_range.2 (Nat.lt_succ_of_le hi), ?_⟩, he⟩
    by_contra hle'
    push Not at hle'
    have := gz_le (a := a) hw0 hle'
    simp only [t] at hω; rw [he] at hω; linarith
  have hnullY : ∀ᵐ ω ∂P, Y ω ≤ t := by
    have hn : P (⋃ i ∈ (range (Kb+1)).filter (fun i => Kp < i), Y ⁻¹' {gz a w0 i}) = 0 := by
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1
        (hgz i (Nat.lt_succ_iff.mp (mem_range.mp hi1)) hi2)
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hn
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
  have hle2 : Le3 P X2 Y2 := by
    refine ⟨?_, fun s => ?_⟩
    · rw [integral_congr_ae hX2e, integral_congr_ae hY2e]; exact hle.1
    · have e1 : ∫ ω, (max (X2 ω - s) 0) ^ 2 ∂P = ∫ ω, (max (X ω - s) 0) ^ 2 ∂P :=
        integral_congr_ae (by filter_upwards [hX2e] with ω h; rw [h])
      have e2 : ∫ ω, (max (Y2 ω - s) 0) ^ 2 ∂P = ∫ ω, (max (Y ω - s) 0) ^ 2 ∂P :=
        integral_congr_ae (by filter_upwards [hY2e] with ω h; rw [h])
      rw [e1, e2]; exact hle.2 s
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
  exact core_refined ha hl hm hc hH hw0 hX2m hY2m hX2v hY2v hle2 hi0 hp0 hθ2

/-- integer lattice values become grid values -/
theorem lattice_of_int {V : Ω → ℝ} {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hV : ∀ ω, ∃ k : ℤ, V ω = k / n) (hB : ∀ ω, |V ω| ≤ B) :
    ∀ ω, ∃ i ≤ 2 * ⌈(n:ℝ) * B⌉₊, V ω = gz (-(⌈(n:ℝ) * B⌉₊ : ℝ) / n) (1 / n) i := by
  intro ω
  obtain ⟨k, hk⟩ := hV ω
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set c := ⌈(n:ℝ) * B⌉₊
  have hc : (n:ℝ) * B ≤ c := Nat.le_ceil _
  have hkb : |(k:ℝ)| ≤ c := by
    have : |(k:ℝ)| = |V ω| * n := by rw [hk, abs_div, abs_of_pos hn']; field_simp
    rw [this]; nlinarith [hB ω, abs_nonneg (V ω)]
  have hk1 := (abs_le.mp hkb).1
  have hk2 := (abs_le.mp hkb).2
  have hkc : 0 ≤ k + (c:ℤ) := by
    have : (0:ℝ) ≤ (k:ℝ) + c := by linarith
    exact_mod_cast this
  refine ⟨(k + c).toNat, ?_, ?_⟩
  · have : (k:ℝ) ≤ c := hk2
    have : k ≤ (c:ℤ) := by exact_mod_cast this
    omega
  · have e : (((k + c).toNat : ℕ) : ℝ) = (k:ℝ) + c := by
      have := Int.toNat_of_nonneg hkc
      exact_mod_cast this
    rw [hk]; simp only [gz]; rw [e]; field_simp; ring

theorem bdd_case {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) (hH : CondH P ρ) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    (hle : Le3 P X Y) : ρ X ≤ ρ Y := by
  refine le_of_forall_nat_div (C := 2) (by norm_num) fun n hn => ?_
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨Xn, hXs, hXW, hXk⟩ := floor_approx hX hn
  obtain ⟨Vn, hVs, hVW, hVk⟩ := floor_approx (bdd_smul hY (-1)) hn
  set Yn : Ω → ℝ := fun ω => -Vn ω
  have hYnb : Bdd Yn := by
    have := bdd_smul hVs.1 (-1); convert this using 2; ring
  have hYk : ∀ ω, ∃ k : ℤ, Yn ω = k / n := fun ω => by
    obtain ⟨k, hk⟩ := hVk ω; exact ⟨-k, by simp only [Yn]; rw [hk]; push_cast; ring⟩
  have hXle : ∀ ω, Xn ω ≤ X ω := fun ω => (hXW ω).1
  have hYle : ∀ ω, Y ω ≤ Yn ω := fun ω => by
    have := (hVW ω).1; simp only [Yn]; linarith
  have h1 : ρ X ≤ ρ Xn + 1 / n := lip hm hc hX hXs.1 _ fun ω => (hXW ω).2
  have h2 : ρ Yn ≤ ρ Y + 1 / n := lip hm hc hYnb hY _ fun ω => by
    have := (hVW ω).2; simp only [Yn]; linarith
  have hle' : Le3 P Xn Yn :=
    le3_trans (le3_trans (le3_of_le hXs.1 hX hXle) hle) (le3_of_le hY hYnb hYle)
  -- a common lattice
  obtain ⟨KX, hKX⟩ := hXs.1.2
  obtain ⟨KY, hKY⟩ := hYnb.2
  set B := |KX| + |KY|
  have hXB : ∀ ω, |Xn ω| ≤ B := fun ω => (hKX ω).trans (by simp only [B]; linarith [le_abs_self KX, abs_nonneg KY])
  have hYB : ∀ ω, |Yn ω| ≤ B := fun ω => (hKY ω).trans (by simp only [B]; linarith [le_abs_self KY, abs_nonneg KX])
  have hmain := lattice_case ha hl hm hc hH (w0 := 1 / n) (by positivity) hXs.1.1 hYnb.1
    (lattice_of_int hn hXk hXB) (lattice_of_int hn hYk hYB) hle'
  have : (2:ℝ) / n = 1 / n + 1 / n := by ring
  linarith

/-- **(b) ⇒ (a)**: (H) implies `≤_3`-consistency (law-invariant, monotone, cash-additive `ρ` on an
atomless space; convexity not assumed). -/
theorem H_to_cons {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) (hH : CondH P ρ) : Cons3 P ρ :=
  fun X Y hX hY h => bdd_case ha hl hm hc hH hX hY (le3_of_le3U hX hY h)

end RmMain
end

#print axioms RmMain.core_refined
#print axioms RmMain.lattice_case
#print axioms RmMain.bdd_case
#print axioms RmMain.H_to_cons
