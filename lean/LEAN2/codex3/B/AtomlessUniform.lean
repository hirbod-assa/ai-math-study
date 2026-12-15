/-
AtomlessUniform (wave 5 infrastructure, group B, 11 Dec 2026).

Statement in words: every atomless probability space carries a random variable with the
uniform law on (0,1). Hence (with `EqUniformLaw.realise`) every probability law on a standard
Borel space is the law of some random variable on any atomless probability space, and every
construction done on the uniform phase space ((0,1) or [0,1) with Lebesgue measure) transfers
to any atomless probability space.

Definitions against the documents:
* `EqAtomless.Atomless μ` (copied unchanged from codex2/A): every measurable set of positive
  mass contains a measurable subset of strictly smaller positive mass. This is the usual
  definition of an atomless probability space used in dep.tex, rm.tex.
* The uniform law on (0,1) is `volume.restrict (Ioo 0 1)`; `exists_uniform_Ico` gives the same
  for `[0,1)` (the endpoints are Lebesgue-null).

Construction: a nested sequence of labels `g k : Ω → ℕ`, `g k ω < 2^k`, each label set of mass
`2^-k`, with `g (k+1) ω / 2 = g k ω` (each label set split into two halves by
`EqAtomless.divide`, Sierpinski's intermediate value theorem). `U = sup_k g k / 2^k` lies in
`[g k / 2^k, (g k + 1)/2^k]`, so `|P(U <= x) - x| <= 2^-k` for every `k`.
No difference from the standard statement.
-/
import EqAtomless
import EqUniformLaw

open MeasureTheory Set Filter

namespace AtomlessUniform

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- a level-`k` dyadic labelling -/
def Good (μ : Measure Ω) (k : ℕ) (g : Ω → ℕ) : Prop :=
  (∀ j, MeasurableSet (g ⁻¹' {j})) ∧ (∀ ω, g ω < 2 ^ k) ∧
    (∀ j, j < 2 ^ k → μ.real (g ⁻¹' {j}) = (1/2 : ℝ) ^ k)

theorem good_zero : Good μ 0 (fun _ => 0) := by
  refine ⟨fun j => ?_, fun _ => by norm_num, fun j hj => ?_⟩
  · by_cases h : (0:ℕ) = j
    · simp [h]
    · simp [h]
  · have : j = 0 := by omega
    subst this
    simp

theorem good_step (ha : EqAtomless.Atomless μ) {k : ℕ} {g : Ω → ℕ} (hg : Good μ k g) :
    ∃ g' : Ω → ℕ, Good μ (k+1) g' ∧ ∀ ω, g' ω / 2 = g ω := by
  classical
  have hH : ∀ j, ∃ H ⊆ g ⁻¹' {j}, MeasurableSet H ∧
      (j < 2 ^ k → μ.real H = (1/2 : ℝ) ^ (k+1)) := by
    intro j
    by_cases hj : j < 2 ^ k
    · have hr : (0:ℝ) ≤ (1/2 : ℝ) ^ (k+1) := by positivity
      have hrs : (1/2 : ℝ) ^ (k+1) ≤ μ.real (g ⁻¹' {j}) := by
        rw [hg.2.2 j hj, pow_succ]
        have : (0:ℝ) ≤ (1/2 : ℝ) ^ k := by positivity
        nlinarith
      obtain ⟨t, hts, htm, htr⟩ := EqAtomless.divide μ ha (hg.1 j) hr hrs
      exact ⟨t, hts, htm, fun _ => htr⟩
    · exact ⟨∅, empty_subset _, MeasurableSet.empty, fun h => absurd h hj⟩
  choose H hHs hHm hHr using hH
  let g' : Ω → ℕ := fun ω => 2 * g ω + (if ω ∈ H (g ω) then 0 else 1)
  have hdiv : ∀ ω, g' ω / 2 = g ω := by
    intro ω
    simp only [g']
    split_ifs <;> omega
  have hmemH : ∀ ω j, ω ∈ H j → g ω = j := fun ω j h => hHs j h
  have hpre : ∀ m, g' ⁻¹' {m} =
      if m % 2 = 0 then H (m / 2) else g ⁻¹' {m / 2} \ H (m / 2) := by
    intro m
    ext ω
    simp only [mem_preimage, mem_singleton_iff, g']
    by_cases hω : ω ∈ H (g ω)
    · rw [if_pos hω]
      split_ifs with hm
      · constructor
        · intro h
          have : g ω = m / 2 := by omega
          rw [← this]; exact hω
        · intro h
          have := hmemH ω _ h
          omega
      · simp only [mem_diff, mem_preimage, mem_singleton_iff]
        constructor
        · intro h; omega
        · rintro ⟨h1, h2⟩
          rw [h1] at hω
          exact absurd hω h2
    · rw [if_neg hω]
      split_ifs with hm
      · constructor
        · intro h; omega
        · intro h
          have := hmemH ω _ h
          rw [this] at hω
          exact absurd h hω
      · simp only [mem_diff, mem_preimage, mem_singleton_iff]
        constructor
        · intro h
          have e : g ω = m / 2 := by omega
          refine ⟨e, ?_⟩
          rw [← e]; exact hω
        · rintro ⟨h1, _⟩
          omega
  refine ⟨g', ⟨fun m => ?_, fun ω => ?_, fun m hm => ?_⟩, hdiv⟩
  · rw [hpre m]
    split_ifs
    · exact hHm _
    · exact (hg.1 _).diff (hHm _)
  · have := hg.2.1 ω
    simp only [g']
    rw [pow_succ]
    split_ifs <;> omega
  · have hj : m / 2 < 2 ^ k := by
      rw [pow_succ] at hm
      omega
    rw [hpre m]
    split_ifs
    · exact hHr _ hj
    · rw [measureReal_sdiff (hHs _) (hHm _), hg.2.2 _ hj, hHr _ hj, pow_succ]
      ring

/-- the nested sequence of labellings -/
noncomputable def levels (ha : EqAtomless.Atomless μ) : (k : ℕ) → {g : Ω → ℕ // Good μ k g} :=
  fun k => Nat.rec ⟨fun _ => 0, good_zero⟩
    (fun _ L => ⟨(good_step ha L.2).choose, (good_step ha L.2).choose_spec.1⟩) k

theorem levels_succ (ha : EqAtomless.Atomless μ) (k : ℕ) (ω : Ω) :
    (levels ha (k+1)).1 ω / 2 = (levels ha k).1 ω :=
  (good_step ha (levels ha k).2).choose_spec.2 ω

theorem levels_bracket (ha : EqAtomless.Atomless μ) (k d : ℕ) (ω : Ω) :
    (levels ha k).1 ω * 2 ^ d ≤ (levels ha (k+d)).1 ω ∧
    (levels ha (k+d)).1 ω < ((levels ha k).1 ω + 1) * 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := levels_succ ha (k+d) ω
    rw [← add_assoc, pow_succ]
    constructor
    · have : (levels ha k).1 ω * 2 ^ d * 2 ≤ (levels ha (k+d)).1 ω * 2 :=
        Nat.mul_le_mul_right 2 ih.1
      rw [← mul_assoc]; omega
    · have : ((levels ha (k+d)).1 ω + 1) * 2 ≤ ((levels ha k).1 ω + 1) * 2 ^ d * 2 :=
        Nat.mul_le_mul_right 2 ih.2
      rw [← mul_assoc]; omega

/-- dyadic approximations -/
noncomputable def V (ha : EqAtomless.Atomless μ) (k : ℕ) (ω : Ω) : ℝ :=
  ((levels ha k).1 ω : ℝ) / 2 ^ k

theorem V_bracket (ha : EqAtomless.Atomless μ) (k m : ℕ) (ω : Ω) :
    V ha m ω ≤ ((levels ha k).1 ω + 1 : ℝ) / 2 ^ k := by
  rcases le_total k m with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hb := (levels_bracket ha k d ω).2
    have hb' : ((levels ha (k+d)).1 ω : ℝ) ≤ (((levels ha k).1 ω + 1 : ℝ)) * 2 ^ d := by
      exact_mod_cast hb.le
    unfold V
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    nlinarith [show (0:ℝ) < 2 ^ k by positivity]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hb := (levels_bracket ha m d ω)
    have hb1 : ((levels ha m).1 ω : ℝ) * 2 ^ d ≤ ((levels ha (m+d)).1 ω : ℝ) := by
      exact_mod_cast hb.1
    unfold V
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    have h2 : (0:ℝ) ≤ 2 ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb1 h2]

theorem V_le_V (ha : EqAtomless.Atomless μ) (k : ℕ) (ω : Ω) (d : ℕ) :
    V ha k ω ≤ V ha (k+d) ω := by
  have hb1 : ((levels ha k).1 ω : ℝ) * 2 ^ d ≤ ((levels ha (k+d)).1 ω : ℝ) := by
    exact_mod_cast (levels_bracket ha k d ω).1
  unfold V
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  have h2 : (0:ℝ) ≤ 2 ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb1 h2]

/-- the uniform variable -/
noncomputable def U (ha : EqAtomless.Atomless μ) (ω : Ω) : ℝ := ⨆ m, V ha m ω

theorem bdd (ha : EqAtomless.Atomless μ) (ω : Ω) : BddAbove (range fun m => V ha m ω) :=
  ⟨((levels ha 0).1 ω + 1 : ℝ) / 2 ^ 0, by rintro _ ⟨m, rfl⟩; exact V_bracket ha 0 m ω⟩

theorem U_bracket (ha : EqAtomless.Atomless μ) (k : ℕ) (ω : Ω) :
    V ha k ω ≤ U ha ω ∧ U ha ω ≤ ((levels ha k).1 ω + 1 : ℝ) / 2 ^ k :=
  ⟨le_ciSup (bdd ha ω) k, ciSup_le fun m => V_bracket ha k m ω⟩

theorem measurable_U (ha : EqAtomless.Atomless μ) : Measurable (U ha) := by
  apply Measurable.iSup
  intro k
  have hg : Measurable (levels ha k).1 := measurable_to_countable' (levels ha k).2.1
  unfold V
  exact (measurable_from_nat.comp hg |>.div_const _)

theorem U_nonneg (ha : EqAtomless.Atomless μ) (ω : Ω) : 0 ≤ U ha ω :=
  le_trans (by unfold V; positivity) (U_bracket ha 0 ω).1

theorem U_le_one (ha : EqAtomless.Atomless μ) (ω : Ω) : U ha ω ≤ 1 := by
  have := (U_bracket ha 0 ω).2
  have h0 : (levels ha 0).1 ω = 0 := by
    have := (levels ha 0).2.2.1 ω
    simp at this
    exact this
  rw [h0] at this
  simpa using this

/-- mass of `{g < n}` -/
theorem mass_lt (k : ℕ) {g : Ω → ℕ} (hg : Good μ k g) (n : ℕ) :
    μ.real (g ⁻¹' Iio n) ≤ n * (1/2 : ℝ) ^ k ∧
    (n ≤ 2 ^ k → μ.real (g ⁻¹' Iio n) = n * (1/2 : ℝ) ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : g ⁻¹' Iio (n+1) = g ⁻¹' Iio n ∪ g ⁻¹' {n} := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_union, mem_singleton_iff]; omega
    have hd : Disjoint (g ⁻¹' Iio n) (g ⁻¹' {n}) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [mem_preimage, mem_Iio, mem_singleton_iff] at h1 h2
      omega
    rw [he, measureReal_union hd (hg.1 n)]
    have hsingle : μ.real (g ⁻¹' {n}) ≤ (1/2 : ℝ) ^ k := by
      by_cases hn : n < 2 ^ k
      · rw [hg.2.2 n hn]
      · have : g ⁻¹' {n} = ∅ := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
          have := hg.2.1 ω
          omega
        rw [this]; simp
    push_cast
    constructor
    · linarith [ih.1]
    · intro hn
      rw [ih.2 (by omega), hg.2.2 n (by omega)]
      ring

theorem cdf_U (ha : EqAtomless.Atomless μ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    μ.real (U ha ⁻¹' Iic x) = x := by
  have key : ∀ k : ℕ, |μ.real (U ha ⁻¹' Iic x) - x| ≤ (1/2 : ℝ) ^ k := by
    intro k
    set g := (levels ha k).1
    have hg := (levels ha k).2
    set n := ⌊x * 2 ^ k⌋₊
    have hpos : (0:ℝ) < 2 ^ k := by positivity
    have hn1 : (n : ℝ) ≤ x * 2 ^ k := Nat.floor_le (by positivity)
    have hn2 : x * 2 ^ k < n + 1 := Nat.lt_floor_add_one _
    have hn3 : n ≤ 2 ^ k := by
      have : (n : ℝ) ≤ 2 ^ k := by nlinarith
      exact_mod_cast this
    have hhalf : (1/2 : ℝ) ^ k = 1 / 2 ^ k := by rw [div_pow, one_pow]
    -- lower bound
    have hsub1 : g ⁻¹' Iio n ⊆ U ha ⁻¹' Iic x := by
      intro ω hω
      simp only [mem_preimage, mem_Iio, mem_Iic] at hω ⊢
      have h1 := (U_bracket ha k ω).2
      have : ((g ω : ℝ) + 1) ≤ n := by exact_mod_cast hω
      calc U ha ω ≤ ((g ω : ℝ) + 1) / 2 ^ k := h1
        _ ≤ n / 2 ^ k := by gcongr
        _ ≤ x := by rw [div_le_iff₀ hpos]; exact hn1
    have hsub2 : U ha ⁻¹' Iic x ⊆ g ⁻¹' Iio (n+1) := by
      intro ω hω
      simp only [mem_preimage, mem_Iio, mem_Iic] at hω ⊢
      have h1 := (U_bracket ha k ω).1
      have : (g ω : ℝ) ≤ x * 2 ^ k := by
        have := h1.trans hω
        unfold V at this
        rwa [div_le_iff₀ hpos] at this
      have : g ω ≤ n := Nat.le_floor this
      omega
    have hgm : Measurable g := measurable_to_countable' hg.1
    have l1 := measureReal_mono (μ := μ) hsub1
    have l2 := measureReal_mono (μ := μ) hsub2
    rw [(mass_lt k hg n).2 hn3] at l1
    have l2' := (mass_lt k hg (n+1)).1
    rw [abs_le]
    push_cast at l2'
    rw [hhalf] at l1 l2' ⊢
    have e1 : (n : ℝ) * (1 / 2 ^ k) = n / 2 ^ k := by ring
    have e2 : ((n : ℝ) + 1) * (1 / 2 ^ k) = n / 2 ^ k + 1 / 2 ^ k := by ring
    rw [e1] at l1
    rw [e2] at l2'
    have a1 : x - 1 / 2 ^ k ≤ n / 2 ^ k := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]; linarith
    have a2 : (n : ℝ) / 2 ^ k ≤ x := by rw [div_le_iff₀ hpos]; exact hn1
    constructor <;> linarith
  apply eq_of_abs_sub_nonpos
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
  linarith [key k]

/-- **Every atomless probability space carries a uniform random variable on (0,1).** -/
theorem exists_uniform (ha : EqAtomless.Atomless μ) :
    ∃ W : Ω → ℝ, Measurable W ∧ μ.map W = volume.restrict (Ioo 0 1) := by
  refine ⟨U ha, measurable_U ha, ?_⟩
  have hm := measurable_U ha
  have : IsProbabilityMeasure (μ.map (U ha)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge x 0 with h0 | h0
  · have e1 : U ha ⁻¹' Iic x = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [U_nonneg ha ω]
    have e2 : Iic x ∩ Ioo (0:ℝ) 1 = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [e1, e2]; simp
  rcases le_or_gt x 1 with h1 | h1
  · have hc := cdf_U ha x h0 h1
    have e2 : volume (Iic x ∩ Ioo (0:ℝ) 1) = ENNReal.ofReal x := by
      rcases eq_or_lt_of_le h1 with h | h
      · subst h
        rw [inter_eq_right.mpr (fun y hy => hy.2.le)]; simp [Real.volume_Ioo]
      · rw [show Iic x ∩ Ioo (0:ℝ) 1 = Ioc 0 x by
          ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
          constructor
          · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
          · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩]
        simp [Real.volume_Ioc]
    rw [e2]
    conv_rhs => rw [← hc]
    rw [ofReal_measureReal]
  · have e1 : U ha ⁻¹' Iic x = univ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      linarith [U_le_one ha ω]
    rw [e1, show Iic x ∩ Ioo (0:ℝ) 1 = Ioo 0 1 from
      inter_eq_right.mpr (fun y (hy : y ∈ Ioo (0:ℝ) 1) => (show y ≤ x by linarith [hy.2]))]
    simp [Real.volume_Ioo]

/-- the same uniform variable, with the law written as Lebesgue measure on `[0,1)` -/
theorem exists_uniform_Ico (ha : EqAtomless.Atomless μ) :
    ∃ W : Ω → ℝ, Measurable W ∧ μ.map W = volume.restrict (Ico 0 1) := by
  obtain ⟨W, hW, hmap⟩ := exists_uniform ha
  exact ⟨W, hW, hmap.trans (Measure.restrict_congr_set Ioo_ae_eq_Ico)⟩

/-- **Every law on a standard Borel space is realised on every atomless probability space.** -/
theorem realise_atomless (ha : EqAtomless.Atomless μ) {A : Type*} [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A] (P : Measure A) [IsProbabilityMeasure P] :
    ∃ Z : Ω → A, Measurable Z ∧ μ.map Z = P := by
  obtain ⟨W, hW, hmap⟩ := exists_uniform ha
  exact EqUniformLaw.realise W hW hmap P

/-- atomless iff a uniform variable exists -/
theorem atomless_iff_uniform :
    EqAtomless.Atomless μ ↔ ∃ W : Ω → ℝ, Measurable W ∧ μ.map W = volume.restrict (Ioo 0 1) :=
  ⟨exists_uniform, fun ⟨W, hW, h⟩ => EqUniformLaw.atomless_of_uniform W hW h⟩

end AtomlessUniform

#print axioms AtomlessUniform.exists_uniform
#print axioms AtomlessUniform.exists_uniform_Ico
#print axioms AtomlessUniform.realise_atomless
#print axioms AtomlessUniform.atomless_iff_uniform
