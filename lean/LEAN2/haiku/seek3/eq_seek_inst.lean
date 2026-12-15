/-
eq:seek:cex, non-vacuity of the market models (worker haiku, seek3).

Imports the two read-only files as modules, compiled unedited from their own folders into
seek3/lib by seek3/build.sh:
* `eq_seek_reduce` = haiku/seekR/eq_seek_reduce.lean (`EqSeekMkt.Setup`, `market_no_eq`,
  `market_characterisation`);
* `eq_seek2`       = haiku/seek2/eq_seek2.lean (`EqSeekTwoMkt.Setup3`, `market_no_eq2`).
No definition is copied or changed.

Model: `Ω = Fin k × ℝ`, `P = (∑ i, w i • δ_i) ⊗ (Lebesgue on [0,1])`, `X (i,u) = c i`, `U (i,u) = u`.
* `setup_two`, `exists_setup`   : `Setup` holds (k = 2, c = (1,2), w = (2/3,1/3));
* `setup_three`, `exists_setup3` : `Setup3` holds (k = 3, c = (1,2,3), w = (100,10,1)/111);
* `concrete_no_eq`, `concrete_eq_two`, `concrete_eq_seven`, `exists_economy` : in this concrete
  economy there is no competitive equilibrium for n ≥ 3 with 7 ∤ n, and there is one for n = 2;
* `concrete_no_eq2`, `exists_economy3` : the concrete two-agent three-outcome economy has no
  competitive equilibrium.
-/
import eq_seek_reduce
import eq_seek2

open MeasureTheory Set

namespace EqSeekInst

/-! ## A discrete law on `Fin k` and the uniform law on `[0,1]` -/

/-- `∑ i, w i • δ_i`. -/
noncomputable def disc {k : ℕ} (w : Fin k → ℝ) : Measure (Fin k) :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac i

open Classical in
lemma disc_apply {k : ℕ} (w : Fin k → ℝ) (s : Set (Fin k)) :
    disc w s = ∑ i, if i ∈ s then ENNReal.ofReal (w i) else 0 := by
  unfold disc
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator_apply]
  split_ifs <;> simp

open Classical in
lemma disc_real {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Set (Fin k)) :
    (disc w).real s = ∑ i, if i ∈ s then w i else 0 := by
  rw [measureReal_def, disc_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs
    · exact ENNReal.toReal_ofReal (hw i)
    · rfl
  · intro i _
    split_ifs <;> simp

open Classical in
lemma disc_prob {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    IsProbabilityMeasure (disc w) := by
  constructor
  rw [disc_apply]
  simp only [Set.mem_univ, ite_true]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hs, ENNReal.ofReal_one]

/-- Lebesgue measure restricted to `[0,1]`. -/
noncomputable def nu : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance nu_prob : IsProbabilityMeasure nu := by
  constructor
  rw [nu, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  simp

lemma nu_Iic {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : nu.real (Iic t) = t := by
  have hset : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 t := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2 ht.2⟩
  rw [measureReal_def, nu, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal ht.1]

/-! ## The generic product model -/

section Generic

variable {k : ℕ} (w : Fin k → ℝ) (c : Fin k → ℝ)

/-- The product measure `disc w ⊗ nu` on `Fin k × ℝ`. -/
noncomputable def PP : Measure (Fin k × ℝ) := (disc w).prod nu

lemma PP_prob (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : IsProbabilityMeasure (PP w) := by
  have := disc_prob w hw hs
  unfold PP
  infer_instance

lemma PP_real_prod (A : Set (Fin k)) (B : Set ℝ) :
    (PP w).real (A ×ˢ B) = (disc w).real A * nu.real B := by
  rw [measureReal_def, PP, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

lemma X_meas : Measurable (fun ω : Fin k × ℝ => c ω.1) :=
  (measurable_of_finite c).comp measurable_fst

lemma U_meas : Measurable (fun ω : Fin k × ℝ => ω.2) := measurable_snd

lemma U_unif : ∀ᵐ ω ∂(PP w), (fun ω : Fin k × ℝ => ω.2) ω ∈ Icc (0:ℝ) 1 := by
  rw [ae_iff]
  have hset : {ω : Fin k × ℝ | ¬ ω.2 ∈ Icc (0:ℝ) 1} = univ ×ˢ (Icc (0:ℝ) 1)ᶜ := by
    ext ω; simp
  rw [hset, PP, Measure.prod_prod, nu, Measure.restrict_apply measurableSet_Icc.compl,
    Set.compl_inter_self, measure_empty, mul_zero]

lemma setX (x : ℝ) : {ω : Fin k × ℝ | c ω.1 = x} = (c ⁻¹' {x}) ×ˢ (univ : Set ℝ) := by
  ext ω; simp

lemma setUX (t x : ℝ) :
    {ω : Fin k × ℝ | ω.2 ≤ t} ∩ {ω : Fin k × ℝ | c ω.1 = x} = (c ⁻¹' {x}) ×ˢ Iic t := by
  ext ω; simp [and_comm]

lemma U_ind (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    (PP w).real ({ω : Fin k × ℝ | ω.2 ≤ t} ∩ {ω : Fin k × ℝ | c ω.1 = x}) =
      t * (PP w).real {ω : Fin k × ℝ | c ω.1 = x} := by
  rw [setUX, setX, PP_real_prod, PP_real_prod, nu_Iic ht, probReal_univ]
  ring

lemma X_law (hw : ∀ i, 0 ≤ w i) (x : ℝ) :
    (PP w).real {ω : Fin k × ℝ | c ω.1 = x} = ∑ i, if c i = x then w i else 0 := by
  rw [setX, PP_real_prod, probReal_univ, mul_one, disc_real w hw]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : c i = x <;> simp [h]

end Generic

/-! ## Two outcomes: `Setup` -/

/-- masses `(2/3, 1/3)`. -/
noncomputable def w2 : Fin 2 → ℝ := ![2/3, 1/3]
/-- values `(1, 2)`. -/
noncomputable def c2 : Fin 2 → ℝ := ![1, 2]

lemma w2_nonneg : ∀ i, 0 ≤ w2 i := by
  intro i; fin_cases i <;> simp [w2] <;> norm_num

lemma w2_sum : ∑ i, w2 i = 1 := by
  simp [w2, Fin.sum_univ_two]; norm_num

/-- the probability measure of the two-outcome economy. -/
noncomputable def P2 : Measure (Fin 2 × ℝ) := PP w2

instance P2_prob : IsProbabilityMeasure P2 := PP_prob w2 w2_nonneg w2_sum

/-- total wealth `X (i,u) = c2 i`. -/
noncomputable def X2 : Fin 2 × ℝ → ℝ := fun ω => c2 ω.1
/-- ER variable `U (i,u) = u`. -/
def U2 : Fin 2 × ℝ → ℝ := fun ω => ω.2

theorem setup_two : EqSeekMkt.Setup P2 X2 U2 where
  Xmeas := X_meas c2
  Umeas := U_meas
  Xval := by
    rintro ⟨i, u⟩
    fin_cases i <;> simp [X2, c2]
  Xlaw1 := by
    refine (X_law w2 c2 w2_nonneg 1).trans ?_
    simp [w2, c2, Fin.sum_univ_two]
  Xlaw2 := by
    refine (X_law w2 c2 w2_nonneg 2).trans ?_
    simp [w2, c2, Fin.sum_univ_two]
  Uunif := U_unif w2
  Uind := fun t ht x => U_ind w2 c2 t ht x

/-- **Non-vacuity of `Setup`.** -/
theorem exists_setup : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X U : Ω → ℝ), EqSeekMkt.Setup P X U :=
  ⟨Fin 2 × ℝ, inferInstance, P2, P2_prob, X2, U2, setup_two⟩

/-! ## Three outcomes: `Setup3` -/

/-- masses `(100/111, 10/111, 1/111)`. -/
noncomputable def w3 : Fin 3 → ℝ := ![100/111, 10/111, 1/111]
/-- values `(1, 2, 3)`. -/
noncomputable def c3 : Fin 3 → ℝ := ![1, 2, 3]

lemma w3_nonneg : ∀ i, 0 ≤ w3 i := by
  intro i; fin_cases i <;> simp [w3] <;> norm_num

lemma w3_sum : ∑ i, w3 i = 1 := by
  simp [w3, Fin.sum_univ_three]; norm_num

/-- the probability measure of the three-outcome economy. -/
noncomputable def P3 : Measure (Fin 3 × ℝ) := PP w3

instance P3_prob : IsProbabilityMeasure P3 := PP_prob w3 w3_nonneg w3_sum

noncomputable def X3 : Fin 3 × ℝ → ℝ := fun ω => c3 ω.1
def U3 : Fin 3 × ℝ → ℝ := fun ω => ω.2

theorem setup_three : EqSeekTwoMkt.Setup3 P3 X3 U3 where
  Xmeas := X_meas c3
  Umeas := U_meas
  Xval := by
    rintro ⟨i, u⟩
    fin_cases i <;> simp [X3, c3]
  Xlaw1 := by
    refine (X_law w3 c3 w3_nonneg 1).trans ?_
    simp [w3, c3, Fin.sum_univ_three]
  Xlaw2 := by
    refine (X_law w3 c3 w3_nonneg 2).trans ?_
    norm_num [w3, c3, Fin.sum_univ_three]
  Xlaw3 := by
    refine (X_law w3 c3 w3_nonneg 3).trans ?_
    norm_num [w3, c3, Fin.sum_univ_three]
  Uunif := U_unif w3
  Uind := fun t ht x => U_ind w3 c3 t ht x

/-- **Non-vacuity of `Setup3`.** -/
theorem exists_setup3 : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X U : Ω → ℝ), EqSeekTwoMkt.Setup3 P X U :=
  ⟨Fin 3 × ℝ, inferInstance, P3, P3_prob, X3, U3, setup_three⟩

/-! ## Corollaries: the concrete economies -/

/-- In the concrete two-outcome economy: no competitive equilibrium for `n ≥ 3`, `7 ∤ n`. -/
theorem concrete_no_eq {n : ℕ} (hn : 3 ≤ n) (h7 : ¬ 7 ∣ n) :
    ¬ ∃ (Y : Fin n → Fin 2 × ℝ → ℝ) (ψ : Fin 2 × ℝ → ℝ), EqSeekMkt.IsCompEq P2 X2 n Y ψ :=
  EqSeekMkt.market_no_eq P2 setup_two hn h7

/-- In the concrete two-outcome economy: a competitive equilibrium exists for `n = 2`. -/
theorem concrete_eq_two :
    ∃ (Y : Fin 2 → Fin 2 × ℝ → ℝ) (ψ : Fin 2 × ℝ → ℝ), EqSeekMkt.IsCompEq P2 X2 2 Y ψ :=
  (EqSeekMkt.market_characterisation P2 setup_two 2 le_rfl).mpr (Or.inl rfl)

/-- and for `n = 7`. -/
theorem concrete_eq_seven :
    ∃ (Y : Fin 7 → Fin 2 × ℝ → ℝ) (ψ : Fin 2 × ℝ → ℝ), EqSeekMkt.IsCompEq P2 X2 7 Y ψ :=
  (EqSeekMkt.market_characterisation P2 setup_two 7 (by norm_num)).mpr (Or.inr dvd_rfl)

/-- **eq:seek:cex, symmetric family, non-vacuous form.** There is a probability space with
`Setup` on which no competitive equilibrium exists for every `n ≥ 3` with `7 ∤ n`, one exists
for `n = 2`, and (for `n ≥ 2`) one exists iff `n = 2` or `7 ∣ n`. -/
theorem exists_economy : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X U : Ω → ℝ), EqSeekMkt.Setup P X U ∧
    (∀ n : ℕ, 3 ≤ n → ¬ 7 ∣ n → ¬ ∃ (Y : Fin n → Ω → ℝ) (ψ : Ω → ℝ),
      EqSeekMkt.IsCompEq P X n Y ψ) ∧
    (∃ (Y : Fin 2 → Ω → ℝ) (ψ : Ω → ℝ), EqSeekMkt.IsCompEq P X 2 Y ψ) ∧
    (∀ n : ℕ, 2 ≤ n → ((∃ (Y : Fin n → Ω → ℝ) (ψ : Ω → ℝ), EqSeekMkt.IsCompEq P X n Y ψ) ↔
      (n = 2 ∨ 7 ∣ n))) :=
  ⟨Fin 2 × ℝ, inferInstance, P2, P2_prob, X2, U2, setup_two,
    fun _ hn h7 => concrete_no_eq hn h7, concrete_eq_two,
    fun n hn => EqSeekMkt.market_characterisation P2 setup_two n hn⟩

/-- The concrete two-agent three-outcome economy has no competitive equilibrium. -/
theorem concrete_no_eq2 : ¬ ∃ Y1 Y2 ψ : Fin 3 × ℝ → ℝ, EqSeekTwoMkt.IsCompEq2 P3 X3 Y1 Y2 ψ :=
  EqSeekTwoMkt.market_no_eq2 P3 setup_three

/-- **eq:seek:cex, two-agent part, non-vacuous form.** -/
theorem exists_economy3 : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X U : Ω → ℝ), EqSeekTwoMkt.Setup3 P X U ∧
    ¬ ∃ Y1 Y2 ψ : Ω → ℝ, EqSeekTwoMkt.IsCompEq2 P X Y1 Y2 ψ :=
  ⟨Fin 3 × ℝ, inferInstance, P3, P3_prob, X3, U3, setup_three, concrete_no_eq2⟩

end EqSeekInst

#print axioms EqSeekInst.exists_setup
#print axioms EqSeekInst.exists_setup3
#print axioms EqSeekInst.exists_economy
#print axioms EqSeekInst.exists_economy3
#print axioms EqSeekInst.concrete_eq_seven
