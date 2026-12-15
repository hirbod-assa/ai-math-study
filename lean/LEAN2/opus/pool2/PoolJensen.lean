/-
# rm:pool:thm — the contact Jensen inequality (Lemmas rmP:pool:pair, simpleJ, A)

* `JC`, `JC2`     : joint contact (Definition rmP:pool:contact) for a finite family / a pair.
* `pair_prob`     : Lemma rmP:pool:pair for simple `X, Z` with joint contact:
                    `ρ(λX+(1-λ)Z) ≤ λρ(X)+(1-λ)ρ(Z)` (via `pair_finite` on the atoms).
* `simpleJ`       : Lemma rmP:pool:simpleJ (equal weights, simple variables), by induction.
* `contactJensen` : Lemma rmP:pool:A, for `[0,1]`-valued measurable variables with joint contact.
  The quantiser is the floor map `x ↦ δ⌊x/δ⌋` with a mesh `δ` chosen outside the countable set
  `{M_j / i}`, so that the contact constants become `δ⌊m_j/δ⌋`, `δ⌊M_j/δ⌋` (the document uses a
  scenario-wise quantiser instead; both give simple variables with joint contact, at uniform
  distance `< δ`, below the original variables).
-/
import PoolPair

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section

namespace RMPoolSuff

open RMPoolReal RMPoolProb

variable {s : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- measurable, finitely many values, values in `[0,1]` -/
def SimpleRV (X : Ω → ℝ) : Prop := Measurable X ∧ (Set.range X).Finite ∧ ∀ ω, X ω ∈ Icc (0:ℝ) 1

/-- joint contact of a finite family (Definition rmP:pool:contact) -/
def JC (μ : Measure Ω) (S : Fin s → Set Ω) {n : ℕ} (X : Fin n → Ω → ℝ) : Prop :=
  ∀ j, ∃ m M : ℝ, (∀ᵐ ω ∂(cond μ (S j)), ∀ k, X k ω ∈ Icc m M) ∧
    (∀ ε > 0, cond μ (S j) {ω | ∀ k, X k ω < m + ε} ≠ 0) ∧
    (∀ ε > 0, cond μ (S j) {ω | ∀ k, M - ε < X k ω} ≠ 0)

/-- joint contact of a pair -/
def JC2 (μ : Measure Ω) (S : Fin s → Set Ω) (X Z : Ω → ℝ) : Prop :=
  ∀ j, ∃ m M : ℝ, (∀ᵐ ω ∂(cond μ (S j)), X ω ∈ Icc m M ∧ Z ω ∈ Icc m M) ∧
    (∀ ε > 0, cond μ (S j) {ω | X ω < m + ε ∧ Z ω < m + ε} ≠ 0) ∧
    (∀ ε > 0, cond μ (S j) {ω | M - ε < X ω ∧ M - ε < Z ω} ≠ 0)

/-- equal-weight average of a family of `n+1` variables -/
def mean {n : ℕ} (X : Fin (n+1) → Ω → ℝ) : Ω → ℝ := fun ω => (∑ k, X k ω) / ((n:ℝ) + 1)

/-! ### Averages -/

lemma mean_le {n : ℕ} {a : Fin (n+1) → ℝ} {b : ℝ} (h : ∀ k, a k ≤ b) :
    (∑ k, a k) / ((n:ℝ) + 1) ≤ b := by
  rw [div_le_iff₀ (by positivity)]
  have : ∑ k, a k ≤ ∑ _k : Fin (n+1), b := Finset.sum_le_sum (fun k _ => h k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

lemma le_mean {n : ℕ} {a : Fin (n+1) → ℝ} {b : ℝ} (h : ∀ k, b ≤ a k) :
    b ≤ (∑ k, a k) / ((n:ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have : ∑ _k : Fin (n+1), b ≤ ∑ k, a k := Finset.sum_le_sum (fun k _ => h k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

lemma mean_lt {n : ℕ} {a : Fin (n+1) → ℝ} {b : ℝ} (h : ∀ k, a k < b) :
    (∑ k, a k) / ((n:ℝ) + 1) < b := by
  rw [div_lt_iff₀ (by positivity)]
  have : ∑ k, a k < ∑ _k : Fin (n+1), b :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => h k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

lemma lt_mean {n : ℕ} {a : Fin (n+1) → ℝ} {b : ℝ} (h : ∀ k, b < a k) :
    b < (∑ k, a k) / ((n:ℝ) + 1) := by
  rw [lt_div_iff₀ (by positivity)]
  have : ∑ _k : Fin (n+1), b < ∑ k, a k :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => h k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

lemma simple_mean {n : ℕ} {X : Fin (n+1) → Ω → ℝ} (hX : ∀ k, SimpleRV (X k)) :
    SimpleRV (mean X) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.measurable_sum _ (fun k _ => (hX k).1)).div_const _
  · apply ((Set.Finite.pi (fun k => (hX k).2.1)).image
      (fun v : Fin (n+1) → ℝ => (∑ k, v k) / ((n:ℝ) + 1))).subset
    rintro _ ⟨ω, rfl⟩
    exact ⟨fun k => X k ω, fun k _ => ⟨ω, rfl⟩, rfl⟩
  · intro ω
    exact ⟨le_mean (fun k => ((hX k).2.2 ω).1), mean_le (fun k => ((hX k).2.2 ω).2)⟩

/-! ### Lemma rmP:pool:pair for simple variables -/

section pair

variable {μ : Measure Ω} {S : Fin s → Set Ω}

lemma real_pairs_filter {X Z : Ω → ℝ} (hX : SimpleRV X) (hZ : SimpleRV Z) (ν : Measure Ω)
    [IsFiniteMeasure ν] (P : ℝ × ℝ → Prop) [DecidablePred P] :
    ν.real {ω | P (X ω, Z ω)} =
      ∑ p ∈ (hX.2.1.toFinset ×ˢ hZ.2.1.toFinset).filter P, ν.real {ω | X ω = p.1 ∧ Z ω = p.2} := by
  rw [← measureReal_biUnion_finset]
  · congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_product,
      Set.Finite.mem_toFinset, mem_range, exists_prop]
    constructor
    · intro h
      exact ⟨(X ω, Z ω), ⟨⟨⟨ω, rfl⟩, ⟨ω, rfl⟩⟩, h⟩, rfl, rfl⟩
    · rintro ⟨p, ⟨_, hp⟩, h1, h2⟩
      have : (X ω, Z ω) = p := Prod.ext h1 h2
      rw [this]; exact hp
  · intro p _ q _ hpq
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hpq (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
  · intro p _
    exact (hX.1 (measurableSet_singleton _)).inter (hZ.1 (measurableSet_singleton _))

theorem pair_prob (hP : CondProb μ S) {g : (Fin s → ℝ) → ℝ} (hg : SDist g) (hC : CStar g)
    {X Z : Ω → ℝ} (hX : SimpleRV X) (hZ : SimpleRV Z) (hJ : JC2 μ S X Z) {l : ℝ}
    (hl : l ∈ Icc (0:ℝ) 1) :
    rho μ S g (fun ω => l * X ω + (1 - l) * Z ω) ≤ l * rho μ S g X + (1 - l) * rho μ S g Z := by
  set R := hX.2.1.toFinset ×ˢ hZ.2.1.toFinset with hR
  set π : ℝ × ℝ → Fin s → ℝ := fun p j => (cond μ (S j)).real {ω | X ω = p.1 ∧ Z ω = p.2}
    with hπ
  have hsurv : ∀ l' t, surv μ S (fun ω => l' * X ω + (1 - l') * Z ω) t = Sv R π l' t := by
    intro l' t
    funext j
    have := hP j
    unfold surv Sv
    rw [Finset.sum_apply]
    exact real_pairs_filter hX hZ _ (fun p => t < wv l' p)
  have hrho : ∀ l', rho μ S g (fun ω => l' * X ω + (1 - l') * Z ω) = Fv g R π l' := by
    intro l'
    unfold rho Fv
    simp_rw [hsurv]
  have hX1 : X = fun ω => 1 * X ω + (1 - 1) * Z ω := by funext ω; ring
  have hZ0 : Z = fun ω => 0 * X ω + (1 - 0) * Z ω := by funext ω; ring
  have hA : Atoms R π := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hR, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
      obtain ⟨⟨ω, hω⟩, ⟨ω', hω'⟩⟩ := hp
      rw [← hω, ← hω']
      exact ⟨hX.2.2 ω, hZ.2.2 ω'⟩
    · intro p _ j
      exact measureReal_nonneg
    · intro j
      have := hP j
      have h := real_pairs_filter hX hZ (cond μ (S j)) (fun _ => True)
      rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at h
      simp only [hπ]
      rw [← h]
      simp
    · intro j
      have := hP j
      obtain ⟨m, M, hae, hlo, hhi⟩ := hJ j
      have hbad : cond μ (S j) {ω | ¬ (X ω ∈ Icc m M ∧ Z ω ∈ Icc m M)} = 0 := ae_iff.1 hae
      have hcharged : ∀ p : ℝ × ℝ, 0 < π p j → p.1 ∈ Icc m M ∧ p.2 ∈ Icc m M := by
        intro p hp
        by_contra hc
        have hsub : {ω | X ω = p.1 ∧ Z ω = p.2} ⊆ {ω | ¬ (X ω ∈ Icc m M ∧ Z ω ∈ Icc m M)} := by
          rintro ω ⟨h1, h2⟩ h3
          rw [h1, h2] at h3
          exact hc h3
        have h0 := measure_mono_null hsub hbad
        simp only [hπ, measureReal_def, h0, ENNReal.toReal_zero, lt_irrefl] at hp
      have hpos : ∀ x z : ℝ, cond μ (S j) {ω | X ω = x ∧ Z ω = z} ≠ 0 →
          (x, z) ∈ R ∧ 0 < π (x, z) j := by
        intro x z h
        obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero h
        refine ⟨?_, ?_⟩
        · rw [hR, Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
          exact ⟨⟨ω, hω.1⟩, ⟨ω, hω.2⟩⟩
        · exact ENNReal.toReal_pos h (measure_ne_top _ _)
      obtain ⟨εb, hεb, hgb⟩ := gap_above (hX.2.1.toFinset ∪ hZ.2.1.toFinset) m
      obtain ⟨εt, hεt, hgt⟩ := gap_below (hX.2.1.toFinset ∪ hZ.2.1.toFinset) M
      have memX : ∀ ω, X ω ∈ hX.2.1.toFinset ∪ hZ.2.1.toFinset := fun ω =>
        Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨ω, rfl⟩)
      have memZ : ∀ ω, Z ω ∈ hX.2.1.toFinset ∪ hZ.2.1.toFinset := fun ω =>
        Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨ω, rfl⟩)
      have hbot : cond μ (S j) {ω | X ω = m ∧ Z ω = m} ≠ 0 := by
        intro h0
        apply hlo εb hεb
        apply measure_mono_null _ (measure_union_null h0 hbad)
        rintro ω ⟨h1, h2⟩
        by_cases hgood : X ω ∈ Icc m M ∧ Z ω ∈ Icc m M
        · left
          exact ⟨le_antisymm (hgb _ (memX ω) h1) hgood.1.1,
            le_antisymm (hgb _ (memZ ω) h2) hgood.2.1⟩
        · right; exact hgood
      have htop : cond μ (S j) {ω | X ω = M ∧ Z ω = M} ≠ 0 := by
        intro h0
        apply hhi εt hεt
        apply measure_mono_null _ (measure_union_null h0 hbad)
        rintro ω ⟨h1, h2⟩
        by_cases hgood : X ω ∈ Icc m M ∧ Z ω ∈ Icc m M
        · left
          exact ⟨le_antisymm hgood.1.2 (hgt _ (memX ω) h1),
            le_antisymm hgood.2.2 (hgt _ (memZ ω) h2)⟩
        · right; exact hgood
      obtain ⟨hmR, hmπ⟩ := hpos m m hbot
      obtain ⟨hMR, hMπ⟩ := hpos M M htop
      refine ⟨m, M, fun p _ hp => ?_, hmR, hmπ, hMR, hMπ⟩
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hcharged p hp
      exact ⟨a1, a2, a3, a4⟩
  have e1 : rho μ S g X = Fv g R π 1 := by rw [← hrho 1, ← hX1]
  have e0 : rho μ S g Z = Fv g R π 0 := by rw [← hrho 0, ← hZ0]
  rw [hrho l, e1, e0]
  exact pair_finite hA hg hC hl

end pair

/-! ### Lemma rmP:pool:simpleJ -/

section simpleJ

variable {μ : Measure Ω} {S : Fin s → Set Ω}

lemma JC_tail {n : ℕ} {X : Fin (n+1) → Ω → ℝ} (hJ : JC μ S X) :
    JC μ S (fun k : Fin n => X k.succ) := by
  intro j
  obtain ⟨m, M, hae, hlo, hhi⟩ := hJ j
  refine ⟨m, M, hae.mono (fun ω h k => h k.succ), fun ε hε h0 => hlo ε hε ?_,
    fun ε hε h0 => hhi ε hε ?_⟩
  · have hsub : {ω | ∀ k : Fin (n+1), X k ω < m + ε} ⊆ {ω | ∀ k : Fin n, X k.succ ω < m + ε} :=
      fun ω h k => h k.succ
    exact measure_mono_null hsub h0
  · have hsub : {ω | ∀ k : Fin (n+1), M - ε < X k ω} ⊆ {ω | ∀ k : Fin n, M - ε < X k.succ ω} :=
      fun ω h k => h k.succ
    exact measure_mono_null hsub h0

lemma JC2_head_mean {n : ℕ} {X : Fin (n+2) → Ω → ℝ} (hJ : JC μ S X) :
    JC2 μ S (X 0) (mean (fun k : Fin (n+1) => X k.succ)) := by
  intro j
  obtain ⟨m, M, hae, hlo, hhi⟩ := hJ j
  refine ⟨m, M, hae.mono (fun ω h => ⟨h 0, le_mean (fun k => (h k.succ).1),
    mean_le (fun k => (h k.succ).2)⟩), fun ε hε h0 => hlo ε hε ?_, fun ε hε h0 => hhi ε hε ?_⟩
  · have hsub : {ω | ∀ k : Fin (n+2), X k ω < m + ε} ⊆
        {ω | X 0 ω < m + ε ∧ mean (fun k : Fin (n+1) => X k.succ) ω < m + ε} :=
      fun ω h => ⟨h 0, mean_lt (fun k => h k.succ)⟩
    exact measure_mono_null hsub h0
  · have hsub : {ω | ∀ k : Fin (n+2), M - ε < X k ω} ⊆
        {ω | M - ε < X 0 ω ∧ M - ε < mean (fun k : Fin (n+1) => X k.succ) ω} :=
      fun ω h => ⟨h 0, lt_mean (fun k => h k.succ)⟩
    exact measure_mono_null hsub h0

theorem simpleJ (hP : CondProb μ S) {g : (Fin s → ℝ) → ℝ} (hg : SDist g) (hC : CStar g) :
    ∀ (n : ℕ) (X : Fin (n+1) → Ω → ℝ), (∀ k, SimpleRV (X k)) → JC μ S X →
      rho μ S g (mean X) ≤ (∑ k, rho μ S g (X k)) / ((n:ℝ) + 1) := by
  intro n
  induction n with
  | zero =>
    intro X _ _
    have : mean X = X 0 := by funext ω; simp [mean]
    rw [this]; simp
  | succ n ih =>
    intro X hX hJ
    set Z := mean (fun k : Fin (n+1) => X k.succ) with hZdef
    set l : ℝ := 1 / ((n:ℝ) + 2) with hl
    have hl01 : l ∈ Icc (0:ℝ) 1 := by
      rw [hl]; constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hdec : mean X = fun ω => l * X 0 ω + (1 - l) * Z ω := by
      funext ω
      simp only [mean, hZdef, hl, Fin.sum_univ_succ]
      push_cast
      field_simp
      ring
    have hp := pair_prob hP hg hC (hX 0) (simple_mean (fun k => hX k.succ))
      (JC2_head_mean hJ) hl01
    have hih := ih (fun k => X k.succ) (fun k => hX k.succ) (JC_tail hJ)
    rw [hdec]
    refine le_trans hp ?_
    rw [Fin.sum_univ_succ]
    have hl1 : 0 ≤ 1 - l := by linarith [hl01.2]
    have := mul_le_mul_of_nonneg_left hih hl1
    have e : l * rho μ S g (X 0) + (1 - l) * ((∑ k : Fin (n+1), rho μ S g (X k.succ)) /
        ((n:ℝ) + 1)) = (rho μ S g (X 0) + ∑ k : Fin (n+1), rho μ S g (X k.succ)) /
        (((n+1 : ℕ) : ℝ) + 1) := by
      rw [hl]; push_cast; field_simp; ring
    linarith

end simpleJ

/-! ### Lemma rmP:pool:A (quantisation) -/

section contactJ

variable {μ : Measure Ω} {S : Fin s → Set Ω}

/-- the floor quantiser of mesh `δ` -/
def qz (δ x : ℝ) : ℝ := δ * ⌊x / δ⌋

lemma qz_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : qz δ x ≤ x := by
  unfold qz
  have := Int.floor_le (x / δ)
  rw [le_div_iff₀ hδ] at this
  linarith

lemma lt_qz_add {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : x < qz δ x + δ := by
  unfold qz
  have := Int.lt_floor_add_one (x / δ)
  rw [div_lt_iff₀ hδ] at this
  linarith

lemma qz_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (qz δ) := by
  intro x y h
  unfold qz
  apply mul_le_mul_of_nonneg_left _ hδ.le
  exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right h hδ.le)

lemma qz_qz {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : qz δ (qz δ x) = qz δ x := by
  unfold qz
  rw [mul_div_cancel_left₀ _ hδ.ne', Int.floor_intCast]

lemma qz_nonneg {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ qz δ x := by
  unfold qz
  have : (0:ℤ) ≤ ⌊x / δ⌋ := Int.floor_nonneg.2 (div_nonneg hx hδ.le)
  have : (0:ℝ) ≤ ⌊x / δ⌋ := by exact_mod_cast this
  positivity

lemma qz_simple {δ : ℝ} (hδ : 0 < δ) {X : Ω → ℝ} (hXm : Measurable X)
    (hX01 : ∀ ω, X ω ∈ Icc (0:ℝ) 1) : SimpleRV (fun ω => qz δ (X ω)) := by
  refine ⟨(qz_mono hδ).measurable.comp hXm, ?_, fun ω => ⟨qz_nonneg hδ (hX01 ω).1,
    le_trans (qz_le hδ _) (hX01 ω).2⟩⟩
  apply ((Finset.Icc (0:ℤ) ⌊1 / δ⌋).finite_toSet.image (fun i : ℤ => δ * i)).subset
  rintro _ ⟨ω, rfl⟩
  refine ⟨⌊X ω / δ⌋, ?_, rfl⟩
  rw [Finset.coe_Icc, mem_Icc]
  exact ⟨Int.floor_nonneg.2 (div_nonneg (hX01 ω).1 hδ.le),
    Int.floor_mono (div_le_div_of_nonneg_right (hX01 ω).2 hδ.le)⟩

/-- a mesh avoiding a countable set -/
lemma exists_good_mesh {B : Set ℝ} (hB : B.Countable) {δ0 : ℝ} (hδ0 : 0 < δ0) :
    ∃ δ ∈ Ioo 0 δ0, δ ∉ B := by
  by_contra h
  push Not at h
  have hsub : Ioo 0 δ0 ⊆ B := fun x hx => h x hx
  have h1 := measure_mono (μ := (volume : Measure ℝ)) hsub
  rw [hB.measure_zero, Real.volume_Ioo] at h1
  simp at h1
  linarith

theorem contactJensen (hP : CondProb μ S) {g : (Fin s → ℝ) → ℝ} (hg : SDist g) (hC : CStar g)
    (n : ℕ) (X : Fin (n+1) → Ω → ℝ) (hXm : ∀ k, Measurable (X k))
    (hX01 : ∀ k ω, X k ω ∈ Icc (0:ℝ) 1) (hJ : JC μ S X) :
    rho μ S g (mean X) ≤ (∑ k, rho μ S g (X k)) / ((n:ℝ) + 1) := by
  choose m M hae hlo hhi using hJ
  set B : Set ℝ := ⋃ j, Set.range (fun i : ℤ => M j / (i:ℝ)) with hB
  have hBc : B.Countable := Set.countable_iUnion (fun j => Set.countable_range _)
  have key : ∀ δ ∈ Ioo (0:ℝ) 1, δ ∉ B →
      rho μ S g (mean X) ≤ (∑ k, rho μ S g (X k)) / ((n:ℝ) + 1) + δ := by
    intro δ hδ hδB
    have hδ0 := hδ.1
    set X' : Fin (n+1) → Ω → ℝ := fun k ω => qz δ (X k ω) with hX'
    have hsimple : ∀ k, SimpleRV (X' k) := fun k => qz_simple hδ0 (hXm k) (hX01 k)
    have htopq : ∀ j, 0 < M j → qz δ (M j) < M j := by
      intro j hMj
      rcases lt_or_eq_of_le (qz_le hδ0 (M j)) with h | h
      · exact h
      · exfalso
        apply hδB
        rw [hB, mem_iUnion]
        refine ⟨j, ⌊M j / δ⌋, ?_⟩
        have hq : δ * (⌊M j / δ⌋ : ℝ) = M j := h
        have hne : (⌊M j / δ⌋ : ℝ) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hq; linarith
        simp only
        rw [div_eq_iff hne]
        linarith [hq]
    have hJ' : JC μ S X' := by
      intro j
      refine ⟨qz δ (m j), qz δ (M j), ?_, ?_, ?_⟩
      · exact (hae j).mono (fun ω h k => ⟨qz_mono hδ0 (h k).1, qz_mono hδ0 (h k).2⟩)
      · intro ε hε
        have hε' : 0 < δ * ((⌊m j / δ⌋ : ℝ) + 1) - m j := by
          have := Int.lt_floor_add_one (m j / δ)
          rw [div_lt_iff₀ hδ0] at this
          linarith
        intro h0
        apply hlo j _ hε'
        apply measure_mono_null _ h0
        intro ω hω k
        have h1 : X k ω < δ * ((⌊m j / δ⌋ : ℝ) + 1) := by linarith [hω k]
        have h2 : ⌊X k ω / δ⌋ ≤ ⌊m j / δ⌋ := by
          rw [← Int.lt_add_one_iff, Int.floor_lt]
          rw [div_lt_iff₀ hδ0]
          push_cast
          linarith
        have h3 : qz δ (X k ω) ≤ qz δ (m j) := by
          unfold qz
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hδ0.le
        show qz δ (X k ω) < qz δ (m j) + ε
        linarith
      · intro ε hε
        rcases le_or_gt (M j) 0 with hM0 | hM0
        · have := hP j
          have huniv : {ω | ∀ k, qz δ (M j) - ε < X' k ω} = univ := by
            ext ω
            simp only [mem_ofPred_eq, mem_univ, iff_true]
            intro k
            have a1 := qz_le hδ0 (M j)
            have a2 := qz_nonneg hδ0 (hX01 k ω).1
            show qz δ (M j) - ε < qz δ (X k ω)
            linarith
          rw [huniv, measure_univ]
          exact one_ne_zero
        · have hq := htopq j hM0
          intro h0
          apply hhi j (M j - qz δ (M j)) (by linarith)
          apply measure_mono_null _ h0
          intro ω hω k
          have h1 : qz δ (M j) < X k ω := by linarith [hω k]
          have h2 : qz δ (M j) ≤ qz δ (X k ω) := by
            have := qz_mono hδ0 h1.le
            rwa [qz_qz hδ0] at this
          show qz δ (M j) - ε < qz δ (X k ω)
          linarith
    have s1 : rho μ S g (mean X) ≤ rho μ S g (mean X') + δ := by
      apply rho_le_add hP hg hδ0.le
      intro j
      refine Eventually.of_forall (fun ω => ?_)
      simp only [mean, hX']
      have : ∑ k, X k ω ≤ ∑ k, (qz δ (X k ω) + δ) :=
        Finset.sum_le_sum (fun k _ => (lt_qz_add hδ0 _).le)
      rw [Finset.sum_add_distrib] at this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast at this
      rw [div_le_iff₀ (by positivity)]
      rw [add_mul, div_mul_cancel₀ _ (by positivity)]
      linarith
    have s2 := simpleJ hP hg hC n X' hsimple hJ'
    have s3 : ∀ k, rho μ S g (X' k) ≤ rho μ S g (X k) :=
      fun k => rho_mono hP hg (fun ω => qz_le hδ0 _)
    have s4 : (∑ k, rho μ S g (X' k)) / ((n:ℝ) + 1) ≤ (∑ k, rho μ S g (X k)) / ((n:ℝ) + 1) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun k _ => s3 k)) (by positivity)
    linarith
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨δ, hδ, hδB⟩ := exists_good_mesh hBc (lt_min hε one_pos)
  have := key δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩ hδB
  have : δ < ε := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  linarith

end contactJ

end RMPoolSuff
