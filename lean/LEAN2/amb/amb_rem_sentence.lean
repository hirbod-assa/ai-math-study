import Mathlib

/-!
Claim amb:rem:sentence (APPROACH/claims/amb.tex): a published sentence on α-maxmin.

Mathematical content of the remark (the reading of a published sentence is not a mathematical statement):
(a) with C = T = {p ∈ Δ : p_k ≤ 1/2} the three-event insensitivity index is -1/2 for every weight
(so a negative value occurs for a closed convex set of priors); (b) for ε-contamination sets and for sets
given by lower bounds on the three events one has d_k = 0, hence a_ins = 1 - Σℓ_k ≥ 0.

Lean statements: (a) `T4a.item3_T` (copied from F623, proved there) with `Tset_isCompact`, `Tset_convex`;
(b) `T4a.Sentence.lower_bounds` and `T4a.Sentence.contamination` (any finite S, any partition into three
nonempty events, any weight). The justification in the proofs file takes d_k = 0 from the literature;
here it is proved.

Definitions: `Simplex`, `pr`, `Plow`, `Pup`, `ains`, `dd` from LP-F F623_AlphaMaxminIndex.lean. Lower-bound
set: {p ∈ Δ : p(E_k) ≥ b_k}, b_k ≥ 0, Σ b_k ≤ 1. ε-contamination: {(1-ε)Q + εR : R ∈ Δ}, ε ∈ [0,1], Q ∈ Δ.
-/

set_option linter.all false

open Finset

namespace LPF.T4a

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- the probability simplex Δ ⊆ ℝ^S -/
def Simplex (S : Type*) [Fintype S] : Set (S → ℝ) := {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}

/-- p(E) -/
def pr (p : S → ℝ) (E : Finset S) : ℝ := ∑ s ∈ E, p s

/-- lower envelope P_*(E) -/
noncomputable def Plow (C : Set (S → ℝ)) (E : Finset S) : ℝ := sInf ((fun p => pr p E) '' C)
/-- upper envelope P^*(E) -/
noncomputable def Pup (C : Set (S → ℝ)) (E : Finset S) : ℝ := sSup ((fun p => pr p E) '' C)

/-- matching probability under alpha-maxmin with weight a -/
noncomputable def mE (a : ℝ) (C : Set (S → ℝ)) (E : Finset S) : ℝ := a * Plow C E + (1 - a) * Pup C E

/-- BHSW insensitivity index of the three-cell design -/
noncomputable def ains (a : ℝ) (C : Set (S → ℝ)) (E1 E2 E3 : Finset S) : ℝ :=
  let ms := (mE a C E1 + mE a C E2 + mE a C E3) / 3
  let mc := (mE a C (univ \ E1) + mE a C (univ \ E2) + mE a C (univ \ E3)) / 3
  3 * (1/3 - (mc - ms))

section Envelopes

variable {C : Set (S → ℝ)} (hC : C ⊆ Simplex S) (hne : C.Nonempty)
include hC

lemma pr_nonneg {p : S → ℝ} (hp : p ∈ C) (E : Finset S) : 0 ≤ pr p E :=
  Finset.sum_nonneg (fun s _ => (hC hp).1 s)

lemma pr_le_one {p : S → ℝ} (hp : p ∈ C) (E : Finset S) : pr p E ≤ 1 := by
  have h := (hC hp).2
  have : pr p E ≤ ∑ s, p s :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun s _ _ => (hC hp).1 s)
  linarith

lemma bddB (E : Finset S) : BddBelow ((fun p => pr p E) '' C) :=
  ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact pr_nonneg hC hp E⟩

lemma bddA (E : Finset S) : BddAbove ((fun p => pr p E) '' C) :=
  ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact pr_le_one hC hp E⟩

lemma low_le {p : S → ℝ} (hp : p ∈ C) (E : Finset S) : Plow C E ≤ pr p E :=
  csInf_le (bddB hC E) ⟨p, hp, rfl⟩

lemma le_up {p : S → ℝ} (hp : p ∈ C) (E : Finset S) : pr p E ≤ Pup C E :=
  le_csSup (bddA hC E) ⟨p, hp, rfl⟩

include hne

lemma le_low_of (E : Finset S) (c : ℝ) (h : ∀ p ∈ C, c ≤ pr p E) : c ≤ Plow C E :=
  le_csInf (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

lemma up_le_of (E : Finset S) (c : ℝ) (h : ∀ p ∈ C, pr p E ≤ c) : Pup C E ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

lemma low_nonneg (E : Finset S) : 0 ≤ Plow C E :=
  le_low_of hC hne E 0 (fun p hp => pr_nonneg hC hp E)

/-- complements: `P^*(S \ E) = 1 - P_*(E)` -/
lemma up_compl (E : Finset S) : Pup C (univ \ E) = 1 - Plow C E := by
  have hc : ∀ p ∈ C, pr p (univ \ E) = 1 - pr p E := by
    intro p hp
    have h := (hC hp).2
    have := Finset.sum_sdiff (f := p) (subset_univ E)
    unfold pr; linarith
  apply le_antisymm
  · apply up_le_of hC hne; intro p hp; rw [hc p hp]; linarith [low_le hC hp E]
  · have : 1 - Pup C (univ \ E) ≤ Plow C E := by
      apply le_low_of hC hne; intro p hp; have := le_up hC hp (univ \ E); rw [hc p hp] at this
      linarith
    linarith

/-- complements: `P_*(S \ E) = 1 - P^*(E)` -/
lemma low_compl (E : Finset S) : Plow C (univ \ E) = 1 - Pup C E := by
  have hc : ∀ p ∈ C, pr p (univ \ E) = 1 - pr p E := by
    intro p hp
    have h := (hC hp).2
    have := Finset.sum_sdiff (f := p) (subset_univ E)
    unfold pr; linarith
  apply le_antisymm
  · have : Pup C E ≤ 1 - Plow C (univ \ E) := by
      apply up_le_of hC hne; intro p hp; have := low_le hC hp (univ \ E); rw [hc p hp] at this
      linarith
    linarith
  · apply le_low_of hC hne; intro p hp; rw [hc p hp]; linarith [le_up hC hp E]

end Envelopes

section Partition

variable {C : Set (S → ℝ)} (hC : C ⊆ Simplex S) (hne : C.Nonempty)
  {E1 E2 E3 : Finset S} (h12 : Disjoint E1 E2) (h13 : Disjoint E1 E3) (h23 : Disjoint E2 E3)
  (hcov : E1 ∪ E2 ∪ E3 = univ)

/-- the numbers `d_k` -/
noncomputable def dd (C : Set (S → ℝ)) (Ei Ej : Finset S) : ℝ := Plow C (Ei ∪ Ej) - Plow C Ei - Plow C Ej

include h12 h13 h23 hcov

lemma compl1 : univ \ E1 = E2 ∪ E3 := by
  rw [← hcov]; ext x; simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h, hx⟩; tauto
  · rintro (h | h)
    · exact ⟨Or.inl (Or.inr h), fun h1 => Finset.disjoint_left.mp h12 h1 h⟩
    · exact ⟨Or.inr h, fun h1 => Finset.disjoint_left.mp h13 h1 h⟩

lemma compl2 : univ \ E2 = E1 ∪ E3 := by
  rw [← hcov]; ext x; simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h, hx⟩; tauto
  · rintro (h | h)
    · exact ⟨Or.inl (Or.inl h), fun h1 => Finset.disjoint_left.mp h12 h h1⟩
    · exact ⟨Or.inr h, fun h1 => Finset.disjoint_left.mp h23 h1 h⟩

lemma compl3 : univ \ E3 = E1 ∪ E2 := by
  rw [← hcov]; ext x; simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h, hx⟩; tauto
  · rintro (h | h)
    · exact ⟨Or.inl (Or.inl h), fun h1 => Finset.disjoint_left.mp h13 h h1⟩
    · exact ⟨Or.inl (Or.inr h), fun h1 => Finset.disjoint_left.mp h23 h h1⟩

include hC hne

/-- **Item (1), first expression**: `a_ins = Σu + Σl - 2`, for every `a`. -/
theorem item1_formula (a : ℝ) :
    ains a C E1 E2 E3 = (Pup C E1 + Pup C E2 + Pup C E3) + (Plow C E1 + Plow C E2 + Plow C E3) - 2 := by
  unfold ains mE
  simp only
  rw [up_compl hC hne, up_compl hC hne, up_compl hC hne, low_compl hC hne, low_compl hC hne,
    low_compl hC hne]
  ring

/-- the index does not depend on `a` -/
theorem item1_indep_a (a b : ℝ) : ains a C E1 E2 E3 = ains b C E1 E2 E3 := by
  rw [item1_formula hC hne h12 h13 h23 hcov a, item1_formula hC hne h12 h13 h23 hcov b]

/-- **Item (1), second expression**: `a_ins = 1 - Σl - Σd`. -/
theorem item1_formula_d (a : ℝ) :
    ains a C E1 E2 E3 = 1 - (Plow C E1 + Plow C E2 + Plow C E3)
      - (dd C E2 E3 + dd C E1 E3 + dd C E1 E2) := by
  rw [item1_formula hC hne h12 h13 h23 hcov a]
  unfold dd
  rw [← compl1 h12 h13 h23 hcov, ← compl2 h12 h13 h23 hcov, ← compl3 h12 h13 h23 hcov,
    low_compl hC hne, low_compl hC hne, low_compl hC hne]
  ring

omit h12 h13 hcov in
/-- `d_k ≥ 0` -/
theorem d_nonneg : 0 ≤ dd C E2 E3 := by
  unfold dd
  have : Plow C E2 + Plow C E3 ≤ Plow C (E2 ∪ E3) := by
    apply le_low_of hC hne; intro p hp
    have e : pr p (E2 ∪ E3) = pr p E2 + pr p E3 := Finset.sum_union h23
    rw [e]; linarith [low_le hC hp E2, low_le hC hp E3]
  linarith

omit h12 h13 h23 hcov in
lemma pair_bound (Ei Ej Ek : Finset S) (hij : Disjoint Ei Ej) (hik : Disjoint Ei Ek)
    (hjk : Disjoint Ej Ek) (hc : Ei ∪ Ej ∪ Ek = univ) :
    1 - Plow C Ei ≤ Pup C Ej + Pup C Ek ∧ Pup C Ei ≤ 1 - Plow C Ej - Plow C Ek := by
  have hsum : ∀ p ∈ C, pr p Ei + pr p Ej + pr p Ek = 1 := by
    intro p hp
    have h := (hC hp).2
    unfold pr
    rw [← Finset.sum_union hij, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hik, hjk⟩), hc]
    exact h
  constructor
  · have : 1 - Pup C Ej - Pup C Ek ≤ Plow C Ei := by
      apply le_low_of hC hne; intro p hp
      linarith [hsum p hp, le_up hC hp Ej, le_up hC hp Ek]
    linarith
  · apply up_le_of hC hne; intro p hp
    linarith [hsum p hp, low_le hC hp Ej, low_le hC hp Ek]

/-- **Item (2), lower bound** `-1/2 ≤ a_ins`. -/
theorem item2_lower (a : ℝ) : -1/2 ≤ ains a C E1 E2 E3 := by
  rw [item1_formula hC hne h12 h13 h23 hcov a]
  have b1 := (pair_bound hC hne E1 E2 E3 h12 h13 h23 hcov).1
  have b2 := (pair_bound hC hne E2 E1 E3 h12.symm h23 h13 (by rw [← hcov]; ext; simp; tauto)).1
  have b3 := (pair_bound hC hne E3 E1 E2 h13.symm h23.symm h12 (by rw [← hcov]; ext; simp; tauto)).1
  have := low_nonneg hC hne E1; have := low_nonneg hC hne E2; have := low_nonneg hC hne E3
  linarith

/-- **Item (2), upper bound** `a_ins ≤ 1`. -/
theorem item2_upper (a : ℝ) : ains a C E1 E2 E3 ≤ 1 := by
  rw [item1_formula hC hne h12 h13 h23 hcov a]
  have b1 := (pair_bound hC hne E1 E2 E3 h12 h13 h23 hcov).2
  have b2 := (pair_bound hC hne E2 E1 E3 h12.symm h23 h13 (by rw [← hcov]; ext; simp; tauto)).2
  have b3 := (pair_bound hC hne E3 E1 E2 h13.symm h23.symm h12 (by rw [← hcov]; ext; simp; tauto)).2
  have := low_nonneg hC hne E1; have := low_nonneg hC hne E2; have := low_nonneg hC hne E3
  linarith

/-- **Item (4)**: `a_ins < 0` iff `Σl + Σd > 1`. -/
theorem item4 (a : ℝ) : ains a C E1 E2 E3 < 0 ↔
    (Plow C E1 + Plow C E2 + Plow C E3) + (dd C E2 E3 + dd C E1 E3 + dd C E1 E2) > 1 := by
  rw [item1_formula_d hC hne h12 h13 h23 hcov a]
  constructor <;> intro h <;> linarith

end Partition

/-! ### Item (3): three states, the states as cells -/

section Three

/-- `T = {p ∈ Δ : p_k ≤ 1/2 ∀ k}` -/
def Tset : Set (Fin 3 → ℝ) := {p | p ∈ Simplex (Fin 3) ∧ ∀ k, p k ≤ 1/2}

/-- the uniform vector (1/3,1/3,1/3) -/
noncomputable def cen : Fin 3 → ℝ := fun _ => 1/3

/-- `C_t = (1-t){(1/3,1/3,1/3)} + tT` -/
def Ct (t : ℝ) : Set (Fin 3 → ℝ) := (fun q => (1 - t) • cen + t • q) '' Tset

/-- ε-contamination set `{(1-ε)Q + εR : R ∈ Δ}` -/
def Ceps (ε : ℝ) (Q : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  (fun R => (1 - ε) • Q + ε • R) '' Simplex (Fin 3)

lemma simplex_isClosed : IsClosed (Simplex (Fin 3)) := by
  have h1 : IsClosed {p : Fin 3 → ℝ | ∀ s, 0 ≤ p s} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun s => isClosed_le continuous_const (continuous_apply s))
  have h2 : IsClosed {p : Fin 3 → ℝ | ∑ s, p s = 1} :=
    isClosed_eq (continuous_finsetSum _ (fun s _ => continuous_apply s)) continuous_const
  exact h1.inter h2

lemma simplex_isCompact : IsCompact (Simplex (Fin 3)) := by
  apply Metric.isCompact_of_isClosed_isBounded simplex_isClosed
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun p hp => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 s)]
  have := Finset.single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ s)
  linarith [hp.2]

lemma Tset_isCompact : IsCompact Tset := by
  have : Tset = Simplex (Fin 3) ∩ {p | ∀ k, p k ≤ 1/2} := rfl
  rw [this]
  apply simplex_isCompact.inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun s => isClosed_le (continuous_apply s) continuous_const)

lemma Tset_convex : Convex ℝ Tset := by
  rintro p ⟨⟨hp0, hp1⟩, hp2⟩ q ⟨⟨hq0, hq1⟩, hq2⟩ a b ha hb hab
  refine ⟨⟨fun s => ?_, ?_⟩, fun k => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hp0 s; have := hq0 s; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp1, hq1]; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hp2 k; have := hq2 k; nlinarith

lemma simplex_convex : Convex ℝ (Simplex (Fin 3)) := by
  rintro p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ a b ha hb hab
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hp0 s; have := hq0 s; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp1, hq1]; linarith

lemma affine_image_convex {K : Set (Fin 3 → ℝ)} (hK : Convex ℝ K) (z : Fin 3 → ℝ) (t : ℝ) :
    Convex ℝ ((fun q => z + t • q) '' K) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  refine ⟨a • p + b • q, hK hp hq ha hb hab, ?_⟩
  funext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this; ring

lemma Ct_closed (t : ℝ) : IsClosed (Ct t) :=
  (Tset_isCompact.image (by fun_prop)).isClosed

lemma Ct_convex (t : ℝ) : Convex ℝ (Ct t) :=
  affine_image_convex Tset_convex _ t

lemma Ceps_closed (ε : ℝ) (Q : Fin 3 → ℝ) : IsClosed (Ceps ε Q) :=
  (simplex_isCompact.image (by fun_prop)).isClosed

lemma Ceps_convex (ε : ℝ) (Q : Fin 3 → ℝ) : Convex ℝ (Ceps ε Q) :=
  affine_image_convex simplex_convex _ ε

/-- three explicit points of `T` with `q_k = 0` and with `q_k = 1/2` -/
noncomputable def vzero (k : Fin 3) : Fin 3 → ℝ := fun s => if s = k then 0 else 1/2
noncomputable def vhalf (k : Fin 3) : Fin 3 → ℝ := fun s => if s = k then 1/2 else
  if s = k + 1 then 1/2 else 0

lemma vzero_mem (k : Fin 3) : vzero k ∈ Tset := by
  refine ⟨⟨fun s => ?_, ?_⟩, fun s => ?_⟩
  · unfold vzero; split_ifs <;> norm_num
  · fin_cases k <;> norm_num [vzero, Fin.sum_univ_three]
  · unfold vzero; split_ifs <;> norm_num

lemma vhalf_mem (k : Fin 3) : vhalf k ∈ Tset := by
  refine ⟨⟨fun s => ?_, ?_⟩, fun s => ?_⟩
  · unfold vhalf; split_ifs <;> norm_num
  · fin_cases k <;> norm_num [vhalf, Fin.sum_univ_three]
  · unfold vhalf; split_ifs <;> norm_num

lemma Ct_sub (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Ct t ⊆ Simplex (Fin 3) := by
  rintro _ ⟨q, ⟨⟨hq0, hq1⟩, _⟩, rfl⟩
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cen]
    have := hq0 s; have : 0 ≤ 1 - t := by linarith
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cen, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq1]
    norm_num [Fin.sum_univ_three]

lemma Ct_ne (t : ℝ) : (Ct t).Nonempty := ⟨_, ⟨vzero 0, vzero_mem 0, rfl⟩⟩

lemma pr_single (p : Fin 3 → ℝ) (k : Fin 3) : pr p {k} = p k := by simp [pr]

lemma Ct_low (t : ℝ) (ht0 : 0 ≤ t) (k : Fin 3) : Plow (Ct t) {k} = (1 - t) / 3 := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨_, ⟨vzero k, vzero_mem k, rfl⟩, ?_⟩
    simp only [pr_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cen, vzero, ↓reduceIte]; ring
  · rintro _ ⟨_, ⟨q, ⟨⟨hq0, _⟩, _⟩, rfl⟩, rfl⟩
    simp only [pr_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cen]
    have := hq0 k; nlinarith

lemma Ct_up (t : ℝ) (ht0 : 0 ≤ t) (k : Fin 3) : Pup (Ct t) {k} = (1 - t) / 3 + t / 2 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨_, ⟨vhalf k, vhalf_mem k, rfl⟩, ?_⟩
    simp only [pr_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cen, vhalf, ↓reduceIte]; ring
  · rintro _ ⟨_, ⟨q, ⟨_, hq2⟩, rfl⟩, rfl⟩
    simp only [pr_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cen]
    have := hq2 k; nlinarith

lemma sing_disj (i j : Fin 3) (h : i ≠ j) : Disjoint ({i} : Finset (Fin 3)) {j} := by
  simpa using h

lemma sing_cov : ({0} ∪ {1} ∪ {2} : Finset (Fin 3)) = univ := by decide

/-- **Item (3), the sets `C_t`**: `a_ins = -t/2` for `t ∈ [0,1]`, every `a`. -/
theorem item3_Ct (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : ℝ) :
    ains a (Ct t) {0} {1} {2} = -t / 2 := by
  rw [item1_formula (Ct_sub t ht0 ht1) (Ct_ne t) (sing_disj 0 1 (by decide))
    (sing_disj 0 2 (by decide)) (sing_disj 1 2 (by decide)) sing_cov a]
  rw [Ct_up t ht0, Ct_up t ht0, Ct_up t ht0, Ct_low t ht0, Ct_low t ht0, Ct_low t ht0]
  ring

/-- **Item (3), `C = T`** gives `-1/2` for every `a` (T = C_1). -/
theorem item3_T (a : ℝ) : Ct 1 = Tset ∧ ains a Tset {0} {1} {2} = -1/2 := by
  have e : Ct 1 = Tset := by
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩; convert hq using 1; funext s; simp
    · intro hp; exact ⟨p, hp, by funext s; simp⟩
  refine ⟨e, ?_⟩
  rw [← e, item3_Ct 1 zero_le_one le_rfl a]

lemma Ceps_sub (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (Q : Fin 3 → ℝ) (hQ : Q ∈ Simplex (Fin 3)) :
    Ceps ε Q ⊆ Simplex (Fin 3) := by
  rintro _ ⟨R, ⟨hR0, hR1⟩, rfl⟩
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hR0 s; have := hQ.1 s; have : 0 ≤ 1 - ε := by linarith
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hR1, hQ.2]; ring

/-- point masses -/
noncomputable def δ (j : Fin 3) : Fin 3 → ℝ := fun s => if s = j then 1 else 0

lemma δ_mem (j : Fin 3) : δ j ∈ Simplex (Fin 3) := by
  refine ⟨fun s => ?_, ?_⟩
  · unfold δ; split_ifs <;> norm_num
  · simp [δ]

lemma Ceps_low (ε : ℝ) (hε0 : 0 ≤ ε) (Q : Fin 3 → ℝ) (k : Fin 3) :
    Plow (Ceps ε Q) {k} = (1 - ε) * Q k := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨_, ⟨δ (k + 1), δ_mem _, rfl⟩, ?_⟩
    have : k ≠ k + 1 := by fin_cases k <;> decide
    simp only [pr_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ, if_neg this]; ring
  · rintro _ ⟨_, ⟨R, ⟨hR0, _⟩, rfl⟩, rfl⟩
    simp only [pr_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hR0 k; nlinarith

lemma Ceps_up (ε : ℝ) (hε0 : 0 ≤ ε) (Q : Fin 3 → ℝ) (k : Fin 3) :
    Pup (Ceps ε Q) {k} = (1 - ε) * Q k + ε := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨_, ⟨δ k, δ_mem _, rfl⟩, ?_⟩
    simp only [pr_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ, ↓reduceIte]; ring
  · rintro _ ⟨_, ⟨R, ⟨hR0, hR1⟩, rfl⟩, rfl⟩
    simp only [pr_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : R k ≤ 1 := by
      have := Finset.single_le_sum (f := R) (fun j _ => hR0 j) (mem_univ k); linarith
    nlinarith

/-- **Item (3), ε-contamination**: `a_ins = ε` for `ε ∈ [0,1]`, every `Q ∈ Δ`, every `a`. -/
theorem item3_eps (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (Q : Fin 3 → ℝ) (hQ : Q ∈ Simplex (Fin 3))
    (a : ℝ) : ains a (Ceps ε Q) {0} {1} {2} = ε := by
  rw [item1_formula (Ceps_sub ε hε0 hε1 Q hQ) ⟨_, ⟨Q, hQ, rfl⟩⟩ (sing_disj 0 1 (by decide))
    (sing_disj 0 2 (by decide)) (sing_disj 1 2 (by decide)) sing_cov a]
  rw [Ceps_up ε hε0, Ceps_up ε hε0, Ceps_up ε hε0, Ceps_low ε hε0, Ceps_low ε hε0, Ceps_low ε hε0]
  have h := hQ.2; simp only [Fin.sum_univ_three] at h
  linear_combination (2 - 2 * ε) * h

/-- **Item (3), all values**: every `v ∈ [-1/2, 1]` is the index of some nonempty closed convex
`C ⊆ Δ` on three states (cells = states), for every `a`. -/
theorem item3_all_values (v : ℝ) (hv0 : -1/2 ≤ v) (hv1 : v ≤ 1) :
    ∃ C : Set (Fin 3 → ℝ), C ⊆ Simplex (Fin 3) ∧ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      ∀ a : ℝ, ains a C {0} {1} {2} = v := by
  rcases le_or_gt v 0 with h | h
  · refine ⟨Ct (-2 * v), Ct_sub _ (by linarith) (by linarith), Ct_ne _, Ct_closed _, Ct_convex _,
      fun a => ?_⟩
    rw [item3_Ct _ (by linarith) (by linarith) a]; ring
  · refine ⟨Ceps v cen, Ceps_sub v h.le hv1 cen ?_, ⟨_, ⟨cen, ?_, rfl⟩⟩, Ceps_closed _ _,
      Ceps_convex _ _, fun a => item3_eps v h.le hv1 cen ?_ a⟩ <;>
    · refine ⟨fun s => by norm_num [cen], ?_⟩; norm_num [cen, Fin.sum_univ_three]

end Three

end LPF.T4a


namespace LPF.T4a.Sentence

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def pm (x : S) : S → ℝ := fun s => if s = x then 1 else 0

lemma pr_pm (x : S) (E : Finset S) : pr (pm x) E = if x ∈ E then 1 else 0 := by
  unfold pr pm; rw [sum_ite_eq']

lemma pm_mem (x : S) : pm x ∈ Simplex S := by
  refine ⟨fun s => by unfold pm; split_ifs <;> norm_num, ?_⟩
  unfold pm; rw [sum_ite_eq']; simp

lemma low_eq (C : Set (S → ℝ)) (E : Finset S) (c : ℝ) (h1 : ∀ p ∈ C, c ≤ pr p E)
    (h2 : ∃ p ∈ C, pr p E = c) : Plow C E = c := by
  apply IsLeast.csInf_eq
  obtain ⟨p, hp, e⟩ := h2
  exact ⟨⟨p, hp, e⟩, by rintro _ ⟨q, hq, rfl⟩; exact h1 q hq⟩

def LB (E1 E2 E3 : Finset S) (b1 b2 b3 : ℝ) : Set (S → ℝ) :=
  {p | p ∈ Simplex S ∧ b1 ≤ pr p E1 ∧ b2 ≤ pr p E2 ∧ b3 ≤ pr p E3}

section
variable (E1 E2 E3 : Finset S) (h12 : Disjoint E1 E2) (h13 : Disjoint E1 E3) (h23 : Disjoint E2 E3)
  (hcov : E1 ∪ E2 ∪ E3 = univ) (n1 : E1.Nonempty) (n2 : E2.Nonempty) (n3 : E3.Nonempty)
include h12 h13 h23 hcov n1 n2 n3

theorem lower_bounds (b1 b2 b3 : ℝ) (p1 : 0 ≤ b1) (p2 : 0 ≤ b2) (p3 : 0 ≤ b3) (hs : b1 + b2 + b3 ≤ 1)
    (a : ℝ) :
    dd (LB E1 E2 E3 b1 b2 b3) E2 E3 = 0 ∧ dd (LB E1 E2 E3 b1 b2 b3) E1 E3 = 0 ∧
    dd (LB E1 E2 E3 b1 b2 b3) E1 E2 = 0 ∧
    ains a (LB E1 E2 E3 b1 b2 b3) E1 E2 E3 = 1 - (b1 + b2 + b3) ∧
    0 ≤ ains a (LB E1 E2 E3 b1 b2 b3) E1 E2 E3 := by
  set C := LB E1 E2 E3 b1 b2 b3 with hC
  obtain ⟨e1, he1⟩ := n1
  obtain ⟨e2, he2⟩ := n2
  obtain ⟨e3, he3⟩ := n3
  have m12 : e1 ∉ E2 := Finset.disjoint_left.mp h12 he1
  have m13 : e1 ∉ E3 := Finset.disjoint_left.mp h13 he1
  have m21 : e2 ∉ E1 := Finset.disjoint_right.mp h12 he2
  have m23 : e2 ∉ E3 := Finset.disjoint_left.mp h23 he2
  have m31 : e3 ∉ E1 := Finset.disjoint_right.mp h13 he3
  have m32 : e3 ∉ E2 := Finset.disjoint_right.mp h23 he3
  -- the points x e1 + y e2 + z e3
  set P : ℝ → ℝ → ℝ → (S → ℝ) := fun x y z s => x * pm e1 s + y * pm e2 s + z * pm e3 s with hP
  have prP : ∀ (x y z : ℝ) (E : Finset S), pr (P x y z) E
      = x * pr (pm e1) E + y * pr (pm e2) E + z * pr (pm e3) E := by
    intro x y z E
    unfold pr; simp only [hP, sum_add_distrib, ← mul_sum]
  have v1 : ∀ x y z, pr (P x y z) E1 = x := fun x y z => by
    rw [prP, pr_pm, pr_pm, pr_pm, if_pos he1, if_neg m21, if_neg m31]; ring
  have v2 : ∀ x y z, pr (P x y z) E2 = y := fun x y z => by
    rw [prP, pr_pm, pr_pm, pr_pm, if_neg m12, if_pos he2, if_neg m32]; ring
  have v3 : ∀ x y z, pr (P x y z) E3 = z := fun x y z => by
    rw [prP, pr_pm, pr_pm, pr_pm, if_neg m13, if_neg m23, if_pos he3]; ring
  have mem : ∀ x y z, b1 ≤ x → b2 ≤ y → b3 ≤ z → x + y + z = 1 → P x y z ∈ C := by
    intro x y z a1 a2 a3 s
    refine ⟨⟨fun t => ?_, ?_⟩, by rw [v1]; exact a1, by rw [v2]; exact a2, by rw [v3]; exact a3⟩
    · simp only [hP]
      have h := fun (w : S) => (pm_mem w).1 t
      have := mul_nonneg (p1.trans a1) (h e1)
      have := mul_nonneg (p2.trans a2) (h e2)
      have := mul_nonneg (p3.trans a3) (h e3)
      linarith
    · have : ∑ t, P x y z t = pr (P x y z) univ := rfl
      rw [this, prP, pr_pm, pr_pm, pr_pm, if_pos (mem_univ _), if_pos (mem_univ _),
        if_pos (mem_univ _)]; linarith
  have hsub : C ⊆ Simplex S := fun p hp => hp.1
  have hne : C.Nonempty := ⟨_, mem b1 b2 (1 - b1 - b2) le_rfl le_rfl (by linarith) (by ring)⟩
  have l1 : Plow C E1 = b1 := low_eq _ _ _ (fun p hp => hp.2.1)
    ⟨_, mem b1 (1 - b1 - b3) b3 le_rfl (by linarith) le_rfl (by ring), v1 _ _ _⟩
  have l2 : Plow C E2 = b2 := low_eq _ _ _ (fun p hp => hp.2.2.1)
    ⟨_, mem (1 - b2 - b3) b2 b3 (by linarith) le_rfl le_rfl (by ring), v2 _ _ _⟩
  have l3 : Plow C E3 = b3 := low_eq _ _ _ (fun p hp => hp.2.2.2)
    ⟨_, mem (1 - b2 - b3) b2 b3 (by linarith) le_rfl le_rfl (by ring), v3 _ _ _⟩
  have un : ∀ (p : S → ℝ) (A B : Finset S), Disjoint A B → pr p (A ∪ B) = pr p A + pr p B :=
    fun p A B h => sum_union h
  have l23 : Plow C (E2 ∪ E3) = b2 + b3 := low_eq _ _ _
    (fun p hp => by rw [un p _ _ h23]; linarith [hp.2.2.1, hp.2.2.2])
    ⟨_, mem (1 - b2 - b3) b2 b3 (by linarith) le_rfl le_rfl (by ring), by rw [un _ _ _ h23, v2, v3]⟩
  have l13 : Plow C (E1 ∪ E3) = b1 + b3 := low_eq _ _ _
    (fun p hp => by rw [un p _ _ h13]; linarith [hp.2.1, hp.2.2.2])
    ⟨_, mem b1 (1 - b1 - b3) b3 le_rfl (by linarith) le_rfl (by ring), by rw [un _ _ _ h13, v1, v3]⟩
  have l12 : Plow C (E1 ∪ E2) = b1 + b2 := low_eq _ _ _
    (fun p hp => by rw [un p _ _ h12]; linarith [hp.2.1, hp.2.2.1])
    ⟨_, mem b1 b2 (1 - b1 - b2) le_rfl le_rfl (by linarith) (by ring), by rw [un _ _ _ h12, v1, v2]⟩
  have d1 : dd C E2 E3 = 0 := by unfold dd; rw [l23, l2, l3]; ring
  have d2 : dd C E1 E3 = 0 := by unfold dd; rw [l13, l1, l3]; ring
  have d3 : dd C E1 E2 = 0 := by unfold dd; rw [l12, l1, l2]; ring
  have f := item1_formula_d hsub hne h12 h13 h23 hcov a
  rw [d1, d2, d3, l1, l2, l3] at f
  refine ⟨d1, d2, d3, by rw [f]; ring, by rw [f]; linarith⟩

theorem contamination (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (Q : S → ℝ) (hQ : Q ∈ Simplex S) (a : ℝ) :
    let C := (fun R : S → ℝ => fun s => (1 - ε) * Q s + ε * R s) '' Simplex S
    dd C E2 E3 = 0 ∧ dd C E1 E3 = 0 ∧ dd C E1 E2 = 0 ∧
    ains a C E1 E2 E3 = 1 - (1 - ε) * (pr Q E1 + pr Q E2 + pr Q E3) ∧ 0 ≤ ains a C E1 E2 E3 := by
  intro C
  have e0 : 0 ≤ 1 - ε := by linarith
  have prm : ∀ (R : S → ℝ) (E : Finset S),
      pr (fun s => (1 - ε) * Q s + ε * R s) E = (1 - ε) * pr Q E + ε * pr R E := by
    intro R E; unfold pr; rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hsub : C ⊆ Simplex S := by
    rintro _ ⟨R, hR, rfl⟩
    refine ⟨fun s => add_nonneg (mul_nonneg e0 (hQ.1 s)) (mul_nonneg hε0 (hR.1 s)), ?_⟩
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hQ.2, hR.2]; ring
  have hne : C.Nonempty := ⟨_, Q, hQ, rfl⟩
  have low : ∀ E : Finset S, (∃ x, x ∉ E) → Plow C E = (1 - ε) * pr Q E := by
    rintro E ⟨x, hx⟩
    apply low_eq
    · rintro _ ⟨R, hR, rfl⟩
      rw [prm]
      have : 0 ≤ pr R E := sum_nonneg (fun s _ => hR.1 s)
      nlinarith
    · refine ⟨_, ⟨pm x, pm_mem x, rfl⟩, ?_⟩
      rw [prm, pr_pm, if_neg hx]; ring
  obtain ⟨e1, he1⟩ := n1
  obtain ⟨e2, he2⟩ := n2
  obtain ⟨e3, he3⟩ := n3
  have l1 := low E1 ⟨e2, Finset.disjoint_right.mp h12 he2⟩
  have l2 := low E2 ⟨e1, Finset.disjoint_left.mp h12 he1⟩
  have l3 := low E3 ⟨e1, Finset.disjoint_left.mp h13 he1⟩
  have l23 := low (E2 ∪ E3) ⟨e1, by
    rw [mem_union, not_or]; exact ⟨Finset.disjoint_left.mp h12 he1, Finset.disjoint_left.mp h13 he1⟩⟩
  have l13 := low (E1 ∪ E3) ⟨e2, by
    rw [mem_union, not_or]; exact ⟨Finset.disjoint_right.mp h12 he2, Finset.disjoint_left.mp h23 he2⟩⟩
  have l12 := low (E1 ∪ E2) ⟨e3, by
    rw [mem_union, not_or]; exact ⟨Finset.disjoint_right.mp h13 he3, Finset.disjoint_right.mp h23 he3⟩⟩
  have un : ∀ (p : S → ℝ) (A B : Finset S), Disjoint A B → pr p (A ∪ B) = pr p A + pr p B :=
    fun p A B h => sum_union h
  have d1 : dd C E2 E3 = 0 := by unfold dd; rw [l23, l2, l3, un _ _ _ h23]; ring
  have d2 : dd C E1 E3 = 0 := by unfold dd; rw [l13, l1, l3, un _ _ _ h13]; ring
  have d3 : dd C E1 E2 = 0 := by unfold dd; rw [l12, l1, l2, un _ _ _ h12]; ring
  have f := item1_formula_d hsub hne h12 h13 h23 hcov a
  rw [d1, d2, d3, l1, l2, l3] at f
  have tot : pr Q E1 + pr Q E2 + pr Q E3 = 1 := by
    rw [← un Q _ _ h12, ← un Q _ _ (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), hcov]
    exact hQ.2
  refine ⟨d1, d2, d3, by rw [f]; ring, ?_⟩
  rw [f]
  have : (1 - ε) * pr Q E1 + (1 - ε) * pr Q E2 + (1 - ε) * pr Q E3 = 1 - ε := by
    linear_combination (1 - ε) * tot
  linarith
end

end LPF.T4a.Sentence

#print axioms LPF.T4a.Sentence.lower_bounds
#print axioms LPF.T4a.Sentence.contamination
#print axioms LPF.T4a.item3_T
#print axioms LPF.T4a.Tset_isCompact
#print axioms LPF.T4a.Tset_convex

