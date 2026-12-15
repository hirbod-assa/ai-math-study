import amb_thm_band_pentA
set_option linter.all false
open Finset Matrix
namespace AmbThree
open Amb

noncomputable section

def qx : Fin 6 → ℝ := ![1/6, 1/6, 2/6, 3/6, 3/6, 2/6]
def qy : Fin 6 → ℝ := ![2/6, 3/6, 3/6, 2/6, 1/6, 1/6]
def qz : Fin 6 → ℝ := ![3/6, 2/6, 1/6, 1/6, 2/6, 3/6]
/-- the six marginal vectors = permutations of (1/6,1/3,1/2), in cyclic (hexagon) order -/
def Q (k : Fin 6) : Fin 3 → ℝ := ![qx k, qy k, qz k]
def Q6 : Finset (Fin 3 → ℝ) := Finset.univ.image Q
def C3 : Set (Fin 3 → ℝ) := convexHull ℝ (Q6 : Set (Fin 3 → ℝ))

lemma mem_Q6 {w : Fin 3 → ℝ} : w ∈ Q6 ↔ ∃ k, Q k = w := by simp [Q6]
lemma Q_mem (k : Fin 6) : Q k ∈ Q6 := mem_Q6.2 ⟨k, rfl⟩

lemma Q_std (k : Fin 6) : Q k ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun t => ?_, ?_⟩
  · fin_cases t <;> fin_cases k <;> simp [Q, qx, qy, qz] <;> norm_num
  · fin_cases k <;> simp [Q, qx, qy, qz, Fin.sum_univ_succ] <;> norm_num

lemma C3_sub : C3 ⊆ stdSimplex ℝ (Fin 3) :=
  convexHull_min (fun w hw => by obtain ⟨k, rfl⟩ := mem_Q6.1 hw; exact Q_std k)
    (convex_stdSimplex ℝ _)
lemma C3_cpt : IsCompact C3 := Q6.finite_toSet.isCompact_convexHull ℝ
lemma C3_conv : Convex ℝ C3 := convex_convexHull ℝ _
lemma C3_ne : C3.Nonempty := AmbPent.hull_ne ⟨Q 0, Q_mem 0⟩

/-- the Choquet integral of the capacity `v(i) = 1/6`, `v(ij) = 1/2`, written as `min_{C3}`;
`ceu_layer` below shows it is the layer-cake formula of the document -/
def ceu : (Fin 3 → ℝ) → ℝ := Imm 1 C3

lemma ceu_IB : IB ceu := Imm_IB C3_cpt C3_ne C3_sub 1 (by norm_num) (by norm_num)

lemma ceu_eq (φ : Fin 3 → ℝ) (k : Fin 6) (h : ∀ j, Q k ⬝ᵥ φ ≤ Q j ⬝ᵥ φ) : ceu φ = Q k ⬝ᵥ φ := by
  have s : supp C3 (-φ) = -(Q k ⬝ᵥ φ) :=
    AmbPent.supp_hull_eq (Q_mem k) (by rw [dotProduct_neg]) (fun w hw => by
      obtain ⟨j, rfl⟩ := mem_Q6.1 hw; rw [dotProduct_neg]; linarith [h j])
  unfold ceu Imm; rw [s]; ring

lemma ceu_le (φ : Fin 3 → ℝ) (k : Fin 6) : ceu φ ≤ Q k ⬝ᵥ φ := by
  have := le_supp C3_cpt (subset_convexHull ℝ _ (Q_mem k) : Q k ∈ C3) (-φ)
  rw [dotProduct_neg] at this
  unfold ceu Imm; linarith

/-- vertex values -/
def y (φ : Fin 3 → ℝ) (k : Fin 6) : ℝ := Q k ⬝ᵥ φ

lemma y_eq (φ : Fin 3 → ℝ) (k : Fin 6) :
    y φ k = qx k * φ 0 + qy k * φ 1 + qz k * φ 2 := by
  rw [y, AmbPent.dot3]; rfl

set_option maxHeartbeats 1000000 in
/-- layer-cake form of the Choquet integral: for `φ_a ≥ φ_b ≥ φ_c` (distinct labels)
`ceu φ = φ_c + (φ_b-φ_c) v(ab) + (φ_a-φ_b) v(a)` with `v(ab) = 1/2`, `v(a) = 1/6`. -/
theorem ceu_layer (φ : Fin 3 → ℝ) (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : φ b ≤ φ a) (h2 : φ c ≤ φ b) :
    ceu φ = φ c + (φ b - φ c) * (1/2) + (φ a - φ b) * (1/6) := by
  have key : ∀ k : Fin 6, (∀ j, y φ k ≤ y φ j) → ceu φ = y φ k := fun k h => ceu_eq φ k h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc hac <;> simp at h1 h2 ⊢
  · rw [key 0 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 1 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 5 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 4 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 2 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith
  · rw [key 3 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> linarith)]
    simp only [y_eq, qx, qy, qz]; norm_num; linarith


/-! ### the revealed set, the bets, the band -/

lemma anti3 (k : Fin 6) : Antipodal Q6 (Q k) (Q (k + 3)) := by
  refine ⟨Q_mem k, Q_mem _, Q (k + 3),
    AmbPent.umax_of_strict Q6 _ _ (Q_mem k) (fun w hw hne => ?_),
    AmbPent.umax_of_strict Q6 _ _ (Q_mem _) (fun w hw hne => ?_)⟩
  all_goals
    obtain ⟨j, rfl⟩ := mem_Q6.1 hw
    fin_cases k <;> fin_cases j
  all_goals
    first
      | exact absurd rfl hne
      | (simp [AmbPent.dot3, Q, qx, qy, qz]; norm_num)

theorem Cset_ceu : Cset ceu = C3 := by
  have e1 := (clarke_one C3_cpt C3_ne C3_conv C3_sub 1 (by norm_num) (by norm_num)).1
  have e2 := clarke_two Q6 1
  change Cset (Imm 1 C3) = _
  rw [e1]
  change Da 1 (convexHull ℝ (Q6 : Set (Fin 3 → ℝ))) = convexHull ℝ (Q6 : Set (Fin 3 → ℝ))
  rw [e2]
  apply subset_antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro g ⟨p, q, ⟨pm, qm, _⟩, rfl⟩
    have : (1:ℝ) • p + (1 - 1 : ℝ) • q = p := by simp
    rw [this]; exact subset_convexHull ℝ _ pm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro g hg
    obtain ⟨k, rfl⟩ := mem_Q6.1 hg
    exact subset_convexHull ℝ _ ⟨Q k, Q (k + 3), anti3 k, by simp⟩

lemma ceu_neg (φ : Fin 3 → ℝ) : ceu φ = -supp C3 (-φ) := by unfold ceu Imm; ring
lemma one0 : Amb.one ({0} : Finset (Fin 3)) = ![1, 0, 0] := by
  funext t; fin_cases t <;> simp [Amb.one]
lemma one1 : Amb.one ({1} : Finset (Fin 3)) = ![0, 1, 0] := by
  funext t; fin_cases t <;> simp [Amb.one]
lemma one2 : Amb.one ({2} : Finset (Fin 3)) = ![0, 0, 1] := by
  funext t; fin_cases t <;> simp [Amb.one]
lemma one01 : Amb.one ({0, 1} : Finset (Fin 3)) = ![1, 1, 0] := by
  funext t; fin_cases t <;> simp [Amb.one]
lemma one02 : Amb.one ({0, 2} : Finset (Fin 3)) = ![1, 0, 1] := by
  funext t; fin_cases t <;> simp [Amb.one]
lemma one12 : Amb.one ({1, 2} : Finset (Fin 3)) = ![0, 1, 1] := by
  funext t; fin_cases t <;> simp [Amb.one]
lemma bet0 : ceu (Amb.one ({0} : Finset (Fin 3))) = (1/6) := by
  rw [one0, ceu_eq _ 0 (fun j => by fin_cases j <;> simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)]
  simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num
lemma bet1 : ceu (Amb.one ({1} : Finset (Fin 3))) = (1/6) := by
  rw [one1, ceu_eq _ 4 (fun j => by fin_cases j <;> simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)]
  simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num
lemma bet2 : ceu (Amb.one ({2} : Finset (Fin 3))) = (1/6) := by
  rw [one2, ceu_eq _ 2 (fun j => by fin_cases j <;> simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)]
  simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num
lemma bet01 : ceu (Amb.one ({0, 1} : Finset (Fin 3))) = (1/2) := by
  rw [one01, ceu_eq _ 5 (fun j => by fin_cases j <;> simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)]
  simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num
lemma bet02 : ceu (Amb.one ({0, 2} : Finset (Fin 3))) = (1/2) := by
  rw [one02, ceu_eq _ 1 (fun j => by fin_cases j <;> simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)]
  simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num
lemma bet12 : ceu (Amb.one ({1, 2} : Finset (Fin 3))) = (1/2) := by
  rw [one12, ceu_eq _ 3 (fun j => by fin_cases j <;> simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)]
  simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num

lemma Lb_ge {I : (Fin 3 → ℝ) → ℝ} (h : IB I) (φ : Fin 3 → ℝ) :
    -supp (Cset I) (-φ) ≤ Lb I (Inter_ne (by simp)) φ := by
  have hne := Inter_ne (S := Fin 3) (by simp)
  obtain ⟨A, hA⟩ := id hne
  have : -supp (Kge I A) (-φ) ≤ Lb I hne φ := le_sup' (fun A => -supp (Kge I A) (-φ)) hA
  have h2 : supp (Kge I A) (-φ) ≤ supp (Cset I) (-φ) :=
    supp_le (Kge_prop h A).2.2.1 (fun p hp => le_supp h.C_compact hp.1 _)
  linarith

/-- weak duality for `K_A^-` -/
lemma supp_Kle_le3 (A : Finset (Fin 3)) (t : ℝ) (ht : 0 ≤ t) (φ : Fin 3 → ℝ) (r : ℝ)
    (h : ∀ j : Fin 6, y φ j - t * (Q j ⬝ᵥ Amb.one A) + t * ceu (Amb.one A) ≤ r) :
    supp (Kle ceu A) φ ≤ r := by
  refine supp_le (Kle_prop ceu_IB A).2.2.1 (fun p hp => ?_)
  obtain ⟨hp1, hp2⟩ := hp
  rw [Cset_ceu] at hp1
  have := AmbPent.hull_dot_le (V := Q6) (φ := φ - t • Amb.one A) (r := r - t * ceu (Amb.one A))
    (fun w hw => by
      obtain ⟨j, rfl⟩ := mem_Q6.1 hw
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have := h j
      change Q j ⬝ᵥ φ - t * (Q j ⬝ᵥ Amb.one A) ≤ r - t * ceu (Amb.one A)
      change y φ j - t * (Q j ⬝ᵥ Amb.one A) + t * ceu (Amb.one A) ≤ r at this
      have e : y φ j = Q j ⬝ᵥ φ := rfl
      linarith) p hp1
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
  have h2 : p ⬝ᵥ Amb.one A ≤ ceu (Amb.one A) := hp2
  nlinarith [mul_le_mul_of_nonneg_left h2 ht]

lemma Q_dot_one (j : Fin 6) (A : Finset (Fin 3)) : Q j ⬝ᵥ Amb.one A = ∑ i ∈ A, Q j i := by
  simp [dotProduct, Amb.one, Finset.sum_ite_mem]

lemma edge0 (φ : Fin 3 → ℝ) : supp (Kle ceu {0}) φ ≤ max (y φ 0) (y φ 1) := by
  set M := max (y φ 0) (y φ 1) with hM
  have e1 : y φ 0 ≤ M := le_max_left _ _
  have e2 : y φ 1 ≤ M := le_max_right _ _
  obtain ⟨T, hT0, t1, t2, t3, t4⟩ : ∃ T : ℝ, 0 ≤ T ∧ (y φ 2 - M) / (1/6) ≤ T ∧ (y φ 3 - M) / (1/3) ≤ T ∧ (y φ 4 - M) / (1/3) ≤ T ∧ (y φ 5 - M) / (1/6) ≤ T :=
    ⟨max 0 (max (max ((y φ 2 - M) / (1/6)) ((y φ 3 - M) / (1/3))) (max ((y φ 4 - M) / (1/3)) ((y φ 5 - M) / (1/6)))), le_max_left _ _,
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine supp_Kle_le3 _ T hT0 φ M (fun j => ?_)
  rw [bet0, Q_dot_one]
  fin_cases j <;> simp [Q, qx, qy, qz, Finset.sum_insert] <;> norm_num <;> linarith

lemma edge1 (φ : Fin 3 → ℝ) : supp (Kle ceu {0, 2}) φ ≤ max (y φ 1) (y φ 2) := by
  set M := max (y φ 1) (y φ 2) with hM
  have e1 : y φ 1 ≤ M := le_max_left _ _
  have e2 : y φ 2 ≤ M := le_max_right _ _
  obtain ⟨T, hT0, t1, t2, t3, t4⟩ : ∃ T : ℝ, 0 ≤ T ∧ (y φ 0 - M) / (1/6) ≤ T ∧ (y φ 3 - M) / (1/6) ≤ T ∧ (y φ 4 - M) / (1/3) ≤ T ∧ (y φ 5 - M) / (1/3) ≤ T :=
    ⟨max 0 (max (max ((y φ 0 - M) / (1/6)) ((y φ 3 - M) / (1/6))) (max ((y φ 4 - M) / (1/3)) ((y φ 5 - M) / (1/3)))), le_max_left _ _,
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine supp_Kle_le3 _ T hT0 φ M (fun j => ?_)
  rw [bet02, Q_dot_one]
  fin_cases j <;> simp [Q, qx, qy, qz, Finset.sum_insert] <;> norm_num <;> linarith

lemma edge2 (φ : Fin 3 → ℝ) : supp (Kle ceu {2}) φ ≤ max (y φ 2) (y φ 3) := by
  set M := max (y φ 2) (y φ 3) with hM
  have e1 : y φ 2 ≤ M := le_max_left _ _
  have e2 : y φ 3 ≤ M := le_max_right _ _
  obtain ⟨T, hT0, t1, t2, t3, t4⟩ : ∃ T : ℝ, 0 ≤ T ∧ (y φ 0 - M) / (1/3) ≤ T ∧ (y φ 1 - M) / (1/6) ≤ T ∧ (y φ 4 - M) / (1/6) ≤ T ∧ (y φ 5 - M) / (1/3) ≤ T :=
    ⟨max 0 (max (max ((y φ 0 - M) / (1/3)) ((y φ 1 - M) / (1/6))) (max ((y φ 4 - M) / (1/6)) ((y φ 5 - M) / (1/3)))), le_max_left _ _,
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine supp_Kle_le3 _ T hT0 φ M (fun j => ?_)
  rw [bet2, Q_dot_one]
  fin_cases j <;> simp [Q, qx, qy, qz, Finset.sum_insert] <;> norm_num <;> linarith

lemma edge3 (φ : Fin 3 → ℝ) : supp (Kle ceu {1, 2}) φ ≤ max (y φ 3) (y φ 4) := by
  set M := max (y φ 3) (y φ 4) with hM
  have e1 : y φ 3 ≤ M := le_max_left _ _
  have e2 : y φ 4 ≤ M := le_max_right _ _
  obtain ⟨T, hT0, t1, t2, t3, t4⟩ : ∃ T : ℝ, 0 ≤ T ∧ (y φ 0 - M) / (1/3) ≤ T ∧ (y φ 1 - M) / (1/3) ≤ T ∧ (y φ 2 - M) / (1/6) ≤ T ∧ (y φ 5 - M) / (1/6) ≤ T :=
    ⟨max 0 (max (max ((y φ 0 - M) / (1/3)) ((y φ 1 - M) / (1/3))) (max ((y φ 2 - M) / (1/6)) ((y φ 5 - M) / (1/6)))), le_max_left _ _,
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine supp_Kle_le3 _ T hT0 φ M (fun j => ?_)
  rw [bet12, Q_dot_one]
  fin_cases j <;> simp [Q, qx, qy, qz, Finset.sum_insert] <;> norm_num <;> linarith

lemma edge4 (φ : Fin 3 → ℝ) : supp (Kle ceu {1}) φ ≤ max (y φ 4) (y φ 5) := by
  set M := max (y φ 4) (y φ 5) with hM
  have e1 : y φ 4 ≤ M := le_max_left _ _
  have e2 : y φ 5 ≤ M := le_max_right _ _
  obtain ⟨T, hT0, t1, t2, t3, t4⟩ : ∃ T : ℝ, 0 ≤ T ∧ (y φ 0 - M) / (1/6) ≤ T ∧ (y φ 1 - M) / (1/3) ≤ T ∧ (y φ 2 - M) / (1/3) ≤ T ∧ (y φ 3 - M) / (1/6) ≤ T :=
    ⟨max 0 (max (max ((y φ 0 - M) / (1/6)) ((y φ 1 - M) / (1/3))) (max ((y φ 2 - M) / (1/3)) ((y φ 3 - M) / (1/6)))), le_max_left _ _,
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine supp_Kle_le3 _ T hT0 φ M (fun j => ?_)
  rw [bet1, Q_dot_one]
  fin_cases j <;> simp [Q, qx, qy, qz, Finset.sum_insert] <;> norm_num <;> linarith

lemma edge5 (φ : Fin 3 → ℝ) : supp (Kle ceu {0, 1}) φ ≤ max (y φ 5) (y φ 0) := by
  set M := max (y φ 5) (y φ 0) with hM
  have e1 : y φ 5 ≤ M := le_max_left _ _
  have e2 : y φ 0 ≤ M := le_max_right _ _
  obtain ⟨T, hT0, t1, t2, t3, t4⟩ : ∃ T : ℝ, 0 ≤ T ∧ (y φ 1 - M) / (1/6) ≤ T ∧ (y φ 2 - M) / (1/3) ≤ T ∧ (y φ 3 - M) / (1/3) ≤ T ∧ (y φ 4 - M) / (1/6) ≤ T :=
    ⟨max 0 (max (max ((y φ 1 - M) / (1/6)) ((y φ 2 - M) / (1/3))) (max ((y φ 3 - M) / (1/3)) ((y φ 4 - M) / (1/6)))), le_max_left _ _,
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine supp_Kle_le3 _ T hT0 φ M (fun j => ?_)
  rw [bet01, Q_dot_one]
  fin_cases j <;> simp [Q, qx, qy, qz, Finset.sum_insert] <;> norm_num <;> linarith

end
end AmbThree
