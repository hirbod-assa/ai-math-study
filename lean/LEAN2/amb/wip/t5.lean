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
      | (simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)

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

/-! ### U = second smallest vertex value -/

lemma hne3 : (Amb.Inter (Fin 3)).Nonempty := Inter_ne (by simp)

/-- the upper functional of the band for the Choquet functional -/
def Ubc : (Fin 3 → ℝ) → ℝ := Ub ceu hne3

/-- minimum over the six edges of the hexagon of the larger endpoint value -/
def edgemin (φ : Fin 3 → ℝ) : ℝ :=
  min (min (min (max (y φ 0) (y φ 1)) (max (y φ 1) (y φ 2)))
    (min (max (y φ 2) (y φ 3)) (max (y φ 3) (y φ 4))))
    (min (max (y φ 4) (y φ 5)) (max (y φ 5) (y φ 0)))

lemma mem_edge {A : Finset (Fin 3)} (j : Fin 6) (hj : Q j ⬝ᵥ Amb.one A = ceu (Amb.one A)) :
    Q j ∈ Kle ceu A := by
  refine ⟨?_, hj.le⟩
  rw [Cset_ceu]; exact subset_convexHull ℝ _ (Q_mem j)

lemma ge_edge {A : Finset (Fin 3)} (a b : Fin 6) (ha : Q a ⬝ᵥ Amb.one A = ceu (Amb.one A))
    (hb : Q b ⬝ᵥ Amb.one A = ceu (Amb.one A)) (φ : Fin 3 → ℝ) :
    max (y φ a) (y φ b) ≤ supp (Kle ceu A) φ :=
  max_le (le_supp (Kle_prop ceu_IB A).1 (mem_edge a ha) φ) (le_supp (Kle_prop ceu_IB A).1 (mem_edge b hb) φ)

theorem Ubc_eq_edgemin (φ : Fin 3 → ℝ) : Ubc φ = edgemin φ := by
  have mI : ∀ A, A ∈ Amb.Inter (Fin 3) → Ubc φ ≤ supp (Kle ceu A) φ := fun A hA =>
    inf'_le (fun A => supp (Kle ceu A) φ) hA
  apply le_antisymm
  · have h0 := (mI {0} (AmbPent.mem_Inter.2 (by simp))).trans (edge0 φ)
    have h1 := (mI {0, 2} (AmbPent.mem_Inter.2 (by simp))).trans (edge1 φ)
    have h2 := (mI {2} (AmbPent.mem_Inter.2 (by simp))).trans (edge2 φ)
    have h3 := (mI {1, 2} (AmbPent.mem_Inter.2 (by simp))).trans (edge3 φ)
    have h4 := (mI {1} (AmbPent.mem_Inter.2 (by simp))).trans (edge4 φ)
    have h5 := (mI {0, 1} (AmbPent.mem_Inter.2 (by simp))).trans (edge5 φ)
    unfold edgemin
    simp only [le_min_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> assumption
  · show edgemin φ ≤ (Amb.Inter (Fin 3)).inf' hne3 (fun A => supp (Kle ceu A) φ)
    refine (Finset.le_inf'_iff _ _).2 (fun A hA => ?_)
    have key : ∀ (a b : Fin 6), (Q a ⬝ᵥ Amb.one A = ceu (Amb.one A)) →
        (Q b ⬝ᵥ Amb.one A = ceu (Amb.one A)) → max (y φ a) (y φ b) ≤ supp (Kle ceu A) φ :=
      fun a b ha hb => ge_edge a b ha hb φ
    rcases AmbPent.mem_Inter.1 hA with rfl | rfl | rfl | rfl | rfl | rfl
    · have := key 0 1 (by rw [bet0, one0]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
        (by rw [bet0, one0]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
      refine le_trans ?_ this
      unfold edgemin; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · have := key 4 5 (by rw [bet1, one1]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
        (by rw [bet1, one1]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
      refine le_trans ?_ this
      unfold edgemin; exact (min_le_right _ _).trans (min_le_left _ _)
    · have := key 2 3 (by rw [bet2, one2]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
        (by rw [bet2, one2]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
      refine le_trans ?_ this
      unfold edgemin; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · have := key 5 0 (by rw [bet01, one01]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
        (by rw [bet01, one01]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
      refine le_trans ?_ this
      unfold edgemin; exact (min_le_right _ _).trans (min_le_right _ _)
    · have := key 1 2 (by rw [bet02, one02]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
        (by rw [bet02, one02]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
      refine le_trans ?_ this
      unfold edgemin; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · have := key 3 4 (by rw [bet12, one12]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
        (by rw [bet12, one12]; simp [AmbPent.dot3, Q, qx, qy, qz] <;> norm_num)
      refine le_trans ?_ this
      unfold edgemin; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
lemma yv0 (φ : Fin 3 → ℝ) : y φ 0 = (1/6) * φ 0 + (1/3) * φ 1 + (1/2) * φ 2 := by
  rw [y_eq]; norm_num [qx, qy, qz]
lemma yv1 (φ : Fin 3 → ℝ) : y φ 1 = (1/6) * φ 0 + (1/2) * φ 1 + (1/3) * φ 2 := by
  rw [y_eq]; norm_num [qx, qy, qz]
lemma yv2 (φ : Fin 3 → ℝ) : y φ 2 = (1/3) * φ 0 + (1/2) * φ 1 + (1/6) * φ 2 := by
  rw [y_eq]; norm_num [qx, qy, qz]
lemma yv3 (φ : Fin 3 → ℝ) : y φ 3 = (1/2) * φ 0 + (1/3) * φ 1 + (1/6) * φ 2 := by
  rw [y_eq]; norm_num [qx, qy, qz]
lemma yv4 (φ : Fin 3 → ℝ) : y φ 4 = (1/2) * φ 0 + (1/6) * φ 1 + (1/3) * φ 2 := by
  rw [y_eq]; norm_num [qx, qy, qz]
lemma yv5 (φ : Fin 3 → ℝ) : y φ 5 = (1/3) * φ 0 + (1/6) * φ 1 + (1/2) * φ 2 := by
  rw [y_eq]; norm_num [qx, qy, qz]

set_option maxHeartbeats 4000000 in
/-- every pair of distinct vertices has a larger value at least `edgemin`: the two smallest vertex
values are adjacent on the hexagon -/
theorem edgemin_le_pair (φ : Fin 3 → ℝ) (a b : Fin 6) (hab : a ≠ b) :
    edgemin φ ≤ max (y φ a) (y φ b) := by
  by_contra hc
  push Not at hc
  simp only [edgemin, lt_min_iff, lt_max_iff, max_lt_iff] at hc
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4, h5⟩ := hc
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | exact absurd rfl hab
    | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] at h0 h1 h2 h3 h4 h5
       rcases h0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;> (try linarith) <;>
       rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> (try linarith) <;>
       rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> (try linarith) <;>
       rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;> (try linarith) <;>
       rcases h4 with ⟨h4a, h4b⟩ | ⟨h4a, h4b⟩ <;> (try linarith) <;>
       rcases h5 with ⟨h5a, h5b⟩ | ⟨h5a, h5b⟩ <;> linarith)

/-- the number of the pairs: `s2 φ` = minimum over pairs of distinct vertices of the larger value,
i.e. the second smallest of the six vertex values -/
def s2 (φ : Fin 3 → ℝ) : ℝ :=
  (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 ≠ p.2)).inf' ⟨(0, 1), by simp⟩
    (fun p => max (y φ p.1) (y φ p.2))

theorem s2_eq_edgemin (φ : Fin 3 → ℝ) : s2 φ = edgemin φ := by
  apply le_antisymm
  · have hp : ∀ a b : Fin 6, a ≠ b → s2 φ ≤ max (y φ a) (y φ b) := fun a b hab =>
      inf'_le (fun p : Fin 6 × Fin 6 => max (y φ p.1) (y φ p.2))
        (by simp [hab] : (a, b) ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 ≠ p.2))
    unfold edgemin
    simp only [le_min_iff]
    refine ⟨⟨⟨hp 0 1 (by decide), hp 1 2 (by decide)⟩, hp 2 3 (by decide), hp 3 4 (by decide)⟩,
      hp 4 5 (by decide), hp 5 0 (by decide)⟩
  · refine (Finset.le_inf'_iff _ _).2 (fun p hp => ?_)
    exact edgemin_le_pair φ p.1 p.2 (by simpa using hp)

theorem Ubc_eq_s2 (φ : Fin 3 → ℝ) : Ubc φ = s2 φ := by
  rw [Ubc_eq_edgemin, s2_eq_edgemin]

lemma ceu_min (φ : Fin 3 → ℝ) : ∃ k, ceu φ = y φ k ∧ ∀ j, y φ k ≤ y φ j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 6)) (y φ) ⟨0, by simp⟩
  exact ⟨k, ceu_eq φ k (fun j => hk j (Finset.mem_univ j)), fun j => hk j (Finset.mem_univ j)⟩

lemma em0 (φ : Fin 3 → ℝ) : edgemin φ ≤ max (y φ 0) (y φ 1) := by
  unfold edgemin; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
lemma em1 (φ : Fin 3 → ℝ) : edgemin φ ≤ max (y φ 1) (y φ 2) := by
  unfold edgemin; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
lemma em2 (φ : Fin 3 → ℝ) : edgemin φ ≤ max (y φ 2) (y φ 3) := by
  unfold edgemin; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
lemma em3 (φ : Fin 3 → ℝ) : edgemin φ ≤ max (y φ 3) (y φ 4) := by
  unfold edgemin; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
lemma em4 (φ : Fin 3 → ℝ) : edgemin φ ≤ max (y φ 4) (y φ 5) := by
  unfold edgemin; exact (min_le_right _ _).trans (min_le_left _ _)
lemma em5 (φ : Fin 3 → ℝ) : edgemin φ ≤ max (y φ 5) (y φ 0) := by
  unfold edgemin; exact (min_le_right _ _).trans (min_le_right _ _)

lemma edgemin_gt (φ : Fin 3 → ℝ) (m : ℝ)
    (h0 : m < y φ 0 ∨ m < y φ 1) (h1 : m < y φ 1 ∨ m < y φ 2) (h2 : m < y φ 2 ∨ m < y φ 3)
    (h3 : m < y φ 3 ∨ m < y φ 4) (h4 : m < y φ 4 ∨ m < y φ 5) (h5 : m < y φ 5 ∨ m < y φ 0) :
    m < edgemin φ := by
  unfold edgemin
  simp only [lt_min_iff, lt_max_iff]
  exact ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4, h5⟩

/-- `U = CEU` exactly when two coordinates of `φ` coincide -/
theorem strict_iff (φ : Fin 3 → ℝ) :
    ceu φ < Ubc φ ↔ (φ 0 ≠ φ 1 ∧ φ 1 ≠ φ 2 ∧ φ 0 ≠ φ 2) := by
  rw [Ubc_eq_edgemin]
  constructor
  · intro h
    by_contra hc
    refine absurd h (not_lt.2 ?_)
    have tie : φ 0 = φ 1 ∨ φ 1 = φ 2 ∨ φ 0 = φ 2 := by
      by_contra c; push Not at c; exact hc ⟨c.1, c.2.1, c.2.2⟩
    have key : ∀ k : Fin 6, (∀ j, y φ k ≤ y φ j) → ceu φ = y φ k := fun k h => ceu_eq φ k h
    rcases tie with t | t | t
    · rcases le_total (φ 2) (φ 0) with c | c
      · have e := key 2 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em2 φ
        have h3 : y φ 3 = y φ 2 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h3, max_self] at this; exact this
      · have e := key 0 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em5 φ
        have h5 : y φ 5 = y φ 0 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h5, max_self] at this; exact this
    · rcases le_total (φ 1) (φ 0) with c | c
      · have e := key 0 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em0 φ
        have h1 : y φ 1 = y φ 0 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h1, max_self] at this; exact this
      · have e := key 3 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em3 φ
        have h4 : y φ 4 = y φ 3 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h4, max_self] at this; exact this
    · rcases le_total (φ 0) (φ 1) with c | c
      · have e := key 1 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em1 φ
        have h2 : y φ 2 = y φ 1 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h2, max_self] at this; exact this
      · have e := key 4 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em4 φ
        have h5 : y φ 5 = y φ 4 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h5, max_self] at this; exact this
  · rintro ⟨h01, h12, h02⟩
    have key : ∀ k : Fin 6, (∀ j, y φ k ≤ y φ j) → ceu φ = y φ k := fun k h => ceu_eq φ k h
    -- the unique minimiser, by the ordering of the coordinates
    have go : ∀ k : Fin 6, (∀ j, y φ k ≤ y φ j) →
        (∀ j, j ≠ k → y φ k < y φ j) → ceu φ < edgemin φ := by
      intro k hmin hs
      rw [key k hmin]
      have hk := hs
      have hk' : ∀ a b : Fin 6, a ≠ b → y φ k < y φ a ∨ y φ k < y φ b := by
        intro a b hab
        by_cases ha : a = k
        · exact Or.inr (hs b (by rintro rfl; exact hab ha.symm))
        · exact Or.inl (hs a ha)
      exact edgemin_gt φ _ (hk' 0 1 (by decide)) (hk' 1 2 (by decide)) (hk' 2 3 (by decide))
        (hk' 3 4 (by decide)) (hk' 4 5 (by decide)) (hk' 5 0 (by decide))
    rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h12 with b | b <;>
      rcases lt_or_gt_of_ne h02 with c | c
    all_goals first
      | (exfalso; linarith)
      | exact go 0 (fun j => by fin_cases j <;> simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith)
          (fun j hj => by
            fin_cases j <;> first | exact absurd rfl hj | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | exact go 1 (fun j => by fin_cases j <;> simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith)
          (fun j hj => by
            fin_cases j <;> first | exact absurd rfl hj | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | exact go 2 (fun j => by fin_cases j <;> simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith)
          (fun j hj => by
            fin_cases j <;> first | exact absurd rfl hj | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | exact go 3 (fun j => by fin_cases j <;> simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith)
          (fun j hj => by
            fin_cases j <;> first | exact absurd rfl hj | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | exact go 4 (fun j => by fin_cases j <;> simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith)
          (fun j hj => by
            fin_cases j <;> first | exact absurd rfl hj | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | exact go 5 (fun j => by fin_cases j <;> simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith)
          (fun j hj => by
            fin_cases j <;> first | exact absurd rfl hj | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))

lemma Ubc_local (k r : Fin 6) (hkr : (k = 0 ∧ r = 1) ∨ (k = 1 ∧ r = 2) ∨ (k = 2 ∧ r = 3) ∨
    (k = 3 ∧ r = 4) ∨ (k = 4 ∧ r = 5) ∨ (k = 5 ∧ r = 0)) (φ : Fin 3 → ℝ)
    (h1 : y φ k ≤ y φ r) (h2 : ∀ j, j ≠ k → y φ r ≤ y φ j) : Ubc φ = y φ r := by
  rw [Ubc_eq_edgemin]
  have lo : y φ r ≤ edgemin φ := by
    unfold edgemin
    simp only [le_min_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
      first
        | exact le_max_of_le_left (h2 _ (by decide))
        | exact le_max_of_le_right (h2 _ (by decide))
  refine le_antisymm ?_ lo
  rcases hkr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (em0 φ).trans (max_le h1 le_rfl)
  · exact (em1 φ).trans (max_le h1 le_rfl)
  · exact (em2 φ).trans (max_le h1 le_rfl)
  · exact (em3 φ).trans (max_le h1 le_rfl)
  · exact (em4 φ).trans (max_le h1 le_rfl)
  · exact (em5 φ).trans (max_le h1 le_rfl)

lemma ev_lt (a b : Fin 6) (ψ : Fin 3 → ℝ) (h : y ψ a < y ψ b) :
    ∀ᶠ φ in nhds ψ, y φ a < y φ b :=
  ((cont_dot' (Q a)).continuousAt).eventually_lt ((cont_dot' (Q b)).continuousAt) h

lemma Q_mem_G (k r : Fin 6) (hkr : (k = 0 ∧ r = 1) ∨ (k = 1 ∧ r = 2) ∨ (k = 2 ∧ r = 3) ∨
    (k = 3 ∧ r = 4) ∨ (k = 4 ∧ r = 5) ∨ (k = 5 ∧ r = 0)) (ψ : Fin 3 → ℝ)
    (h1 : y ψ k < y ψ r) (h2 : ∀ j, j ≠ k → j ≠ r → y ψ r < y ψ j) : Q r ∈ Gset Ubc := by
  have ev : ∀ᶠ φ in nhds ψ, y φ k < y φ r ∧ ∀ j, j ≠ k → j ≠ r → y φ r < y φ j := by
    refine (ev_lt k r ψ h1).and ?_
    refine Filter.eventually_all.2 (fun j => ?_)
    by_cases hk : j = k
    · exact Filter.Eventually.of_forall (fun _ h => absurd hk h)
    by_cases hr : j = r
    · exact Filter.Eventually.of_forall (fun _ _ h => absurd hr h)
    filter_upwards [ev_lt r j ψ (h2 j hk hr)] with φ hφ _ _ using hφ
  have ev' : ∀ᶠ φ in nhds ψ, Ubc φ = Q r ⬝ᵥ φ + 0 := by
    filter_upwards [ev] with φ ⟨a, b⟩
    rw [add_zero]
    exact Ubc_local k r hkr φ a.le (fun j hj => by
      by_cases hjr : j = r
      · rw [hjr]
      · exact (b j hj hjr).le)
  obtain ⟨hd, hg⟩ := grad_of_eventually_dot (Q r) ψ 0 ev'
  exact ⟨ψ, hd, hg.symm⟩

lemma Cset_Ubc_sup : Cset Ubc ⊆ C3 := by
  have := (band ceu ceu_IB (by simp)).2.2.2.2.2.1
  rw [Cset_ceu] at this
  exact this

lemma Q_G (r : Fin 6) : Q r ∈ Gset Ubc := by
  have ha : ∀ k r : Fin 6, True := fun _ _ => trivial
  fin_cases r
  · exact Q_mem_G 5 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) ![2, 8, -20]
      (by simp only [yv0, yv5]; norm_num [Matrix.cons_val_zero]) (fun j hj1 hj2 => by
        fin_cases j <;> first | exact absurd rfl hj1 | exact absurd rfl hj2 | (simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num))
  all_goals sorry

end
end AmbThree
