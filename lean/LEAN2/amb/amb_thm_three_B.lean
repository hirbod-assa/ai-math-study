import amb_thm_three_A

/-!
Claim `amb:thm:three`, part B (see `amb_thm_three_A.lean` for the setting and definitions).
SPECIALISED to the capacity `v(i)=1/6`, `v(ij)=1/2`.
* `strict_iff`: `U φ > CEU φ` iff `φ` has three distinct coordinates.
* `Cset_Ubc : Cset Ubc = C3`, `Ubc_IB`, `Ubc_bets`: `U ∈ J(C, v)` (each of the six vertices is the
  gradient of `U` on an open set where it is the second smallest vertex value: `Q_G`).
* `ceu` is in `J(C,v)` (`ceu_IB`, `Cset_ceu`, `bet*`) and `extremal`: every invariant biseparable `I`
  with `Cset I = C3` and the same bets satisfies `ceu <= I <= Ubc`.
* `example_values`: `CEU(1,-1,0) = -1/3`, `U(1,-1,0) = -1/6`, `max_C = 1/3`.
Difference from the document: only the document's example capacity, not every strictly convex `v`
(the hexagon-geometry argument was done by exact linear arithmetic for these numbers).
-/
set_option linter.all false
open Finset Matrix
namespace AmbThree
open Amb

noncomputable section

lemma fin6_cases (j : Fin 6) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
  fin_cases j <;> simp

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
      · have e := key 0 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em5 φ
        have h : y φ 5 = y φ 0 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h, max_self] at this; exact this
      · have e := key 2 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em2 φ
        have h : y φ 3 = y φ 2 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h, max_self] at this; exact this
    · rcases le_total (φ 1) (φ 0) with c | c
      · have e := key 0 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em0 φ
        have h : y φ 1 = y φ 0 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h, max_self] at this; exact this
      · have e := key 3 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em3 φ
        have h : y φ 4 = y φ 3 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h, max_self] at this; exact this
    · rcases le_total (φ 0) (φ 1) with c | c
      · have e := key 4 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em4 φ
        have h : y φ 5 = y φ 4 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h, max_self] at this; exact this
      · have e := key 1 (fun j => by fin_cases j <;> simp only [y_eq, qx, qy, qz] <;> norm_num <;> nlinarith)
        have := em1 φ
        have h : y φ 2 = y φ 1 := by simp only [y_eq, qx, qy, qz]; norm_num; nlinarith
        rw [e]; rw [h, max_self] at this; exact this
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
        · exact Or.inr (hs b (fun hbk => hab (ha.trans hbk.symm)))
        · exact Or.inl (hs a ha)
      exact edgemin_gt φ _ (hk' 0 1 (by decide)) (hk' 1 2 (by decide)) (hk' 2 3 (by decide))
        (hk' 3 4 (by decide)) (hk' 4 5 (by decide)) (hk' 5 0 (by decide))
    rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h12 with b | b <;>
      rcases lt_or_gt_of_ne h02 with c | c
    all_goals first
      | (exfalso; linarith)
      | (apply go 0 <;> intro j <;> (try intro hj) <;>
          rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact absurd rfl hj
            | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | (apply go 1 <;> intro j <;> (try intro hj) <;>
          rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact absurd rfl hj
            | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | (apply go 2 <;> intro j <;> (try intro hj) <;>
          rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact absurd rfl hj
            | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | (apply go 3 <;> intro j <;> (try intro hj) <;>
          rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact absurd rfl hj
            | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | (apply go 4 <;> intro j <;> (try intro hj) <;>
          rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact absurd rfl hj
            | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))
      | (apply go 5 <;> intro j <;> (try intro hj) <;>
          rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
            | exact absurd rfl hj
            | (simp only [yv0, yv1, yv2, yv3, yv4, yv5] <;> linarith))

lemma Ubc_local (k r : Fin 6) (hkr : (k = 0 ∧ r = 1) ∨ (k = 1 ∧ r = 2) ∨ (k = 2 ∧ r = 3) ∨
    (k = 3 ∧ r = 4) ∨ (k = 4 ∧ r = 5) ∨ (k = 5 ∧ r = 0)) (φ : Fin 3 → ℝ)
    (h1 : y φ k ≤ y φ r) (h2 : ∀ j, j ≠ k → y φ r ≤ y φ j) : Ubc φ = y φ r := by
  rw [Ubc_eq_edgemin]
  rcases hkr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    first
      | refine le_antisymm ((em0 φ).trans (max_le h1 le_rfl)) ?_
      | refine le_antisymm ((em1 φ).trans (max_le h1 le_rfl)) ?_
      | refine le_antisymm ((em2 φ).trans (max_le h1 le_rfl)) ?_
      | refine le_antisymm ((em3 φ).trans (max_le h1 le_rfl)) ?_
      | refine le_antisymm ((em4 φ).trans (max_le h1 le_rfl)) ?_
      | refine le_antisymm ((em5 φ).trans (max_le h1 le_rfl)) ?_
    unfold edgemin
    simp only [le_min_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
      first
        | exact le_max_of_le_left (h2 _ (by decide))
        | exact le_max_of_le_right (h2 _ (by decide))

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
  fin_cases r
  · exact Q_mem_G 5 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))) ![2, 8, -20]
      (by simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num)
      (fun j hj1 hj2 => by
        rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hj1 | exact absurd rfl hj2 | (simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num))
  · exact Q_mem_G 0 1 (Or.inl ⟨rfl, rfl⟩) ![12, -5, -13]
      (by simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num)
      (fun j hj1 hj2 => by
        rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hj1 | exact absurd rfl hj2 | (simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num))
  · exact Q_mem_G 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) ![17, 14, 16]
      (by simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num)
      (fun j hj1 hj2 => by
        rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hj1 | exact absurd rfl hj2 | (simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num))
  · exact Q_mem_G 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ![-10, -20, 5]
      (by simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num)
      (fun j hj1 hj2 => by
        rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hj1 | exact absurd rfl hj2 | (simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num))
  · exact Q_mem_G 3 4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) ![-15, 4, 13]
      (by simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num)
      (fun j hj1 hj2 => by
        rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hj1 | exact absurd rfl hj2 | (simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num))
  · exact Q_mem_G 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) ![-20, 4, -9]
      (by simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num)
      (fun j hj1 hj2 => by
        rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hj1 | exact absurd rfl hj2 | (simp only [yv0, yv1, yv2, yv3, yv4, yv5]; norm_num))

theorem Cset_Ubc : Cset Ubc = C3 := by
  apply Set.Subset.antisymm Cset_Ubc_sup
  refine convexHull_min (fun w hw => ?_) C_convex
  obtain ⟨r, rfl⟩ := mem_Q6.1 hw
  exact G_sub_C (Q_G r)

theorem Ubc_IB : IB Ubc := (band ceu ceu_IB (by simp)).2.2.2.1

theorem Ubc_bets (B : Finset (Fin 3)) : Ubc (Amb.one B) = ceu (Amb.one B) :=
  ((band ceu ceu_IB (by simp)).2.2.1 B).1

theorem Lb_eq (φ : Fin 3 → ℝ) : Lb ceu hne3 φ = ceu φ := by
  apply le_antisymm ((band ceu ceu_IB (by simp)).2.1 φ).1
  have := Lb_ge ceu_IB φ
  rw [Cset_ceu, ← ceu_neg] at this
  exact this

/-- extremality: every invariant biseparable functional with revealed set `C3` and the same bets lies
between the Choquet functional and `U` -/
theorem extremal {I : (Fin 3 → ℝ) → ℝ} (hI : IB I) (hC : Cset I = C3)
    (hv : ∀ A : Finset (Fin 3), I (Amb.one A) = ceu (Amb.one A)) (φ : Fin 3 → ℝ) :
    ceu φ ≤ I φ ∧ I φ ≤ Ubc φ := by
  constructor
  · have m := hI.mv_lower φ 0
    simp only [hI.zero, sub_zero, zero_sub] at m
    rw [hC] at m
    rw [ceu_neg]; linarith
  · have b := ((band I hI (by simp)).2.1 φ).2
    refine b.trans (le_of_eq ?_)
    unfold Ubc Ub
    congr 1
    funext A
    unfold Kle
    rw [hC, hv A, Cset_ceu]

lemma yv_ex (k : Fin 6) : y ![1, -1, 0] k = qx k - qy k := by
  rw [y_eq]; simp <;> ring

/-- the example of the document: `v(i) = 1/6`, `v(ij) = 1/2`, `φ = (1, -1, 0)` -/
theorem example_values :
    ceu ![1, -1, 0] = -1/3 ∧ Ubc ![1, -1, 0] = -1/6 ∧ supp C3 ![1, -1, 0] = 1/3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ceu_eq _ 1 (fun j => by
      show y ![1, -1, 0] 1 ≤ y ![1, -1, 0] j
      rw [yv_ex, yv_ex]
      rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [qx, qy] <;> norm_num)]
    show y ![1, -1, 0] 1 = -1/3
    rw [yv_ex]; simp [qx, qy]; norm_num
  · rw [Ubc_eq_edgemin]
    unfold edgemin
    simp only [yv_ex, qx, qy]
    norm_num
  · refine AmbPent.supp_hull_eq (Q_mem 4) ?_ (fun w hw => ?_)
    · show y ![1, -1, 0] 4 = 1/3
      rw [yv_ex]; simp [qx, qy]; norm_num
    · obtain ⟨j, rfl⟩ := mem_Q6.1 hw
      show y ![1, -1, 0] j ≤ 1/3
      rw [yv_ex]
      rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [qx, qy] <;> norm_num


/-- the whole statement for the document's example capacity -/
theorem three_main :
    (IB ceu ∧ Cset ceu = C3 ∧ ceu (Amb.one {0}) = 1/6 ∧ ceu (Amb.one {1}) = 1/6 ∧
      ceu (Amb.one {2}) = 1/6 ∧ ceu (Amb.one {0, 1}) = 1/2 ∧ ceu (Amb.one {0, 2}) = 1/2 ∧
      ceu (Amb.one {1, 2}) = 1/2) ∧
    (∀ φ, Lb ceu hne3 φ = ceu φ) ∧
    (∀ φ, Ubc φ = s2 φ) ∧
    (IB Ubc ∧ Cset Ubc = C3 ∧ ∀ B, Ubc (Amb.one B) = ceu (Amb.one B)) ∧
    (∀ I : (Fin 3 → ℝ) → ℝ, IB I → Cset I = C3 → (∀ A, I (Amb.one A) = ceu (Amb.one A)) →
      ∀ φ, ceu φ ≤ I φ ∧ I φ ≤ Ubc φ) ∧
    (∀ φ, ceu φ < Ubc φ ↔ (φ 0 ≠ φ 1 ∧ φ 1 ≠ φ 2 ∧ φ 0 ≠ φ 2)) :=
  ⟨⟨ceu_IB, Cset_ceu, bet0, bet1, bet2, bet01, bet02, bet12⟩, Lb_eq, Ubc_eq_s2,
    ⟨Ubc_IB, Cset_Ubc, Ubc_bets⟩, fun I hI hC hv φ => extremal hI hC hv φ,
    fun φ => strict_iff φ⟩

end
end AmbThree

#print axioms AmbThree.three_main
#print axioms AmbThree.example_values
#print axioms AmbThree.ceu_layer
