import amb_thm_band_pentA

/-!
Claim `amb:thm:band`, pentagon counterexample, part B: the upper functional `U` of the band
(`Ubp = Amb.Ub Ipent`, i.e. `U = min_A max_{K_A^-}` over interior events A) has `∂U(0) = Cset Ubp`
contained in the half-space `p_2 >= 31/96`, hence it does not contain the two vertices
`H 1 = (17/48,1/6,23/48)` and `H 2 = (23/48,1/6,17/48)` of the revealed set `C = Cset Ipent`.
So `Cset U ≠ C` and `U ∉ J(C,v)` (same bets by `Amb.band`, but different revealed set).
Method (no numerical evidence used): `Ubp (φ + s e_2) >= Ubp φ + 31/96 s` for all φ, s >= 0
(`Ubp_incr`), hence every gradient of `Ubp` has second coordinate >= 31/96 (`grad_ge`), hence
`Cset Ubp ⊆ {p_2 >= 31/96}` (`Cset_Ubp_sub`).  The increment inequality is proved by the exact
comparison `U ≤ max over W_A` for the finite point sets `W_A ⊆ K_A^-` (all with p_2 >= 31/96),
using weak duality (`supp_Kle_le`) with explicit dual multipliers (`U_le_M4`, `U_le_m01`, `U_le_m12`).
Main theorem `AmbPent.pentagon`.  Difference from the document: the document lists all six vertices
of `∂U(0)`; here only the half-space bound (enough for the claim "two vertices of C are not in ∂U(0)")
is proved.
-/
set_option linter.all false
open Finset Matrix
namespace AmbPent
open Amb

noncomputable section

def Pd : Fin 3 → ℝ := ![41/96, 31/96, 1/4]
def Pe : Fin 3 → ℝ := ![1/4, 31/96, 41/96]

lemma exists_vec (φ : Fin 3 → ℝ) : ∃ x y z : ℝ, φ = ![x, y, z] :=
  ⟨φ 0, φ 1, φ 2, by funext i; fin_cases i <;> rfl⟩

lemma one0 : Amb.one ({0} : Finset (Fin 3)) = ![1, 0, 0] := by funext t; fin_cases t <;> simp [Amb.one]
lemma one1 : Amb.one ({1} : Finset (Fin 3)) = ![0, 1, 0] := by funext t; fin_cases t <;> simp [Amb.one]
lemma one2 : Amb.one ({2} : Finset (Fin 3)) = ![0, 0, 1] := by funext t; fin_cases t <;> simp [Amb.one]
lemma one01 : Amb.one ({0, 1} : Finset (Fin 3)) = ![1, 1, 0] := by funext t; fin_cases t <;> simp [Amb.one]
lemma one02 : Amb.one ({0, 2} : Finset (Fin 3)) = ![1, 0, 1] := by funext t; fin_cases t <;> simp [Amb.one]
lemma one12 : Amb.one ({1, 2} : Finset (Fin 3)) = ![0, 1, 1] := by funext t; fin_cases t <;> simp [Amb.one]

lemma Pd_mem : Pd ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  refine comb3 ![0, 0, 1/6, 5/6, 0, 0] _ ?_ ?_ ?_
  · intro k; fin_cases k <;> simp <;> norm_num
  · simp [Fin.sum_univ_succ]; norm_num
  · funext t; fin_cases t <;> simp [Pd, H, hx, hy, hz, Fin.sum_univ_succ] <;> norm_num

lemma Pe_mem : Pe ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  refine comb3 ![5/6, 1/6, 0, 0, 0, 0] _ ?_ ?_ ?_
  · intro k; fin_cases k <;> simp <;> norm_num
  · simp [Fin.sum_univ_succ]; norm_num
  · funext t; fin_cases t <;> simp [Pe, H, hx, hy, hz, Fin.sum_univ_succ] <;> norm_num

lemma U_le_M4 (φ : Fin 3 → ℝ) (M : ℝ) (h1 : H 0 ⬝ᵥ φ ≤ M) (h4 : H 3 ⬝ᵥ φ ≤ M)
    (h5 : H 4 ⬝ᵥ φ ≤ M) (h6 : H 5 ⬝ᵥ φ ≤ M) : Ubp φ ≤ M := by
  refine (Ubp_le {0, 2} (mem_Inter.2 (by simp)) φ).trans ?_
  obtain ⟨T, hT0, hT2, hT3, hTc⟩ : ∃ T : ℝ, 0 ≤ T ∧ H 1 ⬝ᵥ φ - M ≤ T ∧ H 2 ⬝ᵥ φ - M ≤ T ∧
      (T = 0 ∨ T = H 1 ⬝ᵥ φ - M ∨ T = H 2 ⬝ᵥ φ - M) := by
    refine ⟨max 0 (max (H 1 ⬝ᵥ φ - M) (H 2 ⬝ᵥ φ - M)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _), ?_⟩
    rcases max_choice 0 (max (H 1 ⬝ᵥ φ - M) (H 2 ⬝ᵥ φ - M)) with e | e
    · exact Or.inl e
    · rcases max_choice (H 1 ⬝ᵥ φ - M) (H 2 ⬝ᵥ φ - M) with e' | e'
      · exact Or.inr (Or.inl (e.trans e'))
      · exact Or.inr (Or.inr (e.trans e'))
  refine supp_Kle_le {0, 2} ((16/3) * T) (by positivity) φ M (fun k => ?_)
  rw [bet02]
  obtain ⟨x, y, z, rfl⟩ := exists_vec φ
  simp [dot3, H, hx, hy, hz] at h1 h4 h5 h6 hT2 hT3 hTc
  fin_cases k <;> simp [dot3, H, hx, hy, hz, one02] <;> rcases hTc with e | e | e <;> linarith


lemma U_le_m01 (φ : Fin 3 → ℝ) (m : ℝ) (h1 : H 0 ⬝ᵥ φ ≤ m) (h5 : H 4 ⬝ᵥ φ ≤ m)
    (h6 : H 5 ⬝ᵥ φ ≤ m) (hd : Pd ⬝ᵥ φ ≤ m) (he : Pe ⬝ᵥ φ ≤ m) : Ubp φ ≤ m := by
  by_cases c : H 3 ⬝ᵥ φ ≤ m
  · exact U_le_M4 φ m h1 c h5 h6
  · push Not at c
    refine (Ubp_le {0, 1} (mem_Inter.2 (by simp)) φ).trans ?_
    refine supp_Kle_le {0, 1} (48 * (H 3 ⬝ᵥ φ - m)) (by linarith) φ m (fun k => ?_)
    rw [bet01]
    obtain ⟨x, y, z, rfl⟩ := exists_vec φ
    simp [dot3, H, hx, hy, hz, Pd, Pe] at h1 h5 h6 hd he c ⊢
    fin_cases k <;> simp [dot3, H, hx, hy, hz, one01] <;> linarith

lemma U_le_m12 (φ : Fin 3 → ℝ) (m : ℝ) (h4 : H 3 ⬝ᵥ φ ≤ m) (h5 : H 4 ⬝ᵥ φ ≤ m)
    (h6 : H 5 ⬝ᵥ φ ≤ m) (hd : Pd ⬝ᵥ φ ≤ m) (he : Pe ⬝ᵥ φ ≤ m) : Ubp φ ≤ m := by
  by_cases c : H 0 ⬝ᵥ φ ≤ m
  · exact U_le_M4 φ m c h4 h5 h6
  · push Not at c
    refine (Ubp_le {1, 2} (mem_Inter.2 (by simp)) φ).trans ?_
    refine supp_Kle_le {1, 2} (48 * (H 0 ⬝ᵥ φ - m)) (by linarith) φ m (fun k => ?_)
    rw [bet12]
    obtain ⟨x, y, z, rfl⟩ := exists_vec φ
    simp [dot3, H, hx, hy, hz, Pd, Pe] at h4 h5 h6 hd he c ⊢
    fin_cases k <;> simp [dot3, H, hx, hy, hz, one12] <;> linarith


lemma cases4 (φ : Fin 3 → ℝ) : Ubp φ ≤ H 0 ⬝ᵥ φ ∨ Ubp φ ≤ H 3 ⬝ᵥ φ ∨ Ubp φ ≤ H 4 ⬝ᵥ φ ∨
    Ubp φ ≤ H 5 ⬝ᵥ φ := by
  have := U_le_M4 φ (max (max (H 0 ⬝ᵥ φ) (H 3 ⬝ᵥ φ)) (max (H 4 ⬝ᵥ φ) (H 5 ⬝ᵥ φ)))
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  rcases le_max_iff.1 this with h | h
  · rcases le_max_iff.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases le_max_iff.1 h with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

lemma cases5 (φ : Fin 3 → ℝ) (a b c d e : Fin 3 → ℝ)
    (key : ∀ m : ℝ, a ⬝ᵥ φ ≤ m → b ⬝ᵥ φ ≤ m → c ⬝ᵥ φ ≤ m → d ⬝ᵥ φ ≤ m → e ⬝ᵥ φ ≤ m → Ubp φ ≤ m) :
    Ubp φ ≤ a ⬝ᵥ φ ∨ Ubp φ ≤ b ⬝ᵥ φ ∨ Ubp φ ≤ c ⬝ᵥ φ ∨ Ubp φ ≤ d ⬝ᵥ φ ∨ Ubp φ ≤ e ⬝ᵥ φ := by
  have := key (max (max (max (a ⬝ᵥ φ) (b ⬝ᵥ φ)) (max (c ⬝ᵥ φ) (d ⬝ᵥ φ))) (e ⬝ᵥ φ))
    (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
    (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
    (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
    (le_max_right _ _)
  rcases le_max_iff.1 this with h | h
  · rcases le_max_iff.1 h with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases le_max_iff.1 h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

def e1 : Fin 3 → ℝ := Pi.single 1 1

lemma bet0' : Ipent ![1, 0, 0] = 5/12 := by rw [← one0]; exact bet0
lemma bet1' : Ipent ![0, 1, 0] = 23/48 := by rw [← one1]; exact bet1
lemma bet2' : Ipent ![0, 0, 1] = 5/12 := by rw [← one2]; exact bet2
lemma bet01' : Ipent ![1, 1, 0] = 3/4 := by rw [← one01]; exact bet01
lemma bet02' : Ipent ![1, 0, 1] = 31/48 := by rw [← one02]; exact bet02
lemma bet12' : Ipent ![0, 1, 1] = 3/4 := by rw [← one12]; exact bet12

lemma kpoint (A : Finset (Fin 3)) (hA : A ∈ Amb.Inter (Fin 3)) (w : Fin 3 → ℝ)
    (hwh : w ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)))
    (hcut : w ⬝ᵥ Amb.one A ≤ Ipent (Amb.one A)) (hw1 : 31/96 ≤ w 1)
    (φ : Fin 3 → ℝ) (s : ℝ) (hs : 0 ≤ s) (hU : Ubp φ ≤ w ⬝ᵥ φ) :
    Ubp φ + 31/96 * s ≤ supp (Kle Ipent A) (φ + s • e1) := by
  have hw : w ∈ Kle Ipent A := ⟨by rw [Cset_Ipent]; exact hwh, hcut⟩
  have := le_supp (Kle_prop Ipent_IB A).1 hw (φ + s • e1)
  have e : w ⬝ᵥ (φ + s • e1) = w ⬝ᵥ φ + s * w 1 := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, e1, dotProduct_single, mul_one]
  rw [e] at this
  nlinarith [mul_le_mul_of_nonneg_left hw1 hs]

macro "sidetac" : tactic => `(tactic| first | exact memH _ | exact Pd_mem | exact Pe_mem |
  (simp [dot3, H, hx, hy, hz, Pd, Pe, one0, one1, one2, one01, one02, one12, bet0', bet1', bet2',
    bet01', bet02', bet12'] <;> norm_num))

lemma incr_A (A : Finset (Fin 3)) (hA : A ∈ Amb.Inter (Fin 3)) (φ : Fin 3 → ℝ) (s : ℝ)
    (hs : 0 ≤ s) : Ubp φ + 31/96 * s ≤ supp (Kle Ipent A) (φ + s • e1) := by
  rcases mem_Inter.1 hA with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases cases4 φ with h | h | h | h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
  · rcases cases4 φ with h | h | h | h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
  · rcases cases4 φ with h | h | h | h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
  · rcases cases5 φ (H 0) (H 4) (H 5) Pd Pe
      (fun m a b c d e => U_le_m01 φ m a b c d e) with h | h | h | h | h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
  · rcases cases4 φ with h | h | h | h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
  · rcases cases5 φ (H 3) (H 4) (H 5) Pd Pe
      (fun m a b c d e => U_le_m12 φ m a b c d e) with h | h | h | h | h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h
    · exact kpoint _ hA _ (by sidetac) (by sidetac) (by sidetac) φ s hs h


lemma Ubp_incr (φ : Fin 3 → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    Ubp φ + 31/96 * s ≤ Ubp (φ + s • e1) := by
  show _ ≤ (Amb.Inter (Fin 3)).inf' hneP (fun A => supp (Kle Ipent A) (φ + s • e1))
  exact (Finset.le_inf'_iff _ _).2 (fun A hA => incr_A A hA φ s hs)

lemma Ubp_IB : IB Ubp := (band Ipent Ipent_IB (by simp)).2.2.2.1

lemma grad_ge (ψ : Fin 3 → ℝ) (hd : DifferentiableAt ℝ Ubp ψ) : 31/96 ≤ grad Ubp ψ 1 := by
  have := slope_ge hd e1 (31/96) (fun t ht => by
    have := Ubp_incr ψ t ht.le
    linarith)
  rwa [e1, dotProduct_single, mul_one] at this

lemma Cset_Ubp_sub : Cset Ubp ⊆ {p : Fin 3 → ℝ | 31/96 ≤ p 1} := by
  have cv : Convex ℝ {p : Fin 3 → ℝ | 31/96 ≤ p 1} :=
    convex_halfSpace_ge (f := fun p : Fin 3 → ℝ => p 1) ⟨fun a b => rfl, fun c a => rfl⟩ _
  refine closure_minimal (convexHull_min ?_ cv)
    (isClosed_le continuous_const (continuous_apply 1))
  rintro _ ⟨ψ, hd, rfl⟩
  exact grad_ge ψ hd

theorem pentagon :
    IB Ipent ∧ Cset Ipent = convexHull ℝ (H6 : Set (Fin 3 → ℝ)) ∧
    Ipent (Amb.one {0}) = 5/12 ∧ Ipent (Amb.one {1}) = 23/48 ∧ Ipent (Amb.one {2}) = 5/12 ∧
    Ipent (Amb.one {0, 1}) = 3/4 ∧ Ipent (Amb.one {0, 2}) = 31/48 ∧
    Ipent (Amb.one {1, 2}) = 3/4 ∧
    IB Ubp ∧ Cset Ubp ⊆ Cset Ipent ∧
    (H 1 ∈ Cset Ipent ∧ H 1 ∉ Cset Ubp) ∧ (H 2 ∈ Cset Ipent ∧ H 2 ∉ Cset Ubp) ∧
    Cset Ubp ≠ Cset Ipent := by
  have hC := Cset_Ipent
  have sub := (band Ipent Ipent_IB (by simp)).2.2.2.2.2.1
  have n1 : H 1 ∉ Cset Ubp := fun h => by
    have := Cset_Ubp_sub h
    simp [H, hy] at this; norm_num at this
  have n2 : H 2 ∉ Cset Ubp := fun h => by
    have := Cset_Ubp_sub h
    simp [H, hy] at this; norm_num at this
  refine ⟨Ipent_IB, hC, bet0, bet1, bet2, bet01, bet02, bet12, Ubp_IB, sub,
    ⟨by rw [hC]; exact memH 1, n1⟩, ⟨by rw [hC]; exact memH 2, n2⟩, fun e => n1 ?_⟩
  rw [e, hC]; exact memH 1

end
end AmbPent

open AmbPent in
#print axioms AmbPent.pentagon
