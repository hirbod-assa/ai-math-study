import amb_thm_band
set_option linter.all false
open Finset Matrix
namespace AmbPent
open Amb

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma dot3 (p φ : Fin 3 → ℝ) : p ⬝ᵥ φ = p 0 * φ 0 + p 1 * φ 1 + p 2 * φ 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma hull_dot_le {V : Finset (S → ℝ)} {φ : S → ℝ} {r : ℝ} (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) :
    ∀ x ∈ convexHull ℝ (V : Set (S → ℝ)), x ⬝ᵥ φ ≤ r := by
  have := convexHull_min (s := (V : Set (S → ℝ))) (t := {x | x ⬝ᵥ φ ≤ r})
    (fun w hw => h w hw) (halfspace_convex φ r)
  exact fun x hx => this hx

lemma hull_ne {V : Finset (S → ℝ)} (ne : V.Nonempty) : (convexHull ℝ (V : Set (S → ℝ))).Nonempty :=
  (convexHull_nonempty_iff).2 (by exact_mod_cast ne)

lemma supp_hull_le' {V : Finset (S → ℝ)} (ne : V.Nonempty) {φ : S → ℝ} {r : ℝ}
    (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) : supp (convexHull ℝ (V : Set (S → ℝ))) φ ≤ r :=
  supp_le (hull_ne ne) (hull_dot_le h)

lemma supp_hull_eq {V : Finset (S → ℝ)} {φ : S → ℝ} {r : ℝ} {w0 : S → ℝ} (hw0 : w0 ∈ V)
    (h0 : w0 ⬝ᵥ φ = r) (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) : supp (convexHull ℝ (V : Set (S → ℝ))) φ = r := by
  refine le_antisymm (supp_hull_le' ⟨w0, hw0⟩ h) ?_
  rw [← h0]
  exact le_supp (V.finite_toSet.isCompact_convexHull ℝ) (subset_convexHull ℝ _ hw0) φ

lemma umax_of_strict (V : Finset (S → ℝ)) (φ p : S → ℝ) (hp : p ∈ V)
    (h : ∀ w ∈ V, w ≠ p → w ⬝ᵥ φ < p ⬝ᵥ φ) : UMax (convexHull ℝ (V : Set (S → ℝ))) φ p := by
  have le : ∀ w ∈ V, w ⬝ᵥ φ ≤ p ⬝ᵥ φ := fun w hw => by
    by_cases e : w = p
    · rw [e]
    · exact (h w hw e).le
  have sp : supp (convexHull ℝ (V : Set (S → ℝ))) φ = p ⬝ᵥ φ := supp_hull_eq hp rfl le
  refine ⟨subset_convexHull ℝ _ hp, sp.symm, fun q hq hqs => ?_⟩
  rw [sp] at hqs
  have cv : Convex ℝ {x : S → ℝ | x ⬝ᵥ φ < p ⬝ᵥ φ ∨ x = p} := by
    intro x hx y hy a b ha hb hab
    have key : ∀ (x y : S → ℝ), x ⬝ᵥ φ < p ⬝ᵥ φ ∨ x = p → y ⬝ᵥ φ < p ⬝ᵥ φ ∨ y = p →
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a • x + b • y) ⬝ᵥ φ < p ⬝ᵥ φ ∨ a • x + b • y = p := by
      intro x y hx hy a b ha hb hab
      have hc : a * (p ⬝ᵥ φ) + b * (p ⬝ᵥ φ) = p ⬝ᵥ φ := by rw [← add_mul, hab, one_mul]
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · left
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
        simp only [smul_eq_mul]
        rcases ha.eq_or_lt with h0 | h0
        · subst h0
          have : b = 1 := by linarith
          subst this; simpa using hy
        · nlinarith [mul_pos h0 (sub_pos.2 hx), mul_nonneg hb (sub_pos.2 hy).le]
      · rcases ha.eq_or_lt with h0 | h0
        · subst h0
          have : b = 1 := by linarith
          subst this; right; simp
        · left
          rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
          simp only [smul_eq_mul]
          nlinarith [mul_pos h0 (sub_pos.2 hx)]
      · rcases hb.eq_or_lt with h0 | h0
        · subst h0
          have : a = 1 := by linarith
          subst this; right; simp
        · left
          rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
          simp only [smul_eq_mul]
          nlinarith [mul_pos h0 (sub_pos.2 hy)]
      · right
        rw [← add_smul, hab, one_smul]
    exact key x y hx hy a b ha hb hab
  have sub := convexHull_min (s := (V : Set (S → ℝ))) (t := {x : S → ℝ | x ⬝ᵥ φ < p ⬝ᵥ φ ∨ x = p})
    (fun w hw => by
      by_cases e : w = p
      · exact Or.inr e
      · exact Or.inl (h w hw e)) cv hq
  rcases sub with s | s
  · exact absurd hqs (ne_of_lt s)
  · exact s

lemma strict_of_umax (V : Finset (S → ℝ)) (φ p : S → ℝ)
    (u : UMax (convexHull ℝ (V : Set (S → ℝ))) φ p) :
    ∀ w ∈ V, w ≠ p → w ⬝ᵥ φ < p ⬝ᵥ φ := by
  obtain ⟨pC, pv, uniq⟩ := u
  intro w hw hne
  have wC : w ∈ convexHull ℝ (V : Set (S → ℝ)) := subset_convexHull ℝ _ hw
  have le := le_supp (V.finite_toSet.isCompact_convexHull ℝ) wC φ
  refine lt_of_le_of_ne (pv ▸ le) (fun e => hne (uniq w wC (e.trans pv)))


/-! ### the pentagon -/
noncomputable section

def cx : Fin 5 → ℝ := ![0, 1/6, 2/3, 5/12, 1/3]
def cy : Fin 5 → ℝ := ![2/3, 1/6, 1/6, 7/12, 2/3]
def cz : Fin 5 → ℝ := ![1/3, 2/3, 1/6, 0, 0]
def V (k : Fin 5) : Fin 3 → ℝ := ![cx k, cy k, cz k]
def V0 : Finset (Fin 3 → ℝ) := Finset.univ.image V

def hx : Fin 6 → ℝ := ![11/48, 17/48, 23/48, 20/48, 13/48, 12/48]
def hy : Fin 6 → ℝ := ![17/48, 8/48, 8/48, 17/48, 23/48, 23/48]
def hz : Fin 6 → ℝ := ![20/48, 23/48, 17/48, 11/48, 12/48, 13/48]
def H (k : Fin 6) : Fin 3 → ℝ := ![hx k, hy k, hz k]
def H6 : Finset (Fin 3 → ℝ) := Finset.univ.image H

lemma V_inj {i j : Fin 5} (h : V i = V j) : i = j := by
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  simp only [V] at a b c
  fin_cases i <;> fin_cases j <;> simp [cx, cy, cz] at a b c ⊢ <;> first | done | (norm_num at a; done) | (norm_num at b; done) | (norm_num at c; done)

lemma mem_V0 {w : Fin 3 → ℝ} : w ∈ V0 ↔ ∃ k, V k = w := by simp [V0]

lemma V_mem (k : Fin 5) : V k ∈ V0 := mem_V0.2 ⟨k, rfl⟩

lemma anti_ineq {i j : Fin 5} (h : Antipodal V0 (V i) (V j)) :
    ∃ φ : Fin 3 → ℝ, ∀ k : Fin 5, (k = i ∨ (V i) ⬝ᵥ φ < V k ⬝ᵥ φ) ∧
      (k = j ∨ V k ⬝ᵥ φ < V j ⬝ᵥ φ) := by
  obtain ⟨_, _, φ, u1, u2⟩ := h
  refine ⟨φ, fun k => ⟨?_, ?_⟩⟩
  · by_cases e : k = i
    · exact Or.inl e
    · right
      have := strict_of_umax V0 (-φ) (V i) u1 (V k) (V_mem k) (fun h => e (V_inj h))
      rw [dotProduct_neg, dotProduct_neg] at this
      linarith
  · by_cases e : k = j
    · exact Or.inl e
    · right
      exact strict_of_umax V0 φ (V j) u2 (V k) (V_mem k) (fun h => e (V_inj h))

lemma anti_of_ineq {i j : Fin 5} (φ : Fin 3 → ℝ)
    (h : ∀ k : Fin 5, (k = i ∨ (V i) ⬝ᵥ φ < V k ⬝ᵥ φ) ∧ (k = j ∨ V k ⬝ᵥ φ < V j ⬝ᵥ φ)) :
    Antipodal V0 (V i) (V j) := by
  refine ⟨V_mem i, V_mem j, φ, ?_, ?_⟩
  · refine umax_of_strict V0 (-φ) (V i) (V_mem i) (fun w hw hne => ?_)
    obtain ⟨k, rfl⟩ := mem_V0.1 hw
    rcases (h k).1 with e | e
    · exact absurd (by rw [e]) hne
    · rw [dotProduct_neg, dotProduct_neg]; linarith
  · refine umax_of_strict V0 φ (V j) (V_mem j) (fun w hw hne => ?_)
    obtain ⟨k, rfl⟩ := mem_V0.1 hw
    rcases (h k).2 with e | e
    · exact absurd (by rw [e]) hne
    · exact e


lemma memH (k : Fin 6) : H k ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) :=
  subset_convexHull ℝ _ (by simp [H6])

lemma comb3 (w : Fin 6 → ℝ) (x : Fin 3 → ℝ) (h0 : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1)
    (hx : x = ∑ k, w k • H k) : x ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  rw [hx]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => h0 k) h1 (fun k _ => memH k)

lemma e02 : (3/8:ℝ) • V 0 + (5/8:ℝ) • V 2 = H 3 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e12 : (3/8:ℝ) • V 1 + (5/8:ℝ) • V 2 = H 2 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e14 : (3/8:ℝ) • V 1 + (5/8:ℝ) • V 4 = H 4 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e20 : (3/8:ℝ) • V 2 + (5/8:ℝ) • V 0 = H 5 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e21 : (3/8:ℝ) • V 2 + (5/8:ℝ) • V 1 = H 1 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e41 : (3/8:ℝ) • V 4 + (5/8:ℝ) • V 1 = H 0 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num

lemma m13 : (3/8:ℝ) • V 1 + (5/8:ℝ) • V 3 ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  refine comb3 ![5/108, 0, 0, 10/27, 7/12, 0] _ ?_ ?_ ?_
  · intro k; fin_cases k <;> simp <;> norm_num
  · simp [Fin.sum_univ_succ]; norm_num
  · funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz, Fin.sum_univ_succ] <;> norm_num

lemma m31 : (3/8:ℝ) • V 3 + (5/8:ℝ) • V 1 ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  refine comb3 ![5/6, 1/12, 1/12, 0, 0, 0] _ ?_ ?_ ?_
  · intro k; fin_cases k <;> simp <;> norm_num
  · simp [Fin.sum_univ_succ]; norm_num
  · funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz, Fin.sum_univ_succ] <;> norm_num

set_option maxHeartbeats 2000000 in
lemma mix_mem (i j : Fin 5) (h : Antipodal V0 (V i) (V j)) :
    (3/8:ℝ) • V i + (5/8:ℝ) • V j ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso
       obtain ⟨φ, hφ⟩ := anti_ineq h
       have h0 := hφ 0; have h1 := hφ 1; have h2 := hφ 2; have h3 := hφ 3; have h4 := hφ 4
       simp [V, cx, cy, cz, dot3] at h0 h1 h2 h3 h4
       casesm* _ ∧ _
       linarith)
    | (rw [e02]; exact memH _)
    | (rw [e12]; exact memH _)
    | (rw [e14]; exact memH _)
    | (rw [e20]; exact memH _)
    | (rw [e21]; exact memH _)
    | (rw [e41]; exact memH _)
    | exact m13
    | exact m31

end

end AmbPent
