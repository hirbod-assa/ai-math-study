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

end AmbPent
