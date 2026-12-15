/-
rdu:wmain, a generic branch-and-bound tree walker over boxes with rational corners and its
soundness: if the walk over a token list succeeds, every leaf box satisfies the box property, and
bisection steps combine.
-/
import WCheck

set_option linter.unusedVariables false

namespace WMain.Chk

/-- tokens: `0` empty-box leaf, `1` analytic leaf, `2` bound leaf (followed by its parameters),
`3 + d` bisection along coordinate `d` -/
def walk {n : ℕ} (D A : (Fin n → ℚ) → (Fin n → ℚ) → Bool)
    (P : (Fin n → ℚ) → (Fin n → ℚ) → List ℕ → Option (List ℕ)) :
    ℕ → (Fin n → ℚ) → (Fin n → ℚ) → List ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | _+1, _, _, [] => none
  | f+1, lo, hi, t :: r =>
    if t = 0 then (if D lo hi then some r else none)
    else if t = 1 then (if A lo hi then some r else none)
    else if t = 2 then P lo hi r
    else if h : t - 3 < n then
      (walk D A P f lo (Function.update hi ⟨t-3, h⟩ ((lo ⟨t-3, h⟩ + hi ⟨t-3, h⟩) / 2)) r).bind
        (fun r' => walk D A P f (Function.update lo ⟨t-3, h⟩ ((lo ⟨t-3, h⟩ + hi ⟨t-3, h⟩) / 2)) hi r')
    else none

theorem walk_sound {n : ℕ} (D A : (Fin n → ℚ) → (Fin n → ℚ) → Bool)
    (P : (Fin n → ℚ) → (Fin n → ℚ) → List ℕ → Option (List ℕ))
    (G : (Fin n → ℚ) → (Fin n → ℚ) → Prop)
    (hD : ∀ lo hi, D lo hi = true → G lo hi) (hA : ∀ lo hi, A lo hi = true → G lo hi)
    (hP : ∀ lo hi r r', P lo hi r = some r' → G lo hi)
    (hS : ∀ lo hi (d : Fin n), G lo (Function.update hi d ((lo d + hi d) / 2)) →
      G (Function.update lo d ((lo d + hi d) / 2)) hi → G lo hi) :
    ∀ f lo hi toks r, walk D A P f lo hi toks = some r → G lo hi := by
  intro f
  induction f with
  | zero => intro lo hi toks r h; simp [walk] at h
  | succ f ih =>
    intro lo hi toks r h
    cases toks with
    | nil => simp [walk] at h
    | cons t rest =>
      simp only [walk] at h
      by_cases h0 : t = 0
      · rw [if_pos h0] at h
        by_cases hd : D lo hi = true
        · exact hD lo hi hd
        · simp [hd] at h
      · rw [if_neg h0] at h
        by_cases h1 : t = 1
        · rw [if_pos h1] at h
          by_cases ha : A lo hi = true
          · exact hA lo hi ha
          · simp [ha] at h
        · rw [if_neg h1] at h
          by_cases h2 : t = 2
          · rw [if_pos h2] at h; exact hP lo hi rest r h
          · rw [if_neg h2] at h
            by_cases hn : t - 3 < n
            · rw [dif_pos hn] at h
              obtain ⟨r', hr1, hr2⟩ := Option.bind_eq_some_iff.mp h
              exact hS lo hi ⟨t-3, hn⟩ (ih _ _ _ _ hr1) (ih _ _ _ _ hr2)
            · rw [dif_neg hn] at h; simp at h

/-- the box lies inside the root box -/
def InRoot {n : ℕ} (rlo rhi lo hi : Fin n → ℚ) : Prop :=
  ∀ i, rlo i ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ rhi i

/-- every point of the box (inside the root) satisfies `C` -/
def Good {n : ℕ} (rlo rhi : Fin n → ℚ) (C : (Fin n → ℝ) → Prop) (lo hi : Fin n → ℚ) : Prop :=
  InRoot rlo rhi lo hi → ∀ x : Fin n → ℝ,
    (∀ i, ((lo i : ℚ) : ℝ) ≤ x i ∧ x i ≤ ((hi i : ℚ) : ℝ)) → C x

theorem good_split {n : ℕ} (rlo rhi : Fin n → ℚ) (C : (Fin n → ℝ) → Prop) (lo hi : Fin n → ℚ)
    (d : Fin n) (h1 : Good rlo rhi C lo (Function.update hi d ((lo d + hi d) / 2)))
    (h2 : Good rlo rhi C (Function.update lo d ((lo d + hi d) / 2)) hi) : Good rlo rhi C lo hi := by
  intro hR x hx
  have hlm : lo d ≤ (lo d + hi d) / 2 := by have := (hR d).2.1; linarith
  have hmh : (lo d + hi d) / 2 ≤ hi d := by have := (hR d).2.1; linarith
  by_cases hxd : x d ≤ (((lo d + hi d) / 2 : ℚ) : ℝ)
  · refine h1 ?_ x ?_
    · intro i
      by_cases hi : i = d
      · subst hi
        simp only [Function.update_apply, if_true]
        exact ⟨(hR i).1, hlm, le_trans hmh (hR i).2.2⟩
      · simp only [Function.update_apply, hi, if_false]; exact hR i
    · intro i
      by_cases hi : i = d
      · subst hi; simp only [Function.update_apply, if_true]; exact ⟨(hx i).1, hxd⟩
      · simp only [Function.update_apply, hi, if_false]; exact hx i
  · refine h2 ?_ x ?_
    · intro i
      by_cases hi : i = d
      · subst hi
        simp only [Function.update_apply, if_true]
        exact ⟨le_trans (hR i).1 hlm, hmh, (hR i).2.2⟩
      · simp only [Function.update_apply, hi, if_false]; exact hR i
    · intro i
      by_cases hi : i = d
      · subst hi; simp only [Function.update_apply, if_true]; exact ⟨le_of_lt (not_le.1 hxd), (hx i).2⟩
      · simp only [Function.update_apply, hi, if_false]; exact hx i

theorem walk_good {n : ℕ} (D A : (Fin n → ℚ) → (Fin n → ℚ) → Bool)
    (P : (Fin n → ℚ) → (Fin n → ℚ) → List ℕ → Option (List ℕ))
    (rlo rhi : Fin n → ℚ) (C : (Fin n → ℝ) → Prop)
    (hD : ∀ lo hi, D lo hi = true → Good rlo rhi C lo hi)
    (hA : ∀ lo hi, A lo hi = true → Good rlo rhi C lo hi)
    (hP : ∀ lo hi r r', P lo hi r = some r' → Good rlo rhi C lo hi)
    (f : ℕ) (toks : List ℕ) (r : List ℕ) (hw : walk D A P f rlo rhi toks = some r)
    (hroot : ∀ i, rlo i ≤ rhi i) :
    ∀ x : Fin n → ℝ, (∀ i, ((rlo i : ℚ) : ℝ) ≤ x i ∧ x i ≤ ((rhi i : ℚ) : ℝ)) → C x := by
  have := walk_sound D A P (Good rlo rhi C) hD hA hP (good_split rlo rhi C) f rlo rhi toks r hw
  exact this (fun i => ⟨le_rfl, hroot i, le_rfl⟩)

end WMain.Chk
