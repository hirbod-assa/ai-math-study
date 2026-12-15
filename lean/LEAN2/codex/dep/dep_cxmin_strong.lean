/-
dep:cxmin:strong. Three uniform six-point margins have no convex-order
minimum, with exact gap 1/8, and nonexistence persists in a W₁ ball.

A indexes D's atoms, phi is the document's dual function, stop is
(x-t)₊, and L represents expectation of functions of the three atoms.
Its linearity, positivity and uniform marginals are stated explicitly.
The two cyclic couplings are expressed through their scenario averages.
This checks nonexistence and the exact two-level gap in (i).
The stability deduction assumes the two-way cost transfer in (ii).
The all-level upper bound, construction of the transport, and explicit
continuous example are outside this check.
-/
import Mathlib

namespace DepStrong
set_option maxHeartbeats 1000000

noncomputable def A (i : Fin 6) : ℝ := ![0, 4, 9, 12, 14, 18] i
noncomputable def phi (i : Fin 6) : ℝ := ![-4, -2, 0, 1, 2, 4] i
noncomputable def stop (t s : ℝ) : ℝ := max (s - t) 0

theorem dual (i j k : Fin 6) :
    2 * (phi i + phi j + phi k) ≤ stop 28 (A i + A j + A k) + stop 30 (A i + A j + A k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [A, phi, stop, Matrix.cons_val_zero, Matrix.cons_val_succ, max_def]

noncomputable def cost (t : ℝ) (i j k : Fin 6) := stop t (A i + A j + A k)

noncomputable def C28 (f : Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  (f 0 2 5 + f 2 5 0 + f 5 0 2 + f 0 4 4 + f 4 4 0 + f 4 0 4 +
   f 1 2 5 + f 2 5 1 + f 5 1 2 + f 1 3 3 + f 3 3 1 + f 3 1 3) / 12

noncomputable def C30 (f : Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  (f 0 2 5 + f 2 5 0 + f 5 0 2 + f 1 3 4 + f 3 4 1 + f 4 1 3) / 6

theorem witness_marginals (v : Fin 6 → ℝ) :
    let m := (v 0 + v 1 + v 2 + v 3 + v 4 + v 5) / 6
    C28 (fun i _ _ => v i) = m ∧ C28 (fun _ j _ => v j) = m ∧
    C28 (fun _ _ k => v k) = m ∧ C30 (fun i _ _ => v i) = m ∧
    C30 (fun _ j _ => v j) = m ∧ C30 (fun _ _ k => v k) = m := by
  dsimp [C28, C30]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem equal_mixture_regret :
    max ((C28 (cost 28) + C30 (cost 28)) / 2 - C28 (cost 28))
        ((C28 (cost 30) + C30 (cost 30)) / 2 - C30 (cost 30)) = 1 / 8 := by
  norm_num [C28, C30, cost, A, stop, max_def]

theorem twoLevelGap
    (L : (Fin 6 → Fin 6 → Fin 6 → ℝ) →ₗ[ℝ] ℝ)
    (mono : ∀ f g : Fin 6 → Fin 6 → Fin 6 → ℝ, (∀ i j k, f i j k ≤ g i j k) → L f ≤ L g)
    (h₁ : L (fun i _ _ => phi i) = 1 / 6)
    (h₂ : L (fun _ j _ => phi j) = 1 / 6)
    (h₃ : L (fun _ _ k => phi k) = 1 / 6) :
    1 ≤ L (cost 28) + L (cost 30) ∧
    1 / 8 ≤ max (L (cost 28) - C28 (cost 28)) (L (cost 30) - C30 (cost 30)) := by
  let f : Fin 6 → Fin 6 → Fin 6 → ℝ := fun i _ _ => phi i
  let g : Fin 6 → Fin 6 → Fin 6 → ℝ := fun _ j _ => phi j
  let h : Fin 6 → Fin 6 → Fin 6 → ℝ := fun _ _ k => phi k
  have hh := mono ((2 : ℝ) • (f + g + h)) (cost 28 + cost 30) (fun i j k => by simpa [f, g, h, cost, smul_eq_mul] using dual i j k)
  rw [map_smul, map_add, map_add, map_add] at hh
  change (2 : ℝ) * (L f + L g + L h) ≤ _ at hh
  change L f = _ at h₁
  change L g = _ at h₂
  change L h = _ at h₃
  have a : C28 (cost 28) = 3 / 4 := by norm_num [C28, C30, cost, A, stop, max_def]
  have b : C30 (cost 30) = 0 := by norm_num [C28, C30, cost, A, stop, max_def]
  rw [a, b]
  have low : 1 ≤ L (cost 28) + L (cost 30) := by linarith
  exact ⟨low, by
    have := le_max_left (L (cost 28) - 3 / 4) (L (cost 30) - 0)
    have := le_max_right (L (cost 28) - 3 / 4) (L (cost 30) - 0)
    linarith⟩

/-- The two-level certificate transfers through couplings whose two costs
each change by at most three times the marginal transport distance. -/
theorem stability {C D : Type*} (base : C → Bool → ℝ) (perturbed : D → Bool → ℝ)
    (c28 c30 : C) (δ : ℝ) (radius : δ < 1 / 48)
    (lower : ∀ c, 1 ≤ base c false + base c true)
    (upper : base c28 false + base c30 true ≤ 3 / 4)
    (forward : ∀ c, ∃ d, ∀ t, |base c t - perturbed d t| ≤ 3 * δ)
    (backward : ∀ d, ∃ c, ∀ t, |base c t - perturbed d t| ≤ 3 * δ) :
    ¬ ∃ d, ∀ d' t, perturbed d t ≤ perturbed d' t := by
  rintro ⟨d, h⟩
  obtain ⟨p, hp⟩ := forward c28
  obtain ⟨q, hq⟩ := forward c30
  obtain ⟨c, hc⟩ := backward d
  linarith [lower c, h p false, h q true, (abs_le.mp (hc false)).2,
    (abs_le.mp (hc true)).2, (abs_le.mp (hp false)).1, (abs_le.mp (hq true)).1]

end DepStrong

#print axioms DepStrong.dual
#print axioms DepStrong.twoLevelGap
#print axioms DepStrong.witness_marginals
#print axioms DepStrong.equal_mixture_regret
#print axioms DepStrong.stability
