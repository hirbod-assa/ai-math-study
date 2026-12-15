/-
dep:cxmin:strong. Three uniform six-point margins have no convex-order
minimum, with exact gap 1/8, and nonexistence persists in a W₁ ball.

A indexes D's atoms, phi is the document's dual function, stop is
(x-t)₊, and L represents expectation of functions of the three atoms.
Its linearity, positivity and uniform marginals are stated explicitly.
The two cyclic couplings are expressed through their scenario averages.
This checks the lower bound and exact all-level regret in the finite
expectation model for (i). minimumCost is the stop-loss minimum, computed
by integer interpolation and attained by one of the two cyclic couplings
at each level. The equiprobable mixture of the witnesses has regret ≤1/8
at every level.
The stability deduction assumes the two-way cost transfer in (ii).
Construction of the transport and the explicit continuous example are outside this check.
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

namespace DepStrong

set_option maxHeartbeats 1500000

private theorem stop_affine_between_integers (s j : ℤ) {t : ℝ}
    (ht : (j : ℝ) ≤ t) (ht' : t ≤ (j : ℝ) + 1) :
    stop t s = ((j : ℝ) + 1 - t) * stop j s + (t - j) * stop ((j : ℝ)+1) s := by
  by_cases h : s ≤ j
  · have hs : (s : ℝ) ≤ j := by exact_mod_cast h
    simp [stop, max_eq_right (show (s : ℝ)-t ≤ 0 by linarith),
      max_eq_right (show (s : ℝ)-j ≤ 0 by linarith),
      max_eq_right (show (s : ℝ)-((j : ℝ)+1) ≤ 0 by linarith)]
  · have hs : (j : ℝ)+1 ≤ s := by
      exact_mod_cast (show j+1 ≤ s by omega)
    simp only [stop, max_eq_left (show 0 ≤ (s : ℝ)-t by linarith),
      max_eq_left (show 0 ≤ (s : ℝ)-j by linarith),
      max_eq_left (show 0 ≤ (s : ℝ)-((j : ℝ)+1) by linarith)]
    ring

private theorem A_is_integer (i : Fin 6) : ∃ k : ℤ, A i = k := by
  refine ⟨(![0, 4, 9, 12, 14, 18] : Fin 6 → ℤ) i, ?_⟩
  fin_cases i <;> norm_num [A]

private theorem expectation_affine (L : (Fin 6 → Fin 6 → Fin 6 → ℝ) →ₗ[ℝ] ℝ)
    (j : ℤ) {t : ℝ} (ht : (j : ℝ) ≤ t) (ht' : t ≤ (j : ℝ) + 1) :
    L (cost t) = ((j : ℝ)+1-t) * L (cost j) + (t-j) * L (cost ((j : ℝ)+1)) := by
  have he : cost t = ((j : ℝ)+1-t) • cost j + (t-j) • cost ((j : ℝ)+1) := by
    funext a b c
    obtain ⟨x, hx⟩ := A_is_integer a
    obtain ⟨y, hy⟩ := A_is_integer b
    obtain ⟨z, hz⟩ := A_is_integer c
    simpa [cost, hx, hy, hz] using stop_affine_between_integers (x+y+z) j ht ht'
  rw [he, map_add, map_smul, map_smul]
  rfl

noncomputable def minimumCost (t : ℝ) : ℝ :=
  if t ≤ 27 then 57/2-t else if t ≤ 28 then 3/2-3/4*(t-27)
  else if t ≤ 29 then 3/4-1/4*(t-28) else if t ≤ 30 then 1/2-1/2*(t-29) else 0

/-- All-level lower bound on the stop-loss minimum in the six-atom model.
The marginals enter through the sum mean, normalization and dual moments. -/
theorem minimumCost_lower
    (L : (Fin 6 → Fin 6 → Fin 6 → ℝ) →ₗ[ℝ] ℝ)
    (mono : ∀ f g : Fin 6 → Fin 6 → Fin 6 → ℝ, (∀ i j k, f i j k ≤ g i j k) → L f ≤ L g)
    (hprob : L 1 = 1) (hm : L (fun i j k => A i + A j + A k) = 57/2)
    (h₁ : L (fun i _ _ => phi i) = 1 / 6)
    (h₂ : L (fun _ j _ => phi j) = 1 / 6)
    (h₃ : L (fun _ _ k => phi k) = 1 / 6) (t : ℝ) :
    minimumCost t ≤ L (cost t) := by
  let v : Fin 6 → Fin 6 → Fin 6 → ℝ := fun i j k => phi i + phi j + phi k
  have hv : L v = 1/2 := by
    change L ((fun i _ _ => phi i) + (fun _ j _ => phi j) + (fun _ _ k => phi k)) = _
    rw [map_add, map_add, h₁, h₂, h₃]
    norm_num
  have hmean (u : ℝ) : 57/2-u ≤ L (cost u) := by
    have hh := mono ((fun i j k => A i + A j + A k) - u • 1) (cost u)
      (fun i j k => by simpa [cost, stop] using le_max_left (A i + A j + A k - u) 0)
    rwa [map_sub, map_smul, hm, hprob, smul_eq_mul, mul_one] at hh
  have hn (u : ℝ) : 0 ≤ L (cost u) := by
    simpa using mono 0 (cost u) (fun i j k => by simpa [cost, stop] using le_max_right (A i + A j + A k - u) 0)
  have h28 : 3/4 ≤ L (cost 28) := by
    have hd := mono ((3/2 : ℝ) • v) (cost 28) (by
      intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [v, cost, A, phi, stop, max_def])
    rw [map_smul, hv, smul_eq_mul] at hd
    norm_num at hd ⊢
    exact hd
  have h29 : 1/2 ≤ L (cost 29) := by
    have hd := mono v (cost 29) (by
      intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [v, cost, A, phi, stop, max_def])
    rwa [hv] at hd
  unfold minimumCost
  split_ifs with h27 h28t h29t h30
  · exact hmean _
  · have hi := expectation_affine L 27 (t := t) (by exact_mod_cast (le_of_not_ge h27)) (by norm_num; exact h28t)
    norm_num at hi
    rw [hi]
    nlinarith [mul_nonneg (show 0 ≤ 28-t by linarith) (show 0 ≤ L (cost 27)-3/2 by linarith [hmean 27]),
      mul_nonneg (show 0 ≤ t-27 by linarith) (show 0 ≤ L (cost 28)-3/4 by linarith)]
  · have hi := expectation_affine L 28 (t := t) (by exact_mod_cast (le_of_not_ge h28t)) (by norm_num; exact h29t)
    norm_num at hi
    rw [hi]
    nlinarith [mul_nonneg (show 0 ≤ 29-t by linarith) (show 0 ≤ L (cost 28)-3/4 by linarith),
      mul_nonneg (show 0 ≤ t-28 by linarith) (show 0 ≤ L (cost 29)-1/2 by linarith)]
  · have hi := expectation_affine L 29 (t := t) (by exact_mod_cast (le_of_not_ge h29t)) (by norm_num; exact h30)
    norm_num at hi
    rw [hi]
    nlinarith [mul_nonneg (show 0 ≤ 30-t by linarith) (show 0 ≤ L (cost 29)-1/2 by linarith),
      mul_nonneg (show 0 ≤ t-29 by linarith) (hn 30)]
  · exact hn _

theorem minimumCost_witness_and_regret (t : ℝ) :
    min (C28 (cost t)) (C30 (cost t)) = minimumCost t ∧
    (C28 (cost t) + C30 (cost t))/2 - minimumCost t ≤ 1/8 := by
  have hC28 : C28 (cost t) = (2 * stop t 28 + stop t 27 + stop t 31)/4 := by
    norm_num [C28, cost, A]
    ring
  have hC30 : C30 (cost t) = (stop t 27 + stop t 30)/2 := by
    norm_num [C30, cost, A]
    ring
  rw [hC28, hC30]
  have low (a : ℝ) (h : t ≤ a) : stop t a = a-t := max_eq_left (sub_nonneg.mpr h)
  have high (a : ℝ) (h : a ≤ t) : stop t a = 0 := max_eq_right (sub_nonpos.mpr h)
  by_cases h27 : t ≤ 27
  · rw [minimumCost, if_pos h27, low 27 h27, low 28 (by linarith), low 30 (by linarith), low 31 (by linarith)]
    constructor
    · rw [min_eq_left (by linarith)]
      ring
    · linarith
  by_cases h28 : t ≤ 28
  · rw [minimumCost, if_neg h27, if_pos h28, high 27 (by linarith), low 28 h28,
      low 30 (by linarith), low 31 (by linarith), min_eq_left (by linarith)]
    constructor <;> linarith
  by_cases h29 : t ≤ 29
  · rw [minimumCost, if_neg h27, if_neg h28, if_pos h29, high 27 (by linarith), high 28 (by linarith),
      low 30 (by linarith), low 31 (by linarith), min_eq_left (by linarith)]
    constructor <;> linarith
  by_cases h30 : t ≤ 30
  · rw [minimumCost, if_neg h27, if_neg h28, if_neg h29, if_pos h30, high 27 (by linarith),
      high 28 (by linarith), low 30 h30, low 31 (by linarith), min_eq_right (by linarith)]
    constructor <;> linarith
  rw [minimumCost, if_neg h27, if_neg h28, if_neg h29, if_neg h30,
    high 27 (by linarith), high 28 (by linarith), high 30 (by linarith)]
  by_cases h31 : t ≤ 31
  · rw [low 31 h31, min_eq_right (by linarith)]
    constructor <;> linarith
  · rw [high 31 (by linarith)]
    norm_num

end DepStrong

#print axioms DepStrong.minimumCost_lower
#print axioms DepStrong.minimumCost_witness_and_regret
