
namespace LPB1

/-! ## CREDIT Part B, Lemma 2.10 (pB:cut) -/

/-- **Lemma 2.10 (cut).**  For every utility `u`, weighting `h`, lottery `X` and `c`:
`V_h(X) = V_h(X ∧ c) + V_h(X ∨ c) - u(c)`, where `X ∧ c` and `X ∨ c` are the laws of
`min(X,c)` and `max(X,c)`.  Only `h 0 = 0`, `h 1 = 1` are used; `u` is arbitrary and `c` need
not lie in `I`. -/
theorem cut_lemma (u h : ℝ → ℝ) (h0 : h 0 = 0) (h1 : h 1 = 1) (X : Lottery) (c : ℝ) :
    V u h X = V u h (X.map (fun x => min x c)) + V u h (X.map (fun x => max x c)) - u c := by
  have hmin : MonotoneOn (fun x => min x c) X.supp := fun x _ y _ hxy => min_le_min_right c hxy
  have hmax : MonotoneOn (fun x => max x c) X.supp := fun x _ y _ hxy => max_le_max_right c hxy
  rw [X.V_map u h _ hmin, X.V_map u h _ hmax, ← Finset.sum_add_distrib]
  have hpt : ∀ x ∈ X.supp, (h (X.S x) - h (X.Sgt x)) * u (min x c) +
      (h (X.S x) - h (X.Sgt x)) * u (max x c) =
      (h (X.S x) - h (X.Sgt x)) * u x + (h (X.S x) - h (X.Sgt x)) * u c := by
    intro x _
    rcases le_total x c with hxc | hxc
    · rw [min_eq_left hxc, max_eq_right hxc]
    · rw [min_eq_right hxc, max_eq_left hxc]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, X.sum_rank h, h0, h1]
  unfold V
  ring

/-- Second identity of the cut lemma (H8-note Lemma lem:cut): with `m₁ = E(X ∧ c)`,
`m₂ = E(X ∨ c)`, `E X = m₁ + m₂ - c` and
`gap(X) = gap(X ∧ c) + gap(X ∨ c) + [u(m₁) + u(m₂) - u(c) - u(m₁ + m₂ - c)]`. -/
theorem cut_lemma_gap (u h : ℝ → ℝ) (h0 : h 0 = 0) (h1 : h 1 = 1) (X : Lottery) (c : ℝ) :
    X.mean = (X.map (fun x => min x c)).mean + (X.map (fun x => max x c)).mean - c ∧
    gap u h X = gap u h (X.map (fun x => min x c)) + gap u h (X.map (fun x => max x c)) +
      (u (X.map (fun x => min x c)).mean + u (X.map (fun x => max x c)).mean - u c -
        u ((X.map (fun x => min x c)).mean + (X.map (fun x => max x c)).mean - c)) := by
  have hmean : X.mean = (X.map (fun x => min x c)).mean + (X.map (fun x => max x c)).mean - c := by
    rw [X.map_mean, X.map_mean, ← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ X.supp, X.p x * min x c + X.p x * max x c = X.p x * x + X.p x * c := by
      intro x _
      rcases le_total x c with hxc | hxc
      · rw [min_eq_left hxc, max_eq_right hxc]
      · rw [min_eq_right hxc, max_eq_left hxc]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, X.total]
    unfold Lottery.mean; ring
  refine ⟨hmean, ?_⟩
  unfold gap
  rw [← hmean, cut_lemma u h h0 h1 X c]
  ring

end LPB1
