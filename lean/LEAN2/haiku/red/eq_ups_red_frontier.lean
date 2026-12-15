import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Convex.Topology

/-!
Frontier helper for eq:ups:red. Model-free step: if K = S - R^n_+ (the downward
closure of a set S of utility vectors) is convex, then every Pareto optimum u of S
is supported by a nonnegative, nonzero weight vector l, i.e. u maximises
l . s over S. This is only the second half of the frontier conclusion. The
convexity of K is the open first half and is NOT proved here.
-/

namespace EqUpsRedFrontier

/-- Downward closure S - R^n_+. -/
def Dom {n : ℕ} (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {v | ∃ s ∈ S, v ≤ s}

lemma linear_formula {n : ℕ} (g : (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) :
    g x = ∑ i, x i * g (fun j => if i = j then (1:ℝ) else 0) := by
  rw [show g x = (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) x from rfl, LinearMap.pi_apply_eq_sum_univ]
  exact Finset.sum_congr rfl (fun i _ => by rw [smul_eq_mul]; rfl)

theorem pareto_supported {n : ℕ} (hn : 0 < n) {S : Set (Fin n → ℝ)}
    (hconv : Convex ℝ (Dom S)) {u : Fin n → ℝ} (hu : u ∈ S)
    (hpar : ∀ s ∈ S, u ≤ s → s = u) :
    ∃ l : Fin n → ℝ, (∀ i, 0 ≤ l i) ∧ (∃ i, l i ≠ 0) ∧
      ∀ s ∈ S, ∑ i, l i * s i ≤ ∑ i, l i * u i := by
  -- open box strictly below u, contained in K
  have hO : IsOpen (Set.univ.pi (fun j : Fin n => Set.Iio (u j))) :=
    isOpen_set_pi Set.finite_univ (fun j _ => isOpen_Iio)
  have hOK : Set.univ.pi (fun j : Fin n => Set.Iio (u j)) ⊆ Dom S := by
    intro v hv
    exact ⟨u, hu, fun j => le_of_lt (Set.mem_Iio.1 (Set.mem_univ_pi.1 hv j))⟩
  have hOint : Set.univ.pi (fun j : Fin n => Set.Iio (u j)) ⊆ interior (Dom S) :=
    interior_maximal hOK hO
  -- u is not interior to K (Pareto)
  have hu_not : u ∉ interior (Dom S) := by
    intro hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u hmem
    have hvball : (fun i => u i + δ / 2) ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      have habs : |u i + δ / 2 - u i| = δ / 2 := by
        rw [show u i + δ / 2 - u i = δ / 2 by ring]
        exact abs_of_pos (half_pos hδ)
      rw [Real.dist_eq, habs]
      linarith
    have hvK : (fun i => u i + δ / 2) ∈ Dom S := interior_subset (hball hvball)
    obtain ⟨s, hs, hvs⟩ := hvK
    have hle : u ≤ (fun i => u i + δ / 2) := fun i => by
      show u i ≤ u i + δ / 2
      linarith [half_pos hδ]
    have hs_eq : s = u := hpar s hs (le_trans hle hvs)
    have h1 : u ⟨0, hn⟩ + δ / 2 ≤ s ⟨0, hn⟩ := hvs ⟨0, hn⟩
    rw [hs_eq] at h1
    linarith [half_pos hδ]
  -- separate u from the open convex set interior K
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hu_not
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, ∀ i, c i = f (fun j => if i = j then (1:ℝ) else 0) :=
    ⟨_, fun i => rfl⟩
  have hfl : ∀ x, f x = ∑ i, x i * c i := fun x => by
    rw [linear_formula f x]
    exact Finset.sum_congr rfl (fun i _ => by rw [hc i])
  have ha0O : (fun j => u j - 1) ∈ Set.univ.pi (fun j : Fin n => Set.Iio (u j)) :=
    Set.mem_univ_pi.2 (fun j => by
      show u j - 1 < u j
      linarith)
  have ha0 : f (fun j => u j - 1) < f u := hf _ (hOint ha0O)
  -- nonnegativity of the weights
  have hnonneg : ∀ i, 0 ≤ c i := by
    intro i
    by_contra hneg
    push Not at hneg
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (-(|f u - f (fun j => u j - 1)| + 1)) / c i := ⟨_, rfl⟩
    have ht_pos : 0 < t := by
      rw [ht]
      exact div_pos_of_neg_of_neg (by linarith [abs_nonneg (f u - f (fun j => u j - 1))]) hneg
    have ht_mul : t * c i = -(|f u - f (fun j => u j - 1)| + 1) := by
      rw [ht]
      exact div_mul_cancel₀ _ (ne_of_lt hneg)
    have hwO : (fun j => u j - 1 - t * (if i = j then (1:ℝ) else 0)) ∈
        Set.univ.pi (fun j : Fin n => Set.Iio (u j)) := by
      apply Set.mem_univ_pi.2
      intro j
      show u j - 1 - t * (if i = j then (1:ℝ) else 0) < u j
      split_ifs <;> linarith
    have hwlt := hf _ (hOint hwO)
    have hfw : f (fun j => u j - 1 - t * (if i = j then (1:ℝ) else 0))
        = f (fun j => u j - 1) - t * c i := by
      have hfun : (fun j => u j - 1 - t * (if i = j then (1:ℝ) else 0))
          = (fun j => u j - 1) - t • (fun j : Fin n => if i = j then (1:ℝ) else 0) := by
        funext j
        simp
      rw [hfun, map_sub, map_smul, smul_eq_mul, hc i]
    rw [hfw] at hwlt
    linarith [le_abs_self (f u - f (fun j => u j - 1))]
  -- some weight is nonzero
  have hnz : ∃ i, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hfl (fun j => u j - 1)
    have h2 := hfl u
    simp only [hall, mul_zero, Finset.sum_const_zero] at h1 h2
    linarith
  -- closure argument: K lies in the closure of interior K, where f <= f u
  have hne : (interior (Dom S)).Nonempty := ⟨_, hOint ha0O⟩
  have hsub : Dom S ⊆ closure (interior (Dom S)) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have hclos : closure (interior (Dom S)) ⊆ {v | f v ≤ f u} :=
    closure_minimal (fun v hv => le_of_lt (hf v hv)) (isClosed_le f.continuous continuous_const)
  refine ⟨c, hnonneg, hnz, fun s hs => ?_⟩
  have hfs : f s ≤ f u := hclos (hsub ⟨s, hs, le_rfl⟩)
  rw [hfl s, hfl u] at hfs
  have e1 : ∑ i, c i * s i = ∑ i, s i * c i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have e2 : ∑ i, c i * u i = ∑ i, u i * c i := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [e1, e2]
  exact hfs

#print axioms EqUpsRedFrontier.pareto_supported
#print axioms EqUpsRedFrontier.linear_formula

end EqUpsRedFrontier
