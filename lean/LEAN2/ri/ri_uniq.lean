import Mathlib

/-!
# ri:uniq — uniqueness of the block representation

Two representations of the same generator differ by an affine term on
each cell and the corresponding linear term in the cell masses. In cells
of size at least three, the entropy coefficient is unique.

Definitions. `K` indexes cells and `State k` indexes states in cell `k`.
`Simplex` is the set of nonnegative vectors with sum one. `vertex i` is
the distribution concentrated at `i`. A posterior with cell masses `s`
and within-cell distributions `q` has state mass `s.val k * (q k).val i`.
`linear b q` is the within-cell dot product. `difference` subtracts the
two representations with `psi = Φ - Φ'`, `gap = G - G'` and
`beta = b - b'`. `negativeEntropy` sums `q * log q` over the cell.

Scope. The statement assumes the two block representations from ri:T1c.
It uses mass and conditional coordinates on the closed simplex, including
zero-mass cells whose conditionals are arbitrary and whose terms vanish.
`block_uniqueness` also verifies the converse compensation formula.
-/

open scoped BigOperators

namespace DeferredRI

def Simplex (I : Type*) [Fintype I] :=
  {p : I → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

noncomputable def vertex {I : Type*} [Fintype I] (i : I) : Simplex I := by
  classical
  exact ⟨fun j => if j = i then 1 else 0, by intro j; by_cases h : j = i <;> simp [h], by simp⟩

noncomputable def linear {I : Type*} [Fintype I] (b : I → ℝ) (q : Simplex I) : ℝ :=
  ∑ i, b i * q.val i

@[simp] theorem linear_vertex {I : Type*} [Fintype I] (b : I → ℝ) (i : I) :
    linear b (vertex i) = b i := by
  classical
  simp [linear, vertex, mul_ite]

noncomputable def difference {K : Type*} [Fintype K] {State : K → Type*}
    [∀ k, Fintype (State k)] (psi : ∀ k, Simplex (State k) → ℝ)
    (gap : Simplex K → ℝ) (beta : ∀ k, State k → ℝ)
    (s : Simplex K) (q : ∀ k, Simplex (State k)) : ℝ :=
  (∑ k, s.val k * (psi k (q k) + linear (beta k) (q k))) + gap s

theorem block_uniqueness {K : Type*} [Fintype K] {State : K → Type*}
    [∀ k, Fintype (State k)] [∀ k, Nonempty (State k)]
    (psi : ∀ k, Simplex (State k) → ℝ) (gap : Simplex K → ℝ)
    (beta : ∀ k, State k → ℝ) :
    (∀ s q, difference psi gap beta s q = 0) ↔
      ∃ c : K → ℝ, (∀ k q, psi k q = c k - linear (beta k) q) ∧
        ∀ s : Simplex K, gap s = -(∑ k, s.val k * c k) := by
  classical
  constructor
  · intro h
    let c : K → ℝ := fun k => -gap (vertex k)
    let base : ∀ k, Simplex (State k) := fun k => vertex (Classical.choice inferInstance)
    have hcell (k : K) (q : Simplex (State k)) :
        psi k q + linear (beta k) q = c k := by
      have hk := h (vertex k) (Function.update base k q)
      simp only [difference] at hk
      have mass (l : K) : (vertex k).val l = if l = k then 1 else 0 := rfl
      simp [mass, ite_mul] at hk
      dsimp [c]
      linarith
    refine ⟨c, fun k q => eq_sub_of_add_eq (hcell k q), fun s => ?_⟩
    have hs := h s base
    unfold difference at hs
    simp_rw [hcell] at hs
    linarith
  · rintro ⟨c, hc, hg⟩ s q
    simp only [difference, hc, sub_add_cancel, hg, add_neg_cancel]

noncomputable def negativeEntropy {I : Type*} [Fintype I] (q : Simplex I) : ℝ :=
  ∑ i, q.val i * Real.log (q.val i)

@[simp] theorem entropy_vertex {I : Type*} [Fintype I] (i : I) :
    negativeEntropy (vertex i) = 0 := by
  classical
  simp [negativeEntropy, vertex, ite_mul]

/-- A nonzero multiple of negative entropy cannot be affine on a cell with two
distinct states. The proposition applies this on its cells of size at least three. -/
theorem entropy_coefficient_unique {I : Type*} [Fintype I] {i j : I} (hij : i ≠ j)
    (a a' c : ℝ) (b : I → ℝ)
    (h : ∀ q : Simplex I, (a - a') * negativeEntropy q = c - linear b q) :
    a = a' ∧ ∀ k, b k = c := by
  classical
  have hb (k : I) : b k = c := by
    have hk := h (vertex k)
    simp at hk
    linarith
  let q : Simplex I := ⟨fun k => (vertex i).val k / 2 + (vertex j).val k / 2,
    by
      intro k
      exact add_nonneg (by positivity [ (vertex i).property.1 k ])
        (by positivity [ (vertex j).property.1 k ]),
    by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        (vertex i).property.2, (vertex j).property.2]
      norm_num⟩
  have hq (k : I) : q.val k = if k ∈ ({i, j} : Finset I) then 1 / 2 else 0 := by
    by_cases hki : k = i
    · subst k
      simp [q, vertex, hij]
    by_cases hkj : k = j
    · subst k
      simp [q, vertex, hij.symm]
    simp [q, vertex, hki, hkj]
  have he : negativeEntropy q = Real.log (1 / 2 : ℝ) := by
    unfold negativeEntropy
    have term (k : I) : q.val k * Real.log (q.val k) =
        if k ∈ ({i, j} : Finset I) then (1 / 2) * Real.log (1 / 2) else 0 := by
      by_cases hk : k ∈ ({i, j} : Finset I) <;> simp [hq, hk]
    simp_rw [term]
    rw [← Finset.sum_filter]
    have filtered : Finset.univ.filter (fun k : I => k ∈ ({i, j} : Finset I)) =
        {i, j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [filtered, Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
    ring
  have hl : linear b q = c := by
    simp_rw [linear, hb, ← Finset.mul_sum, q.property.2, mul_one]
  have hd := h q
  rw [hl, sub_self, he] at hd
  have hlog : Real.log (1 / 2 : ℝ) ≠ 0 :=
    ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hlog), hb⟩

/-- The affine ambiguity and the uniqueness of the entropy coefficients in
one statement. The entropy-form hypothesis is imposed only on large cells. -/
theorem representation_unique {K : Type*} [Fintype K] {State : K → Type*}
    [∀ k, Fintype (State k)] [∀ k, Nonempty (State k)]
    (psi : ∀ k, Simplex (State k) → ℝ) (gap : Simplex K → ℝ)
    (beta : ∀ k, State k → ℝ) (a a' : K → ℝ)
    (h : ∀ s q, difference psi gap beta s q = 0)
    (hEntropy : ∀ k, 3 ≤ Fintype.card (State k) →
      ∀ q, psi k q = (a k - a' k) * negativeEntropy q) :
    ∃ c : K → ℝ, (∀ k q, psi k q = c k - linear (beta k) q) ∧
      (∀ s : Simplex K, gap s = -(∑ k, s.val k * c k)) ∧
      ∀ k, 3 ≤ Fintype.card (State k) → a k = a' k ∧ ∀ i, beta k i = c k := by
  obtain ⟨c, hcell, hgap⟩ := (block_uniqueness psi gap beta).mp h
  refine ⟨c, hcell, hgap, fun k hk => ?_⟩
  have : Nontrivial (State k) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne (State k)
  exact entropy_coefficient_unique hij (a k) (a' k) (c k) (beta k)
    (fun q => (hEntropy k hk q).symm.trans (hcell k q))

#print axioms representation_unique
#print axioms block_uniqueness
#print axioms entropy_coefficient_unique

end DeferredRI
