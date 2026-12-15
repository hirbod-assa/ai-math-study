
lemma all_cert (a b c d : Fin 3) (h1 : a ≠ b) (h2 : c ≠ d) : Cert a b c d := by
  fin_cases a <;> fin_cases b <;> (try exact absurd rfl h1) <;>
    fin_cases c <;> fin_cases d <;> (try exact absurd rfl h2) <;>
    first
CASES

theorem exD3 :
    (IsCap v0 ∧ IsCap v1 ∧ IsCap v2 ∧ IsCap v3) ∧
    (Supermod v0 ∧ Supermod v1 ∧ Supermod v2 ∧ Supermod v3) ∧
    (∀ σ τ : Equiv.Perm (Fin 3), ∃ lam ∈ Delta 3,
      (∀ B ∈ chain σ, vmix lam vv B ≤ v0 B) ∧ (∀ B ∈ chain τ, v0 B ≤ vmix lam vv B)) ∧
    (∀ {L : Type} (u : L → ℝ), (interior (Set.range u)).Nonempty → FP u v0 vv) ∧
    ¬ ∃ lam ∈ Delta 3, ∀ B, v0 B = vmix lam vv B := by
  have cond : ∀ σ τ : Equiv.Perm (Fin 3), ∃ lam ∈ Delta 3,
      (∀ B ∈ chain σ, vmix lam vv B ≤ v0 B) ∧ (∀ B ∈ chain τ, v0 B ≤ vmix lam vv B) := by
    intro σ τ
    have hne : ∀ π : Equiv.Perm (Fin 3), π 0 ≠ π 1 := fun π h => absurd (π.injective h) (by decide)
    obtain ⟨lam, hl, a, b, c, d⟩ := all_cert (σ 0) (σ 1) (τ 0) (τ 1) (hne σ) (hne τ)
    refine ⟨lam, hl, fun B hB => ?_, fun B hB => ?_⟩
    · rcases (chain3 σ B).mp hB with rfl | rfl
      exacts [a, b]
    · rcases (chain3 τ B).mp hB with rfl | rfl
      exacts [c, d]
  refine ⟨⟨cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num),
      cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num)⟩,
    ⟨cap3_supermod _ _ _ _ _ _ (by norm_num), cap3_supermod _ _ _ _ _ _ (by norm_num),
      cap3_supermod _ _ _ _ _ _ (by norm_num), cap3_supermod _ _ _ _ _ _ (by norm_num)⟩,
    cond, fun u hU => (theoremE (by norm_num) u hU v0 vv).mpr cond, ?_⟩
  rintro ⟨lam, hl, h⟩
  have a := h {0}
  have b := h {1}
  have c := h {2}
  have s := hl.2
  rw [Fin.sum_univ_three] at s
  norm_num [vmix, vv, v0, v1, v2, v3, cap3, Fin.sum_univ_three, Fin.ext_iff] at a b c
  linarith
end D3

end AggCEU

#print axioms AggCEU.N1.nonsuff_i
#print axioms AggCEU.N2.nonsuff_ii_convex
#print axioms AggCEU.N3.nonsuff_ii_nonconvex
#print axioms AggCEU.D3.exD3
