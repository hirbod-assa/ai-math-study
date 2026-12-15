namespace LPB1

/-- The gap of the lottery with masses `p` and values `y` and rank weights `ω`. -/
noncomputable def Gam {N : ℕ} (u : ℝ → ℝ) (p ω : Fin N → ℝ) (y : Fin N → ℝ) : ℝ :=
  ∑ i, ω i * u (y i) - u (∑ i, p i * y i)

/-- **rdu:red, Step 2 (vertices)**.  For fixed positive masses `p` (levels fixed) and rank weights
`ω ≥ 0`, the maximum of `Γ(y) = Σ ω_i u(y_i) - u(Σ p_i y_i)` over the ordered vectors with values in
the interval of a piecewise-linear `u` is attained at a vector whose distinct coordinates are all
knots, or all but one are knots and the mean `Σ p_i y_i` is a knot. -/
theorem red_vertex (u : ℝ → ℝ) (n : ℕ) (c σ : ℕ → ℝ) (P : PLdata u n c σ) {N : ℕ} (p ω : Fin N → ℝ)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hω : ∀ i, 0 ≤ ω i) :
    ∃ x ∈ MonoBox N (c 0) (c n), (∀ y ∈ MonoBox N (c 0) (c n), Gam u p ω y ≤ Gam u p ω x) ∧
      ((∀ i, x i ∈ P.knots) ∨
       (∃ i0, x i0 ∉ P.knots ∧ (∀ i, x i ∉ P.knots → x i = x i0) ∧ ∑ i, p i * x i ∈ P.knots)) := by
  set a := c 0 with ha
  set b := c n with hb
  have hucont : ContinuousOn u (Set.Icc a b) := P.cont n le_rfl
  have hab : a ≤ b := P.mono_c 0 n (Nat.zero_le _) le_rfl
  have hx0 : (fun _ : Fin N => a) ∈ MonoBox N a b :=
    ⟨fun i j _ => le_rfl, fun i => ⟨le_rfl, hab⟩⟩
  have hmean_mem : ∀ y ∈ MonoBox N a b, ∑ i, p i * y i ∈ Set.Icc a b := by
    intro y hy
    constructor
    · calc a = ∑ i, p i * a := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hy.2 i).1 (hp i).le)
    · calc ∑ i, p i * y i ≤ ∑ i, p i * b :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hy.2 i).2 (hp i).le)
      _ = b := by rw [← Finset.sum_mul, h1, one_mul]
  have hGc : ContinuousOn (Gam u p ω) (MonoBox N a b) :=
    (continuousOn_sum_u ω hucont).sub
      (hucont.comp (by fun_prop : Continuous fun y : Fin N → ℝ => ∑ i, p i * y i).continuousOn
        hmean_mem)
  obtain ⟨x, hx, hmax, hext⟩ :=
    exists_extremal_max _ (isCompact_monoBox N a b) ⟨_, hx0⟩ (Gam u p ω) hGc
  refine ⟨x, hx, hmax, ?_⟩
  have two : ∀ v1 v2, v1 ≠ v2 → (∃ i, x i = v1) → (∃ i, x i = v2) → v1 ∉ P.knots →
      v2 ∉ P.knots → False := by
    intro v1 v2 ne m1 m2 k1 k2
    have mem : ∀ v, (∃ i, x i = v) → v ∈ Set.Icc a b := by
      rintro v ⟨i, rfl⟩; exact hx.2 i
    obtain ⟨d, A, B, hd, eA, eB, hs⟩ := two_blocks p ω x hp h1 hω u hx v1 v2 ne m1 m2
      (P.affine_nonknot (mem v1 m1) k1).1 (P.affine_nonknot (mem v2 m2) k2).1
      (P.midCvx_nonknot (mem v1 m1) k1) (P.midCvx_nonknot (mem v2 m2) k2)
    refine hd (hext d A B ?_)
    simp only [Gam]
    rw [eA, eB]
    linarith
  by_cases hfree : ∃ i, x i ∉ P.knots
  swap
  · left
    intro i
    by_contra hc
    exact hfree ⟨i, hc⟩
  right
  obtain ⟨i0, hi0⟩ := hfree
  refine ⟨i0, hi0, fun i hi => ?_, ?_⟩
  · by_contra ne
    exact two (x i) (x i0) ne ⟨i, rfl⟩ ⟨i0, rfl⟩ hi hi0
  · by_contra hmk
    have hzI : x i0 ∈ Set.Icc a b := hx.2 i0
    have hzo := (P.affine_nonknot hzI hi0).1
    set m := ∑ i, p i * x i with hm'
    have hmo : m ∈ Set.Ioo a b := by
      constructor
      · have : ∑ i, p i * a < ∑ i, p i * x i :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).1 (hp i).le)
            ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left hzo.1 (hp i0)⟩
        rwa [← Finset.sum_mul, h1, one_mul] at this
      · have : ∑ i, p i * x i < ∑ i, p i * b :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).2 (hp i).le)
            ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left hzo.2 (hp i0)⟩
        rwa [← Finset.sum_mul, h1, one_mul] at this
    obtain ⟨δ', hδ', gm⟩ := P.midCcv hmo (fun j j0 jn js e => hmk (e ▸ P.mem_knots (by omega)))
    obtain ⟨d, A, B, hd, ⟨t, ht, eA, eB⟩, hs⟩ := one_block p ω x hp hω u hx (x i0) ⟨i0, rfl⟩ hzo
      (P.midCvx_nonknot hzI hi0) δ' hδ' h1
    refine hd (hext d A B ?_)
    have := gm t ht
    simp only [Gam]
    rw [eA, eB]
    linarith

end LPB1
