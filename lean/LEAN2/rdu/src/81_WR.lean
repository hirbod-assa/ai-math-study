namespace LPB1

/-- The set of chord slopes of `u` (for convex `u`, its infimum is `inf_t u'_+(t)` and its supremum
is `sup_t u'_-(t)`). -/
def chordSlopes (u : ℝ → ℝ) : Set ℝ := {r | ∃ s t, s < t ∧ r = (u t - u s) / (t - s)}

/-- **rdu:wR**, lower bound `φ_u ≥ χ_{σ̄/σ_}` for a strictly increasing `u` on `ℝ` with chord slopes in
`[σ_, σ̄]`, `σ_ = inf`, `σ̄ = sup` of the chord slopes (`σ_ > 0`, `σ̄ < ∞`). -/
theorem wR_lower {u : ℝ → ℝ} (hu : StrictMono u) (hbdd : BddAbove (chordSlopes u))
    (hpos : 0 < sInf (chordSlopes u)) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    chi (sSup (chordSlopes u) / sInf (chordSlopes u)) p ≤ phi Set.univ u p := by
  have hI : IsInterval (Set.univ : Set ℝ) := ⟨Set.ordConnected_univ, 0, trivial, 1, trivial, by norm_num⟩
  have hne : (chordSlopes u).Nonempty := ⟨_, 0, 1, zero_lt_one, rfl⟩
  have hbelow : BddBelow (chordSlopes u) := ⟨0, by
    rintro r ⟨s, t, hst, rfl⟩
    exact div_nonneg (sub_nonneg.2 (hu hst).le) (sub_pos.2 hst).le⟩
  set lo := sInf (chordSlopes u) with hlo
  set hi := sSup (chordSlopes u) with hhi
  have hhilo : lo ≤ hi := le_csSup_of_le hbdd (hne.some_mem) (csInf_le hbelow hne.some_mem)
  refine le_phi hI p0 p1 (fun y _ x _ hyx => ?_)
  have hs : 0 < hi / lo := div_pos (lt_of_lt_of_le hpos hhilo) hpos
  have hD : 0 < x - y := sub_pos.2 hyx
  refine chi_le_of_bounds (I := Set.univ) (hu.strictMonoOn _) trivial trivial hyx p0 p1 hpos hs
    (by rw [div_mul_cancel₀ _ hpos.ne']) ?_ ?_
  · set m := y + p * (x - y) with hm
    have hmy : y < m := by nlinarith
    have := csInf_le hbelow ⟨y, m, hmy, rfl⟩
    rw [le_div_iff₀ (sub_pos.2 hmy)] at this
    exact this
  · set m := y + p * (x - y) with hm
    have hmx : m < x := by nlinarith
    have := le_csSup hbdd ⟨m, x, hmx, rfl⟩
    rw [div_le_iff₀ (sub_pos.2 hmx)] at this
    exact this

end LPB1
