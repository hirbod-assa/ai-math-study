/-
JnTransfer (opus/jn, 12 Dec 2026): Lemma eq:ups:transfer (APPROACH/claims/eq.tex l.232), in the
form needed for Theorem eq:ups:Jn: the "top" agents form an arbitrary finite set `T` of `m`
indices whose weights dominate every other weight (this replaces the ordering
`λ_1 ≥ … ≥ λ_n` with `T = {1,…,m}`, and avoids sorting).

Statement (`transfer_le`): `w` nondecreasing on `[0,1]`, `wb` concave on `[0,1]`,
`w = wb` on `[0, 1/(m+1)]` (implied by `γ(w) ≥ 1/(m+1)`), `λ ≥ 0`, `λ_i ≤ λ_k` for `k ∈ T`,
`i ∉ T`.  For every `p ∈ Δ_n` there is `q ∈ Δ_n` with
  `Σ_{k∈T} λ_k w(p_k) + Σ_{i∉T} λ_i wb(p_i) ≤ Σ_i λ_i w(q_i)`.
Hence `H(λ_T w, λ_{T^c} wb) ≤ h(λ)`; the reverse inequality (`w ≤ wb`) is not needed here.

Proof: the move argument of the proof of eq:ups:transfer (APPROACH/proofs/eq.tex, eqP:ups), run as
a strong induction on the number of "bad" agents (`i ∉ T` with `p_i > c` or `k ∈ T` with
`p_k < c`, `c = 1/(m+1)`), moving `τ = min(c - p_k, p_i - c)` from `i ∉ T` to `k ∈ T`.  This is
the argument of PROOF/LEAN/LP-DEA/D42_Transfer.lean (lead-checked), rewritten for an index set
`T` and for an arbitrary concave majorant `wb` (only concavity of `wb` and `w = wb` on `[0,c]`
are used).
-/
import StackCore

open Set Finset

namespace JnTransfer

/-- Equal-length chords of a concave function: `φ(x+τ) - φ(x) ≥ φ(y+τ) - φ(y)` for `x ≤ y`. -/
lemma chord_mono (φ : ℝ → ℝ) (hφ : ConcaveOn ℝ (Icc (0:ℝ) 1) φ) (x y τ : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hτ : 0 ≤ τ) (hy : y + τ ≤ 1) :
    φ (y + τ) - φ y ≤ φ (x + τ) - φ x := by
  set L := y + τ - x with hL
  rcases eq_or_lt_of_le (show 0 ≤ L by linarith) with hL0 | hLpos
  · have hτ0 : τ = 0 := by linarith
    have hxy' : x = y := by linarith
    subst hτ0; subst hxy'; simp
  · set t := τ / L with ht
    have ht0 : 0 ≤ t := div_nonneg hτ hLpos.le
    have ht1 : 0 ≤ 1 - t := by
      rw [ht, one_sub_div hLpos.ne']; exact div_nonneg (by linarith) hLpos.le
    have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx, by linarith⟩
    have hyI : y + τ ∈ Icc (0:ℝ) 1 := ⟨by linarith, hy⟩
    have e1 : (1 - t) * x + t * (y + τ) = x + τ := by rw [ht]; field_simp; ring
    have e2 : t * x + (1 - t) * (y + τ) = y := by rw [ht]; field_simp; ring
    have c1 := hφ.2 hxI hyI ht1 ht0 (by ring)
    have c2 := hφ.2 hxI hyI ht0 ht1 (by ring)
    simp only [smul_eq_mul] at c1 c2
    rw [e1] at c1; rw [e2] at c2
    linarith

open StackCore

/-- **Transfer** (index-set form, one direction). -/
theorem transfer_le {n m : ℕ} (T : Finset (Fin n)) (hT : T.card = m)
    (w wb : ℝ → ℝ) (hmono : MonotoneOn w (Icc 0 1)) (hwb : ConcaveOn ℝ (Icc (0:ℝ) 1) wb)
    (hwc : ∀ x ∈ Icc (0:ℝ) (1 / ((m:ℝ) + 1)), w x = wb x)
    (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hdom : ∀ k ∈ T, ∀ i ∉ T, lam i ≤ lam k) :
    ∀ p ∈ simplex n, ∃ q ∈ simplex n,
      ∑ i, (if i ∈ T then lam i * w (p i) else lam i * wb (p i)) ≤ ∑ i, lam i * w (q i) := by
  classical
  set c : ℝ := 1 / ((m:ℝ) + 1) with hc
  have hcm : (m:ℝ) * c + c = 1 := by rw [hc]; field_simp
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by
    have : (0:ℝ) ≤ m * c := mul_nonneg (Nat.cast_nonneg m) hcpos.le
    linarith
  set F : (Fin n → ℝ) → ℝ := fun p => ∑ i, (if i ∈ T then lam i * w (p i) else lam i * wb (p i))
    with hF
  set G : (Fin n → ℝ) → ℝ := fun p => ∑ i, lam i * w (p i) with hG
  let bad : (Fin n → ℝ) → Finset (Fin n) := fun p =>
    univ.filter (fun j => (j ∉ T ∧ c < p j) ∨ (j ∈ T ∧ p j < c))
  have main : ∀ N : ℕ, ∀ p ∈ simplex n, (bad p).card = N → ∃ q ∈ simplex n, F p ≤ G q := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro p hp hN
    by_cases hA : ∀ i : Fin n, i ∉ T → p i ≤ c
    · refine ⟨p, hp, le_of_eq ?_⟩
      simp only [hF, hG]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ∈ T
      · simp [hi]
      · simp only [hi, ite_false]
        rw [hwc (p i) ⟨hp.1 i, hA i hi⟩]
    · push Not at hA
      obtain ⟨i, hi, hpi⟩ := hA
      by_cases hB : ∀ k : Fin n, k ∈ T → c ≤ p k
      · exfalso
        have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun j : Fin n => j ∈ T) p
        have hcard : (univ.filter (fun j : Fin n => j ∈ T)).card = m := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hT]
        have hlow : (m:ℝ) * c ≤ ∑ j ∈ univ.filter (fun j : Fin n => j ∈ T), p j := by
          have := Finset.card_nsmul_le_sum (univ.filter (fun j : Fin n => j ∈ T)) p c
            (fun k hk => hB k (Finset.mem_filter.mp hk).2)
          rw [hcard, nsmul_eq_mul] at this; exact this
        have hup : p i ≤ ∑ j ∈ univ.filter (fun j : Fin n => j ∉ T), p j :=
          Finset.single_le_sum (f := p) (fun j _ => hp.1 j)
            (Finset.mem_filter.mpr ⟨mem_univ _, hi⟩)
        rw [hp.2] at hsplit
        linarith
      · push Not at hB
        obtain ⟨k, hk, hpk⟩ := hB
        have hik : i ≠ k := fun e => hi (e ▸ hk)
        set τ := min (c - p k) (p i - c) with hτ
        have hτpos : 0 < τ := lt_min (by linarith) (by linarith)
        set p' : Fin n → ℝ := fun j => p j + (if j = k then τ else 0) - (if j = i then τ else 0)
          with hp'
        have hp'k : p' k = p k + τ := by simp [hp', hik.symm]
        have hp'i : p' i = p i - τ := by simp [hp', hik]
        have hp'j : ∀ j, j ≠ i → j ≠ k → p' j = p j := by
          intro j h1 h2; simp [hp', h1, h2]
        have hτ1 : τ ≤ c - p k := min_le_left _ _
        have hτ2 : τ ≤ p i - c := min_le_right _ _
        have hp'S : p' ∈ simplex n := by
          refine ⟨fun j => ?_, ?_⟩
          · by_cases h1 : j = i
            · rw [h1, hp'i]; linarith
            · by_cases h2 : j = k
              · rw [h2, hp'k]; linarith [hp.1 k]
              · rw [hp'j j h1 h2]; exact hp.1 j
          · simp only [hp', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true, hp.2]; ring
        have hFle : F p ≤ F p' := by
          set φ : Fin n → ℝ → ℝ := fun j x => if j ∈ T then lam j * w x else lam j * wb x
            with hφ
          have hFφ : ∀ r, F r = ∑ j, φ j (r j) := fun r => rfl
          have hdiff : F p' - F p = (φ k (p' k) - φ k (p k)) + (φ i (p' i) - φ i (p i)) := by
            rw [hFφ, hFφ, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_add k i hik.symm]
            · intro j _ hj; rw [hp'j j hj.2 hj.1]; ring
            · simp
            · simp
          have hφk : φ k (p' k) - φ k (p k) = lam k * (w (p k + τ) - w (p k)) := by
            simp only [hφ, hk, ite_true, hp'k]; ring
          have hφi : φ i (p' i) - φ i (p i) = -(lam i * (wb (p i) - wb (p i - τ))) := by
            simp only [hφ, hi, ite_false, hp'i]; ring
          have hpkI := simplex_mem hp k
          have hpiI := simplex_mem hp i
          have hgk : w (p k + τ) - w (p k) = wb (p k + τ) - wb (p k) := by
            rw [hwc (p k) ⟨hpkI.1, by linarith⟩, hwc (p k + τ) ⟨by linarith [hpkI.1], by linarith⟩]
          have hch := chord_mono wb hwb (p k) (p i - τ) τ hpkI.1
            (by linarith) hτpos.le (by linarith [hpiI.2])
          rw [sub_add_cancel] at hch
          have hgk0 : 0 ≤ w (p k + τ) - w (p k) := by
            have := hmono ⟨hpkI.1, by linarith [hpkI.2]⟩ ⟨by linarith [hpkI.1], by linarith⟩
              (show p k ≤ p k + τ by linarith)
            linarith
          have hlki : lam i ≤ lam k := hdom k hk i hi
          have e1 : lam i * (w (p k + τ) - w (p k)) ≤ lam k * (w (p k + τ) - w (p k)) :=
            mul_le_mul_of_nonneg_right hlki hgk0
          have e2 : lam i * (wb (p i) - wb (p i - τ)) ≤ lam i * (w (p k + τ) - w (p k)) :=
            mul_le_mul_of_nonneg_left (by rw [hgk]; exact hch) (hlam0 i)
          linarith
        have hsub : bad p' ⊂ bad p := by
          rw [Finset.ssubset_iff_of_subset]
          · by_cases hcase : τ = c - p k
            · refine ⟨k, ?_, ?_⟩
              · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]; right; exact ⟨hk, hpk⟩
              · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
                refine ⟨fun h => absurd hk h, fun _ => ?_⟩
                rw [hp'k, hcase]; linarith
            · have hcase2 : τ = p i - c := by
                rcases min_choice (c - p k) (p i - c) with h | h
                · exact absurd h hcase
                · exact h
              refine ⟨i, ?_, ?_⟩
              · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]; left; exact ⟨hi, hpi⟩
              · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
                refine ⟨fun _ => ?_, fun h => absurd h hi⟩
                rw [hp'i, hcase2]; linarith
          · intro j hj
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases h1 : j = i
            · subst h1; rw [hp'i] at hj
              rcases hj with h | h
              · left; exact ⟨h.1, by linarith [h.2]⟩
              · exact absurd h.1 hi
            · by_cases h2 : j = k
              · subst h2; rw [hp'k] at hj
                rcases hj with h | h
                · exact absurd hk h.1
                · right; exact ⟨h.1, by linarith [h.2]⟩
              · rwa [hp'j j h1 h2] at hj
        have hlt : (bad p').card < N := hN ▸ Finset.card_lt_card hsub
        obtain ⟨q, hq, hFq⟩ := ih _ hlt p' hp'S rfl
        exact ⟨q, hq, le_trans hFle hFq⟩
  intro p hp
  exact main _ p hp rfl

end JnTransfer

#print axioms JnTransfer.transfer_le
