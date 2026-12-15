/-
rdu:wmain, the splitting criterion: under (H0), (A) [built into `chat`], (B) [families I(t*),
II, IV: `HI`, `HII`, `HIV`] and (C) [`F(X₀) > 0` for a list `X₀` with `n₀` points], for every
`k ≥ n₀` there are a list `X*` with `k+1` points and `ρ` with `F ≤ ρ W` on all lists with `k`
points and `F(X*) > ρ W(X*)`, `W(X*) > 0` (that is, `ρ_{k+1} > ρ_k`).
-/
import WSplit5

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain
open LPB1

lemma T_cases {p ts s : ℝ} (hs : s ∈ Tset p ts) (h : ¬ s ≤ p) : s = ts := by
  rcases hs with hs | hs
  · exact absurd hs.2 h
  · exact Set.mem_singleton_iff.1 hs

section crit
variable {B p ts γ η cs L δ0 : ℝ} {g gd : ℝ → ℝ}
  (hd : ∀ x, HasDerivAt g (gd x) x)
  (hlip : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, |gd x - gd y| ≤ L * |x - y|)
  (hB : 0 ≤ B) (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (hγ : 0 < γ) (hη : 0 < η)
  (hcs : 0 < cs) (hδ0 : 0 < δ0) (hL : 0 ≤ L)
  (H0 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ B → g y - g x - gd x * (y - x) ≤ (γ - δ0) * (y - x))
  (HI : ∀ x S, IsLR B (Tset p ts) 2 x S → S 1 = ts → Ff g (chat γ η cs ts) 2 x S ≤ 0)
  (HII : ∀ x S, IsLR B (Tset p ts) 2 x S → x 1 = B → Ff g (chat γ η cs ts) 2 x S ≤ 0)
  (HIV : ∀ x S, IsLR B (Tset p ts) 3 x S → S 1 = ts → x 2 = B →
    Ff g (chat γ η cs ts) 3 x S ≤ 0)
include hd hlip hB hp hpts hts hγ hη hcs hδ0 hL H0 HI HII HIV

theorem splitting {n0 : ℕ} {x0 S0 : ℕ → ℝ} (h0 : IsLR B (Tset p ts) n0 x0 S0)
    (hF0 : 0 < Ff g (chat γ η cs ts) n0 x0 S0) (k : ℕ) (hk : n0 ≤ k) :
    ∃ (xs Ss : ℕ → ℝ) (ρ : ℝ), IsLR B (Tset p ts) (k+1) xs Ss ∧ 0 < Wf (k+1) xs Ss ∧
      ρ * Wf (k+1) xs Ss < Ff g (chat γ η cs ts) (k+1) xs Ss ∧
      ∀ x S, IsLR B (Tset p ts) k x S → Ff g (chat γ η cs ts) k x S ≤ ρ * Wf k x S := by
  classical
  set e := chat γ η cs ts with hedef
  have he : e 0 = 0 := by rw [hedef]; unfold chat; rw [if_neg (by intro h; linarith)]; ring
  have hT0 : ∀ s ∈ Tset p ts, 0 ≤ s := fun s hs => (Tset_sub hp hpts hts hs).1
  -- the maximiser over lists with k points
  obtain ⟨x0', S0', h0', hF0', -⟩ := padN hp hpts hts g e he (k - n0) n0 x0 S0 h0
  have ek : n0 + (k - n0) = k := by omega
  rw [ek] at h0' hF0'
  obtain ⟨xh, Sh, hh, hWh, hFh, hmaxk⟩ :=
    attain hd hlip hB hp hpts hts hγ hη hcs hδ0 hL H0 k h0' (by rw [hF0']; exact hF0)
  set ρ := Ff g e k xh Sh / Wf k xh Sh with hρ
  have hρ0 : 0 < ρ := div_pos hFh hWh
  have hle : ∀ x S, IsLR B (Tset p ts) k x S → Ff g e k x S ≤ ρ * Wf k x S := by
    intro x S h
    have := hmaxk x S h
    rw [hρ, div_mul_eq_mul_div, le_div_iff₀ hWh]; linarith
  have hle' : ∀ m x S, m ≤ k → IsLR B (Tset p ts) m x S → Ff g e m x S ≤ ρ * Wf m x S := by
    intro m x S hm h
    obtain ⟨x', S', h', hF', hW'⟩ := padN hp hpts hts g e he (k - m) m x S h
    rw [show m + (k - m) = k by omega] at h' hF' hW'
    rw [← hF', ← hW']; exact hle x' S' h'
  -- a minimal list attaining ρ
  have hP : ∃ m, ∃ x S, IsLR B (Tset p ts) m x S ∧ 0 < Wf m x S ∧ Ff g e m x S = ρ * Wf m x S :=
    ⟨k, xh, Sh, hh, hWh, by rw [hρ]; field_simp⟩
  obtain ⟨m, ⟨xm, Sm, hm, hWm, hFm⟩, hmin, hmk⟩ : ∃ m, (∃ x S, IsLR B (Tset p ts) m x S ∧
      0 < Wf m x S ∧ Ff g e m x S = ρ * Wf m x S) ∧ (∀ m', m' < m → ¬ ∃ x S,
      IsLR B (Tset p ts) m' x S ∧ 0 < Wf m' x S ∧ Ff g e m' x S = ρ * Wf m' x S) ∧ m ≤ k :=
    ⟨Nat.find hP, Nat.find_spec hP, fun m' hm' => Nat.find_min hP hm',
      Nat.find_min' hP ⟨xh, Sh, hh, hWh, by rw [hρ]; field_simp⟩⟩
  have hm2 : 2 ≤ m := by
    by_contra hc
    have hm1 : m = 1 := by have := hm.pos; omega
    have : Wf m xm Sm = 0 := by unfold Wf Lam; rw [hm1]; simp
    linarith
  have sx : ∀ i, 1 ≤ i → i < m → xm (i-1) < xm i := by
    intro i hi1 him
    by_contra hc
    have heq : xm (i-1) = xm i := le_antisymm (hm.xmono _ _ (by omega) him) (not_lt.1 hc)
    obtain ⟨hF', hW'⟩ := Ff_del g e he hi1 him (Or.inl heq)
    exact hmin (m-1) (by omega) ⟨_, _, IsLR_del hm hi1 him, by rw [hW']; exact hWm,
      by rw [hF', hW']; exact hFm⟩
  have sS : ∀ i, 1 ≤ i → i + 1 < m → Sm (i+1) < Sm i := by
    intro i hi1 him
    by_contra hc
    have heq : Sm i = Sm (i+1) := le_antisymm (not_lt.1 hc) (hm.Santi i hi1 him)
    obtain ⟨hF', hW'⟩ := Ff_del g e he hi1 (by omega) (Or.inr (Or.inl ⟨him, heq⟩))
    exact hmin (m-1) (by omega) ⟨_, _, IsLR_del hm hi1 (by omega), by rw [hW']; exact hWm,
      by rw [hF', hW']; exact hFm⟩
  have sS0 : 0 < Sm (m-1) := by
    by_contra hc
    have heq : Sm (m-1) = 0 :=
      le_antisymm (not_lt.1 hc) (hT0 _ (hm.Smem (m-1) (by omega) (by omega)))
    obtain ⟨hF', hW'⟩ := Ff_del g e he (n := m) (i := m-1) (x := xm) (S := Sm) (by omega) (by omega)
      (Or.inr (Or.inr ⟨by omega, heq⟩))
    exact hmin (m-1) (by omega) ⟨_, _, IsLR_del hm (i := m-1) (by omega) (by omega), by rw [hW']; exact hWm,
      by rw [hF', hW']; exact hFm⟩
  have hFpos : 0 < Ff g e m xm Sm := by rw [hFm]; exact mul_pos hρ0 hWm
  -- finishing from a list with at most k+1 points, same W and larger F
  have finish : ∀ n' (x' S' : ℕ → ℝ), IsLR B (Tset p ts) n' x' S' → n' ≤ k + 1 →
      Wf n' x' S' = Wf m xm Sm → Ff g e m xm Sm < Ff g e n' x' S' →
      ∃ (xs Ss : ℕ → ℝ) (ρ : ℝ), IsLR B (Tset p ts) (k+1) xs Ss ∧ 0 < Wf (k+1) xs Ss ∧
        ρ * Wf (k+1) xs Ss < Ff g e (k+1) xs Ss ∧
        ∀ x S, IsLR B (Tset p ts) k x S → Ff g e k x S ≤ ρ * Wf k x S := by
    intro n' x' S' h' hn' hW' hF'
    obtain ⟨xs, Ss, hs, hFs, hWs⟩ := padN hp hpts hts g e he (k + 1 - n') n' x' S' h'
    rw [show n' + (k + 1 - n') = k + 1 by omega] at hs hFs hWs
    refine ⟨xs, Ss, ρ, hs, by rw [hWs, hW']; exact hWm, ?_, hle⟩
    rw [hFs, hWs, hW', ← hFm]; exact hF'
  -- interior split
  have interior : ∀ i, 1 ≤ i → i + 1 < m → Sm i ≤ p →
      ∃ (xs Ss : ℕ → ℝ) (ρ : ℝ), IsLR B (Tset p ts) (k+1) xs Ss ∧ 0 < Wf (k+1) xs Ss ∧
        ρ * Wf (k+1) xs Ss < Ff g e (k+1) xs Ss ∧
        ∀ x S, IsLR B (Tset p ts) k x S → Ff g e k x S ≤ ρ * Wf k x S := by
    intro i hi1 him hSp
    obtain ⟨x', S', h', hW', -, hF'⟩ := split_step (γ := γ) (cs := cs) hd hlip hp hpts hts hη hL hm hi1 him
      (sx i hi1 (by omega)) (sx (i+1) (by omega) him) (sS i hi1 him) hSp
    exact finish (m+1) x' S' h' (by omega) hW' hF'
  -- split of the top atom (pad with `B`, split, drop the zero top level)
  have top : xm (m-1) < B → Sm (m-1) ≤ p →
      ∃ (xs Ss : ℕ → ℝ) (ρ : ℝ), IsLR B (Tset p ts) (k+1) xs Ss ∧ 0 < Wf (k+1) xs Ss ∧
        ρ * Wf (k+1) xs Ss < Ff g e (k+1) xs Ss ∧
        ∀ x S, IsLR B (Tset p ts) k x S → Ff g e k x S ≤ ρ * Wf k x S := by
    intro hxB hSp
    obtain ⟨hp1, hpF, hpW⟩ := pad_props g e he (Or.inl ⟨le_rfl, hp.le⟩) hT0 hm B
      (hm.xmem (m-1) (by omega)).2 le_rfl
    have hx1 : padX m xm B (m-1-1) < padX m xm B (m-1) := by
      unfold padX
      rw [if_pos (show m - 1 - 1 < m by omega), if_pos (show m - 1 < m by omega)]
      exact sx (m-1) (by omega) (by omega)
    have hx2 : padX m xm B (m-1) < padX m xm B (m-1+1) := by
      unfold padX
      rw [if_pos (show m - 1 < m by omega), if_neg (show ¬ (m - 1 + 1 < m) by omega)]
      exact hxB
    have hS1 : padS m Sm (m-1+1) < padS m Sm (m-1) := by
      unfold padS
      rw [if_neg (show ¬ (m - 1 + 1 < m) by omega), if_pos (show m - 1 < m by omega)]
      exact sS0
    have hS2 : padS m Sm (m-1) ≤ p := by unfold padS; rw [if_pos (by omega)]; exact hSp
    obtain ⟨x', S', h', hW', hSn, hF'⟩ := split_step (γ := γ) (cs := cs) hd hlip hp hpts hts hη hL hp1
      (i := m-1) (by omega) (by omega) hx1 hx2 hS1 hS2
    have hz : S' (m+1) = 0 := by
      rw [hSn]; unfold padS; rw [if_neg (by omega)]
    obtain ⟨hF'', hW''⟩ := Ff_del g e he (n := m+1+1) (i := m+1) (x := x') (S := S') (by omega)
      (by omega) (Or.inr (Or.inr ⟨rfl, hz⟩))
    refine finish (m+1+1-1) _ _ (IsLR_del h' (i := m+1) (by omega) (by omega)) (by omega) ?_ ?_
    · rw [hW'', hW', hpW]
    · rw [hF'', ← hpF]; exact hF'
  -- the blocked-atom analysis
  have hS1T := hm.Smem 1 le_rfl (by omega)
  rcases Nat.lt_or_ge m 4 with hm4 | hm4
  · rcases (show m = 2 ∨ m = 3 by omega) with hm' | hm'
    · -- two values
      have hm2' : m = 2 := hm'
      by_cases hS1 : Sm 1 ≤ p
      · by_cases hx : xm 1 = B
        · exfalso
          have := HII xm Sm (hm2' ▸ hm) hx
          rw [← hm2'] at this; linarith
        · apply top
          · rw [show m - 1 = 1 by omega]
            exact lt_of_le_of_ne (hm.xmem 1 (by omega)).2 hx
          · rw [show m - 1 = 1 by omega]; exact hS1
      · exfalso
        have := HI xm Sm (hm2' ▸ hm) (T_cases hS1T hS1)
        rw [← hm2'] at this; linarith
    · -- three values
      have hm3 : m = 3 := hm'
      by_cases hS1 : Sm 1 ≤ p
      · exact interior 1 le_rfl (by omega) hS1
      · have hts1 := T_cases hS1T hS1
        have hS2p : Sm 2 ≤ p := by
          by_contra hc
          have := T_cases (hm.Smem 2 (by omega) (by omega)) hc
          have := sS 1 le_rfl (by omega)
          simp only [show 1 + 1 = 2 by rfl] at this
          linarith
        by_cases hx : xm 2 = B
        · exfalso
          have := HIV xm Sm (hm3 ▸ hm) hts1 hx
          rw [← hm3] at this; linarith
        · apply top
          · rw [show m - 1 = 2 by omega]
            exact lt_of_le_of_ne (hm.xmem 2 (by omega)).2 hx
          · rw [show m - 1 = 2 by omega]; exact hS2p
  · -- four or more values: split the atom with index 2
    have hS2p : Sm 2 ≤ p := by
      by_contra hc
      have := T_cases (hm.Smem 2 (by omega) (by omega)) hc
      have h12 := sS 1 le_rfl (by omega)
      have := T_le_ts hp hpts hS1T
      simp only [show 1 + 1 = 2 by rfl] at h12
      linarith
    exact interior 2 (by omega) (by omega) hS2p

end crit

end WMain
