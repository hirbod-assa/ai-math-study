/-
eq:ups:red (opus/red): the jackpot conjecture J_n on the real objects, and the descent n -> m.

* `hval w lam = sup_{p ∈ Δ_n} Σ λ_i w(p_i)`                    (h(λ) of eq.tex)
* `Vval μ w lam = sup_{Y allocation of 1} Σ λ_i ρ_w(Y_i)`        (V(λ) of eq.tex, X ≡ 1)
* `Jn μ w n : ∀ λ ∈ ℝ^n_+, V(λ) = h(λ)`                         (J_n for w)
* `HRDUw w n`: the weighting part of H-RDU for n agents: w is a cavex weighting function with
  `w = w̄` on `[0,1/n]` (`γ(w) ≥ 1/n`) for its concave envelope `w̄`.
* `descend_one : J_{m+2} → J_{m+1}` (pad with an agent of weight 0, merge two agents), hence
  `descend : J_k → J_m` for `1 ≤ m ≤ k`.
* `part2`, `part3`: the second and third assertions of Corollary eq:ups:red.
-/
import RedBase

open MeasureTheory Set Filter Topology

namespace EqUpsRedOpus
open EqBase

section defs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `h(λ) = sup_{p ∈ Δ_n} Σ λ_i w(p_i)` -/
noncomputable def hval {n : ℕ} (w : ℝ → ℝ) (lam : Fin n → ℝ) : ℝ :=
  sSup {r | ∃ p ∈ Dn n, r = ∑ i, lam i * w (p i)}

/-- `V(λ) = sup over allocations Y of 1 of Σ λ_i ρ_w(Y_i)` -/
noncomputable def Vval {n : ℕ} (μ : Measure Ω) (w : ℝ → ℝ) (lam : Fin n → ℝ) : ℝ :=
  sSup {r | ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ r = ∑ i, lam i * rho μ w (Y i)}

/-- the jackpot conjecture J_n for `w`: `V(λ) = h(λ)` for all `λ ∈ ℝ^n_+` -/
def Jn (μ : Measure Ω) (w : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → Vval μ w lam = hval w lam

end defs

/-- weighting part of H-RDU for `n` agents: a cavex weighting function with `γ(w) ≥ 1/n`,
i.e. `w = w̄` on `[0, 1/n]` for its concave envelope `w̄` -/
def HRDUw (w : ℝ → ℝ) (n : ℕ) : Prop :=
  IsWeight w ∧ IsCavex w ∧ ∃ wb : ℝ → ℝ, IsConcEnv w wb ∧ ∀ s ∈ Icc (0:ℝ) (1 / (n:ℝ)), w s = wb s

lemma sSup_le_sSup_of_dom {A B : Set ℝ} (hA : A.Nonempty) (hB : BddAbove B)
    (h : ∀ a ∈ A, ∃ b ∈ B, a ≤ b) : sSup A ≤ sSup B :=
  csSup_le hA (fun a ha => by obtain ⟨b, hb, hab⟩ := h a ha; exact le_csSup_of_le hB hb hab)

section bounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℝ → ℝ}

lemma alloc_le_one {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) (i : Fin n)
    (ω : Ω) : Y i ω ≤ 1 := by
  have h : ∑ j, Y j ω = 1 := hY.2.2 ω
  rw [← h]
  exact Finset.single_le_sum (fun j _ => hY.2.1 j ω) (Finset.mem_univ i)

lemma Vset_bdd (hw : IsWeight w) {n : ℕ} {lam : Fin n → ℝ} (hl : ∀ i, 0 ≤ lam i) :
    BddAbove {r | ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      r = ∑ i, lam i * rho μ w (Y i)} := by
  refine ⟨∑ i, lam i, ?_⟩
  rintro r ⟨Y, hY, rfl⟩
  refine Finset.sum_le_sum (fun i _ => ?_)
  have := (rho_bounds (μ := μ) hw zero_le_one (alloc_le_one hY i)).2
  nlinarith [hl i]

lemma Vset_ne {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) :
    {r | ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      r = ∑ i, lam i * rho μ w (Y i)}.Nonempty := by
  classical
  set i0 : Fin n := ⟨0, hn⟩
  refine ⟨_, fun i _ => if i = i0 then (1:ℝ) else 0, ⟨fun i => measurable_const,
    fun i ω => by dsimp only; split_ifs <;> norm_num, fun ω => by simp⟩, rfl⟩

lemma hset_bdd (hw : IsWeight w) {n : ℕ} {lam : Fin n → ℝ} (hl : ∀ i, 0 ≤ lam i) :
    BddAbove {r | ∃ p ∈ Dn n, r = ∑ i, lam i * w (p i)} := by
  refine ⟨∑ i, lam i, ?_⟩
  rintro r ⟨p, hp, rfl⟩
  refine Finset.sum_le_sum (fun i _ => ?_)
  have := (weight_mem hw (Dn_mem_Icc hp i)).2
  nlinarith [hl i]

lemma hset_ne {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) :
    {r | ∃ p ∈ Dn n, r = ∑ i, lam i * w (p i)}.Nonempty := by
  classical
  set i0 : Fin n := ⟨0, hn⟩
  refine ⟨_, fun i => if i = i0 then (1:ℝ) else 0, ⟨fun i => by dsimp only; split_ifs <;> norm_num,
    by simp⟩, rfl⟩

end bounds

section descent
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℝ → ℝ}

/-- J_{m+2} implies J_{m+1}: the extra agent 0 gets weight 0; shares are merged into agent 1 -/
theorem descend_one (hw : IsWeight w) {m : ℕ} (h : Jn μ w (m + 2)) : Jn μ w (m + 1) := by
  intro mu hmu
  set lam : Fin (m + 2) → ℝ := Fin.cons 0 mu with hlam
  have hlam0 : ∀ i, 0 ≤ lam i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hlam]
    · simpa [hlam] using hmu j
  have hJ := h lam hlam0
  -- V_{m+1}(mu) ≤ V_{m+2}(lam)
  have h1 : Vval μ w mu ≤ Vval μ w lam := by
    refine sSup_le_sSup_of_dom (Vset_ne (Nat.succ_pos m) mu) (Vset_bdd hw hlam0) ?_
    rintro r ⟨Y, hY, rfl⟩
    set Y' : Fin (m + 2) → Ω → ℝ := Fin.cons (fun _ => 0) Y with hY'
    have hY'a : IsAlloc (fun _ => (1:ℝ)) Y' := by
      refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp only [hY', Fin.cons_zero]; exact measurable_const
        · simp only [hY', Fin.cons_succ]; exact hY.1 j
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp only [hY', Fin.cons_zero]; exact le_rfl
        · simp only [hY', Fin.cons_succ]; exact hY.2.1 j ω
      · have h' : ∑ j, Y j ω = 1 := hY.2.2 ω
        show ∑ j, Y' j ω = 1
        rw [Fin.sum_univ_succ]
        simp only [hY', Fin.cons_zero, Fin.cons_succ, zero_add]
        exact h'
    refine ⟨_, ⟨Y', hY'a, rfl⟩, le_of_eq ?_⟩
    have e : ∑ i : Fin (m + 2), lam i * rho μ w (Y' i) = ∑ j : Fin (m + 1), mu j * rho μ w (Y j) := by
      rw [Fin.sum_univ_succ]
      simp only [hlam, hY', Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    exact e.symm
  -- V_{m+2}(lam) ≤ V_{m+1}(mu): merge agents 0 and 1
  have h2 : Vval μ w lam ≤ Vval μ w mu := by
    refine sSup_le_sSup_of_dom (Vset_ne (Nat.succ_pos _) lam) (Vset_bdd hw hmu) ?_
    rintro r ⟨Y, hY, rfl⟩
    have hsumY : ∀ ω, Y 0 ω + Y (Fin.succ 0) ω + ∑ i : Fin m, Y i.succ.succ ω = 1 := by
      intro ω
      have h' : ∑ j, Y j ω = 1 := hY.2.2 ω
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h'
      linarith
    set W : Fin (m + 1) → Ω → ℝ :=
      Fin.cons (fun ω => Y 0 ω + Y (Fin.succ 0) ω) (fun j => Y j.succ.succ) with hW
    have hWa : IsAlloc (fun _ => (1:ℝ)) W := by
      refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp only [hW, Fin.cons_zero]; exact (hY.1 0).add (hY.1 _)
        · simp only [hW, Fin.cons_succ]; exact hY.1 _
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp only [hW, Fin.cons_zero]; exact add_nonneg (hY.2.1 0 ω) (hY.2.1 _ ω)
        · simp only [hW, Fin.cons_succ]; exact hY.2.1 _ ω
      · show ∑ j, W j ω = 1
        rw [Fin.sum_univ_succ]
        simp only [hW, Fin.cons_zero, Fin.cons_succ]
        exact hsumY ω
    refine ⟨_, ⟨W, hWa, rfl⟩, ?_⟩
    have hmono : rho μ w (Y (Fin.succ 0)) ≤ rho μ w (fun ω => Y 0 ω + Y (Fin.succ 0) ω) :=
      rho_mono hw zero_le_one (fun ω => by linarith [hY.2.1 0 ω])
        (fun ω => by
          have h0 : 0 ≤ ∑ i : Fin m, Y i.succ.succ ω := Finset.sum_nonneg (fun i _ => hY.2.1 _ ω)
          linarith [hsumY ω])
    have eL : ∑ i : Fin (m + 2), lam i * rho μ w (Y i) =
        mu 0 * rho μ w (Y (Fin.succ 0)) + ∑ j : Fin m, mu j.succ * rho μ w (Y j.succ.succ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [hlam, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    have eR : ∑ j : Fin (m + 1), mu j * rho μ w (W j) =
        mu 0 * rho μ w (fun ω => Y 0 ω + Y (Fin.succ 0) ω) +
          ∑ j : Fin m, mu j.succ * rho μ w (Y j.succ.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [hW, Fin.cons_zero, Fin.cons_succ]
    rw [eL, eR]
    have := mul_le_mul_of_nonneg_left hmono (hmu 0)
    linarith
  -- h_{m+1}(mu) ≤ h_{m+2}(lam): pad with 0
  have h3 : hval w mu ≤ hval w lam := by
    refine sSup_le_sSup_of_dom (hset_ne (Nat.succ_pos m) mu) (hset_bdd hw hlam0) ?_
    rintro r ⟨p, hp, rfl⟩
    set p' : Fin (m + 2) → ℝ := Fin.cons 0 p with hp'
    have hp'D : p' ∈ Dn (m + 2) := by
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [hp']
        · simpa [hp'] using hp.1 j
      · rw [Fin.sum_univ_succ]
        simp only [hp', Fin.cons_zero, Fin.cons_succ, zero_add]
        exact hp.2
    refine ⟨_, ⟨p', hp'D, rfl⟩, le_of_eq ?_⟩
    have e : ∑ i : Fin (m + 2), lam i * w (p' i) = ∑ j : Fin (m + 1), mu j * w (p j) := by
      rw [Fin.sum_univ_succ]
      simp only [hlam, hp', Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    exact e.symm
  -- h_{m+2}(lam) ≤ h_{m+1}(mu): merge
  have h4 : hval w lam ≤ hval w mu := by
    refine sSup_le_sSup_of_dom (hset_ne (Nat.succ_pos _) lam) (hset_bdd hw hmu) ?_
    rintro r ⟨p, hp, rfl⟩
    have hsum : p 0 + p (Fin.succ 0) + ∑ i : Fin m, p i.succ.succ = 1 := by
      have h' := hp.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h'
      linarith
    set q : Fin (m + 1) → ℝ := Fin.cons (p 0 + p (Fin.succ 0)) (fun j => p j.succ.succ) with hq
    have hqD : q ∈ Dn (m + 1) := by
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp only [hq, Fin.cons_zero]; exact add_nonneg (hp.1 0) (hp.1 _)
        · simp only [hq, Fin.cons_succ]; exact hp.1 _
      · rw [Fin.sum_univ_succ]
        simp only [hq, Fin.cons_zero, Fin.cons_succ]
        exact hsum
    refine ⟨_, ⟨q, hqD, rfl⟩, ?_⟩
    have hmono : w (p (Fin.succ 0)) ≤ w (p 0 + p (Fin.succ 0)) := by
      have := Dn_mem_Icc hqD 0
      simp only [hq, Fin.cons_zero] at this
      exact hw.mono (Dn_mem_Icc hp _) this (by linarith [hp.1 0])
    have eL : ∑ i : Fin (m + 2), lam i * w (p i) =
        mu 0 * w (p (Fin.succ 0)) + ∑ j : Fin m, mu j.succ * w (p j.succ.succ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [hlam, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
    have eR : ∑ j : Fin (m + 1), mu j * w (q j) =
        mu 0 * w (p 0 + p (Fin.succ 0)) + ∑ j : Fin m, mu j.succ * w (p j.succ.succ) := by
      rw [Fin.sum_univ_succ]
      simp only [hq, Fin.cons_zero, Fin.cons_succ]
    rw [eL, eR]
    have := mul_le_mul_of_nonneg_left hmono (hmu 0)
    linarith
  have hJ' : Vval μ w lam = hval w lam := hJ
  exact le_antisymm (h1.trans (hJ'.le.trans h4)) (h3.trans (hJ'.ge.trans h2))

/-- descent: J_k for `w` implies J_m for `1 ≤ m ≤ k` -/
theorem descend (hw : IsWeight w) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (h : Jn μ w k) :
    Jn μ w m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = m' + 1 + d := ⟨k - (m' + 1), by omega⟩
  clear hmk hm
  induction d with
  | zero => simpa using h
  | succ d ih =>
    apply ih
    have e : m' + 1 + (d + 1) = (m' + d) + 2 := by omega
    rw [e] at h
    have := descend_one hw h
    have e2 : m' + d + 1 = m' + 1 + d := by omega
    rw [e2] at this
    exact this

end descent

section parts
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma hrdu_of_gamma {w wb : ℝ → ℝ} {γ : ℝ} (hw : IsWeight w) (hcav : IsCavex w)
    (henv : IsConcEnv w wb) (hγ : IsGreatest (gammaSet w wb) γ) {n : ℕ} (hn : 0 < n)
    (hγn : 1 / γ ≤ (n:ℝ)) (hγ0 : 0 < γ) : HRDUw w n := by
  refine ⟨hw, hcav, wb, henv, fun s hs => hγ.1.2 s ⟨hs.1, hs.2.trans ?_⟩⟩
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hnpos]
  rw [div_le_iff₀ hγ0] at hγn
  linarith

/-- Corollary eq:ups:red, second assertion: if J_n holds under H-RDU for every n, then J_3 holds
for every continuous cavex `w` with `γ(w) > 0`. -/
theorem part2 (hJ : ∀ n : ℕ, 2 ≤ n → ∀ w : ℝ → ℝ, HRDUw w n → Jn μ w n)
    {w : ℝ → ℝ} (hw : IsWeight w) (hcav : IsCavex w) {wb : ℝ → ℝ} {γ : ℝ}
    (henv : IsConcEnv w wb) (hγ : IsGreatest (gammaSet w wb) γ) (hγ0 : 0 < γ) : Jn μ w 3 := by
  set N : ℕ := max 3 ⌈1 / γ⌉₊ with hN
  have hN3 : 3 ≤ N := le_max_left _ _
  have hNγ : 1 / γ ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈1 / γ⌉₊)
  have hH := hrdu_of_gamma hw hcav henv hγ (by omega) hNγ hγ0
  exact descend hw (by norm_num) hN3 (hJ N (by omega) w hH)

/-- Corollary eq:ups:red, third assertion: a cavex `w` with `0 < γ < 1/3` for which J_3 fails
satisfies H-RDU for every `n ≥ 1/γ`, and J_n fails for it; hence J_n under H-RDU is refuted for
all `n ≥ 1/γ`. -/
theorem part3 {w : ℝ → ℝ} (hw : IsWeight w) (hcav : IsCavex w) {wb : ℝ → ℝ} {γ : ℝ}
    (henv : IsConcEnv w wb) (hγ : IsGreatest (gammaSet w wb) γ) (hγ0 : 0 < γ) (hγ3 : γ < 1 / 3)
    (hJ3 : ¬ Jn μ w 3) :
    ∀ n : ℕ, 1 / γ ≤ (n:ℝ) →
      HRDUw w n ∧ ¬ Jn μ w n ∧ ¬ (∀ w' : ℝ → ℝ, HRDUw w' n → Jn μ w' n) := by
  intro n hn
  have h3 : (3:ℝ) < 1 / γ := by
    rw [lt_div_iff₀ hγ0]; linarith
  have hn3 : 3 ≤ n := by
    have : (3:ℝ) < n := h3.trans_le hn
    exact_mod_cast this.le
  have hH := hrdu_of_gamma hw hcav henv hγ (by omega) hn hγ0
  have hnot : ¬ Jn μ w n := fun hJ => hJ3 (descend hw (by norm_num) hn3 hJ)
  exact ⟨hH, hnot, fun hall => hnot (hall w hH)⟩

end parts

end EqUpsRedOpus
