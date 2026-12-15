/-
eq:ups:centre (Theorem "centre bound"), APPROACH/claims/eq.tex l.276; proof APPROACH/proofs/eq.tex,
"Proof of Theorem eq:ups:centre".

Statement checked: `P` atomless, `w` a (continuous) weighting function, `λ ∈ R^n_+`,
`h_c(λ) = max_{p∈Δ_n} [λ_c w(p_c) + Σ_{j≠c} λ_j w̄(p_j)]`.  Then
(1) `Σ_i λ_i ρ_w(Y_i) ≤ h_c(λ)` for every allocation `Y` of 1 and every `c`;
(2) `h ≤ V ≤ min_c h_c ≤ h̄`;
(3) if some maximiser `p` of the `h_c` objective has `p_j ≤ γ(w)` for all `j ≠ c`, then
    `V(λ) = h(λ) = h_c(λ)`;
(4) never weaker than `h̄` (`h_c ≤ h̄` for every `c`); (5) sometimes strictly sharper (the example of
    the proof: `w` piecewise linear through the nodes `k/8` listed there, `λ = (1/12, 5/12, 1/2)`:
    `h_3 = 185/336 < h̄ = 2857/5040`).

Lean definitions (EqBase + StackCore): `w` with `IsWeight w` (nondecreasing on [0,1], w(0)=0,
w(1)=1); `w̄` with `IsConcEnv w wb` (EqBase: concave on [0,1], ≥ w, ≤ every concave majorant);
`γ(w)` with `IsGreatest (gammaSet w wb) γ` (EqBase `gammaSet`: `{p ∈ [0,1] : w = w̄ on [0,p]}`).
`h_c = hc lam w wb c = sup_{Δ_n} Σ_i uC i (p_i)` (`uC c c = λ_c w`, `uC c j = λ_j w̄`);
`h = hlam = H(λ_1 w, …)`, `h̄ = hbar = H(λ_1 w̄, …)`, `V = Vlam = V(λ_1 w, …)` (sSup over allocations;
`Vlam_eq` rewrites it as `sup_Y Σ λ_i ρ_w(Y_i)`).  The document writes `max`; sSup is used (the
supremum is attained for continuous `w`, which is not needed here).  Continuity of `w` is not used:
the statement below holds for every weighting function.
Proof of (1): `c` at the bottom, all other agents share the block `[Y_c, 1)` (`StackCore.covN`); the
bottom agent is exact, the others satisfy `λ_j ρ_w(Y_j) ≤ λ_j ρ_{w̄}-type integral ≤ ∫ λ_j w̄(coverage)`
(`w ≤ w̄`, then the majorisation `StackBlock.block_major` for the concave `w̄`); the coverage vector
lies in `Δ_n` at every level `s < 1`.  This replaces the conditional-jackpot argument of the written
proof by the stacking construction (same bound).
-/
import StackJack
import CentreEx

open MeasureTheory Set Filter EqBase StackMajor StackBlock StackCore StackJack

namespace EqUpsCentreFull

/-- the functions of the `h_c` objective -/
def uC {n : ℕ} (lam : Fin n → ℝ) (w wb : ℝ → ℝ) (c i : Fin n) (x : ℝ) : ℝ :=
  if i = c then lam i * w x else lam i * wb x

/-- `h_c(λ)` -/
noncomputable def hc {n : ℕ} (lam : Fin n → ℝ) (w wb : ℝ → ℝ) (c : Fin n) : ℝ := Hval (uC lam w wb c)
/-- `h(λ) = H(λ_1 w, …, λ_n w)` -/
noncomputable def hlam {n : ℕ} (lam : Fin n → ℝ) (w : ℝ → ℝ) : ℝ := Hval fun i x => lam i * w x
/-- `h̄(λ) = H(λ_1 w̄, …, λ_n w̄)` -/
noncomputable def hbar {n : ℕ} (lam : Fin n → ℝ) (wb : ℝ → ℝ) : ℝ := Hval fun i x => lam i * wb x

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `V(λ) = V(λ_1 w, …, λ_n w)` -/
noncomputable def Vlam (μ : Measure Ω) {n : ℕ} (lam : Fin n → ℝ) (w : ℝ → ℝ) : ℝ :=
  Vval μ fun i x => lam i * w x

lemma rho_smul (a : ℝ) (w : ℝ → ℝ) (Y : Ω → ℝ) :
    rho μ (fun x => a * w x) Y = a * rho μ w Y := by
  unfold rho; exact integral_const_mul a _

lemma Vlam_eq {n : ℕ} (lam : Fin n → ℝ) (w : ℝ → ℝ) :
    Vlam μ lam w = sSup ((fun Y => ∑ i, lam i * rho μ w (Y i)) ''
      {Y : Fin n → Ω → ℝ | IsAlloc (fun _ => (1:ℝ)) Y}) := by
  unfold Vlam Vval Vset; simp only [rho_smul]

lemma w_mem {w : ℝ → ℝ} (hw : IsWeight w) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : w x ∈ Icc (0:ℝ) 1 := by
  have h0 := hw.mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  have h1 := hw.mono hx ⟨zero_le_one, le_rfl⟩ hx.2
  rw [hw.zero] at h0; rw [hw.one] at h1; exact ⟨h0, h1⟩

lemma integrable_wsurv {w : ℝ → ℝ} (hw : IsWeight w) (Y : Ω → ℝ) :
    Integrable (fun s => w (surv μ Y s)) lev :=
  Integrable.of_bound (wsurv_antitone hw Y).measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun s => by
      have := w_mem hw (surv_mem (μ := μ) (Y := Y) s)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma bdd_smul {f : ℝ → ℝ} (hf : ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) (a : ℝ) :
    ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |a * f x| ≤ C := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨|a| * C, fun x hx => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg a)⟩

lemma w_bdd {w : ℝ → ℝ} (hw : IsWeight w) : ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |w x| ≤ C :=
  ⟨1, fun x hx => by have := w_mem hw hx; rw [abs_le]; constructor <;> linarith [this.1, this.2]⟩

lemma uC_bdd {n : ℕ} (lam : Fin n → ℝ) {w wb : ℝ → ℝ} (hw : IsWeight w) (hwb : IsConcEnv w wb)
    (c : Fin n) : BddAbove (Hset (uC lam w wb c)) :=
  Hset_bdd fun i => by
    unfold uC
    by_cases h : i = c
    · simp only [h, if_true]; exact bdd_smul (w_bdd hw) _
    · simp only [h, if_false]; exact bdd_smul ⟨_, concave_bound hwb.1⟩ _

/-- **(1) centre bound** for one allocation and one centre `c` -/
theorem centre_bound {n : ℕ} (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) {w wb : ℝ → ℝ}
    (hw : IsWeight w) (hwb : IsConcEnv w wb) (c : Fin n) {Y : Fin n → Ω → ℝ}
    (hY : IsAlloc (fun _ => (1:ℝ)) Y) : ∑ i, lam i * rho μ w (Y i) ≤ hc lam w wb c := by
  have key : ∀ i, lam i * rho μ w (Y i) ≤ ∫ s, uC lam w wb c i (covN μ c Y i s) ∂lev ∧
      Integrable (fun s => uC lam w wb c i (covN μ c Y i s)) lev := by
    intro i
    by_cases hic : i = c
    · subst hic
      have e : (fun s => uC lam w wb i i (covN μ i Y i s)) = fun s => lam i * w (surv μ (Y i) s) := by
        ext s; simp [uC, covN]
      rw [e, integral_const_mul, rho_eq_lev hw.zero (alloc_one hY i)]
      exact ⟨le_rfl, (integrable_wsurv hw _).const_mul _⟩
    · have e : (fun s => uC lam w wb c i (covN μ c Y i s)) =
          fun s => lam i * wb (bc μ (Y c) (fun _ => 1) (Y i) s) := by
        ext s; simp [uC, covN, hic]
      rw [e, integral_const_mul, rho_eq_lev hw.zero (alloc_one hY i)]
      obtain ⟨i1, i2, i3⟩ := block_major (μ := μ) (blockN hY hic) hwb.1
      refine ⟨mul_le_mul_of_nonneg_left ?_ (hlam0 i), i1.const_mul _⟩
      refine le_trans (integral_mono (integrable_wsurv hw _) i2 fun s => ?_) i3
      exact hwb.2.1 _ (surv_mem s)
  exact integrate_bound _ (covN μ c Y) _ (fun i => (key i).1) (fun i => (key i).2)
    (by filter_upwards [mem_lev_lt_one] with s hs
        exact le_Hval (uC_bdd lam hw hwb c) (covN_simplex hY c hs.2))

/-- `h_c ≤ h̄` -/
theorem hc_le_hbar {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) {w wb : ℝ → ℝ}
    (hw : IsWeight w) (hwb : IsConcEnv w wb) (c : Fin n) : hc lam w wb c ≤ hbar lam wb := by
  have hb : BddAbove (Hset fun i x => lam i * wb x) :=
    Hset_bdd fun i => bdd_smul ⟨_, concave_bound hwb.1⟩ _
  refine csSup_le ((simplex_nonempty hn).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_Hval hb hp)
  unfold uC; split_ifs
  · exact mul_le_mul_of_nonneg_left (hwb.2.1 _ (simplex_mem hp i)) (hlam0 i)
  · exact le_rfl

/-- **eq:ups:centre, full statement.** -/
theorem eq_ups_centre_full (ha : EqAtomless.Atomless μ) :
    (∀ {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ), (∀ i, 0 ≤ lam i) →
      ∀ {w wb : ℝ → ℝ}, IsWeight w → IsConcEnv w wb → ∀ {γ : ℝ}, IsGreatest (gammaSet w wb) γ →
      -- (1) the centre bound for every allocation of 1 and every centre c
      (∀ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y → ∀ c,
        ∑ i, lam i * rho μ w (Y i) ≤ hc lam w wb c) ∧
      -- (2) h ≤ V ≤ min_c h_c ≤ h̄
      (hlam lam w ≤ Vlam μ lam w ∧
        Vlam μ lam w ≤ Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (hc lam w wb) ∧
        Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (hc lam w wb) ≤ hbar lam wb) ∧
      -- (3) a maximiser with p_j ≤ γ(w) off the centre gives V = h = h_c
      (∀ c, ∀ p ∈ simplex n, ∑ i, uC lam w wb c i (p i) = hc lam w wb c →
        (∀ j, j ≠ c → p j ≤ γ) → Vlam μ lam w = hlam lam w ∧ hlam lam w = hc lam w wb c) ∧
      -- (4) never weaker than the envelope bound
      (∀ c, hc lam w wb c ≤ hbar lam wb)) ∧
    -- (5) sometimes strictly sharper
    (IsWeight CentreEx.w8 ∧ Continuous CentreEx.w8 ∧ IsConcEnv CentreEx.w8 CentreEx.wb8 ∧
      hc ![1/12, 5/12, 1/2] CentreEx.w8 CentreEx.wb8 2 = 185/336 ∧
      hbar ![1/12, 5/12, 1/2] CentreEx.wb8 = 2857/5040 ∧
      Finset.univ.inf' Finset.univ_nonempty (hc ![1/12, 5/12, 1/2] CentreEx.w8 CentreEx.wb8) <
        hbar ![1/12, 5/12, 1/2] CentreEx.wb8) := by
  refine ⟨fun {n} hn lam hlam0 {w wb} hw hwb {γ} hγ => ?_, ?_⟩
  · have h1 : ∀ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y → ∀ c,
        ∑ i, lam i * rho μ w (Y i) ≤ hc lam w wb c := fun Y hY c => centre_bound lam hlam0 hw hwb c hY
    set u : Fin n → ℝ → ℝ := fun i x => lam i * w x with hu
    have hsum : ∀ Y : Fin n → Ω → ℝ, ∑ i, rho μ (u i) (Y i) = ∑ i, lam i * rho μ w (Y i) :=
      fun Y => Finset.sum_congr rfl fun i _ => rho_smul _ _ _
    have hVb : BddAbove (Vset μ u) := ⟨hc lam w wb ⟨0, hn⟩, by
      rintro _ ⟨Y, hY, rfl⟩; exact (hsum Y).trans_le (h1 Y hY _)⟩
    have hjack : ∀ p ∈ simplex n, ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
        ∑ i, rho μ (u i) (Y i) = ∑ i, u i (p i) := by
      intro p hp
      obtain ⟨Y, hY, -, hr⟩ := jackpot_exists ha hp
      exact ⟨Y, hY, Finset.sum_congr rfl fun i _ => hr (u i) (by simp [hu, hw.zero]) i⟩
    have hVne : (Vset μ u).Nonempty := by
      obtain ⟨p, hp⟩ := simplex_nonempty hn
      obtain ⟨Y, hY, -⟩ := hjack p hp
      exact ⟨_, Y, hY, rfl⟩
    have hhV : hlam lam w ≤ Vlam μ lam w := by
      refine csSup_le ((simplex_nonempty hn).image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨Y, hY, hs⟩ := hjack p hp
      show ∑ i, u i (p i) ≤ Vval μ u
      rw [← hs]; exact le_csSup hVb ⟨Y, hY, rfl⟩
    have hVc : ∀ c, Vlam μ lam w ≤ hc lam w wb c := fun c =>
      csSup_le hVne (by rintro _ ⟨Y, hY, rfl⟩; exact (hsum Y).trans_le (h1 Y hY c))
    have h4 : ∀ c, hc lam w wb c ≤ hbar lam wb := fun c => hc_le_hbar hn lam hlam0 hw hwb c
    refine ⟨h1, ⟨hhV, Finset.le_inf' _ _ fun c _ => hVc c,
      (Finset.inf'_le _ (Finset.mem_univ ⟨0, hn⟩)).trans (h4 _)⟩, fun c p hp hpmax hpγ => ?_, h4⟩
    have hobj : ∑ i, uC lam w wb c i (p i) = ∑ i, lam i * w (p i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold uC; split_ifs with h
      · rfl
      · rw [hγ.1.2 (p i) ⟨hp.1 i, hpγ i h⟩]
    have hhb : BddAbove (Hset fun i x => lam i * w x) := Hset_bdd fun i => bdd_smul (w_bdd hw) _
    have hle : hc lam w wb c ≤ hlam lam w := by
      rw [← hpmax, hobj]; exact le_Hval hhb hp
    exact ⟨le_antisymm ((hVc c).trans hle) hhV, le_antisymm (hhV.trans (hVc c)) hle⟩
  · -- the example
    open CentreEx in
    have hsimp : ∀ p : Fin 3 → ℝ, p ∈ simplex 3 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 = 1 :=
      fun p hp => ⟨hp.1 0, hp.1 1, hp.1 2, by have := hp.2; simpa [Fin.sum_univ_three] using this⟩
    have mem1 : (![0, 5/8, 3/8] : Fin 3 → ℝ) ∈ simplex 3 :=
      ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
    have mem2 : (![0, 3/8, 5/8] : Fin 3 → ℝ) ∈ simplex 3 :=
      ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
    have ehc : hc ![1/12, 5/12, 1/2] w8 wb8 2 = 185/336 := by
      refine IsGreatest.csSup_eq ⟨⟨_, mem1, ?_⟩, ?_⟩
      · simp only [uC, Fin.sum_univ_three]
        simp
        linarith [hc_attained]
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨a, b, c, d⟩ := hsimp p hp
        simp only [uC, Fin.sum_univ_three]
        simp
        linarith [hc_le a b c d]
    have ehb : hbar ![1/12, 5/12, 1/2] wb8 = 2857/5040 := by
      refine IsGreatest.csSup_eq ⟨⟨_, mem2, ?_⟩, ?_⟩
      · simp only [Fin.sum_univ_three]
        simp
        linarith [hbar_attained]
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨a, b, c, d⟩ := hsimp p hp
        simp only [Fin.sum_univ_three]
        simp
        linarith [hbar_le a b c d]
    refine ⟨w8_weight, w8_continuous, wb8_env, ehc, ehb, ?_⟩
    calc Finset.univ.inf' Finset.univ_nonempty (hc ![1/12, 5/12, 1/2] w8 wb8)
        ≤ hc ![1/12, 5/12, 1/2] w8 wb8 2 := Finset.inf'_le _ (Finset.mem_univ _)
      _ < hbar ![1/12, 5/12, 1/2] wb8 := by rw [ehc, ehb]; norm_num

end EqUpsCentreFull

#print axioms EqUpsCentreFull.eq_ups_centre_full
