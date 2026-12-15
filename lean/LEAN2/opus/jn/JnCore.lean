/-
JnCore (opus/jn, 12 Dec 2026): J_n for every λ when `γ(w) ≥ 1/3`, at unit wealth, on the
objects of opus/red (`EqUpsRedOpus.Vval`, `hval`, `Jn`; eq.tex l.211-220).

Proof (eq.tex l.243, APPROACH/proofs/eq.tex eqP:ups): stacking (Theorem eq:ups:stack) with the two
agents of largest weight exact (`λ_b w`, `λ_t w`, at the bottom and at the top) and all others
with `λ_j w̄` (concave), then the transfer lemma with `m = 2` (`JnTransfer.transfer_le`).

* `mixed_bound` : for every allocation `Y` of 1 and every bound `H` of the mixed jackpot scores,
  `Σ λ_i ρ_w(Y_i) ≤ H` (any probability space).  It is the stacking construction of
  StackCore.stack_bound (coverage `covT`, `block_major`, `top_exact`, `integrate_bound`, all
  unchanged from opus/stack), with the extra step `ρ_w ≤ ∫ w̄(S_Y)` for the middle agents.
* `V_le_h` : `Σ λ_i ρ_w(Y_i) ≤ h(λ)` when `w = w̄` on `[0,1/3]`.
* `Jn_third` : on an atomless space, `J_n` holds for `w` (`V(λ) = h(λ)` for all `λ ≥ 0`), and
  `V(λ)` is attained by a jackpot allocation (continuity of `w` used only here).
-/
import JnTransfer
import StackJack
import RedDesc
import JnBridge

open MeasureTheory Set Filter EqBase StackMajor StackBlock StackCore

namespace JnCore

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- the mixed functions: the agents in `{b, t}` exact (`λ_i w`), the others `λ_i w̄` -/
def uM {n : ℕ} (lam : Fin n → ℝ) (w wb : ℝ → ℝ) (b t : Fin n) (i : Fin n) (x : ℝ) : ℝ :=
  if i ∈ ({b, t} : Finset (Fin n)) then lam i * w x else lam i * wb x

lemma clamp01_mem (x : ℝ) : clamp01 x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clamp01_mono : Monotone clamp01 := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

/-- a weighting function is a generalised weighting -/
lemma isGenW_of_weight {w : ℝ → ℝ} (hw : IsWeight w) : IsGenW w where
  meas := Monotone.measurable fun x y h =>
    hw.mono (clamp01_mem x) (clamp01_mem y) (clamp01_mono h)
  bdd := ⟨1, fun x hx => by
    have h0 := hw.mono ⟨le_rfl, zero_le_one⟩ hx hx.1
    have h1 := hw.mono hx ⟨zero_le_one, le_rfl⟩ hx.2
    rw [hw.zero] at h0; rw [hw.one] at h1
    rw [abs_le]; constructor <;> linarith⟩
  zero := hw.zero

/-- **Stacking bound with two exact agents and envelope agents.** -/
theorem mixed_bound {n : ℕ} (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) {w wb : ℝ → ℝ}
    (hw : IsWeight w) (hwb : IsConcEnv w wb) {b t : Fin n} (hbt : b ≠ t) {H : ℝ}
    (hH : ∀ p ∈ simplex n, ∑ i, uM lam w wb b t i (p i) ≤ H)
    {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, lam i * rho μ w (Y i) ≤ H := by
  have hg := isGenW_of_weight hw
  have key : ∀ i, lam i * rho μ w (Y i) ≤ ∫ s, uM lam w wb b t i (covT μ b t Y i s) ∂lev ∧
      Integrable (fun s => uM lam w wb b t i (covT μ b t Y i s)) lev := by
    intro i
    by_cases hib : i = b
    · subst hib
      have e : (fun s => uM lam w wb i t i (covT μ i t Y i s)) =
          fun s => lam i * w (surv μ (Y i) s) := by
        ext s; simp [uM, covT]
      rw [e, integral_const_mul, rho_eq_lev hw.zero (alloc_one hY i)]
      exact ⟨le_rfl, (genW_integrable hg (surv_antitone _).measurable
        (fun s => surv_mem s)).const_mul _⟩
    by_cases hit : i = t
    · subst hit
      have e : (fun s => uM lam w wb b i i (covT μ b i Y i s)) =
          fun s => lam i * w (μ.real {ω | 1 - Y i ω ≤ s}) := by
        ext s; simp [uM, covT, hib]
      rw [e, integral_const_mul, top_exact hw.zero (hY.1 i) (alloc_one hY i)]
      exact ⟨le_rfl, (genW_integrable hg (measurable_top _) (top_mem _)).const_mul _⟩
    · have e : (fun s => uM lam w wb b t i (covT μ b t Y i s)) =
          fun s => lam i * wb (bc μ (Y b) (fun ω => 1 - Y t ω) (Y i) s) := by
        ext s; simp [uM, covT, hib, hit]
      rw [e, integral_const_mul, rho_eq_lev hw.zero (alloc_one hY i)]
      obtain ⟨i1, i2, i3⟩ := block_major (μ := μ) (blockT hY hbt hib hit) hwb.1
      refine ⟨mul_le_mul_of_nonneg_left ?_ (hlam0 i), i1.const_mul _⟩
      refine le_trans (integral_mono (genW_integrable hg (surv_antitone _).measurable
        (fun s => surv_mem s)) i2 fun s => ?_) i3
      exact hwb.2.1 _ (surv_mem s)
  exact integrate_bound _ (covT μ b t Y) _ (fun i => (key i).1) (fun i => (key i).2)
    (Eventually.of_forall fun s => hH _ (covT_simplex hY hbt s))

/-- the two largest weights -/
lemma two_largest {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℝ) :
    ∃ b t : Fin n, b ≠ t ∧ ∀ k ∈ ({b, t} : Finset (Fin n)), ∀ i ∉ ({b, t} : Finset (Fin n)),
      lam i ≤ lam k := by
  classical
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ lam
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hne : (Finset.univ.erase b).Nonempty := by
    by_cases h : b = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, Finset.mem_erase.2 ⟨fun e => by rw [h] at e; simp at e,
        Finset.mem_univ _⟩⟩
    · exact ⟨⟨0, by omega⟩, Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ _⟩⟩
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image (Finset.univ.erase b) lam hne
  have htb : t ≠ b := Finset.ne_of_mem_erase ht
  refine ⟨b, t, Ne.symm htb, fun k hk i hi => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hi
  have hit : lam i ≤ lam t := htmax i (Finset.mem_erase.2 ⟨hi.1, Finset.mem_univ _⟩)
  rcases hk with rfl | rfl
  · exact hit.trans (hb t (Finset.mem_univ _))
  · exact hit

/-- **`Σ λ_i ρ_w(Y_i) ≤ h(λ)` for every allocation of 1, when `w = w̄` on `[0,1/3]`.**
Any probability space; cavexity and continuity of `w` are not used. -/
theorem V_le_h {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) {w wb : ℝ → ℝ}
    (hw : IsWeight w) (hwb : IsConcEnv w wb) (h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = wb s)
    {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, lam i * rho μ w (Y i) ≤ EqUpsRedOpus.hval w lam := by
  classical
  obtain ⟨b, t, hbt, hdom⟩ := two_largest hn lam
  have hcard : ({b, t} : Finset (Fin n)).card = 2 := Finset.card_pair hbt
  have hwc : ∀ x ∈ Icc (0:ℝ) (1 / (((2:ℕ):ℝ) + 1)), w x = wb x :=
    fun x hx => h3 x ⟨hx.1, le_trans hx.2 (by norm_num)⟩
  have htr := JnTransfer.transfer_le _ hcard w wb hw.mono hwb.1 hwc lam hlam0 hdom
  refine mixed_bound lam hlam0 hw hwb hbt (fun p hp => ?_) hY
  obtain ⟨q, hq, hpq⟩ := htr p hp
  exact hpq.trans (le_csSup (EqUpsRedOpus.hset_bdd hw hlam0) ⟨q, hq, rfl⟩)

/-- `h(λ)` is attained for continuous `w` -/
lemma hval_attained {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) {w : ℝ → ℝ}
    (hcont : ContinuousOn w (Icc 0 1)) :
    ∃ p ∈ simplex n, ∑ i, lam i * w (p i) = EqUpsRedOpus.hval w lam := by
  have hF : ContinuousOn (fun p : Fin n → ℝ => ∑ i, lam i * w (p i)) (simplex n) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (hcont.comp (continuous_apply i).continuousOn fun p hp => simplex_mem hp i)
  obtain ⟨p, hp, hmax⟩ := (StackJack.simplex_compact n).exists_isMaxOn (simplex_nonempty hn) hF
  have hG : IsGreatest {r | ∃ q ∈ EqUpsRedOpus.Dn n, r = ∑ i, lam i * w (q i)}
      (∑ i, lam i * w (p i)) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro r ⟨q, hq, rfl⟩
    exact hmax hq
  exact ⟨p, hp, hG.csSup_eq.symm⟩

/-- **J_n for every λ when `w = w̄` on `[0,1/3]`**, unit wealth, atomless space; `V(λ)` attained
by a jackpot allocation. -/
theorem Jn_third (ha : EqAtomless.Atomless μ) {n : ℕ} (hn : 2 ≤ n) {w wb : ℝ → ℝ}
    (hw : IsWeight w) (hcont : ContinuousOn w (Icc 0 1)) (hwb : IsConcEnv w wb)
    (h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = wb s) :
    EqUpsRedOpus.Jn μ w n ∧
      ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → ∃ Y : Fin n → Ω → ℝ,
        IsAlloc (fun _ => (1:ℝ)) Y ∧ IsJackpot μ (fun _ => (1:ℝ)) Y ∧
        ∑ i, lam i * rho μ w (Y i) = EqUpsRedOpus.Vval μ w lam := by
  have hn0 : 0 < n := by omega
  have hJ : EqUpsRedOpus.Jn μ w n := by
    intro lam hl
    apply le_antisymm
    · exact csSup_le (EqUpsRedOpus.Vset_ne hn0 lam) (by
        rintro r ⟨Y, hY, rfl⟩; exact V_le_h hn lam hl hw hwb h3 hY)
    · refine csSup_le (EqUpsRedOpus.hset_ne hn0 lam) ?_
      rintro r ⟨p, hp, rfl⟩
      obtain ⟨Y, hY, -, hr⟩ := StackJack.jackpot_exists ha hp
      have e : ∑ i, lam i * w (p i) = ∑ i, lam i * rho μ w (Y i) :=
        Finset.sum_congr rfl fun i _ => by rw [hr w hw.zero i]
      rw [e]
      exact le_csSup (EqUpsRedOpus.Vset_bdd hw hl) ⟨Y, hY, rfl⟩
  refine ⟨hJ, fun lam hl => ?_⟩
  obtain ⟨p, hp, hpmax⟩ := hval_attained hn0 lam hcont
  obtain ⟨Y, hY, hjack, hr⟩ := StackJack.jackpot_exists ha hp
  refine ⟨Y, hY, hjack, ?_⟩
  rw [hJ lam hl, ← hpmax]
  exact Finset.sum_congr rfl fun i _ => by rw [hr w hw.zero i]

/-- `γ(w) ≥ 1/3` (with `γ` the maximum of `gammaSet`) iff `w = w̄` on `[0,1/3]` -/
lemma gamma_ge_iff {w wb : ℝ → ℝ} {γ : ℝ} (hγ : IsGreatest (gammaSet w wb) γ) (c : ℝ)
    (hc : c ∈ Icc (0:ℝ) 1) : c ≤ γ ↔ ∀ s ∈ Icc (0:ℝ) c, w s = wb s :=
  ⟨fun h s hs => hγ.1.2 s ⟨hs.1, hs.2.trans h⟩, fun h => hγ.2 ⟨hc, h⟩⟩

end JnCore

#print axioms JnCore.mixed_bound
#print axioms JnCore.V_le_h
#print axioms JnCore.Jn_third
