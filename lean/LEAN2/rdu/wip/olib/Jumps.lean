import Mathlib
import Compact

open Finset
namespace LPB1

lemma quant_one (X : Lottery) : X.quant 1 = X.bot := by
  have h := X.quant_spec (le_refl (1:ℝ))
  refine le_antisymm (not_lt.1 (fun hlt => ?_)) (X.bot_le h.1)
  exact absurd h.2 (not_le.2 (S_lt_one_of_bot_lt X hlt))

/-- `tt J τ = (0, τ_0, ..., τ_{J-1}, 1, 1, ...)`. -/
noncomputable def tt (J : ℕ) (τ : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j = 0 then 0 else if j ≤ J then τ (j-1) else 1

section
variable {J : ℕ} {τ : ℕ → ℝ}

lemma tt_zero : tt J τ 0 = 0 := by simp [tt]
lemma tt_succ_of_le {k : ℕ} (hk : k < J) : tt J τ (k+1) = τ k := by
  simp only [tt]; rw [if_neg (by omega), if_pos (by omega)]; rfl
lemma tt_last : tt J τ (J+1) = 1 := by simp [tt]

lemma tt_mono (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1) (hm : ∀ i j, i < j → j < J → τ i < τ j) :
    ∀ i j, i ≤ j → j ≤ J + 1 → tt J τ i ≤ tt J τ j := by
  have adj : ∀ j, j ≤ J → tt J τ j ≤ tt J τ (j+1) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [tt_zero]
      rcases Nat.eq_zero_or_pos J with rfl | hJ
      · simp [tt]
      · rw [tt_succ_of_le hJ]; exact (hτ 0 hJ).1.le
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
        rw [tt_succ_of_le (by omega : k < J), tt_succ_of_le hlt]
        exact (hm k (k+1) (by omega) hlt).le
      · rw [tt_last]
        have e : tt j τ j = τ (j-1) := by
          have := tt_succ_of_le (J := j) (τ := τ) (show j - 1 < j by omega)
          rwa [show j - 1 + 1 = j by omega] at this
        rw [e]; exact (hτ (j-1) (by omega)).2
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | @step m _ ih => intro h; exact le_trans (ih (by omega)) (adj m (by omega))

lemma tt_le_one (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1) : ∀ j, tt J τ j ≤ 1 := by
  intro j
  simp only [tt]
  split_ifs with a b
  · exact zero_le_one
  · exact (hτ (j-1) (by omega)).2
  · exact le_rfl

end

/-- **Step reduction (Lemma rduP:wstep (a)-(c))**. -/
theorem step_reduction (u h : ℝ → ℝ) (X : Lottery) (J : ℕ) (hJ : 0 < J) (τ γ : ℕ → ℝ)
    (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1) (hm : ∀ i j, i < j → j < J → τ i < τ j)
    (hh : ∀ s, h s = ∑ j ∈ Finset.range J, if τ j ≤ s then γ j else 0) (hh1 : h 1 = 1) :
    ∃ Y : Lottery, (∀ v ∈ Y.supp, v ∈ X.supp) ∧ Y.supp.card ≤ J + 1 ∧
      (τ (J-1) = 1 → Y.supp.card ≤ J) ∧ Y.mean ≤ X.mean ∧ V u h Y = V u h X := by
  set t := tt J τ with ht
  have tz : t 0 = 0 := tt_zero
  have tl : t (J+1) = 1 := tt_last
  have ts : ∀ k < J, t (k+1) = τ k := fun k hk => tt_succ_of_le hk
  have tJ : t J = τ (J-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J-1, by omega⟩
    rw [ts k (by omega)]; rfl
  have tmono := tt_mono hτ hm
  have t1 := tt_le_one (J := J) hτ
  have hq : ∀ j, X.quant (t j) ∈ X.supp := fun j => (X.quant_spec (t1 j)).1
  -- the vector
  set x : ℕ → ℝ := fun i => X.quant (t (J + 1 - i)) with hx
  set p : ℕ → ℝ := fun i => t (J + 1 - i) - t (J - i) with hp
  set g : ℕ → ℝ := fun k => t (k+1) - t k with hg
  have hpg : ∀ i, i ≤ J → p i = g (J - i) := by
    intro i hi
    simp only [hp, hg]; rw [show J - i + 1 = J + 1 - i by omega]
  have refl : ∀ (F : ℕ → ℝ), ∑ i ∈ Finset.range (J+1), (if i ≤ J then F (J - i) else 0)
      = ∑ k ∈ Finset.range (J+1), F k := by
    intro F
    rw [← Finset.sum_range_reflect F (J+1)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [if_pos (by simpa [Nat.lt_succ_iff] using hi)]
    congr 1
  have refl' : ∀ (F : ℕ → ℝ), ∑ i ∈ Finset.range (J+1), F (J - i) = ∑ k ∈ Finset.range (J+1), F k := by
    intro F
    have := refl F
    rw [← this]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [if_pos (by simpa [Nat.lt_succ_iff] using hi)]
  have hpnn : ∀ i < J + 1, 0 ≤ p i := by
    intro i hi
    rw [hpg i (by omega)]
    simp only [hg]
    have := tmono (J - i) (J - i + 1) (by omega) (by omega)
    linarith
  have htot : ∑ i ∈ Finset.range (J+1), p i = 1 := by
    have : ∑ i ∈ Finset.range (J+1), p i = ∑ i ∈ Finset.range (J+1), g (J - i) :=
      Finset.sum_congr rfl (fun i hi => hpg i (by simpa [Nat.lt_succ_iff] using hi))
    rw [this, refl', Finset.sum_range_sub (fun k => t k), tl, tz]; ring
  have hvec : IsVec (J+1) x p := by
    refine ⟨fun i j hij hj => ?_, hpnn, htot⟩
    exact X.quant_antitone (tmono (J+1-j) (J+1-i) (by omega) (by omega)) (t1 _)
  refine ⟨ofVec (J+1) x p hvec, fun v hv => ?_, ?_, fun h1 => ?_, ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := ofVec_supp_mem hvec hv
    exact hq _
  · exact le_trans (ofVec_card hvec) (le_trans Finset.card_image_le (by simp))
  · have hp0 : p 0 = 0 := by
      simp only [hp, Nat.sub_zero, tl, tJ]
      rw [h1]; ring
    have : (ofVec (J+1) x p hvec).supp.card ≤ ((Finset.range (J+1)).filter (fun i => 0 < p i)).card :=
      le_trans (Finset.card_image_le) le_rfl
    refine le_trans this ?_
    have sub : (Finset.range (J+1)).filter (fun i => 0 < p i) ⊆ Finset.Ico 1 (J+1) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Ico]
      refine ⟨?_, hi.1⟩
      by_contra hc
      have : i = 0 := by omega
      rw [this, hp0] at hi
      exact lt_irrefl _ hi.2
    exact le_trans (Finset.card_le_card sub) (by simp)
  · rw [ofVec_mean]
    have := mean_quant X (J+1) t tz tl (fun j hj => tmono j (j+1) (by omega) (by omega))
      (fun j _ => t1 j)
    refine le_trans (le_of_eq ?_) this
    have e : ∀ i ∈ Finset.range (J+1), p i * x i = (g (J - i)) * X.quant (t (J - i + 1)) := by
      intro i hi
      have hi' : i ≤ J := by simpa [Nat.lt_succ_iff] using hi
      rw [hpg i hi']
      simp only [hx]; rw [show J + 1 - i = J - i + 1 by omega]
    rw [Finset.sum_congr rfl e]
    exact refl' (fun k => g k * X.quant (t (k+1)))
  · -- V
    have hV1 := ofVec_V hvec u h
    have hsig0 : sig p (J+1) (J+1) = 0 := by simp [sig]
    have hsigS : ∀ i, i ≤ J → sig p (J+1) i = p i + sig p (J+1) (i+1) := by
      intro i hi
      unfold sig
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < J + 1)]
    have hsig : ∀ d, d ≤ J + 1 → sig p (J+1) (J + 1 - d) = t d := by
      intro d
      induction d with
      | zero => intro _; simpa [tz] using hsig0
      | succ d ih =>
        intro hd
        have e1 : J + 1 - (d+1) + 1 = J + 1 - d := by omega
        rw [hsigS (J + 1 - (d+1)) (by omega), e1, ih (by omega)]
        simp only [hp, show J + 1 - (J + 1 - (d+1)) = d + 1 by omega,
          show J - (J + 1 - (d+1)) = d by omega]
        ring
    -- partial sums
    have hpart : ∀ k, k ≤ J → h (t k) = ∑ j ∈ Finset.range k, γ j := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [hh, tz]
        simp only [Finset.range_zero, Finset.sum_empty]
        exact Finset.sum_eq_zero (fun j hj => by
          rw [if_neg (not_le.2 (hτ j (Finset.mem_range.1 hj)).1)])
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
        rw [ts k' (by omega), hh]
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hle⟩
          refine Nat.lt_succ_of_le (not_lt.1 (fun hlt => ?_))
          exact absurd (hm k' j hlt hj) (not_lt.2 hle)
        · intro hj
          refine ⟨by omega, ?_⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
          · exact (hm j k' hl (by omega)).le
          · exact le_rfl
    have hsum1 : h (t J) = 1 := by rw [hpart J le_rfl, ← hh1, hh]; exact Finset.sum_congr rfl (fun j hj => by
      rw [if_pos (hτ j (Finset.mem_range.1 hj)).2])
    set F : ℕ → ℝ := fun k => (h (t (k+1)) - h (t k)) * u (X.quant (t (k+1))) with hF
    have eV : V u h (ofVec (J+1) x p hvec) = ∑ k ∈ Finset.range (J+1), F k := by
      rw [hV1, ← refl' F]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ J := by simpa [Nat.lt_succ_iff] using hi
      have a1 := hsig (J - i + 1) (by omega)
      have a2 := hsig (J - i) (by omega)
      rw [show J + 1 - (J - i + 1) = i by omega] at a1
      rw [show J + 1 - (J - i) = i + 1 by omega] at a2
      rw [a1, a2]
      simp only [hF, hx]
      rw [show J + 1 - i = J - i + 1 by omega]
    have hF0 : F J = 0 := by simp only [hF, tl, hsum1, hh1]; ring
    rw [eV, Finset.sum_range_succ, hF0, add_zero, V_step u h X J τ γ hτ hh]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    simp only [hF]
    rw [hpart (k+1) hk', hpart k hk'.le, ts k hk', Finset.sum_range_succ]
    ring


lemma mean_mem_Icc (X : Lottery) {a b : ℝ} (hX : X.InI a b) : X.mean ∈ Set.Icc a b := by
  constructor
  · calc a = ∑ x ∈ X.supp, X.p x * a := by rw [← Finset.sum_mul, X.total, one_mul]
    _ ≤ X.mean := Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hX x hx).1 (X.p_nonneg hx))
  · calc X.mean ≤ ∑ x ∈ X.supp, X.p x * b :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hX x hx).2 (X.p_nonneg hx))
    _ = b := by rw [← Finset.sum_mul, X.total, one_mul]

/-- **rdu:wjumps**: a right-continuous step weighting with `J` jump points `τ 0 < ... < τ (J-1)`. -/
theorem wjumps (a b : ℝ) (u h : ℝ → ℝ) (hu : IsUtility a b u) (J : ℕ) (hJ : 0 < J) (τ γ : ℕ → ℝ)
    (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1) (hm : ∀ i j, i < j → j < J → τ i < τ j)
    (hh : ∀ s, h s = ∑ j ∈ Finset.range J, if τ j ≤ s then γ j else 0) (hh1 : h 1 = 1) :
    (WRA a b u h ↔ kWRA (J+1) a b u h) ∧ (τ (J-1) = 1 → (WRA a b u h ↔ kWRA J a b u h)) ∧
    ∀ k, kWRA k a b u h → ¬ WRA a b u h → k ≤ ((Finset.range J).filter (fun j => τ j < 1)).card := by
  have dom : ∀ X : Lottery, X.InI a b → ∃ Y : Lottery, Y.InI a b ∧ Y.supp.card ≤ J + 1 ∧
      (τ (J-1) = 1 → Y.supp.card ≤ J) ∧ gap u h X ≤ gap u h Y := by
    intro X hX
    obtain ⟨Y, hY, c1, c2, hmean, hV⟩ := step_reduction u h X J hJ τ γ hτ hm hh hh1
    have hYI : Y.InI a b := fun v hv => hX v (hY v hv)
    refine ⟨Y, hYI, c1, c2, ?_⟩
    unfold gap
    rw [hV]
    have := hu.2.monotoneOn (mean_mem_Icc Y hYI) (mean_mem_Icc X hX) hmean
    linarith
  have mono' : ∀ {k k' : ℕ}, k' ≤ k → kWRA k a b u h → kWRA k' a b u h :=
    fun hkk hk X hX hc => hk X hX (le_trans hc hkk)
  have A : WRA a b u h ↔ kWRA (J+1) a b u h := by
    refine ⟨fun H X hX _ => H X hX, fun H X hX => ?_⟩
    obtain ⟨Y, hY, c1, _, hg⟩ := dom X hX
    exact le_trans hg (H Y hY c1)
  have B : τ (J-1) = 1 → (WRA a b u h ↔ kWRA J a b u h) := by
    intro e
    refine ⟨fun H X hX _ => H X hX, fun H X hX => ?_⟩
    obtain ⟨Y, hY, _, c2, hg⟩ := dom X hX
    exact le_trans hg (H Y hY (c2 e))
  refine ⟨A, B, fun k hk hn => ?_⟩
  by_cases e : τ (J-1) = 1
  · have hkJ : k < J := by
      by_contra hc
      exact hn ((B e).2 (mono' (not_lt.1 hc) hk))
    have : Finset.range (J-1) ⊆ (Finset.range J).filter (fun j => τ j < 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [← e]; exact hm j (J-1) hj (by omega)⟩
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    omega
  · have hkJ : k < J + 1 := by
      by_contra hc
      exact hn (A.2 (mono' (not_lt.1 hc) hk))
    have : (Finset.range J).filter (fun j => τ j < 1) = Finset.range J := by
      apply Finset.filter_true_of_mem
      intro j hj
      have hj' := Finset.mem_range.1 hj
      rcases lt_or_eq_of_le (hτ j hj').2 with l | l
      · exact l
      · rcases lt_or_eq_of_le (show j ≤ J - 1 by omega) with l' | l'
        · exact absurd (l ▸ hm j (J-1) l' (by omega)) (not_lt.2 (hτ (J-1) (by omega)).2)
        · exact absurd (l' ▸ l) e
    rw [this, Finset.card_range]
    omega

end LPB1
