
namespace LPB1
namespace Cert

lemma PL_biLip {Dc Du : ℕ} (hDc : 0 < Dc) (hDu : 0 < Du) (u : ℝ → ℝ) : ∀ (t : List Pt) (a : Pt),
    incr (a :: t) = true → PLon u Dc Du (a :: t) →
    ∃ m M, BiLip (rc Dc a) ((lastC (a :: t) : ℝ) / Dc) m M u := by
  intro t
  induction t with
  | nil =>
    intro a _ _
    have e : ((lastC [a] : ℕ) : ℝ) / Dc = rc Dc a := rfl
    refine ⟨1, 1, one_pos, le_rfl, fun x hx y hy hxy => ?_⟩
    rw [e] at hx hy
    exact absurd hxy (not_lt.2 (le_trans hx.2 hy.1))
  | cons b t ih =>
    intro a h hp
    rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, M, hm0, hmM, hB⟩ := ih b h3 hp.2.2.2
    set s := slope Dc Du a b with hs
    have hs0 : 0 < s := by
      rw [hs]; unfold slope
      refine div_pos (sub_pos.2 ?_) (sub_pos.2 (rc_lt hDc h1))
      unfold rv
      exact div_lt_div_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hDu)
    have hab : rc Dc a ≤ rc Dc b := rc_le h1.le
    have hbL : rc Dc b ≤ ((lastC (b :: t) : ℕ) : ℝ) / Dc :=
      rc_le (a := b) (b := (lastC (b :: t), 0)) (lastC_ge b t hp.2.2.2)
    have elast : lastC (a :: b :: t) = lastC (b :: t) := rfl
    refine ⟨min s m, max s M, lt_min hs0 hm0, le_trans (min_le_left _ _) (le_max_left _ _), ?_⟩
    rw [elast]
    -- first piece
    have P1 : ∀ x y, rc Dc a ≤ y → y ≤ x → x ≤ rc Dc b →
        min s m * (x - y) ≤ u x - u y ∧ u x - u y ≤ max s M * (x - y) := by
      intro x y hy hyx hx
      have e : u x - u y = s * (x - y) := by
        rw [hp.2.2.1 x ⟨le_trans hy hyx, hx⟩, hp.2.2.1 y ⟨hy, le_trans hyx hx⟩, ← hs]; ring
      rw [e]
      exact ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.2 hyx),
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hyx)⟩
    have P2 : ∀ x y, rc Dc b ≤ y → y ≤ x → x ≤ ((lastC (b :: t) : ℕ) : ℝ) / Dc →
        min s m * (x - y) ≤ u x - u y ∧ u x - u y ≤ max s M * (x - y) := by
      intro x y hy hyx hx
      have := BiLip.le_of_le ⟨hm0, hmM, hB⟩ ⟨le_trans hy hyx, hx⟩ ⟨hy, le_trans hyx hx⟩ hyx
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.2 hyx)) this.1,
        le_trans this.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hyx))⟩
    intro x hx y hy hyx
    rcases le_total x (rc Dc b) with c | c
    · exact P1 x y hy.1 hyx.le c
    · rcases le_total (rc Dc b) y with d | d
      · exact P2 x y d hyx.le hx.2
      · have q1 := P1 (rc Dc b) y hy.1 d le_rfl
        have q2 := P2 x (rc Dc b) le_rfl c hx.2
        constructor <;> nlinarith [q1.1, q1.2, q2.1, q2.2]

/-- `κ(S) ≥ 8` within continuous strictly increasing weightings, for one certified instance. -/
lemma Inst.smoothed (I : Inst) (hok : I.ok = true) (hJ : 2 ≤ I.J) (k : ℕ) (hk : kWRA k 0 1 I.u I.h)
    (hnot : ¬ WRA 0 1 I.u I.h) :
    ∃ h' : ℝ → ℝ, ContinuousOn h' (Set.Icc 0 1) ∧ StrictMonoOn h' (Set.Icc 0 1) ∧
      IsWeighting h' ∧ kWRA k 0 1 I.u h' ∧ ¬ WRA 0 1 I.u h' := by
  have F := I.facts hok
  obtain ⟨m, M, hB⟩ := PL_biLip F.Dc F.Du I.u _ _ F.incr (Inst.u_PLon F)
  have e0 : rc I.Dc I.a0 = 0 := by simp [rc, F.a0]
  have e1 : ((lastC I.K : ℕ) : ℝ) / I.Dc = 1 := by
    rw [F.last, div_self]; exact_mod_cast F.Dc.ne'
  rw [e0, e1] at hB
  have h1J : 1 < I.J := hJ
  have hτ0 : 0 < I.level 1 := Inst.level_pos F h1J
  have hτ1 : I.level 1 < 1 := by
    have h0 := Inst.level_zero F
    rw [Inst.level_succ (show 0 < I.J by omega), zero_add] at h0
    linarith [Inst.mass_pos F (show 0 < I.J by omega)]
  refine smoothing_general 0 1 m M I.u hB I.h (Inst.isWeighting F) (I.level 1) ⟨hτ0.le, hτ1⟩
    (fun s hs => ?_) k hk hnot
  unfold Inst.h
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [Inst.level_zero F, if_neg (not_le.2 hs.2), if_neg (not_le.2 hτ1)]
  · have hi : I.level i ≤ I.level 1 := Inst.level_antitone F h
    rw [if_pos hi, if_pos (le_trans hi hs.1)]

end Cert
end LPB1
