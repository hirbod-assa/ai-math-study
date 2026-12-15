/-
rdu:red — finite reduction for increasing piecewise-linear utility and
right-continuous step weightings. Lottery, gap, survival levels and PLdata
are inherited from RduRedVertex. The step reduction represents h as a sum
of right-continuous jumps with heights γ at τ. The snapped lottery is
constructed from quantiles at the jump levels, merging equal values.

JumpForm allows survival 1 at the bottom and jump levels elsewhere.
KnotForm states the document's condition on the support and mean.
redCandidates is E_k, with the unused mass function off the support
fixed to zero to give one representation per law. survivalGrid,
massGrid and valueGrid give finite bounds for the law's data.
red_finite proves finiteness and red_max gives an attained maximum
over all lotteries of at most k outcomes. The theorem uses k > 0
because otherwise there are no lotteries. It supports arbitrary
interval endpoints c 0 and c n and does not require the last jump
at 1. The real-valued weighting is extended by the jump formula
outside [0,1], which does not affect the gap.
-/
import RduRedVertex

open Finset
namespace LPB1

/-! ## Quantiles and step weightings (proofs.tex, Lemma "step reduction") -/

namespace Lottery
variable (X : Lottery)

lemma quant_nonempty {t : ℝ} (ht : t ≤ 1) : (X.supp.filter (fun x => t ≤ X.S x)).Nonempty := by
  refine ⟨X.bot, Finset.mem_filter.2 ⟨X.bot_mem, ?_⟩⟩
  rw [X.S_eq_one_of_le (fun x hx => X.bot_le hx)]; exact ht

/-- `q t` = the largest value `x` with `P(X ≥ x) ≥ t`. -/
noncomputable def quant (t : ℝ) : ℝ :=
  if h : (X.supp.filter (fun x => t ≤ X.S x)).Nonempty then
    (X.supp.filter (fun x => t ≤ X.S x)).max' h else 0

lemma quant_spec {t : ℝ} (ht : t ≤ 1) : X.quant t ∈ X.supp ∧ t ≤ X.S (X.quant t) := by
  have h := X.quant_nonempty ht
  unfold quant
  rw [dite_eq_left h]
  exact Finset.mem_filter.1 (Finset.max'_mem _ h)

lemma le_quant {t x : ℝ} (ht : t ≤ 1) (hx : x ∈ X.supp) (h : t ≤ X.S x) : x ≤ X.quant t := by
  have hne := X.quant_nonempty ht
  unfold quant
  rw [dite_eq_left hne]
  exact Finset.le_max' _ x (Finset.mem_filter.2 ⟨hx, h⟩)

lemma Sgt_quant_lt {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) : X.Sgt (X.quant t) < t := by
  by_contra hc
  push Not at hc
  have hpos : 0 < X.Sgt (X.quant t) := lt_of_lt_of_le ht0 hc
  have hne : (X.supp.filter (fun x => X.quant t < x)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    unfold Lottery.Sgt at hpos
    rw [h, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  set y := (X.supp.filter (fun x => X.quant t < x)).min' hne with hy
  have hym := Finset.min'_mem _ hne
  rw [← hy, Finset.mem_filter] at hym
  have e : X.Sgt (X.quant t) = X.S y := X.Sgt_eq_S_of_gap hym.2
    (fun w hw h => Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, h⟩))
  have := X.le_quant ht hym.1 (e ▸ hc)
  exact absurd hym.2 (not_lt.2 this)

lemma window_iff {t x : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) (hx : x ∈ X.supp) :
    (X.Sgt x < t ∧ t ≤ X.S x) ↔ x = X.quant t := by
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm (X.le_quant ht hx h2)
    by_contra hc
    push Not at hc
    have := X.S_le_Sgt_of_lt hc
    linarith [(X.quant_spec ht).2]
  · intro h
    subst h
    exact ⟨X.Sgt_quant_lt ht0 ht, (X.quant_spec ht).2⟩

lemma quant_antitone {t t' : ℝ} (h : t ≤ t') (ht' : t' ≤ 1) : X.quant t' ≤ X.quant t :=
  X.le_quant (le_trans h ht') (X.quant_spec ht').1 (le_trans h (X.quant_spec ht').2)

end Lottery

/-- `V_h(X) = Σ_j γ_j u(q(τ_j))` for the step weighting `h(s) = Σ_{τ_j ≤ s} γ_j`. -/
lemma V_step (u h : ℝ → ℝ) (X : Lottery) (J : ℕ) (τ γ : ℕ → ℝ)
    (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1)
    (hh : ∀ s, h s = ∑ j ∈ Finset.range J, if τ j ≤ s then γ j else 0) :
    V u h X = ∑ j ∈ Finset.range J, γ j * u (X.quant (τ j)) := by
  unfold V
  have step : ∀ x ∈ X.supp, (h (X.S x) - h (X.Sgt x)) * u x
      = ∑ j ∈ Finset.range J, if x = X.quant (τ j) then γ j * u x else 0 := by
    intro x hx
    rw [hh, hh, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := hτ j (Finset.mem_range.1 hj)
    have hw := X.window_iff hj'.1 hj'.2 hx
    by_cases hx' : x = X.quant (τ j)
    · obtain ⟨h1, h2⟩ := hw.2 hx'
      rw [ite_eq_left h2, ite_eq_right (not_le.2 h1), ite_eq_left hx', sub_zero]
    · rw [ite_eq_right hx']
      by_cases h2 : τ j ≤ X.S x
      · have h1 : τ j ≤ X.Sgt x := by
          by_contra hc
          exact hx' (hw.1 ⟨not_le.1 hc, h2⟩)
        rw [ite_eq_left h2, ite_eq_left h1, sub_self, zero_mul]
      · have h1 : ¬ τ j ≤ X.Sgt x := fun hc => h2 (le_trans hc (X.Sgt_le_S x))
        rw [ite_eq_right h2, ite_eq_right h1, sub_self, zero_mul]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := hτ j (Finset.mem_range.1 hj)
  rw [Finset.sum_ite_eq' X.supp, ite_eq_left (X.quant_spec hj'.2).1]

lemma clamp_tele (τ : ℕ → ℝ) (J : ℕ) (h0 : τ 0 = 0) (hm : ∀ j < J, τ j ≤ τ (j+1)) (s : ℝ)
    (hs : 0 ≤ s) :
    ∑ j ∈ Finset.range J, (max (τ j) (min (τ (j+1)) s) - τ j) = min (τ J) s := by
  induction J with
  | zero => simp [h0, hs]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hm j (Nat.lt_succ_of_lt hj))]
    have := hm J (Nat.lt_succ_self J)
    rcases le_total s (τ J) with h | h
    · rw [min_eq_right h, min_eq_right (le_trans h this), max_eq_left h]; ring
    · rw [min_eq_left h, max_eq_right (le_min this h)]; ring

/-- Mean bound: `Σ_j (τ_{j+1} - τ_j) q(τ_{j+1}) ≤ E X` for `0 = τ_0 ≤ ... ≤ τ_J = 1`. -/
lemma mean_quant (X : Lottery) (J : ℕ) (τ : ℕ → ℝ) (h0 : τ 0 = 0) (h1 : τ J = 1)
    (hm : ∀ j < J, τ j ≤ τ (j+1)) (hle : ∀ j ≤ J, τ j ≤ 1) :
    ∑ j ∈ Finset.range J, (τ (j+1) - τ j) * X.quant (τ (j+1)) ≤ X.mean := by
  set c : ℕ → ℝ → ℝ := fun j s => max (τ j) (min (τ (j+1)) s) with hc
  have hmean : X.mean = ∑ j ∈ Finset.range J, ∑ x ∈ X.supp, (c j (X.S x) - c j (X.Sgt x)) * x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← Finset.sum_mul]
    congr 1
    have e1 := clamp_tele τ J h0 hm (X.S x) (X.S_nonneg x)
    have e2 := clamp_tele τ J h0 hm (X.Sgt x) (X.Sgt_nonneg x)
    rw [h1, min_eq_right (X.S_le_one x)] at e1
    rw [h1, min_eq_right (X.Sgt_le_one x)] at e2
    have e3 : ∑ j ∈ Finset.range J, (c j (X.S x) - c j (X.Sgt x))
        = ∑ j ∈ Finset.range J, (max (τ j) (min (τ (j+1)) (X.S x)) - τ j)
          - ∑ j ∈ Finset.range J, (max (τ j) (min (τ (j+1)) (X.Sgt x)) - τ j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by simp only [hc]; ring)
    rw [e3, e1, e2, X.S_sub_Sgt hx]
  rw [hmean]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hjJ := Finset.mem_range.1 hj
  have hmj := hm j hjJ
  have h1j : τ (j+1) ≤ 1 := hle _ (Nat.succ_le_of_lt hjJ)
  have hj0 : 0 ≤ τ j := by
    have : ∀ k ≤ J, 0 ≤ τ k := by
      intro k hk
      induction k with
      | zero => exact h0.ge
      | succ k ih => exact le_trans (ih (Nat.le_of_succ_le hk)) (hm k hk)
    exact this j hjJ.le
  have htot : ∑ x ∈ X.supp, (c j (X.S x) - c j (X.Sgt x)) = τ (j+1) - τ j := by
    rw [X.sum_rank (c j)]
    have a : c j 1 = τ (j+1) := by simp only [hc]; rw [min_eq_left h1j, max_eq_right hmj]
    have b : c j 0 = τ j := by
      simp only [hc]
      rw [min_eq_right (le_trans hj0 hmj), max_eq_left hj0]
    rw [a, b]
  rw [← htot, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x hx => ?_)
  have hnn : 0 ≤ c j (X.S x) - c j (X.Sgt x) :=
    sub_nonneg.2 (max_le_max le_rfl (min_le_min le_rfl (X.Sgt_le_S x)))
  rcases eq_or_lt_of_le hnn with h | h
  · rw [← h, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ hnn
    have hlt : X.Sgt x < τ (j+1) := by
      by_contra hcon
      push Not at hcon
      have a : c j (X.Sgt x) = τ (j+1) := by simp only [hc]; rw [min_eq_left hcon, max_eq_right hmj]
      have b : c j (X.S x) = τ (j+1) := by
        simp only [hc]; rw [min_eq_left (le_trans hcon (X.Sgt_le_S x)), max_eq_right hmj]
      rw [a, b, sub_self] at h
      exact lt_irrefl _ h
    by_contra hcon
    push Not at hcon
    have := X.S_le_Sgt_of_lt hcon
    linarith [(X.quant_spec h1j).2]

end LPB1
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
  simp only [tt]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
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

/-- The survival level at a supported value comes from the first vector entry at or above it. -/
lemma ofVec_level {n : ℕ} {x p : ℕ → ℝ} (hv : IsVec n x p) {v : ℝ}
    (hs : v ∈ (ofVec n x p hv).supp) :
    ∃ i < n, (ofVec n x p hv).S v = sig p n i := by
  let A := (range n).filter (fun j => v ≤ x j)
  obtain ⟨j,hj,hxj⟩ := ofVec_supp_mem hv hs
  have hn : A.Nonempty := ⟨j, mem_filter.mpr ⟨mem_range.mpr hj,hxj.ge⟩⟩
  let i := A.min' hn
  have hi := mem_filter.mp (min'_mem A hn)
  have he : A = Ico i n := by
    ext k
    constructor
    · intro hk
      exact mem_Ico.mpr ⟨min'_le A k hk, mem_range.mp (mem_filter.mp hk).1⟩
    · intro hk
      obtain ⟨hik,hkn⟩ := mem_Ico.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr hkn, hi.2.trans (hv.1 i k hik hkn)⟩
  exact ⟨i, mem_range.mp hi.1, by rw [ofVec_S]; exact congrArg (fun B => ∑ j ∈ B, p j) he⟩

/-- **Step reduction (Lemma rduP:wstep (a)-(c))**. -/
theorem step_reduction (u h : ℝ → ℝ) (X : Lottery) (J : ℕ) (hJ : 0 < J) (τ γ : ℕ → ℝ)
    (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1) (hm : ∀ i j, i < j → j < J → τ i < τ j)
    (hh : ∀ s, h s = ∑ j ∈ Finset.range J, if τ j ≤ s then γ j else 0) (hh1 : h 1 = 1) :
    ∃ Y : Lottery, (∀ v ∈ Y.supp, v ∈ X.supp) ∧ Y.supp.card ≤ J + 1 ∧
      (τ (J-1) = 1 → Y.supp.card ≤ J) ∧ Y.mean ≤ X.mean ∧ V u h Y = V u h X ∧
      ∀ v ∈ Y.supp, Y.S v = 1 ∨ ∃ j < J, Y.S v = τ j := by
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
    rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hi)]
    congr 1
  have refl' : ∀ (F : ℕ → ℝ), ∑ i ∈ Finset.range (J+1), F (J - i) = ∑ k ∈ Finset.range (J+1), F k := by
    intro F
    have := refl F
    rw [← this]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hi)]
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
  refine ⟨ofVec (J+1) x p hvec, fun v hv => ?_, ?_, fun h1 => ?_, ?_, ?_, ?_⟩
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
    -- partial sums
    have hpart : ∀ k, k ≤ J → h (t k) = ∑ j ∈ Finset.range k, γ j := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [hh, tz]
        simp only [Finset.range_zero, Finset.sum_empty]
        exact Finset.sum_eq_zero (fun j hj => by
          rw [ite_eq_right (not_le.2 (hτ j (Finset.mem_range.1 hj)).1)])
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
      rw [ite_eq_left (hτ j (Finset.mem_range.1 hj)).2])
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


  · intro v hv
    obtain ⟨i,hi,he⟩ := ofVec_level hvec hv
    let d := J+1-i
    have e : (ofVec (J+1) x p hvec).S v = t d := by
      rw [he, ← hsig d (by dsimp [d]; omega)]
      congr 1
      dsimp [d]
      omega
    by_cases hd : d = J+1
    · exact Or.inl (e.trans (by rw [hd]; exact tl))
    · have hlt : d-1 < J := by dsimp [d] at *; omega
      refine Or.inr ⟨d-1,hlt, e.trans ?_⟩
      have hh := ts (d-1) hlt
      rwa [show d-1+1=d by dsimp [d]; omega] at hh

theorem red_snap (u h : ℝ → ℝ) (X : Lottery) {a b : ℝ}
    (hu : MonotoneOn u (Set.Icc a b)) (hX : X.InI a b)
    (J : ℕ) (hJ : 0 < J) (τ γ : ℕ → ℝ) (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1)
    (hm : ∀ i j, i < j → j < J → τ i < τ j)
    (hh : ∀ s, h s = ∑ j ∈ range J, if τ j ≤ s then γ j else 0) (hh1 : h 1 = 1) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.supp.card ≤ X.supp.card ∧ gap u h X ≤ gap u h Y ∧
      ∀ v ∈ Y.supp, Y.S v = 1 ∨ ∃ j < J, Y.S v = τ j := by
  obtain ⟨Y, hsub, _, _, hmean, hval, hlevels⟩ := step_reduction u h X J hJ τ γ hτ hm hh hh1
  have hY : Y.InI a b := fun v hv => hX v (hsub v hv)
  refine ⟨Y,hY,card_le_card hsub,?_ ,hlevels⟩
  have hutil := hu (mean_mem_Icc Y hY) (mean_mem_Icc X hX) hmean
  unfold gap
  rw [← hval]
  linarith

lemma lot_of_levels {n : ℕ} (x p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hx : Monotone x) :
    ∃ Y : Lottery, (∀ v ∈ Y.supp, ∃ i, x i = v) ∧ (∀ i, x i ∈ Y.supp) ∧
      Y.mean = ∑ i, p i * x i ∧ (∀ u H : ℝ → ℝ, V u H Y = ∑ i, rw_ p H i * u (x i)) ∧
      (∀ v ∈ Y.supp, ∃ i < n, Y.S v = lv p i) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h1
    · exact h
  set x' : ℕ → ℝ := fun i => x ⟨min i (n-1), by omega⟩ with hx'
  set p' : ℕ → ℝ := fun i => if h : i < n then p ⟨i, h⟩ else 0 with hp'
  have ex : ∀ i : Fin n, x' i.val = x i := by
    intro i
    simp only [hx']
    congr 1
    apply Fin.ext
    show min i.val (n-1) = i.val
    omega
  have ep : ∀ i : Fin n, p' i.val = p i := by
    intro i
    simp only [hp', dite_eq_left i.isLt, Fin.eta]
  have esum : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range n, g i = ∑ i : Fin n, g i.val :=
    fun g => (Fin.sum_univ_eq_sum_range g n).symm
  have hvec : IsVec n x' p' := by
    refine ⟨fun i j hij _ => hx ?_, fun i hi => ?_, ?_⟩
    · show min i (n-1) ≤ min j (n-1)
      omega
    · simp only [hp', dite_eq_left hi]; exact (hp _).le
    · rw [esum, ← h1]; exact Finset.sum_congr rfl (fun i _ => ep i)
  have esig : ∀ k, sig p' n k = lv p k := by
    intro k
    unfold sig lv
    have e1 : Finset.Ico k n = (Finset.range n).filter (fun j => k ≤ j) := by
      ext j; simp [and_comm]
    rw [e1, Finset.sum_filter, esum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ep]
  refine ⟨ofVec n x' p' hvec, fun v hv => ?_, fun i => ?_, ?_, (fun u H => ?_), ?_⟩
  · obtain ⟨i, hi, rfl⟩ := ofVec_supp_mem hvec hv
    exact ⟨⟨i, hi⟩, (ex ⟨i, hi⟩).symm⟩
  · refine Finset.mem_image.2 ⟨i.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 i.isLt, ?_⟩, ex i⟩
    rw [ep]; exact hp i
  · rw [ofVec_mean, esum]
    exact Finset.sum_congr rfl (fun i _ => by rw [ep, ex])
  · rw [ofVec_V, esum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [esig, esig, ex]
    rfl
  · intro v hv
    obtain ⟨i,hi,he⟩ := ofVec_level hvec hv
    exact ⟨i,hi,he.trans (esig i)⟩

lemma enum_level (X : Lottery) {n : ℕ} (e : Fin n → ℝ) (he : StrictMono e)
    (himg : univ.image e = X.supp) (i : Fin n) :
    X.S (e i) = lv (fun j => X.p (e j)) i.val := by
  unfold Lottery.S lv
  rw [← himg, filter_image, sum_image (fun _ _ _ _ hij => he.injective hij)]
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [mem_filter, mem_univ, true_and, he.le_iff_le, Fin.le_def]

/-- At most one distinct outcome is outside the knots, and if present its mean is a knot. -/
def KnotForm (K : Finset ℝ) (X : Lottery) : Prop :=
  (∀ v ∈ X.supp, v ∈ K) ∨ ∃ w ∈ X.supp, w ∉ K ∧
    (∀ v ∈ X.supp, v ∉ K → v = w) ∧ X.mean ∈ K

/-- The non-bottom survival levels are jump levels. At the bottom the level is one. -/
def JumpForm (J : ℕ) (τ : ℕ → ℝ) (X : Lottery) : Prop :=
  ∀ v ∈ X.supp, X.S v = 1 ∨ ∃ j < J, X.S v = τ j

theorem red_domination (u h : ℝ → ℝ) {n : ℕ} {c σ : ℕ → ℝ} (P : PLdata u n c σ)
    (hw : IsWeighting h) (hu : MonotoneOn u (Set.Icc (c 0) (c n)))
    (J : ℕ) (hJ : 0 < J) (τ γ : ℕ → ℝ) (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1)
    (hm : ∀ i j, i < j → j < J → τ i < τ j)
    (hh : ∀ s, h s = ∑ j ∈ range J, if τ j ≤ s then γ j else 0)
    (X : Lottery) (hX : X.InI (c 0) (c n)) :
    ∃ Z : Lottery, Z.InI (c 0) (c n) ∧ Z.supp.card ≤ X.supp.card ∧
      JumpForm J τ Z ∧ KnotForm P.knots Z ∧ gap u h X ≤ gap u h Z := by
  obtain ⟨Y,hY,hcard,hgap,hlev⟩ := red_snap u h X hu hX J hJ τ γ hτ hm hh hw.2.2.1
  obtain ⟨N,e,he,himg⟩ := exists_enum Y
  let p : Fin N → ℝ := fun i => Y.p (e i)
  have heY (i : Fin N) : e i ∈ Y.supp := by rw [← himg]; exact mem_image_of_mem e (mem_univ i)
  have hp (i : Fin N) : 0 < p i := Y.pos _ (heY i)
  have hone : ∑ i,p i = 1 := by
    rw [← Y.total, ← himg, sum_image (fun _ _ _ _ hij => he.injective hij)]
  obtain ⟨x,hx,hmax,hknots⟩ := red_vertex u n c σ P p (rw_ p h) hp hone
    (rw_nonneg (fun i => (hp i).le) hone hw)
  obtain ⟨Z,hfrom,hto,hmean,hval,hZlev⟩ := lot_of_levels x p hp hone hx.1
  obtain ⟨eyV,eyM,eyC⟩ := V_eq_credit u h Y e he himg
  have heV : V u h Y = ∑ i, rw_ p h i * u (e i) := eyV
  have hcardZ : Z.supp.card ≤ N := by
    have hs : Z.supp ⊆ univ.image x := fun v hv => by
      obtain ⟨i,rfl⟩ := hfrom v hv
      exact mem_image_of_mem _ (mem_univ i)
    exact (card_le_card hs).trans (card_image_le.trans (by simp))
  refine ⟨Z, ?_, hcardZ.trans (eyC ▸ hcard), ?_, ?_, hgap.trans ?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := hfrom v hv
    exact hx.2 i
  · intro v hv
    obtain ⟨i,hi,eith⟩ := hZlev v hv
    rw [eith, ← enum_level Y e he himg ⟨i,hi⟩]
    exact hlev _ (heY ⟨i,hi⟩)
  · rcases hknots with hk | ⟨i,hi,heq,hm⟩
    · exact Or.inl (fun v hv => by obtain ⟨j,rfl⟩ := hfrom v hv; exact hk j)
    · refine Or.inr ⟨x i, hto i, hi, ?_, hmean ▸ hm⟩
      intro v hv hnk
      obtain ⟨j,rfl⟩ := hfrom v hv
      exact heq j hnk
  · unfold gap
    rw [heV, eyM, hval, hmean]
    exact hmax e ⟨he.monotone, fun i => hY _ (heY i)⟩

/-- Survival levels, including the two endpoints used to recover the masses. -/
noncomputable def survivalGrid (J : ℕ) (τ : ℕ → ℝ) : Finset ℝ :=
  insert 0 (insert 1 ((range J).image τ))

noncomputable def massGrid (J : ℕ) (τ : ℕ → ℝ) : Finset ℝ :=
  (survivalGrid J τ ×ˢ survivalGrid J τ).image (fun z => z.1-z.2)

lemma massGrid_zero (J : ℕ) (τ : ℕ → ℝ) : 0 ∈ massGrid J τ := by
  exact mem_image.mpr ⟨(0,0), by simp [survivalGrid], sub_self _⟩

lemma massGrid_mem {J : ℕ} {τ : ℕ → ℝ} {X : Lottery} (hX : JumpForm J τ X)
    {v : ℝ} (hv : v ∈ X.supp) : X.p v ∈ massGrid J τ := by
  have level_mem {w : ℝ} (hw : w ∈ X.supp) : X.S w ∈ survivalGrid J τ := by
    rcases hX w hw with h | ⟨j,hj,h⟩
    · simp [survivalGrid, h]
    · simp [survivalGrid, h, mem_image_of_mem τ (mem_range.mpr hj)]
  have hs : X.Sgt v ∈ survivalGrid J τ := by
    by_cases h : v < X.top
    · obtain ⟨w, hw, _, hnext, he | hmem⟩ := X.exists_right_nbr v X.top h
      · rw [X.Sgt_eq_S_of_gap hw hnext, he]
        exact level_mem X.top_mem
      · rw [X.Sgt_eq_S_of_gap hw hnext]
        exact level_mem hmem
    · rw [X.Sgt_eq_zero_of_ge (fun w hw => (X.le_top hw).trans (le_of_not_gt h))]
      simp [survivalGrid]
  exact mem_image.mpr ⟨(X.S v,X.Sgt v), mem_product.mpr ⟨level_mem hv,hs⟩, X.S_sub_Sgt hv⟩

/-- All possible values in the reduction, including all candidate free outcomes. -/
noncomputable def valueGrid (K M : Finset ℝ) : Finset ℝ :=
  K ∪ univ.image (fun z : (K → M) × K × M =>
    ((z.2.1 : ℝ) - ∑ j : K, (z.1 j : ℝ) * (j : ℝ)) / (z.2.2 : ℝ))

lemma valueGrid_mem {K : Finset ℝ} {J : ℕ} {τ : ℕ → ℝ} {X : Lottery}
    (hJ : JumpForm J τ X) (hK : KnotForm K X) {v : ℝ} (hv : v ∈ X.supp) :
    v ∈ valueGrid K (massGrid J τ) := by
  by_cases hk : v ∈ K
  · exact mem_union_left _ hk
  · obtain ⟨w,hw,_,he,hmean⟩ := hK.resolve_left (fun h => hk (h v hv))
    have ev := he v hv hk
    subst w
    let m : K → massGrid J τ := fun j =>
      if hj : (j : ℝ) ∈ X.supp then ⟨X.p j, massGrid_mem hJ hj⟩ else ⟨0,massGrid_zero J τ⟩
    have hsplit : X.mean = X.p v * v + ∑ j : K, (m j : ℝ) * (j : ℝ) := by
      unfold Lottery.mean
      rw [← insert_erase hv, sum_insert (notMem_erase v X.supp)]
      congr 1
      have hsum : ∑ j ∈ X.supp.erase v, X.p j * j =
          ∑ j ∈ K, if j ∈ X.supp then X.p j * j else 0 := by
        rw [← sum_filter]
        congr 1
        ext j
        simp only [mem_erase, mem_filter]
        constructor
        · intro hj
          refine ⟨?_,hj.2⟩
          by_contra hn
          exact hj.1 (he j hj.2 hn)
        · exact fun hj => ⟨fun h => hk (h ▸ hj.1),hj.2⟩
      rw [hsum, ← sum_coe_sort K (fun j => if j ∈ X.supp then X.p j * j else 0)]
      exact sum_congr rfl fun j _ => by
        by_cases hj : (j : ℝ) ∈ X.supp <;> simp [m,hj]
    apply mem_union_right
    refine mem_image.mpr ⟨(m,⟨X.mean,hmean⟩,⟨X.p v,massGrid_mem hJ hv⟩),mem_univ _,?_⟩
    change (X.mean - ∑ j : K, (m j : ℝ)*(j : ℝ))/X.p v = v
    rw [hsplit, add_sub_cancel_right, mul_div_cancel_left₀ _ (X.pos _ hv).ne']

/-- The probability off the support is irrelevant. Set it to zero to represent a unique law. -/
noncomputable def canonical (X : Lottery) : Lottery where
  supp := X.supp
  p v := if v ∈ X.supp then X.p v else 0
  pos := fun v hv => by simpa [hv] using X.pos v hv
  total := by simpa only [sum_congr rfl (fun x hx => ite_eq_left hx)] using X.total

/-- Finite candidate set from the document, represented by laws canonical off their supports. -/
def redCandidates (k J : ℕ) (a b : ℝ) (τ : ℕ → ℝ) (K : Finset ℝ) : Set Lottery :=
  {X | X.InI a b ∧ X.supp.card ≤ k ∧ JumpForm J τ X ∧ KnotForm K X ∧
    ∀ v ∉ X.supp, X.p v = 0}

theorem red_finite (k J : ℕ) (a b : ℝ) (τ : ℕ → ℝ) (K : Finset ℝ) :
    (redCandidates k J a b τ K).Finite := by
  classical
  let M := massGrid J τ
  let G := valueGrid K M
  let f (X : redCandidates k J a b τ K) : ↑G.powerset × (G → M) :=
    ⟨⟨X.val.supp, mem_powerset.mpr (fun v hv => valueGrid_mem X.property.2.2.1 X.property.2.2.2.1 hv)⟩,
      fun v => ⟨X.val.p v, by
        by_cases hv : (v : ℝ) ∈ X.val.supp
        · exact massGrid_mem X.property.2.2.1 hv
        · rw [X.property.2.2.2.2 v hv]; exact massGrid_zero J τ⟩⟩
  have hinj : Function.Injective f := by
    intro X Y eqf
    have hs : X.val.supp = Y.val.supp := congrArg (fun z => z.1.val) eqf
    have hp : X.val.p = Y.val.p := by
      funext v
      by_cases hv : v ∈ G
      · exact congrArg (fun z => (z.2 ⟨v,hv⟩).val) eqf
      · have hx : v ∉ X.val.supp := fun h =>
          hv (valueGrid_mem X.property.2.2.1 X.property.2.2.2.1 h)
        rw [X.property.2.2.2.2 v hx, Y.property.2.2.2.2 v (hs ▸ hx)]
    apply Subtype.ext
    generalize X.val = A at hs hp ⊢
    generalize Y.val = B at hs hp ⊢
    cases A
    cases B
    congr
  let : Finite (redCandidates k J a b τ K) := Finite.of_injective f hinj
  exact Set.toFinite _

lemma canonical_S (X : Lottery) (v : ℝ) : (canonical X).S v = X.S v := by
  apply sum_congr rfl
  intro w hw
  exact ite_eq_left (mem_filter.mp hw).1

lemma canonical_Sgt (X : Lottery) (v : ℝ) : (canonical X).Sgt v = X.Sgt v := by
  apply sum_congr rfl
  intro w hw
  exact ite_eq_left (mem_filter.mp hw).1

lemma canonical_mean (X : Lottery) : (canonical X).mean = X.mean := by
  apply sum_congr rfl
  intro w hw
  simp [canonical,show w ∈ X.supp from hw]

lemma canonical_gap (u h : ℝ → ℝ) (X : Lottery) : gap u h (canonical X) = gap u h X := by
  simp only [gap, canonical_mean, V, canonical_S, canonical_Sgt]
  rfl

theorem red_max (u h : ℝ → ℝ) {n : ℕ} {c σ : ℕ → ℝ} (P : PLdata u n c σ)
    (hw : IsWeighting h) (hu : MonotoneOn u (Set.Icc (c 0) (c n)))
    (J : ℕ) (hJ : 0 < J) (τ γ : ℕ → ℝ) (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1)
    (hm : ∀ i j, i < j → j < J → τ i < τ j)
    (hh : ∀ s, h s = ∑ j ∈ range J, if τ j ≤ s then γ j else 0)
    (k : ℕ) (hk : 0 < k) :
    ∃ Z ∈ redCandidates k J (c 0) (c n) τ P.knots,
      ∀ X : Lottery, X.InI (c 0) (c n) → X.supp.card ≤ k → gap u h X ≤ gap u h Z := by
  classical
  let E := redCandidates k J (c 0) (c n) τ P.knots
  have dominate (X : Lottery) (hX : X.InI (c 0) (c n)) (hc : X.supp.card ≤ k) :
      ∃ Y ∈ E, gap u h X ≤ gap u h Y := by
    obtain ⟨Y,hY,hycard,hjump,hknot,hgap⟩ :=
      red_domination u h P hw hu J hJ τ γ hτ hm hh X hX
    refine ⟨canonical Y, ⟨hY,hycard.trans hc,?_ ,?_ ,?_⟩, ?_⟩
    · intro v hv
      rw [canonical_S]
      exact hjump v hv
    · unfold KnotForm at *
      simpa only [canonical_mean, show (canonical Y).supp = Y.supp from rfl] using hknot
    · intro v hv
      exact ite_eq_right hv
    · rwa [canonical_gap]
  let X0 : Lottery := ⟨{c 0}, fun _ => 1, by simp, by simp⟩
  have X0_in : X0.InI (c 0) (c n) := by
    intro x hx
    have e : x = c 0 := mem_singleton.mp hx
    subst x
    exact ⟨le_rfl, P.mono_c 0 n (Nat.zero_le _) le_rfl⟩
  have X0_card : X0.supp.card ≤ k := by simpa [X0] using (Nat.succ_le_of_lt hk)
  obtain ⟨Y,hY,_⟩ := dominate X0 X0_in X0_card
  have fin : E.Finite := red_finite k J _ _ τ P.knots
  have ne : fin.toFinset.Nonempty := ⟨Y, fin.mem_toFinset.mpr hY⟩
  obtain ⟨Z,hZ,hmax⟩ := exists_max_image fin.toFinset (gap u h) ne
  refine ⟨Z,fin.mem_toFinset.mp hZ,fun X hX hc => ?_⟩
  obtain ⟨Q,hQ,hXQ⟩ := dominate X hX hc
  exact hXQ.trans (hmax Q (fin.mem_toFinset.mpr hQ))

end LPB1

#print axioms LPB1.red_snap

#print axioms LPB1.red_domination

#print axioms LPB1.red_finite

#print axioms LPB1.red_max
