import Mathlib
import Base

open Finset
namespace LPB1

/-! ## `φ_u`, WRA on a general interval, two-point lotteries -/

/-- WRA on a set `I` of outcomes: every finite lottery with values in `I` has gap `≤ 0`. -/
def WRAon (I : Set ℝ) (u h : ℝ → ℝ) : Prop :=
  ∀ X : Lottery, (∀ x ∈ X.supp, x ∈ I) → gap u h X ≤ 0

/-- `k`-WRA on a set `I`. -/
def kWRAon (k : ℕ) (I : Set ℝ) (u h : ℝ → ℝ) : Prop :=
  ∀ X : Lottery, (∀ x ∈ X.supp, x ∈ I) → X.supp.card ≤ k → gap u h X ≤ 0

lemma WRAon_Icc (a b : ℝ) (u h : ℝ → ℝ) : WRAon (Set.Icc a b) u h ↔ WRA a b u h := Iff.rfl

lemma kWRAon_Icc (k : ℕ) (a b : ℝ) (u h : ℝ → ℝ) :
    kWRAon k (Set.Icc a b) u h ↔ kWRA k a b u h := Iff.rfl

/-- `R(y,x,p) = (u(y+p(x-y)) - u y) / (u x - u y)`. -/
noncomputable def Rr (u : ℝ → ℝ) (y x p : ℝ) : ℝ := (u (y + p * (x - y)) - u y) / (u x - u y)

/-- The set whose infimum is `φ_u(p)`. -/
def Rset (I : Set ℝ) (u : ℝ → ℝ) (p : ℝ) : Set ℝ :=
  {r | ∃ y ∈ I, ∃ x ∈ I, y < x ∧ r = Rr u y x p}

/-- `φ_u`: `0` at `0`, `1` at `1`, the infimum of `R(·,·,p)` inside.  (Outside `[0,1]` it is
continued by `0` and `1`.) -/
noncomputable def phi (I : Set ℝ) (u : ℝ → ℝ) (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else if 1 ≤ p then 1 else sInf (Rset I u p)

/-- `I` is an interval with non-empty interior. -/
def IsInterval (I : Set ℝ) : Prop := I.OrdConnected ∧ ∃ y ∈ I, ∃ x ∈ I, y < x

lemma IsInterval.Icc {a b : ℝ} (h : a < b) : IsInterval (Set.Icc a b) :=
  ⟨Set.ordConnected_Icc, a, ⟨le_rfl, h.le⟩, b, ⟨h.le, le_rfl⟩, h⟩

lemma mid_mem {I : Set ℝ} (hI : I.OrdConnected) {y x p : ℝ} (hy : y ∈ I) (hx : x ∈ I) (hyx : y ≤ x)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : y + p * (x - y) ∈ I :=
  hI.out hy hx ⟨by nlinarith, by nlinarith⟩

lemma Rr_nonneg {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ Rr u y x p := by
  have hm := mid_mem hI hy hx hyx.le hp0 hp1
  refine div_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 (hu hy hx hyx).le)
  exact hu.monotoneOn hy hm (by nlinarith)

lemma Rr_le_one {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Rr u y x p ≤ 1 := by
  have hm := mid_mem hI hy hx hyx.le hp0 hp1
  unfold Rr
  rw [div_le_one (sub_pos.2 (hu hy hx hyx))]
  have := hu.monotoneOn hm hx (by nlinarith)
  linarith

lemma Rr_mono {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p q : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    Rr u y x p ≤ Rr u y x q := by
  have hm := mid_mem hI hy hx hyx.le hp0 (le_trans hpq hq1)
  have hm' := mid_mem hI hy hx hyx.le (le_trans hp0 hpq) hq1
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.2 (hu hy hx hyx).le)
  have := hu.monotoneOn hm hm' (by nlinarith)
  linarith

lemma Rset_nonempty {I : Set ℝ} (hI : IsInterval I) (u : ℝ → ℝ) (p : ℝ) : (Rset I u p).Nonempty := by
  obtain ⟨y, hy, x, hx, h⟩ := hI.2
  exact ⟨_, y, hy, x, hx, h, rfl⟩

lemma Rset_bdd {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : BddBelow (Rset I u p) := by
  refine ⟨0, ?_⟩
  rintro r ⟨y, hy, x, hx, h, rfl⟩
  exact Rr_nonneg hI hu hy hx h hp0 hp1

lemma phi_inner {I : Set ℝ} {u : ℝ → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    phi I u p = sInf (Rset I u p) := by
  unfold phi
  rw [if_neg (not_le.2 hp0), if_neg (not_le.2 hp1)]

@[simp] lemma phi_zero (I : Set ℝ) (u : ℝ → ℝ) : phi I u 0 = 0 := by simp [phi]

@[simp] lemma phi_one (I : Set ℝ) (u : ℝ → ℝ) : phi I u 1 = 1 := by simp [phi]

lemma phi_le_Rr {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1) :
    phi I u p ≤ Rr u y x p := by
  rw [phi_inner hp0 hp1]
  exact csInf_le (Rset_bdd hI hu hp0.le hp1.le) ⟨y, hy, x, hx, hyx, rfl⟩

lemma le_phi {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h : ∀ y ∈ I, ∀ x ∈ I, y < x → c ≤ Rr u y x p) : c ≤ phi I u p := by
  rw [phi_inner hp0 hp1]
  refine le_csInf (Rset_nonempty hI u p) ?_
  rintro r ⟨y, hy, x, hx, hyx, rfl⟩
  exact h y hy x hx hyx

lemma phi_nonneg {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ phi I u p := by
  rcases eq_or_lt_of_le hp0 with h | h
  · simp [← h]
  rcases eq_or_lt_of_le hp1 with h' | h'
  · simp [h']
  exact le_phi hI h h' (fun y hy x hx hyx => Rr_nonneg hI.1 hu hy hx hyx hp0 hp1)

lemma phi_le_one {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : phi I u p ≤ 1 := by
  rcases eq_or_lt_of_le hp0 with h | h
  · simp [← h]
  rcases eq_or_lt_of_le hp1 with h' | h'
  · simp [h']
  obtain ⟨y, hy, x, hx, hyx⟩ := hI.2
  exact le_trans (phi_le_Rr hI.1 hu hy hx hyx h h') (Rr_le_one hI.1 hu hy hx hyx hp0 hp1)

/-- (F2) `φ_u` is a weighting. -/
lemma phi_isWeighting {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) :
    IsWeighting (phi I u) := by
  refine ⟨?_, phi_zero I u, phi_one I u,
    fun p hp => ⟨phi_nonneg hI hu hp.1 hp.2, phi_le_one hI hu hp.1 hp.2⟩⟩
  intro p hp q hq hpq
  rcases eq_or_lt_of_le hp.1 with h | h
  · rw [← h, phi_zero]; exact phi_nonneg hI hu hq.1 hq.2
  rcases eq_or_lt_of_le hq.2 with h' | h'
  · rw [h', phi_one]; exact phi_le_one hI hu hp.1 hp.2
  have hp1 : p < 1 := lt_of_le_of_lt hpq h'
  have hq0 : 0 < q := lt_of_lt_of_le h hpq
  refine le_phi hI hq0 h' (fun y hy x hx hyx => ?_)
  exact le_trans (phi_le_Rr hI.1 hu hy hx hyx h hp1) (Rr_mono hI.1 hu hy hx hyx hp.1 hpq hq.2)

/-! ### Two-point lotteries -/

/-- The lottery with values `y < x` and `P(x) = p ∈ (0,1)`. -/
noncomputable def two (y x p : ℝ) (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1) : Lottery where
  supp := {y, x}
  p := fun t => if t = x then p else 1 - p
  pos := by
    intro t _
    split_ifs
    · exact hp0
    · linarith
  total := by
    rw [Finset.sum_pair hyx.ne, if_neg hyx.ne, if_pos rfl]; ring

lemma two_mean (y x p : ℝ) (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1) :
    (two y x p hyx hp0 hp1).mean = y + p * (x - y) := by
  unfold Lottery.mean two
  simp only []
  rw [Finset.sum_pair hyx.ne, if_neg hyx.ne, if_pos rfl]; ring

lemma two_V (y x p : ℝ) (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1) (u h : ℝ → ℝ)
    (h0 : h 0 = 0) (h1 : h 1 = 1) : V u h (two y x p hyx hp0 hp1) = u y + h p * (u x - u y) := by
  set X := two y x p hyx hp0 hp1 with hX
  have e1 : X.S y = 1 := by
    refine X.S_eq_one_of_le (fun t ht => ?_)
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact le_rfl
    · rw [Finset.mem_singleton.1 ht]; exact hyx.le
  have e2 : X.Sgt x = 0 := by
    refine X.Sgt_eq_zero_of_ge (fun t ht => ?_)
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hyx.le
    · rw [Finset.mem_singleton.1 ht]
  have hxm : x ∈ X.supp := Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
  have e3 : X.S x = p := by
    have h' := X.S_sub_Sgt hxm
    rw [e2, sub_zero] at h'
    rw [h']
    show (if x = x then p else 1 - p) = p
    rw [if_pos rfl]
  have e4 : X.Sgt y = p := by
    rw [X.Sgt_eq_S_of_gap hyx, e3]
    intro w hw hyw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact absurd hyw (lt_irrefl _)
    · rw [Finset.mem_singleton.1 hw]
  unfold V
  have hs : X.supp = {y, x} := rfl
  rw [hs, Finset.sum_pair hyx.ne, e1, e2, e3, e4, h0, h1]
  ring

/-- Every lottery with at most two values is a point or a two-point lottery (as far as `V`, `E`
are concerned). -/
lemma card_le_two (X : Lottery) (hX : X.supp.card ≤ 2) (u h : ℝ → ℝ) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    gap u h X = 0 ∨ ∃ y ∈ X.supp, ∃ x ∈ X.supp, ∃ p, ∃ (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1),
      gap u h X = gap u h (two y x p hyx hp0 hp1) := by
  have hne := X.supp_nonempty
  have hc : X.supp.card = 1 ∨ X.supp.card = 2 := by
    have := Finset.card_pos.2 hne; omega
  rcases hc with hc | hc
  · left
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
    have hpa : X.p a = 1 := by
      have := X.total; rwa [ha, Finset.sum_singleton] at this
    have e1 : X.S a = 1 := X.S_eq_one_of_le (fun t ht => by
      rw [ha, Finset.mem_singleton] at ht; rw [ht])
    have e2 : X.Sgt a = 0 := X.Sgt_eq_zero_of_ge (fun t ht => by
      rw [ha, Finset.mem_singleton] at ht; rw [ht])
    unfold gap V Lottery.mean
    rw [ha, Finset.sum_singleton, Finset.sum_singleton, e1, e2, h0, h1, hpa]
    simp
  · right
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 hc
    obtain ⟨y, x, hyx, hs⟩ : ∃ y x, y < x ∧ X.supp = {y, x} := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, hs⟩
      · exact ⟨b, a, h, by rw [hs, Finset.pair_comm]⟩
    have hym : y ∈ X.supp := by rw [hs]; exact Finset.mem_insert_self _ _
    have hxm : x ∈ X.supp := by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    have htot : X.p y + X.p x = 1 := by
      have := X.total; rwa [hs, Finset.sum_pair hyx.ne] at this
    have hpx : 0 < X.p x := X.pos x hxm
    have hpx1 : X.p x < 1 := by linarith [X.pos y hym]
    refine ⟨y, hym, x, hxm, X.p x, hyx, hpx, hpx1, ?_⟩
    have em : X.mean = (two y x (X.p x) hyx hpx hpx1).mean := by
      rw [two_mean]
      unfold Lottery.mean
      rw [hs, Finset.sum_pair hyx.ne]
      have : X.p y = 1 - X.p x := by linarith
      rw [this]; ring
    have eV : V u h X = V u h (two y x (X.p x) hyx hpx hpx1) := by
      unfold V
      have hs' : (two y x (X.p x) hyx hpx hpx1).supp = X.supp := hs.symm
      rw [hs']
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hp : ∀ s ∈ X.supp, (two y x (X.p x) hyx hpx hpx1).p s = X.p s := by
        intro s hsm
        show (if s = x then X.p x else 1 - X.p x) = X.p s
        rw [hs] at hsm
        rcases Finset.mem_insert.1 hsm with rfl | hsm
        · rw [if_neg hyx.ne]; linarith
        · rw [Finset.mem_singleton.1 hsm, if_pos rfl]
      have eS : ∀ s, (two y x (X.p x) hyx hpx hpx1).S s = X.S s := by
        intro s
        unfold Lottery.S
        rw [hs']
        exact Finset.sum_congr rfl (fun r hr => hp r (Finset.mem_filter.1 hr).1)
      have eG : ∀ s, (two y x (X.p x) hyx hpx hpx1).Sgt s = X.Sgt s := by
        intro s
        unfold Lottery.Sgt
        rw [hs']
        exact Finset.sum_congr rfl (fun r hr => hp r (Finset.mem_filter.1 hr).1)
      rw [eS, eG]
    unfold gap
    rw [em, eV]

/-- (F4), product form: `2`-WRA iff `h p · (u x - u y) ≤ u(y+p(x-y)) - u y` on all pairs. -/
lemma two_WRA_iff_pairs {I : Set ℝ} (u h : ℝ → ℝ) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    kWRAon 2 I u h ↔ ∀ y ∈ I, ∀ x ∈ I, y < x → ∀ p, 0 < p → p < 1 →
      u y + h p * (u x - u y) ≤ u (y + p * (x - y)) := by
  constructor
  · intro H y hy x hx hyx p hp0 hp1
    have := H (two y x p hyx hp0 hp1) (fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hy
      · rw [Finset.mem_singleton.1 ht]; exact hx) (by
        show ({y, x} : Finset ℝ).card ≤ 2
        exact Finset.card_le_two)
    unfold gap at this
    rw [two_V y x p hyx hp0 hp1 u h h0 h1, two_mean] at this
    linarith
  · intro H X hX hc
    rcases card_le_two X hc u h h0 h1 with e | ⟨y, hy, x, hx, p, hyx, hp0, hp1, e⟩
    · rw [e]
    · rw [e]
      unfold gap
      rw [two_V y x p hyx hp0 hp1 u h h0 h1, two_mean]
      have := H y (hX y hy) x (hX x hx) hyx p hp0 hp1
      linarith

/-- (F4): `2`-WRA holds iff `h ≤ φ_u` on `[0,1]`. -/
lemma two_WRA_iff {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {h : ℝ → ℝ}
    (hw : IsWeighting h) : kWRAon 2 I u h ↔ ∀ p ∈ Set.Icc (0:ℝ) 1, h p ≤ phi I u p := by
  rw [two_WRA_iff_pairs u h hw.2.1 hw.2.2.1]
  constructor
  · intro H p hp
    rcases eq_or_lt_of_le hp.1 with e | hp0
    · rw [← e, phi_zero, hw.2.1]
    rcases eq_or_lt_of_le hp.2 with e | hp1
    · rw [e, phi_one, hw.2.2.1]
    refine le_phi hI hp0 hp1 (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (hu hy hx hyx))]
    have := H y hy x hx hyx p hp0 hp1
    linarith
  · intro H y hy x hx hyx p hp0 hp1
    have h2 := le_trans (H p ⟨hp0.le, hp1.le⟩) (phi_le_Rr hI.1 hu hy hx hyx hp0 hp1)
    unfold Rr at h2
    rw [le_div_iff₀ (sub_pos.2 (hu hy hx hyx))] at h2
    linarith

lemma WRAon.kWRAon {I : Set ℝ} {u h : ℝ → ℝ} (H : WRAon I u h) (k : ℕ) : kWRAon k I u h :=
  fun X hX _ => H X hX

/-- The strong form holds for `u`: `W_u = {h weighting : h ≤ φ_u}`. -/
def StrongForm (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ h, IsWeighting h → (WRAon I u h ↔ ∀ p ∈ Set.Icc (0:ℝ) 1, h p ≤ phi I u p)

lemma V_mono_on {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : MonotoneOn u I) {h₁ h₂ : ℝ → ℝ}
    (hw1 : IsWeighting h₁) (hw2 : IsWeighting h₂) (hle : ∀ s ∈ Set.Icc (0:ℝ) 1, h₁ s ≤ h₂ s)
    (X : Lottery) (hX : ∀ x ∈ X.supp, x ∈ I) : V u h₁ X ≤ V u h₂ X := by
  refine V_mono_h X.bot X.top u h₁ h₂ X (fun x hx => ⟨X.bot_le hx, X.le_top hx⟩)
    (hu.mono ?_) hw1.2.1 hw1.2.2.1 hw2.2.1 hw2.2.2.1 hle
  exact hI.out (hX _ X.bot_mem) (hX _ X.top_mem)

/-- The strong form holds iff `(u, φ_u)` is WRA. -/
lemma strongForm_iff {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) :
    StrongForm I u ↔ WRAon I u (phi I u) := by
  have hf := phi_isWeighting hI hu
  constructor
  · intro H
    exact (H _ hf).2 (fun p _ => le_rfl)
  · intro H h hw
    constructor
    · intro G
      exact (two_WRA_iff hI hu hw).1 (G.kWRAon 2)
    · intro hle X hX
      have := V_mono_on hI.1 hu.monotoneOn hw hf hle X hX
      have h' := H X hX
      unfold gap at h' ⊢
      linarith

end LPB1
