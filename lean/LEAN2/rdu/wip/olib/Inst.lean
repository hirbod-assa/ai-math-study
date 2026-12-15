import Mathlib
import CertMain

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
  rw [dif_pos h]
  exact Finset.mem_filter.1 (Finset.max'_mem _ h)

lemma le_quant {t x : ℝ} (ht : t ≤ 1) (hx : x ∈ X.supp) (h : t ≤ X.S x) : x ≤ X.quant t := by
  have hne := X.quant_nonempty ht
  unfold quant
  rw [dif_pos hne]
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
      rw [if_pos h2, if_neg (not_le.2 h1), if_pos hx', sub_zero]
    · rw [if_neg hx']
      by_cases h2 : τ j ≤ X.S x
      · have h1 : τ j ≤ X.Sgt x := by
          by_contra hc
          exact hx' (hw.1 ⟨not_le.1 hc, h2⟩)
        rw [if_pos h2, if_pos h1, sub_self, zero_mul]
      · have h1 : ¬ τ j ≤ X.Sgt x := fun hc => h2 (le_trans hc (X.Sgt_le_S x))
        rw [if_neg h2, if_neg h1, sub_self, zero_mul]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := hτ j (Finset.mem_range.1 hj)
  rw [Finset.sum_ite_eq' X.supp, if_pos (X.quant_spec hj'.2).1]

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
namespace Cert

/-! ## Instances: piecewise-linear utility, step weighting, `k`-WRA from `k` certificates -/

/-- The piecewise-linear interpolation of the knots `(C/Dc, U/Du)`. -/
noncomputable def plOf (Dc Du : ℕ) : List Pt → ℝ → ℝ
  | a :: b :: t, x =>
      if t = [] ∨ x ≤ rc Dc b then rv Du a + slope Dc Du a b * (x - rc Dc a)
      else plOf Dc Du (b :: t) x
  | [a], _ => rv Du a
  | [], _ => 0

/-- Both coordinates strictly increase. -/
def incr : List Pt → Bool
  | a :: b :: t => decide (a.1 < b.1 ∧ a.2 < b.2) && incr (b :: t)
  | _ => true

variable {Dc Du : ℕ}

lemma PLon_congr (hDc : 0 < Dc) (u v : ℝ → ℝ) : ∀ (t : List Pt) (a : Pt),
    (∀ x, rc Dc a ≤ x → u x = v x) → PLon u Dc Du (a :: t) → PLon v Dc Du (a :: t) := by
  intro t
  induction t with
  | nil =>
    intro a h hp
    show v (rc Dc a) = rv Du a
    rw [← h _ le_rfl]; exact hp
  | cons b t ih =>
    intro a h hp
    refine ⟨hp.1, hp.2.1, fun x hx => ?_, ih b (fun x hx => h x ?_) hp.2.2.2⟩
    · rw [← h x hx.1]; exact hp.2.2.1 x hx
    · exact le_trans (rc_le hp.1.le) hx

lemma slope_end (hDc : 0 < Dc) {a b : Pt} (h : a.1 < b.1) :
    rv Du a + slope Dc Du a b * (rc Dc b - rc Dc a) = rv Du b := by
  have : rc Dc b - rc Dc a ≠ 0 := (sub_pos.2 (rc_lt hDc h)).ne'
  unfold slope
  field_simp
  ring

lemma PLon_plOf (hDc : 0 < Dc) : ∀ (t : List Pt) (a : Pt), incr (a :: t) = true →
    PLon (plOf Dc Du (a :: t)) Dc Du (a :: t) := by
  intro t
  induction t with
  | nil => intro a _; rfl
  | cons b t ih =>
    intro a h
    rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, h2.le, fun x hx => ?_, ?_⟩
    · rw [plOf, if_pos (Or.inr hx.2)]
    · cases t with
      | nil =>
        show plOf Dc Du [a, b] (rc Dc b) = rv Du b
        rw [plOf, if_pos (Or.inl rfl), slope_end hDc h1]
      | cons c t =>
        refine PLon_congr hDc (plOf Dc Du (b :: c :: t)) _ (c :: t) b (fun x hx => ?_) (ih b h3)
        conv_rhs => rw [plOf]
        split
        · next h' =>
          rcases h' with h' | h'
          · exact absurd h' (List.cons_ne_nil _ _)
          · have e : x = rc Dc b := le_antisymm h' hx
            have hbc : b.1 < c.1 := by
              rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h3
              exact h3.1.1
            rw [e, slope_end hDc h1, plOf, if_pos (Or.inr (rc_le hbc.le))]
            ring
        · rfl

lemma PLon_strictMono (hDc : 0 < Dc) (hDu : 0 < Du) (u : ℝ → ℝ) : ∀ (t : List Pt) (a : Pt),
    incr (a :: t) = true → PLon u Dc Du (a :: t) →
    StrictMonoOn u (Set.Icc (rc Dc a) ((lastC (a :: t) : ℝ) / Dc)) := by
  intro t
  induction t with
  | nil =>
    intro a _ _ x hx y hy hxy
    have e : ((lastC [a] : ℕ) : ℝ) / Dc = rc Dc a := rfl
    rw [e] at hx hy
    exact absurd hxy (not_lt.2 (le_trans hy.2 hx.1))
  | cons b t ih =>
    intro a h hp
    rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hab : rc Dc a ≤ rc Dc b := rc_le h1.le
    have hbl : rc Dc b ≤ ((lastC (b :: t) : ℕ) : ℝ) / Dc :=
      rc_le (a := b) (b := (lastC (b :: t), 0)) (lastC_ge b t hp.2.2.2)
    have m1 : StrictMonoOn u (Set.Icc (rc Dc a) (rc Dc b)) := by
      intro x hx y hy hxy
      rw [hp.2.2.1 x hx, hp.2.2.1 y hy]
      have hs : 0 < slope Dc Du a b := by
        unfold slope
        refine div_pos (sub_pos.2 ?_) (sub_pos.2 (rc_lt hDc h1))
        unfold rv
        exact div_lt_div_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hDu)
      have := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (rc Dc a)) hs
      linarith
    have m2 := ih b h3 hp.2.2.2
    have := m1.union m2 (c := rc Dc b) (isGreatest_Icc hab) (isLeast_Icc hbl)
    rwa [Set.Icc_union_Icc_eq_Icc hab hbl] at this

/-- Instance data: knots and the list `(γ-numerator, Δ-numerator)` in increasing order of the
lottery's values. -/
structure Inst where
  a0 : Pt
  kt : List Pt
  Dc : ℕ
  Du : ℕ
  Dg : ℕ
  Dp : ℕ
  rem : List Pt

namespace Inst
variable (I : Inst)

abbrev K : List Pt := I.a0 :: I.kt
abbrev J : ℕ := I.rem.length
def r (i : ℕ) : Pt := I.rem.getD i (0,0)

/-- the utility -/
noncomputable def u : ℝ → ℝ := plOf I.Dc I.Du I.K
/-- the `i`-th mass of the bad lottery -/
noncomputable def mass (i : ℕ) : ℝ := ((I.r i).2 : ℝ) / I.Dp
noncomputable def jump (i : ℕ) : ℝ := ((I.r i).1 : ℝ) / I.Dg
/-- the `i`-th jump point -/
noncomputable def level (i : ℕ) : ℝ := sig I.mass I.J i
/-- the right-continuous step weighting -/
noncomputable def h (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range I.J, if I.level i ≤ s then I.jump i else 0

/-- The data conditions (all decidable on naturals). -/
def ok : Bool :=
  incr I.K && decide (I.a0.1 = 0 ∧ lastC I.K = I.Dc ∧ 0 < I.Dc ∧ 0 < I.Du ∧ 0 < I.Dg ∧ 0 < I.Dp ∧
    (I.rem.map Prod.fst).sum = I.Dg ∧ (I.rem.map Prod.snd).sum = I.Dp) &&
  I.rem.all (fun a => decide (0 < a.2))

/-- Merge the entries `i` and `i+1`. -/
def merged (i : ℕ) : List Pt :=
  (List.range' 0 (I.J - 1)).map (fun j =>
    if j < i then I.r j else if j = i then ((I.r i).1 + (I.r (i+1)).1, (I.r i).2 + (I.r (i+1)).2)
    else I.r (j+1))

noncomputable def mergedOk (i : ℕ) : Bool := check I.K I.Dg I.Dp (I.merged i)

lemma sum_r (f : Pt → ℕ) : ∑ i ∈ Finset.range I.J, f (I.r i) = (I.rem.map f).sum := by
  unfold r J
  induction I.rem with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, add_comm]

structure Facts : Prop where
  incr : Cert.incr I.K = true
  a0 : I.a0.1 = 0
  last : lastC I.K = I.Dc
  Dc : 0 < I.Dc
  Du : 0 < I.Du
  Dg : 0 < I.Dg
  Dp : 0 < I.Dp
  sg : ∑ i ∈ Finset.range I.J, (I.r i).1 = I.Dg
  sp : ∑ i ∈ Finset.range I.J, (I.r i).2 = I.Dp
  pos : ∀ i < I.J, 0 < (I.r i).2

lemma facts (hok : I.ok = true) : I.Facts := by
  unfold ok at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10⟩ := hok
  refine ⟨h1, h2, h3, h4, h5, h6, h7, by rw [I.sum_r]; exact h8, by rw [I.sum_r]; exact h9, ?_⟩
  intro i hi
  have := List.all_eq_true.1 h10 (I.r i) (by
    unfold r
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi)
  simpa using this

variable {I}

lemma mass_pos (F : I.Facts) {i : ℕ} (hi : i < I.J) : 0 < I.mass i :=
  div_pos (by exact_mod_cast F.pos i hi) (by exact_mod_cast F.Dp)

lemma mass_total (F : I.Facts) : ∑ i ∈ Finset.range I.J, I.mass i = 1 := by
  unfold mass
  rw [← Finset.sum_div, ← Nat.cast_sum, F.sp, div_self]
  exact_mod_cast F.Dp.ne'

lemma jump_nonneg (i : ℕ) : 0 ≤ I.jump i := by unfold jump; positivity

lemma jump_total (F : I.Facts) : ∑ i ∈ Finset.range I.J, I.jump i = 1 := by
  unfold jump
  rw [← Finset.sum_div, ← Nat.cast_sum, F.sg, div_self]
  exact_mod_cast F.Dg.ne'

lemma J_pos (F : I.Facts) : 0 < I.J := by
  by_contra h
  have h0 : I.J = 0 := by omega
  have := mass_total F
  rw [h0] at this
  simp at this

lemma level_zero (F : I.Facts) : I.level 0 = 1 := by
  unfold level sig
  rw [← Finset.range_eq_Ico]; exact mass_total F

lemma level_J : I.level I.J = 0 := by simp [level, sig]

lemma level_succ {i : ℕ} (hi : i < I.J) : I.level i = I.mass i + I.level (i+1) := by
  unfold level sig
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]

lemma level_antitone (F : I.Facts) {i j : ℕ} (hij : i ≤ j) : I.level j ≤ I.level i := by
  unfold level sig
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hij le_rfl)
  intro m hm _
  exact (mass_pos F (Finset.mem_Ico.1 hm).2).le

lemma level_pos (F : I.Facts) {i : ℕ} (hi : i < I.J) : 0 < I.level i := by
  unfold level sig
  refine Finset.sum_pos (fun m hm => mass_pos F (Finset.mem_Ico.1 hm).2) ⟨i, ?_⟩
  rw [Finset.mem_Ico]; omega

lemma level_le_one (F : I.Facts) (i : ℕ) : I.level i ≤ 1 := by
  rw [← level_zero F]; exact level_antitone F (Nat.zero_le _)

lemma isWeighting (F : I.Facts) : IsWeighting I.h := by
  have hmono : ∀ s t, s ≤ t → I.h s ≤ I.h t := by
    intro s t hst
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h : I.level i ≤ s
    · rw [if_pos h, if_pos (le_trans h hst)]
    · rw [if_neg h]; split
      · exact jump_nonneg i
      · exact le_rfl
  have h0 : I.h 0 = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [if_neg (not_le.2 (level_pos F (Finset.mem_range.1 hi)))]
  have h1 : I.h 1 = 1 := by
    have : I.h 1 = ∑ i ∈ Finset.range I.J, I.jump i :=
      Finset.sum_congr rfl (fun i _ => if_pos (level_le_one F i))
    rw [this, jump_total F]
  refine ⟨fun s _ t _ hst => hmono s t hst, h0, h1, fun s hs => ?_⟩
  exact ⟨h0 ▸ hmono 0 s hs.1, h1 ▸ hmono s 1 hs.2⟩

lemma u_PLon (F : I.Facts) : PLon I.u I.Dc I.Du I.K := PLon_plOf F.Dc _ _ F.incr

lemma Icc01 (F : I.Facts) : Set.Icc (rc I.Dc I.a0) ((lastC I.K : ℝ) / I.Dc) = Set.Icc (0:ℝ) 1 := by
  have e1 : rc I.Dc I.a0 = 0 := by simp [rc, F.a0]
  have e2 : ((lastC I.K : ℕ) : ℝ) / I.Dc = 1 := by
    rw [F.last, div_self]; exact_mod_cast F.Dc.ne'
  rw [e1, e2]

lemma isUtility (F : I.Facts) : IsUtility 0 1 I.u := by
  refine ⟨?_, ?_⟩
  · have := PLon_cont F.Dc _ _ (u_PLon F)
    rwa [Icc01 F] at this
  · have := PLon_strictMono F.Dc F.Du I.u _ _ F.incr (u_PLon F)
    rwa [Icc01 F] at this

/-- **`k`-WRA** from the `k` certificates (`J = k+1` jumps). -/
theorem kWRA_of (hok : I.ok = true) (k : ℕ) (hk : I.J = k+1)
    (hm : ∀ i < k, I.mergedOk i = true) : kWRA k 0 1 I.u I.h := by
  have F := I.facts hok
  intro X hX hcard
  -- ascending quantiles
  set w : ℕ → ℝ := fun i => X.quant (I.level i) with hw
  have hlev : ∀ i, I.level i ≤ 1 := level_le_one F
  have hwsupp : ∀ i, w i ∈ X.supp := fun i => (X.quant_spec (hlev i)).1
  have hwmono : ∀ i j, i ≤ j → w i ≤ w j := fun i j hij =>
    X.quant_antitone (level_antitone F hij) (hlev i)
  have hV : V I.u I.h X = ∑ i ∈ Finset.range (k+1), I.jump i * I.u (w i) := by
    rw [← hk]
    exact V_step I.u I.h X I.J I.level I.jump
      (fun i hi => ⟨level_pos F hi, hlev i⟩) (fun s => rfl)
  have hmean : ∑ i ∈ Finset.range (k+1), I.mass i * w i ≤ X.mean := by
    set τ : ℕ → ℝ := fun j => I.level (k+1-j) with hτ
    have := mean_quant X (k+1) τ (by simp only [hτ, Nat.sub_zero]; rw [← hk, level_J])
      (by simp only [hτ, Nat.sub_self]; exact level_zero F)
      (fun j _ => level_antitone F (by omega)) (fun j _ => hlev _)
    refine le_trans (le_of_eq ?_) this
    rw [← Finset.sum_range_reflect (fun j => (τ (j+1) - τ j) * X.quant (τ (j+1))) (k+1)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have e1 : τ (k+1-1-i+1) = I.level i := by simp only [hτ]; congr 1; omega
    have e2 : τ (k+1-1-i) = I.level (i+1) := by simp only [hτ]; congr 1; omega
    have e3 : I.level i - I.level (i+1) = I.mass i := by
      rw [level_succ (by omega : i < I.J)]; ring
    rw [e1, e2, e3]
  -- two adjacent quantiles coincide
  have hpig : ∃ i < k, w i = w (i+1) := by
    by_contra hc
    push Not at hc
    have hstrict : StrictMonoOn w (Finset.range (k+1)) := by
      intro a _ b hb hab
      have hb' : b < k+1 := by simpa using hb
      have h1 : w a < w (a+1) := lt_of_le_of_ne (hwmono _ _ (Nat.le_succ _)) (hc a (by omega))
      exact lt_of_lt_of_le h1 (hwmono _ _ hab)
    have := Finset.card_le_card_of_injOn w (s := Finset.range (k+1)) (t := X.supp)
      (fun i _ => hwsupp i) hstrict.injOn
    rw [Finset.card_range] at this
    omega
  obtain ⟨i, hik, hwi⟩ := hpig
  -- the merged problem
  set σ : ℕ → ℕ := fun j => if j ≤ i then j else j+1 with hσ
  set rm : ℕ → Pt := fun j =>
    if j < i then I.r j else if j = i then ((I.r i).1 + (I.r (i+1)).1, (I.r i).2 + (I.r (i+1)).2)
    else I.r (j+1) with hrm
  have hmerge : ∀ (f : ℕ → ℝ) (g : ℕ → ℝ), g i = g (i+1) →
      ∑ j ∈ Finset.range (k+1), f j * g j = ∑ j ∈ Finset.range k,
        (if j < i then f j else if j = i then f i + f (i+1) else f (j+1)) * g (σ j) := by
    intro f g hg
    have hsplit : ∀ (a : ℕ → ℝ) (n : ℕ), i < n → ∑ j ∈ Finset.range n, a j
        = (∑ j ∈ Finset.range i, a j) + a i + ∑ j ∈ Finset.Ico (i+1) n, a j := by
      intro a n hn
      rw [← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico a (Nat.succ_le_of_lt hn)]
    rw [hsplit _ (k+1) (by omega), hsplit _ k hik]
    have e1 : ∑ j ∈ Finset.range i,
        (if j < i then f j else if j = i then f i + f (i+1) else f (j+1)) * g (σ j)
          = ∑ j ∈ Finset.range i, f j * g j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have := Finset.mem_range.1 hj
      simp only [hσ, if_pos this, if_pos this.le]
    have e2 : ∑ j ∈ Finset.Ico (i+1) (k+1), f j * g j
        = f (i+1) * g (i+1) + ∑ j ∈ Finset.Ico (i+1) k,
            (if j < i then f j else if j = i then f i + f (i+1) else f (j+1)) * g (σ j) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i+1 < k+1),
        ← Finset.sum_Ico_add' (fun j => f j * g j) (i+1) k 1]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have := (Finset.mem_Ico.1 hj).1
      simp only [hσ, if_neg (show ¬ j < i by omega), if_neg (show ¬ j = i by omega),
        if_neg (show ¬ j ≤ i by omega)]
    rw [e1, e2]
    simp only [hσ, lt_irrefl, if_false, le_refl, if_true]
    rw [← hg]; ring
  have hsumN : ∀ f : Pt → ℕ, (∀ a b : Pt, f (a.1 + b.1, a.2 + b.2) = f a + f b) →
      ∑ j ∈ Finset.range k, f (rm j) = ∑ j ∈ Finset.range (k+1), f (I.r j) := by
    intro f hf
    have := hmerge (fun j => (f (I.r j) : ℝ)) (fun _ => 1) rfl
    simp only [mul_one] at this
    have h2 : ∀ j, (if j < i then (f (I.r j) : ℝ) else if j = i then (f (I.r i) : ℝ) + f (I.r (i+1))
        else f (I.r (j+1))) = ((f (rm j) : ℕ) : ℝ) := by
      intro j
      simp only [hrm]
      split
      · rfl
      · split
        · rw [hf]; push_cast; ring
        · rfl
    simp only [h2] at this
    exact_mod_cast this.symm
  have hmo : check I.K I.Dg I.Dp ((List.range' 0 k).map rm) = true := by
    have := hm i hik
    unfold mergedOk merged at this
    rw [hk] at this
    exact this
  have hsg : ∑ j ∈ Finset.range k, (rm j).1 = I.Dg := by
    rw [hsumN Prod.fst (fun _ _ => rfl), ← hk, F.sg]
  have hsp : ∑ j ∈ Finset.range k, (rm j).2 = I.Dp := by
    rw [hsumN Prod.snd (fun _ _ => rfl), ← hk, F.sp]
  have hσmono : ∀ a b, a ≤ b → σ a ≤ σ b := by
    intro a b hab
    simp only [hσ]; split <;> split <;> omega
  have hwI : ∀ j, w j ∈ Set.Icc (0:ℝ) 1 := fun j => hX _ (hwsupp j)
  have key := check_sound (u := I.u) (Dg := I.Dg) (Dp := I.Dp) F.Dc F.Du F.Dg F.Dp I.a0 I.kt
    (u_PLon F) rm k hsg hsp hmo (fun j => w (σ j))
    (fun a b hab _ => hwmono _ _ (hσmono a b hab))
    (fun j _ => by rw [Icc01 F]; exact hwI _)
  have conv1 : ∑ j ∈ Finset.range k, ((rm j).1 : ℝ) / I.Dg * I.u (w (σ j))
      = ∑ j ∈ Finset.range (k+1), I.jump j * I.u (w j) := by
    rw [hmerge I.jump (fun j => I.u (w j)) (by simp only [hwi])]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    simp only [hrm, jump]
    split
    · rfl
    · split
      · push_cast; ring
      · rfl
  have conv2 : ∑ j ∈ Finset.range k, ((rm j).2 : ℝ) / I.Dp * w (σ j)
      = ∑ j ∈ Finset.range (k+1), I.mass j * w j := by
    rw [hmerge I.mass w hwi]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    simp only [hrm, mass]
    split
    · rfl
    · split
      · push_cast; ring
      · rfl
  rw [conv1, conv2] at key
  have hmI : ∑ j ∈ Finset.range (k+1), I.mass j * w j ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg (fun j hj => mul_nonneg
        (mass_pos F (hk ▸ Finset.mem_range.1 hj)).le (hwI j).1)
    · rw [← mass_total F, hk]
      exact Finset.sum_le_sum (fun j hj => mul_le_of_le_one_right
        (mass_pos F (hk ▸ Finset.mem_range.1 hj)).le (hwI j).2)
  have hXm : X.mean ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg (fun x hx => mul_nonneg (X.p_nonneg hx) (hX x hx).1)
    · calc X.mean ≤ ∑ x ∈ X.supp, X.p x :=
            Finset.sum_le_sum (fun x hx => mul_le_of_le_one_right (X.p_nonneg hx) (hX x hx).2)
        _ = 1 := X.total
  have hmono := (isUtility F).2.monotoneOn hmI hXm hmean
  unfold gap
  rw [hV]
  linarith

/-- The bad lottery with values `z i` (increasing) and the masses of the instance. -/
theorem bad (hok : I.ok = true) (k : ℕ) (hk : I.J = k+1) (z : ℕ → ℝ)
    (hz : ∀ i j, i < j → j < I.J → z i < z j) (hzI : ∀ i < I.J, z i ∈ Set.Icc (0:ℝ) 1) :
    ∃ X : Lottery, X.InI 0 1 ∧ X.supp.card = k+1 ∧
      X.mean = ∑ i ∈ Finset.range I.J, I.mass i * z i ∧
      gap I.u I.h X = (∑ i ∈ Finset.range I.J, I.jump i * I.u (z i))
        - I.u (∑ i ∈ Finset.range I.J, I.mass i * z i) := by
  have F := I.facts hok
  have hvec : IsVec I.J z I.mass := by
    refine ⟨fun i j hij hj => ?_, fun i hi => (mass_pos F hi).le, mass_total F⟩
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hz i j h hj).le
  refine ⟨ofVec I.J z I.mass hvec, ofVec_InI hvec hzI, ?_, ofVec_mean hvec, ?_⟩
  · have e : (ofVec I.J z I.mass hvec).supp = (Finset.range I.J).image z := by
      show ((Finset.range I.J).filter (fun i => 0 < I.mass i)).image z = _
      rw [Finset.filter_true_of_mem (fun i hi => mass_pos F (Finset.mem_range.1 hi))]
    rw [e, Finset.card_image_of_injOn, Finset.card_range, hk]
    intro a ha b hb hab
    have ha' : a < I.J := by simpa using ha
    have hb' : b < I.J := by simpa using hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hz a b h hb').ne
    · exact h
    · exact absurd hab (hz b a h ha').ne'
  · unfold gap
    rw [ofVec_mean hvec, ofVec_V hvec]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    congr 1
    show I.h (I.level i) - I.h (I.level (i+1)) = I.jump i
    unfold Inst.h
    rw [← Finset.sum_sub_distrib]
    have hlt : ∀ a b, a < b → b ≤ I.J → I.level b < I.level a := by
      intro a b hab hb
      calc I.level b ≤ I.level (a+1) := level_antitone F hab
        _ < I.level a := by
          rw [level_succ (show a < I.J by omega)]
          linarith [mass_pos F (show a < I.J by omega)]
    have hiff : ∀ m ∈ Finset.range I.J,
        ((if I.level m ≤ I.level i then I.jump m else 0)
          - if I.level m ≤ I.level (i+1) then I.jump m else 0) = if m = i then I.jump i else 0 := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      rcases lt_trichotomy m i with h | h | h
      · have a := hlt m i h hi'.le
        rw [if_neg (not_le.2 a), if_neg (not_le.2 (lt_of_le_of_lt (level_antitone F (Nat.le_succ i)) a)),
          if_neg h.ne, sub_zero]
      · subst h
        rw [if_pos le_rfl, if_neg (not_le.2 (hlt m (m+1) (Nat.lt_succ_self _) hi')), if_pos rfl,
          sub_zero]
      · rw [if_pos (level_antitone F h.le), if_pos (level_antitone F h), if_neg h.ne', sub_self]
    rw [Finset.sum_congr rfl hiff, Finset.sum_ite_eq' (Finset.range I.J), if_pos hi]

end Inst
end Cert
end LPB1

namespace LPB1
namespace Cert

/-! ## Convex and concave parts of a piecewise-linear utility -/

/-- slopes non-decreasing (`conv = true`) or non-increasing (`conv = false`), on naturals. -/
def slopeMono (conv : Bool) : List Pt → Bool
  | a :: b :: c :: t =>
      (if conv then decide ((b.2 - a.2) * (c.1 - b.1) ≤ (c.2 - b.2) * (b.1 - a.1))
       else decide ((c.2 - b.2) * (b.1 - a.1) ≤ (b.2 - a.2) * (c.1 - b.1))) &&
      slopeMono conv (b :: c :: t)
  | _ => true

variable {Dc Du : ℕ} {u : ℝ → ℝ}

lemma slope_le_of (hDc : 0 < Dc) {a b c : Pt} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : a.2 ≤ b.2)
    (h4 : b.2 ≤ c.2) :
    ((b.2 - a.2) * (c.1 - b.1) ≤ (c.2 - b.2) * (b.1 - a.1) → slope Dc Du a b ≤ slope Dc Du b c) ∧
    ((c.2 - b.2) * (b.1 - a.1) ≤ (b.2 - a.2) * (c.1 - b.1) → slope Dc Du b c ≤ slope Dc Du a b) := by
  have c1 : (0:ℝ) < rc Dc b - rc Dc a := sub_pos.2 (rc_lt hDc h1)
  have c2 : (0:ℝ) < rc Dc c - rc Dc b := sub_pos.2 (rc_lt hDc h2)
  have hDcr : (0:ℝ) < Dc := by exact_mod_cast hDc
  have e1 : (rv Du b - rv Du a) * (rc Dc c - rc Dc b)
      = (((b.2 - a.2) * (c.1 - b.1) : ℕ) : ℝ) / (Du * Dc) := by
    unfold rv rc
    push_cast [h3, h2.le]
    rw [div_sub_div_same, div_sub_div_same, div_mul_div_comm]
  have e2 : (rv Du c - rv Du b) * (rc Dc b - rc Dc a)
      = (((c.2 - b.2) * (b.1 - a.1) : ℕ) : ℝ) / (Du * Dc) := by
    unfold rv rc
    push_cast [h4, h1.le]
    rw [div_sub_div_same, div_sub_div_same, div_mul_div_comm]
  constructor <;> intro h <;> unfold slope
  · rw [div_le_div_iff₀ c1 c2, e1, e2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · rw [div_le_div_iff₀ c2 c1, e1, e2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Every point has a supporting line (below for `σ = 1`, above for `σ = -1`). -/
lemma support_lines (hDc : 0 < Dc) (conv : Bool) (σ : ℝ) (hσ : σ = if conv then 1 else -1) :
    ∀ (t : List Pt) (a b : Pt), PLon u Dc Du (a :: b :: t) → slopeMono conv (a :: b :: t) = true →
      ∀ y ∈ Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc),
        ∃ s : ℝ, σ * slope Dc Du a b ≤ σ * s ∧
          ∀ x ∈ Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc),
            σ * (u y + s * (x - y)) ≤ σ * u x := by
  intro t
  induction t with
  | nil =>
    intro a b hp _ y hy
    have e : ((lastC [a, b] : ℕ) : ℝ) / Dc = rc Dc b := rfl
    rw [e] at hy ⊢
    refine ⟨slope Dc Du a b, le_rfl, fun x hx => le_of_eq ?_⟩
    rw [hp.2.2.1 x hx, hp.2.2.1 y hy]; ring
  | cons c t ih =>
    intro a b hp hs y hy
    rw [slopeMono, Bool.and_eq_true] at hs
    have hp' := hp.2.2.2
    have hab := hp.1
    have hbc := hp'.1
    have hsl : σ * slope Dc Du a b ≤ σ * slope Dc Du b c := by
      have h := slope_le_of (Du := Du) hDc hab hbc hp.2.1 hp'.2.1
      cases conv
      · simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at hs hσ
        rw [hσ]; have := h.2 hs.1; linarith
      · simp only [if_true, decide_eq_true_eq] at hs hσ
        rw [hσ]; have := h.1 hs.1; linarith
    have elast : lastC (a :: b :: c :: t) = lastC (b :: c :: t) := rfl
    rw [elast] at hy ⊢
    set L := ((lastC (b :: c :: t) : ℕ) : ℝ) / Dc with hL
    have habr : rc Dc a ≤ rc Dc b := rc_le hab.le
    have hbL : rc Dc b ≤ L :=
      rc_le (a := b) (b := (lastC (b :: c :: t), 0)) (lastC_ge b _ hp')
    have hbmem : rc Dc b ∈ Set.Icc (rc Dc b) L := ⟨le_rfl, hbL⟩
    have haff := hp.2.2.1
    have ub : u (rc Dc b) = rv Du b := PLon_head _ _ hp'
    have line1 : ∀ x ∈ Set.Icc (rc Dc a) (rc Dc b),
        u x = u (rc Dc b) + slope Dc Du a b * (x - rc Dc b) := by
      intro x hx
      rw [haff x hx, haff _ ⟨habr, le_rfl⟩]; ring
    -- supporting line at a point of the first piece
    have first : ∀ x ∈ Set.Icc (rc Dc a) L,
        σ * (u (rc Dc b) + slope Dc Du a b * (x - rc Dc b)) ≤ σ * u x := by
      intro x hx
      rcases le_total x (rc Dc b) with h | h
      · rw [← line1 x ⟨hx.1, h⟩]
      · obtain ⟨s, hs1, hs2⟩ := ih b c hp' hs.2 (rc Dc b) hbmem
        have h2 := hs2 x ⟨h, hx.2⟩
        have h3 := mul_le_mul_of_nonneg_right (le_trans hsl hs1) (sub_nonneg.2 h)
        linarith
    rcases le_total y (rc Dc b) with h | h
    · refine ⟨slope Dc Du a b, le_rfl, fun x hx => ?_⟩
      have e : u y + slope Dc Du a b * (x - y) = u (rc Dc b) + slope Dc Du a b * (x - rc Dc b) := by
        rw [line1 y ⟨hy.1, h⟩]; ring
      rw [e]; exact first x hx
    · obtain ⟨s, hs1, hs2⟩ := ih b c hp' hs.2 y ⟨h, hy.2⟩
      refine ⟨s, le_trans hsl hs1, fun x hx => ?_⟩
      rcases le_total x (rc Dc b) with hxb | hxb
      · have h2 := hs2 (rc Dc b) hbmem
        have h3 := mul_le_mul_of_nonpos_right (le_trans hsl hs1) (sub_nonpos.2 hxb)
        have h4 := first x hx
        linarith
      · exact hs2 x ⟨hxb, hx.2⟩

lemma convexOn_of_lines {S : Set ℝ} (hS : Convex ℝ S) (f : ℝ → ℝ)
    (h : ∀ y ∈ S, ∃ s : ℝ, ∀ x ∈ S, f y + s * (x - y) ≤ f x) : ConvexOn ℝ S f := by
  refine ⟨hS, fun x hx z hz a b ha hb hab => ?_⟩
  have hy := hS hx hz ha hb hab
  obtain ⟨s, hs⟩ := h _ hy
  have h1 := mul_le_mul_of_nonneg_left (hs x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hs z hz) hb
  simp only [smul_eq_mul] at h1 h2 ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  linarith

lemma PL_convex (hDc : 0 < Dc) (t : List Pt) (a b : Pt) (hp : PLon u Dc Du (a :: b :: t))
    (hs : slopeMono true (a :: b :: t) = true) :
    ConvexOn ℝ (Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc)) u := by
  refine convexOn_of_lines (convex_Icc _ _) _ (fun y hy => ?_)
  obtain ⟨s, _, h⟩ := support_lines hDc true 1 rfl t a b hp hs y hy
  exact ⟨s, fun x hx => by simpa using h x hx⟩

lemma PL_concave (hDc : 0 < Dc) (t : List Pt) (a b : Pt) (hp : PLon u Dc Du (a :: b :: t))
    (hs : slopeMono false (a :: b :: t) = true) :
    ConcaveOn ℝ (Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc)) u := by
  refine neg_convexOn_iff.1 (convexOn_of_lines (convex_Icc _ _) _ (fun y hy => ?_))
  obtain ⟨s, _, h⟩ := support_lines hDc false (-1) rfl t a b hp hs y hy
  refine ⟨-s, fun x hx => ?_⟩
  have := h x hx
  simp only [Pi.neg_apply]
  linarith

lemma PLon_take : ∀ (l : List Pt) (m : ℕ), PLon u Dc Du l → PLon u Dc Du (l.take (m+1)) := by
  intro l
  induction l with
  | nil => intro m h; exact h.elim
  | cons a t ih =>
    intro m h
    cases m with
    | zero =>
      show u (rc Dc a) = rv Du a
      exact PLon_head a t h
    | succ m =>
      cases t with
      | nil => exact h
      | cons b t =>
        refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
        exact ih m h.2.2.2

lemma PLon_drop : ∀ (m : ℕ) (l : List Pt), PLon u Dc Du l → m < l.length →
    PLon u Dc Du (l.drop m) := by
  intro m
  induction m with
  | zero => intro l h _; exact h
  | succ m ih =>
    intro l h hm
    cases l with
    | nil => exact h.elim
    | cons a t =>
      cases t with
      | nil => simp at hm
      | cons b t => exact ih _ h.2.2.2 (by simpa using hm)

/-- `u` is convex on `[a,c]` and concave on `[c,b]` for some `c` (`sShape = true`), or the other
way round (`sShape = false`), certified at the knot with index `m`. -/
def shapeOk (sShape : Bool) (K : List Pt) (m : ℕ) : Bool :=
  decide (1 ≤ m ∧ m + 2 ≤ K.length) && slopeMono sShape (K.take (m+1)) && slopeMono (!sShape) (K.drop m)

/-- S-shaped on `[0,1]` (CREDIT: convex on `[0,c]`, concave on `[c,1]`). -/
def SShaped (u : ℝ → ℝ) : Prop :=
  ∃ c ∈ Set.Icc (0:ℝ) 1, ConvexOn ℝ (Set.Icc 0 c) u ∧ ConcaveOn ℝ (Set.Icc c 1) u

/-- Reverse-S on `[0,1]`. -/
def RSShaped (u : ℝ → ℝ) : Prop :=
  ∃ c ∈ Set.Icc (0:ℝ) 1, ConcaveOn ℝ (Set.Icc 0 c) u ∧ ConvexOn ℝ (Set.Icc c 1) u

lemma lastC_drop : ∀ (m : ℕ) (l : List Pt), m < l.length → lastC (l.drop m) = lastC l := by
  intro m
  induction m with
  | zero => intro l _; rfl
  | succ m ih =>
    intro l hm
    cases l with
    | nil => simp at hm
    | cons a t =>
      cases t with
      | nil => simp at hm
      | cons b t => exact ih (b :: t) (by simpa using hm)

lemma shape_parts (hDc : 0 < Dc) {sShape : Bool} {K : List Pt} {m : ℕ} (hp : PLon u Dc Du K)
    (h : shapeOk sShape K m = true) :
    ∃ a0 c : Pt, K.head? = some a0 ∧ rc Dc a0 ≤ rc Dc c ∧ rc Dc c ≤ (lastC K : ℝ) / Dc ∧
      (if sShape then ConvexOn ℝ (Set.Icc (rc Dc a0) (rc Dc c)) u ∧
        ConcaveOn ℝ (Set.Icc (rc Dc c) ((lastC K : ℝ) / Dc)) u
       else ConcaveOn ℝ (Set.Icc (rc Dc a0) (rc Dc c)) u ∧
        ConvexOn ℝ (Set.Icc (rc Dc c) ((lastC K : ℝ) / Dc)) u) := by
  unfold shapeOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm1, hm2⟩, h1⟩, h2⟩ := h
  have hmK : m < K.length := by omega
  have hP1 := PLon_take K m hp
  have hP2 := PLon_drop m K hp hmK
  have hlast := lastC_drop m K hmK
  obtain ⟨c, c', rest, hdrop⟩ : ∃ c c' rest, K.drop m = c :: c' :: rest := by
    have : 2 ≤ (K.drop m).length := by rw [List.length_drop]; omega
    match hd : K.drop m, this with
    | c :: c' :: rest, _ => exact ⟨c, c', rest, rfl⟩
  obtain ⟨a0, a1, rest1, htake⟩ : ∃ a0 a1 rest1, K.take (m+1) = a0 :: a1 :: rest1 := by
    have : 2 ≤ (K.take (m+1)).length := by rw [List.length_take]; omega
    match hd : K.take (m+1), this with
    | a0 :: a1 :: rest1, _ => exact ⟨a0, a1, rest1, rfl⟩
  have hlt : lastC (K.take (m+1)) = c.1 := by
    have : ∀ (j : ℕ) (l : List Pt) (d : Pt) (r : List Pt), l.drop j = d :: r →
        lastC (l.take (j+1)) = d.1 := by
      intro j
      induction j with
      | zero => intro l d r e; rw [List.drop_zero] at e; rw [e]; rfl
      | succ j ih =>
        intro l d r e
        cases l with
        | nil => simp at e
        | cons a t =>
          rw [List.drop_succ_cons] at e
          have := ih t d r e
          cases t with
          | nil => simp at e
          | cons b t => exact this
    exact this m K c _ hdrop
  have hhead : K.head? = some a0 := by
    have := congrArg List.head? htake
    rw [List.head?_take] at this
    simpa using this
  rw [htake] at h1 hP1 hlt
  rw [hdrop] at h2 hP2 hlast
  have hac : rc Dc a0 ≤ rc Dc c := by
    have := lastC_ge a0 _ hP1
    rw [hlt] at this
    exact rc_le this
  have hcl : rc Dc c ≤ (lastC K : ℝ) / Dc := by
    have := lastC_ge c _ hP2
    rw [hlast] at this
    exact rc_le (a := c) (b := (lastC K, 0)) this
  have e1 : ((lastC (a0 :: a1 :: rest1) : ℕ) : ℝ) / Dc = rc Dc c := by rw [hlt]; rfl
  refine ⟨a0, c, hhead, hac, hcl, ?_⟩
  cases sShape
  · simp only [Bool.false_eq_true, if_false, Bool.not_false] at h1 h2 ⊢
    have A := PL_concave hDc _ _ _ hP1 h1
    have B := PL_convex hDc _ _ _ hP2 h2
    rw [e1] at A; rw [hlast] at B
    exact ⟨A, B⟩
  · simp only [if_true, Bool.not_true] at h1 h2 ⊢
    have A := PL_convex hDc _ _ _ hP1 h1
    have B := PL_concave hDc _ _ _ hP2 h2
    rw [e1] at A; rw [hlast] at B
    exact ⟨A, B⟩

namespace Inst
variable {I : Inst}

lemma shape (F : I.Facts) {sShape : Bool} {m : ℕ} (h : shapeOk sShape I.K m = true) :
    if sShape then SShaped I.u else RSShaped I.u := by
  obtain ⟨a0, c, hh, h1, h2, h3⟩ := shape_parts F.Dc (u_PLon F) h
  have ha : a0 = I.a0 := by simpa using hh.symm
  have e0 : rc I.Dc a0 = 0 := by rw [ha]; simp [rc, F.a0]
  have eL : ((lastC I.K : ℕ) : ℝ) / I.Dc = 1 := by
    rw [F.last, div_self]; exact_mod_cast F.Dc.ne'
  rw [e0] at h1 h3
  rw [eL] at h2 h3
  cases sShape
  · exact ⟨rc I.Dc c, ⟨h1, h2⟩, by simpa using h3⟩
  · exact ⟨rc I.Dc c, ⟨h1, h2⟩, by simpa using h3⟩

end Inst
end Cert
end LPB1
