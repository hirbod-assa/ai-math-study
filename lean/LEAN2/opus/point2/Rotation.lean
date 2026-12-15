/-
dep:point:thm (opus/point2), module 3: rotation on a two-valued piece
(Lemma depP:point:lemR), for arbitrary Borel pieces `P, N ⊆ [0,1)`.

`f = α` on `P`, `f = β` on `N`, `α Leb(P) + β Leb(N) = 0`, `β ≤ α`. The piece `P ∪ N` is carried
by the cumulative maps to `[0, m)`, `m = Leb(N) + Leb(P)`, with `N ↦ [0, n)`, `P ↦ [n, m)`;
there the rotation by `p = Leb(P)` and `G(t) = β + (α-β) t/m ∈ [β, α]` solve the equation.
-/
import PointSol
import CumMap

open MeasureTheory Set Filter

namespace DepPoint

/-- Translating restricted Lebesgue measure on an interval. -/
theorem map_add_restrict_Ico (a b c : ℝ) :
    Measure.map (fun t => t + c) (volume.restrict (Ico a b)) =
      volume.restrict (Ico (a + c) (b + c)) := by
  have hpre : (fun t : ℝ => t + c) ⁻¹' Ico (a + c) (b + c) = Ico a b := by
    ext t; simp only [mem_preimage, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  rw [← hpre, ← Measure.restrict_map (measurable_add_const c) measurableSet_Ico,
    MeasureTheory.map_add_right_eq_self volume c]

/-- The rotation of `[0, n + p)` by `p`: `[0,n) ↦ [p, n+p)`, `[n, n+p) ↦ [0, p)`. -/
noncomputable def rot (n p : ℝ) (t : ℝ) : ℝ := if t < n then t + p else t - n

/-- Its inverse. -/
noncomputable def rotInv (n p : ℝ) (t : ℝ) : ℝ := if t < p then t + n else t - p

/-- The clamped linear transfer function `β + (α - β) t / m` on `[0,m]`. -/
noncomputable def Gt (α β m : ℝ) (t : ℝ) : ℝ := β + (α - β) * (max 0 (min t m)) / m

theorem rot_measurable (n p : ℝ) : Measurable (rot n p) := by
  unfold rot
  exact Measurable.ite measurableSet_Iio (measurable_id.add_const p) (measurable_id.sub_const n)

theorem rotInv_measurable (n p : ℝ) : Measurable (rotInv n p) := by
  unfold rotInv
  exact Measurable.ite measurableSet_Iio (measurable_id.add_const n) (measurable_id.sub_const p)

theorem Gt_measurable (α β m : ℝ) : Measurable (Gt α β m) := by
  unfold Gt
  exact measurable_const.add
    ((measurable_const.mul (measurable_const.max (measurable_id.min measurable_const))).div_const m)

theorem Gt_eq {α β m t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ m) : Gt α β m t = β + (α - β) * t / m := by
  unfold Gt
  rw [min_eq_left ht', max_eq_right ht]

theorem Gt_mem {α β m : ℝ} (hαβ : β ≤ α) (hm : 0 < m) (t : ℝ) : Gt α β m t ∈ Icc β α := by
  unfold Gt
  have h0 : 0 ≤ max 0 (min t m) := le_max_left _ _
  have h1 : max 0 (min t m) ≤ m := max_le hm.le (min_le_right _ _)
  have hd : 0 ≤ (α - β) * max 0 (min t m) / m :=
    div_nonneg (mul_nonneg (by linarith) h0) hm.le
  have hd' : (α - β) * max 0 (min t m) / m ≤ α - β := by
    rw [div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  constructor <;> linarith

theorem rot_measurePreserving {n p : ℝ} (hn : 0 < n) (hp : 0 < p) :
    MeasurePreserving (rot n p) (volume.restrict (Ico 0 (n + p)))
      (volume.restrict (Ico 0 (n + p))) := by
  refine ⟨rot_measurable n p, ?_⟩
  have hsplit : Ico (0:ℝ) (n + p) = Ico 0 n ∪ Ico n (n + p) :=
    (Ico_union_Ico_eq_Ico hn.le (by linarith)).symm
  have hdisj : Disjoint (Ico (0:ℝ) n) (Ico n (n + p)) := by
    rw [Set.disjoint_left]; rintro t ⟨_, h1⟩ ⟨h2, _⟩; exact absurd h1 (not_lt.2 h2)
  have hsplit' : Ico (0:ℝ) (n + p) = Ico 0 p ∪ Ico p (n + p) :=
    (Ico_union_Ico_eq_Ico hp.le (by linarith)).symm
  have hdisj' : Disjoint (Ico (0:ℝ) p) (Ico p (n + p)) := by
    rw [Set.disjoint_left]; rintro t ⟨_, h1⟩ ⟨h2, _⟩; exact absurd h1 (not_lt.2 h2)
  have e1 : Measure.map (rot n p) (volume.restrict (Ico 0 n)) =
      volume.restrict (Ico p (n + p)) := by
    rw [Measure.map_congr (g := fun t => t + p), map_add_restrict_Ico, zero_add]
    filter_upwards [ae_restrict_mem (measurableSet_Ico : MeasurableSet (Ico (0:ℝ) n))]
      with t ht
    show rot n p t = t + p
    unfold rot
    rw [if_pos ht.2]
  have e2 : Measure.map (rot n p) (volume.restrict (Ico n (n + p))) =
      volume.restrict (Ico 0 p) := by
    rw [Measure.map_congr (g := fun t => t + (-n)), map_add_restrict_Ico,
      show n + -n = (0:ℝ) by ring, show n + p + -n = p by ring]
    filter_upwards [ae_restrict_mem (measurableSet_Ico : MeasurableSet (Ico n (n + p)))]
      with t ht
    show rot n p t = t + -n
    unfold rot
    rw [if_neg (not_lt.2 ht.1)]; ring
  have hL : Measure.map (rot n p) (volume.restrict (Ico 0 (n + p))) =
      volume.restrict (Ico p (n + p)) + volume.restrict (Ico 0 p) := by
    rw [hsplit, Measure.restrict_union hdisj measurableSet_Ico,
      Measure.map_add _ _ (rot_measurable n p), e1, e2]
  rw [hL, add_comm, ← Measure.restrict_union hdisj' measurableSet_Ico, ← hsplit']

theorem rotInv_rot {n p t : ℝ} (ht : 0 ≤ t) (ht' : t < n + p) : rotInv n p (rot n p t) = t := by
  unfold rot rotInv
  by_cases h : t < n
  · rw [if_pos h, if_neg (show ¬ (t + p < p) by linarith)]; ring
  · rw [if_neg h, if_pos (show t - n < p by linarith)]; ring

theorem rot_rotInv {n p t : ℝ} (ht : 0 ≤ t) (ht' : t < n + p) : rot n p (rotInv n p t) = t := by
  unfold rot rotInv
  by_cases h : t < p
  · rw [if_pos h, if_neg (show ¬ (t + n < n) by linarith)]; ring
  · rw [if_neg h, if_pos (show t - p < n by linarith)]; ring

/-- The rotation solves the two-valued equation on `[0, n+p)` with `G ∈ [β, α]`. -/
theorem sol_rot {n p α β : ℝ} (hn : 0 < n) (hp : 0 < p) (hαβ : β ≤ α)
    (hbal : α * p + β * n = 0) :
    Sol (volume.restrict (Ico 0 (n + p))) (fun t => if t < n then β else α) β α := by
  have hm : 0 < n + p := by linarith
  have k1 : (α - β) * p = -β * (n + p) := by linear_combination hbal
  have k2 : (α - β) * n = α * (n + p) := by linear_combination (-1 : ℝ) * hbal
  refine ⟨rot n p, rotInv n p, Gt α β (n + p), rot_measurable n p, rotInv_measurable n p,
    Gt_measurable α β (n + p), rot_measurePreserving hn hp, ?_, ?_, Gt_mem hαβ hm, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ico]
    exact Eventually.of_forall fun t ht => rotInv_rot ht.1 ht.2
  · rw [ae_restrict_iff' measurableSet_Ico]
    exact Eventually.of_forall fun t ht => rot_rotInv ht.1 ht.2
  · rw [ae_restrict_iff' measurableSet_Ico]
    refine Eventually.of_forall fun t ht => ?_
    obtain ⟨ht0, ht1⟩ := ht
    have e1 : (α - β) * p / (n + p) = -β := (div_eq_iff hm.ne').2 k1
    have e2 : (α - β) * n / (n + p) = α := (div_eq_iff hm.ne').2 k2
    show (if t < n then β else α) =
      Gt α β (n + p) t - Gt α β (n + p) (if t < n then t + p else t - n)
    by_cases h : t < n
    · rw [if_pos h, if_pos h, Gt_eq ht0 ht1.le,
        Gt_eq (show (0:ℝ) ≤ t + p by linarith) (show t + p ≤ n + p by linarith),
        mul_add, add_div, e1]
      ring
    · have h' : n ≤ t := not_lt.1 h
      rw [if_neg h, if_neg h, Gt_eq ht0 ht1.le,
        Gt_eq (show (0:ℝ) ≤ t - n by linarith) (show t - n ≤ n + p by linarith),
        mul_sub, sub_div, e2]
      ring

/-- Lemma depP:point:lemR for Borel pieces: `f = α` on `P`, `f = β` on `N`,
`α Leb(P) + β Leb(N) = 0`, gives a solution on `P ∪ N` with `G ∈ [β, α]`. -/
theorem sol_two_valued {P N : Set ℝ} (hPm : MeasurableSet P) (hNm : MeasurableSet N)
    (hP : P ⊆ Ico 0 1) (hN : N ⊆ Ico 0 1) (hPN : Disjoint P N)
    (hp : 0 < (volume P).toReal) (hn : 0 < (volume N).toReal)
    {α β : ℝ} (hαβ : β ≤ α) (hbal : α * (volume P).toReal + β * (volume N).toReal = 0)
    {f : ℝ → ℝ} (hfP : ∀ x ∈ P, f x = α) (hfN : ∀ x ∈ N, f x = β) :
    Sol (volume.restrict (P ∪ N)) f β α := by
  classical
  set p := (volume P).toReal with hpdef
  set n := (volume N).toReal with hndef
  set Ψ : ℝ → ℝ := fun x => if x ∈ N then cum N x else cum P x + n with hΨdef
  set Φ : ℝ → ℝ := fun s => if s < n then cinv N s else cinv P (s - n) with hΦdef
  have hΨm : Measurable Ψ :=
    Measurable.ite hNm (cum_measurable hNm hN) ((cum_measurable hPm hP).add_const n)
  have hΦm : Measurable Φ :=
    Measurable.ite measurableSet_Iio (cinv_measurable hN)
      ((cinv_measurable hP).comp (measurable_sub_const n))
  have hnotN : ∀ x ∈ P, x ∉ N := fun x hx => Set.disjoint_left.1 hPN hx
  have hmemP : ∀ᵐ x ∂volume.restrict P, x ∈ P := ae_restrict_mem hPm
  have hmemN : ∀ᵐ x ∂volume.restrict N, x ∈ N := ae_restrict_mem hNm
  -- Ψ is measure preserving onto Leb|[0, n+p)
  have hΨ : MeasurePreserving Ψ (volume.restrict (P ∪ N)) (volume.restrict (Ico 0 (n + p))) := by
    refine ⟨hΨm, ?_⟩
    rw [Measure.restrict_union hPN hNm, Measure.map_add _ _ hΨm]
    have e1 : Measure.map Ψ (volume.restrict P) = volume.restrict (Ico n (n + p)) := by
      rw [Measure.map_congr (g := fun x => cum P x + n)]
      · rw [show (fun x => cum P x + n) = (fun t => t + n) ∘ cum P from rfl,
          ← Measure.map_map (measurable_add_const n) (cum_measurable hPm hP), map_cum hPm hP,
          map_add_restrict_Ico, zero_add, ← hpdef, add_comm p n]
      filter_upwards [hmemP] with x hx
      exact if_neg (hnotN x hx)
    have e2 : Measure.map Ψ (volume.restrict N) = volume.restrict (Ico 0 n) := by
      rw [Measure.map_congr (g := cum N), map_cum hNm hN]
      filter_upwards [hmemN] with x hx
      exact if_pos hx
    have hd : Disjoint (Ico (0:ℝ) n) (Ico n (n + p)) := by
      rw [Set.disjoint_left]; rintro t ⟨_, h1⟩ ⟨h2, _⟩; exact absurd h1 (not_lt.2 h2)
    rw [e1, e2, add_comm, ← Measure.restrict_union hd measurableSet_Ico,
      Ico_union_Ico_eq_Ico (show (0:ℝ) ≤ n by linarith) (show n ≤ n + p by linarith)]
  -- Φ inverts Ψ a.e.
  have hΦΨ : ∀ᵐ x ∂volume.restrict (P ∪ N), Φ (Ψ x) = x := by
    rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [hmemP, ae_cinv_cum hPm hP] with x hx hx'
      have h1 : Ψ x = cum P x + n := if_neg (hnotN x hx)
      have h2 : ¬ (cum P x + n < n) := by linarith [cum_nonneg P x]
      show (if Ψ x < n then cinv N (Ψ x) else cinv P (Ψ x - n)) = x
      rw [h1, if_neg h2, add_sub_cancel_right, hx'.2]
    · filter_upwards [hmemN, ae_cinv_cum hNm hN] with x hx hx'
      have h1 : Ψ x = cum N x := if_pos hx
      have h2 : cum N x < n := hx'.1
      show (if Ψ x < n then cinv N (Ψ x) else cinv P (Ψ x - n)) = x
      rw [h1, if_pos h2, hx'.2]
  have hΨΦ : ∀ᵐ s ∂volume.restrict (Ico 0 (n + p)), Ψ (Φ s) = s :=
    ae_right_inverse hΨ hΦm hΦΨ
  -- f is the pull-back of the two-valued step function
  have hf : ∀ᵐ x ∂volume.restrict (P ∪ N),
      f x = (fun t => if t < n then β else α) (Ψ x) := by
    rw [ae_restrict_union_iff]
    constructor
    · filter_upwards [hmemP] with x hx
      have h1 : Ψ x = cum P x + n := if_neg (hnotN x hx)
      have h2 : ¬ (cum P x + n < n) := by linarith [cum_nonneg P x]
      show f x = (if Ψ x < n then β else α)
      rw [h1, if_neg h2, hfP x hx]
    · filter_upwards [hmemN, ae_cinv_cum hNm hN] with x hx hx'
      have h1 : Ψ x = cum N x := if_pos hx
      have h2 : cum N x < n := hx'.1
      show f x = (if Ψ x < n then β else α)
      rw [h1, if_pos h2, hfN x hx]
  exact (sol_rot hn hp hαβ hbal).conj hΨ hΦm hΦΨ hΨΦ hf

end DepPoint
