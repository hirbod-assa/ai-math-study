/-
Subject agg, Lean wave 2: agg:thm:T1 and agg:prop:PI.
agg:thm:T1  Common strict ranking u_i(x_1)>...>u_i(x_m), condition (R), weighting functions
  continuous on [0,1] and C^1 on (0,1) with positive derivative, u0 arbitrary.
  (a) PI and WP on all lotteries iff u0 = sum a_i u_i + b with a>=0, a<>0, and w_i=w0 whenever
      a_i>0; then V0 = sum a_i V_i + b and a is unique.          AggT1.T1a, AggT1.T1_unique
  (b) SP iff moreover all a_i>0, so all w_i=w0.                   AggT1.T1b
agg:prop:PI  (i) u0 strictly decreasing along x_1..x_m: PI iff V0 = sum beta_i V_i + b, w_i=w0
  whenever beta_i<>0.  (ii) u0 strictly increasing: PI iff u0 = -sum beta_i u_i + b, w_i = dual w0
  whenever beta_i<>0.                                              AggT1.PI_i, AggT1.PI_ii
Definitions against the document:
 * X = Fin (K+1), K = m-1; index 0 is x_1. A common strict ranking: every u_i `StrictAnti`.
 * `AggRDU.V` is the rank-dependent value on all lotteries of X (see AggRDU.V_gaps).
 * `Reg w a`: w(0)=0, w(1)=1, w continuous on [0,1], derivative a on (0,1), a continuous and
   positive on (0,1). Monotonicity of w follows and is not assumed.
 * `gap`, `CondR`: the gap vectors d_k and condition (R) as stated (span of {d_j : j<>k} = R^n).
 * PI, WP, SP written out in each theorem.
Differences:
 * K >= 1 (m >= 2) is assumed. For m=1 condition (R) is vacuous and T1 (a) is false (T1a_false_m1);
   the document's remark "(R) implies m>=n+2" presupposes m>=2.
 * T1b assumes n >= 1 (the document's setting).
Proof route: that of the supplement, with two simplifications: Lemma grad uses the open mapping
theorem for (F, V0) instead of the implicit function theorem; Step 2 goes from P to max(P,P') one
coordinate at a time instead of using connectedness.
-/
import Mathlib

namespace AggRDU

open Finset

variable {ι : Type*} [Fintype ι]

/-- rank-dependent value of the lottery that yields utility `u x` with probability `p x`,
written without choosing an ordering: for each utility level `v`, weight
`w(P(u ≥ v)) - w(P(u > v))`. -/
noncomputable def V (u : ι → ℝ) (w : ℝ → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ v ∈ univ.image u, v * (w (∑ x ∈ univ.filter (fun x => v ≤ u x), p x)
    - w (∑ x ∈ univ.filter (fun x => v < u x), p x))

/-- a lottery (probability vector) -/
def IsLottery (p : ι → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

section ordered
variable [LinearOrder ι]

lemma sum_initial (w : ℝ → ℝ) (p : ι → ℝ) (D : Finset ι) (hD : ∀ a b, a ≤ b → b ∈ D → a ∈ D) :
    ∑ k ∈ D, (w (∑ j ∈ univ.filter (· ≤ k), p j) - w (∑ j ∈ univ.filter (· < k), p j))
      = w (∑ j ∈ D, p j) - w 0 := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hs a h)
    have hs' : ∀ x y, x ≤ y → y ∈ s → x ∈ s := by
      intro x y hxy hy
      have := hD x y hxy (mem_insert_of_mem hy)
      rcases mem_insert.mp this with rfl | h
      · exact absurd (lt_of_le_of_lt hxy (hs y hy)) (lt_irrefl _)
      · exact h
    have e1 : univ.filter (· < a) = s := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun hx => ?_, hs x⟩
      rcases mem_insert.mp (hD x a hx.le (mem_insert_self _ _)) with rfl | h
      · exact absurd hx (lt_irrefl _)
      · exact h
    have e2 : univ.filter (· ≤ a) = insert a s := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq]
      rw [← e1]; simp [or_comm]
    rw [sum_insert has, ih hs', e1, e2]; ring

/-- increment form: valid for any ordering of the index set along which `u` is nonincreasing -/
theorem V_ordered (u : ι → ℝ) (hu : Antitone u) (w : ℝ → ℝ) (p : ι → ℝ) :
    V u w p = ∑ k, u k * (w (∑ j ∈ univ.filter (· ≤ k), p j)
      - w (∑ j ∈ univ.filter (· < k), p j)) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := u) (t := univ.image u)
    (fun k _ => mem_image_of_mem _ (mem_univ k))]
  unfold V
  apply sum_congr rfl
  intro v _
  have h1 : ∑ k ∈ univ.filter (fun k => u k = v), u k * (w (∑ j ∈ univ.filter (· ≤ k), p j)
        - w (∑ j ∈ univ.filter (· < k), p j))
      = v * ∑ k ∈ univ.filter (fun k => u k = v), (w (∑ j ∈ univ.filter (· ≤ k), p j)
        - w (∑ j ∈ univ.filter (· < k), p j)) := by
    rw [mul_sum]; apply sum_congr rfl
    intro k hk; rw [(mem_filter.mp hk).2]
  rw [h1]; congr 1
  have hsplit : univ.filter (fun k => v ≤ u k)
      = univ.filter (fun k => u k = v) ∪ univ.filter (fun k => v < u k) := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_union, le_iff_lt_or_eq]
    rw [or_comm, eq_comm]
  have hdisj : Disjoint (univ.filter (fun k => u k = v)) (univ.filter (fun k => v < u k)) := by
    rw [disjoint_filter]; intro k _ h; rw [h]; exact lt_irrefl _
  have A := sum_initial w p (univ.filter (fun k => v ≤ u k)) (fun a b hab hb => by
    simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact le_trans hb (hu hab))
  have B := sum_initial w p (univ.filter (fun k => v < u k)) (fun a b hab hb => by
    simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact lt_of_lt_of_le hb (hu hab))
  have C : ∑ k ∈ univ.filter (fun k => v ≤ u k),
        (w (∑ j ∈ univ.filter (· ≤ k), p j) - w (∑ j ∈ univ.filter (· < k), p j))
      = ∑ k ∈ univ.filter (fun k => u k = v),
        (w (∑ j ∈ univ.filter (· ≤ k), p j) - w (∑ j ∈ univ.filter (· < k), p j))
      + ∑ k ∈ univ.filter (fun k => v < u k),
        (w (∑ j ∈ univ.filter (· ≤ k), p j) - w (∑ j ∈ univ.filter (· < k), p j)) := by
    rw [← sum_union hdisj, ← hsplit]
  linarith

end ordered

/-- relabelling the states does not change the value -/
theorem V_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (u : ι → ℝ) (w : ℝ → ℝ) (p : ι → ℝ) :
    V (u ∘ e) w (p ∘ e) = V u w p := by
  classical
  have him : univ.image (u ∘ e) = univ.image u := by
    ext v; simp only [mem_image, mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨a, h⟩ => ⟨e a, h⟩, fun ⟨a, h⟩ => ⟨e.symm a, by simpa using h⟩⟩
  have hs : ∀ (P : ι → Prop) [DecidablePred P],
      ∑ x ∈ univ.filter (fun x => P (e x)), p (e x) = ∑ x ∈ univ.filter P, p x := by
    intro P _
    rw [sum_filter, sum_filter]
    exact e.sum_comp (fun x => if P x then p x else 0)
  unfold V
  rw [him]
  apply sum_congr rfl
  intro v _
  simp only [Function.comp]
  rw [hs (fun x => v ≤ u x), hs (fun x => v < u x)]

/-- common-ranking coordinate formula, which is the document's defining formula:
`V = u(last) + ∑ (u k - u (k+1)) w(P_k)` -/
theorem V_gaps {K : ℕ} (u : Fin (K + 1) → ℝ) (hu : Antitone u) (w : ℝ → ℝ) (h0 : w 0 = 0)
    (h1 : w 1 = 1) (p : Fin (K + 1) → ℝ) (hp : ∑ x, p x = 1) :
    V u w p = u (Fin.last K) + ∑ k : Fin K, (u k.castSucc - u k.succ)
      * w (∑ j ∈ univ.filter (· ≤ k.castSucc), p j) := by
  rw [V_ordered u hu]
  set Q : Fin (K + 1) → ℝ := fun k => w (∑ j ∈ univ.filter (· ≤ k), p j) with hQ
  have hlast : Q (Fin.last K) = 1 := by
    have : univ.filter (· ≤ Fin.last K) = (univ : Finset (Fin (K + 1))) := by
      ext x; simp [Fin.le_last]
    simp only [hQ, this, hp, h1]
  have hlt : ∀ k : Fin K, w (∑ j ∈ univ.filter (· < k.succ), p j) = Q k.castSucc := by
    intro k
    have : univ.filter (· < k.succ) = univ.filter (· ≤ k.castSucc) := by
      ext x; simp [Fin.le_castSucc_iff]
    simp only [hQ, this]
  have hz : w (∑ j ∈ univ.filter (· < (0 : Fin (K + 1))), p j) = 0 := by
    have : univ.filter (· < (0 : Fin (K + 1))) = ∅ := by
      ext x; simp
    rw [this, sum_empty, h0]
  have e1 : ∑ k, u k * (Q k - w (∑ j ∈ univ.filter (· < k), p j))
      = ∑ k, u k * Q k - ∑ k : Fin K, u k.succ * Q k.castSucc := by
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    rw [Fin.sum_univ_succ, hz, mul_zero, zero_add]
    exact sum_congr rfl (fun k _ => by rw [hlt])
  show ∑ k, u k * (Q k - w (∑ j ∈ univ.filter (· < k), p j))
      = u (Fin.last K) + ∑ k : Fin K, (u k.castSucc - u k.succ) * Q k.castSucc
  rw [e1, Fin.sum_univ_castSucc (fun k => u k * Q k), hlast]
  simp only [sub_mul, sum_sub_distrib]
  ring

/-- linearity of the value in the weighting function -/
theorem V_mix (u : ι → ℝ) (w1 w2 : ℝ → ℝ) (a b : ℝ) (p : ι → ℝ) :
    V u (fun t => a * w1 t + b * w2 t) p = a * V u w1 p + b * V u w2 p := by
  unfold V
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun v _ => by ring)

/-- with `w = id` the value is expected utility -/
theorem V_id (u : ι → ℝ) (p : ι → ℝ) : V u (fun t => t) p = ∑ x, p x * u x := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := u) (t := univ.image u)
    (fun k _ => mem_image_of_mem _ (mem_univ k))]
  unfold V
  apply sum_congr rfl
  intro v _
  have hsplit : univ.filter (fun k => v ≤ u k)
      = univ.filter (fun k => u k = v) ∪ univ.filter (fun k => v < u k) := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_union, le_iff_lt_or_eq]
    rw [or_comm, eq_comm]
  have hdisj : Disjoint (univ.filter (fun k => u k = v)) (univ.filter (fun k => v < u k)) := by
    rw [disjoint_filter]; intro k _ h; rw [h]; exact lt_irrefl _
  rw [hsplit, sum_union hdisj, add_sub_cancel_right, mul_sum]
  apply sum_congr rfl
  intro k hk; rw [(mem_filter.mp hk).2, mul_comm]

end AggRDU

namespace AggT1
open AggRDU Finset
open scoped Topology

variable {n K : ℕ}

/-- regularity of a weighting function, with `a` its derivative on `(0,1)` -/
structure Reg (w a : ℝ → ℝ) : Prop where
  zero : w 0 = 0
  one : w 1 = 1
  cont : ContinuousOn w (Set.Icc 0 1)
  deriv : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt w (a s) s
  dcont : ContinuousOn a (Set.Ioo 0 1)
  pos : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 < a s

/-- gaps `d_k = u(x_k) - u(x_{k+1})` -/
def gap (u : Fin (K + 1) → ℝ) (k : Fin K) : ℝ := u k.castSucc - u k.succ

/-- condition (R) -/
def CondR (u : Fin n → Fin (K + 1) → ℝ) : Prop :=
  ∀ k : Fin K, Submodule.span ℝ ((fun j => fun i => gap (u i) j) '' {j | j ≠ k}) = ⊤

lemma R_inj {u : Fin n → Fin (K + 1) → ℝ} (hR : CondR u) (k : Fin K) (μ : Fin n → ℝ)
    (h : ∀ j, j ≠ k → ∑ i, μ i * gap (u i) j = 0) : μ = 0 := by
  have key : ∀ y ∈ Submodule.span ℝ ((fun j => fun i => gap (u i) j) '' {j | j ≠ k}),
      ∑ i, μ i * y i = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact h j hj
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, sum_add_distrib, hx, hy]
    | smul c x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show ∑ i, μ i * (c * x i) = c * ∑ i, μ i * x i from by
        rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring), hx, mul_zero]
  have := key μ (by rw [hR k]; trivial)
  funext i
  have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (μ i))).mp this i (mem_univ _)
  exact mul_self_eq_zero.mp h0

/-- decumulative probabilities `P_k` -/
def cum (p : Fin (K + 1) → ℝ) (k : Fin K) : ℝ := ∑ j ∈ univ.filter (· ≤ k.castSucc), p j

lemma cum_mem (p : Fin (K + 1) → ℝ) (hp : IsLottery p) (k : Fin K) : cum p k ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg (fun j _ => hp.1 j), by
    rw [← hp.2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp.1 j)⟩

/-- the open chamber `0 < P_1 < … < P_K < 1` -/
def Int (K : ℕ) : Set (Fin K → ℝ) := {P | StrictMono P ∧ ∀ k, P k ∈ Set.Ioo (0:ℝ) 1}

lemma isOpen_Int : IsOpen (Int K) := by
  have e : Int K = (⋂ a : Fin K, ⋂ b : Fin K, ⋂ _ : a < b, {P : Fin K → ℝ | P a < P b})
      ∩ ⋂ k : Fin K, (fun P : Fin K → ℝ => P k) ⁻¹' Set.Ioo 0 1 := by
    ext P
    simp only [Int, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
    exact Iff.rfl
  rw [e]
  refine IsOpen.inter ?_ ?_
  · refine isOpen_iInter_of_finite (fun a => isOpen_iInter_of_finite (fun b =>
      isOpen_iInter_of_finite (fun _ => isOpen_lt (continuous_apply a) (continuous_apply b))))
  · exact isOpen_iInter_of_finite (fun k => isOpen_Ioo.preimage (continuous_apply k))

/-- every point of the chamber is the decumulative vector of a lottery -/
lemma exists_lot (P : Fin K → ℝ) (hP : P ∈ Int K) :
    ∃ p : Fin (K + 1) → ℝ, IsLottery p ∧ cum p = P := by
  set C : ℕ → ℝ := fun j => if j = 0 then 0 else if h : j - 1 < K then P ⟨j - 1, h⟩ else 1 with hC
  have C0 : C 0 = 0 := by simp [hC]
  have Cs : ∀ (k : ℕ) (h : k < K), C (k + 1) = P ⟨k, h⟩ := by
    intro k h; simp [hC, h]
  have CK : C (K + 1) = 1 := by simp [hC]
  have mono : ∀ j, j < K + 1 → C j ≤ C (j + 1) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      rw [C0]
      rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK; rw [CK]; norm_num
      · rw [Cs 0 hK]; exact (hP.2 _).1.le
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : i < K := by omega
      rw [Cs i hi]
      by_cases h2 : i + 1 < K
      · rw [Cs _ h2]; exact (hP.1 (show (⟨i, hi⟩ : Fin K) < ⟨i + 1, h2⟩ from Nat.lt_succ_self i)).le
      · have : i + 1 + 1 = K + 1 := by omega
        rw [this, CK]; exact (hP.2 _).2.le
  set p : Fin (K + 1) → ℝ := fun x => C (x.val + 1) - C x.val with hp
  have tele : ∀ m, m ≤ K + 1 → ∑ j ∈ univ.filter (fun j : Fin (K+1) => j.val < m), p j = C m := by
    intro m hm
    have : ∑ j ∈ univ.filter (fun j : Fin (K+1) => j.val < m), p j
        = ∑ i ∈ range m, (C (i + 1) - C i) := by
      refine sum_bij (fun a _ => a.val) (fun a ha => ?_) (fun a _ b _ h => Fin.ext h)
        (fun b hb => ?_) (fun a _ => rfl)
      · exact mem_range.mpr (mem_filter.mp ha).2
      · have hb' := mem_range.mp hb
        exact ⟨⟨b, by omega⟩, mem_filter.mpr ⟨mem_univ _, hb'⟩, rfl⟩
    rw [this, sum_range_sub C, C0, sub_zero]
  refine ⟨p, ⟨fun x => sub_nonneg.mpr (mono x.val x.isLt), ?_⟩, ?_⟩
  · have := tele (K + 1) le_rfl
    rw [filter_true_of_mem (fun a _ => a.isLt), CK] at this
    exact this
  · funext k
    have := tele (k.val + 1) (by have := k.isLt; omega)
    rw [Cs k.val k.isLt] at this
    unfold cum
    rw [← this]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_castSucc, Nat.lt_succ_iff]

/-- value as a function of the decumulative vector -/
def Phi (u : Fin (K + 1) → ℝ) (w : ℝ → ℝ) (P : Fin K → ℝ) : ℝ :=
  u (Fin.last K) + ∑ k, gap u k * w (P k)

lemma V_eq_Phi (u : Fin (K + 1) → ℝ) (hu : StrictAnti u) (w : ℝ → ℝ) (h0 : w 0 = 0) (h1 : w 1 = 1)
    (p : Fin (K + 1) → ℝ) (hp : IsLottery p) : V u w p = Phi u w (cum p) :=
  V_gaps u hu.antitone w h0 h1 p hp.2

/-- derivative of `P ↦ c + ∑ e_k w(P_k)` -/
noncomputable def dPhi (e : Fin K → ℝ) (a : ℝ → ℝ) (P : Fin K → ℝ) : (Fin K → ℝ) →L[ℝ] ℝ :=
  ∑ k, (e k * a (P k)) • ContinuousLinearMap.proj k

lemma dPhi_apply (e : Fin K → ℝ) (a : ℝ → ℝ) (P v : Fin K → ℝ) :
    dPhi e a P v = ∑ k, e k * a (P k) * v k := by
  simp [dPhi]

lemma dPhi_single (e : Fin K → ℝ) (a : ℝ → ℝ) (P : Fin K → ℝ) (k : Fin K) :
    dPhi e a P (Pi.single k 1) = e k * a (P k) := by
  rw [dPhi_apply, sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma strict_Phi {w a : ℝ → ℝ} (hw : Reg w a) (c : ℝ) (e : Fin K → ℝ) (P : Fin K → ℝ)
    (hP : P ∈ Int K) :
    HasStrictFDerivAt (fun Q : Fin K → ℝ => c + ∑ k, e k * w (Q k)) (dPhi e a P) P := by
  refine HasStrictFDerivAt.const_add c ?_
  unfold dPhi
  refine HasStrictFDerivAt.fun_sum (fun k _ => ?_)
  have hs : HasStrictDerivAt w (a (P k)) (P k) := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := a) ?_
      (hw.dcont.continuousAt (isOpen_Ioo.mem_nhds (hP.2 k)))
    filter_upwards [isOpen_Ioo.mem_nhds (hP.2 k)] with y hy using hw.deriv y hy
  have h2 : HasStrictFDerivAt (fun Q : Fin K → ℝ => Q k) (ContinuousLinearMap.proj k) P :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k).hasStrictFDerivAt
  have h3 := (hs.comp_hasStrictFDerivAt P h2).const_mul (e k)
  rw [smul_smul] at h3
  exact h3

section engine
variable (u : Fin n → Fin (K + 1) → ℝ) (w a : Fin n → ℝ → ℝ)

/-- the map `P ↦ (V_1,…,V_n)` and its derivative -/
def F (P : Fin K → ℝ) : Fin n → ℝ := fun i => Phi (u i) (w i) P

noncomputable def dF (P : Fin K → ℝ) : (Fin K → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => dPhi (gap (u i)) (a i) P)

variable {u w a}

lemma strict_F (hw : ∀ i, Reg (w i) (a i)) (P : Fin K → ℝ) (hP : P ∈ Int K) :
    HasStrictFDerivAt (F u w) (dF u a P) P :=
  hasStrictFDerivAt_pi.mpr (fun i => strict_Phi (hw i) _ _ P hP)

/-- the Jacobian has full row rank -/
def FullRank (P : Fin K → ℝ) : Prop :=
  ∀ μ : Fin n → ℝ, (∀ k, ∑ i, μ i * (gap (u i) k * a i (P k)) = 0) → μ = 0

lemma dF_surj (P : Fin K → ℝ) (h : FullRank (u := u) (a := a) P) :
    LinearMap.range (dF u a P : (Fin K → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = ⊤ := by
  by_contra hc
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hc)
  have expand : ∀ y : Fin n → ℝ, f y = ∑ i, y i * f (Pi.single i 1) := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ' y]
    rw [map_sum]
    exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
  have : (fun i => f (Pi.single i 1)) = 0 := by
    apply h
    intro k
    have h1 : f (dF u a P (Pi.single k 1)) = 0 := LinearMap.mem_ker.mp (hf ⟨Pi.single k 1, rfl⟩)
    rw [expand] at h1
    rw [← h1]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_comm]
    congr 1
    exact (dPhi_single _ _ _ _).symm
  apply hf0
  refine LinearMap.ext (fun y => ?_)
  rw [expand]
  simp [fun i => congrFun this i]

/-- gradient equations of the society at `P` with multipliers `lam` -/
def Sol (u : Fin n → Fin (K + 1) → ℝ) (a : Fin n → ℝ → ℝ) (D : Fin K → ℝ) (a0 : ℝ → ℝ)
    (P : Fin K → ℝ) (lam : Fin n → ℝ) : Prop :=
  ∀ k, D k * a0 (P k) = ∑ i, lam i * (gap (u i) k * a i (P k))

/-- supplement Lemma grad -/
lemma grad (hw : ∀ i, Reg (w i) (a i)) {w0 a0 : ℝ → ℝ} (h0 : Reg w0 a0) (c : ℝ) (D : Fin K → ℝ)
    (PI : ∀ P ∈ Int K, ∀ Q ∈ Int K, F u w P = F u w Q →
      c + ∑ k, D k * w0 (P k) = c + ∑ k, D k * w0 (Q k))
    (P : Fin K → ℝ) (hP : P ∈ Int K) (hr : FullRank (u := u) (a := a) P) :
    ∃ lam, Sol u a D a0 P lam := by
  set G : (Fin K → ℝ) → ℝ := fun Q => c + ∑ k, D k * w0 (Q k) with hG
  set L := (dF u a P : (Fin K → ℝ) →ₗ[ℝ] (Fin n → ℝ)) with hL
  set M := (dPhi D a0 P : (Fin K → ℝ) →ₗ[ℝ] ℝ) with hM
  have surj := dF_surj (u := u) (a := a) P hr
  have ker : ∀ v, L v = 0 → M v = 0 := by
    intro v hv
    by_contra hMv
    have s2 : LinearMap.range ((dF u a P).prod (dPhi D a0 P) :
        (Fin K → ℝ) →ₗ[ℝ] (Fin n → ℝ) × ℝ) = ⊤ := by
      rw [LinearMap.range_eq_top]
      rintro ⟨y, z⟩
      obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp surj y
      refine ⟨x + ((z - M x) / M v) • v, ?_⟩
      show (L (x + ((z - M x) / M v) • v), M (x + ((z - M x) / M v) • v)) = (y, z)
      rw [map_add, map_add, map_smul, map_smul, hv, smul_zero, add_zero, hx, smul_eq_mul,
        div_mul_cancel₀ _ hMv, add_sub_cancel]
    have hs := (strict_F (u := u) hw P hP).prodMk (strict_Phi h0 c D P hP)
    have himg : (fun Q => (F u w Q, G Q)) '' Int K ∈ 𝓝 (F u w P, G P) := by
      rw [← hs.map_nhds_eq_of_surj s2]
      exact Filter.image_mem_map (isOpen_Int.mem_nhds hP)
    have : ∀ᶠ τ in 𝓝 (0:ℝ), (F u w P, G P + τ) ∈ (fun Q => (F u w Q, G Q)) '' Int K := by
      have cont : Continuous (fun τ : ℝ => (F u w P, G P + τ)) := by fun_prop
      have := cont.tendsto 0
      simp only [add_zero] at this
      exact this himg
    obtain ⟨τ, hτm, hτ⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Set.Ioi (0:ℝ))).exists
    obtain ⟨Q, hQ, hQe⟩ := hτm
    have e1 := congrArg Prod.fst hQe
    have e2 := congrArg Prod.snd hQe
    simp only at e1 e2
    have := PI P hP Q hQ e1.symm
    have e3 : G Q = G P := this.symm
    have : (0:ℝ) < τ := hτ
    linarith
  obtain ⟨g, hg⟩ := L.exists_rightInverse_of_surjective surj
  have fac : ∀ x, M x = M (g (L x)) := by
    intro x
    have : L (x - g (L x)) = 0 := by
      have : L (g (L x)) = L x := LinearMap.congr_fun hg (L x)
      rw [map_sub, this, sub_self]
    have := ker _ this
    rw [map_sub] at this
    exact sub_eq_zero.mp this
  refine ⟨fun i => M (g (Pi.single i 1)), fun k => ?_⟩
  have h1 : M (Pi.single k 1) = D k * a0 (P k) := dPhi_single _ _ _ _
  rw [← h1, fac]
  conv_lhs => rw [pi_eq_sum_univ' (L (Pi.single k 1))]
  rw [map_sum, map_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  congr 1
  exact dPhi_single _ _ _ _

/-- around the diagonal point `t` all the punctured Jacobians have full rank (uses (R)) -/
lemma good_nbhd (hw : ∀ i, Reg (w i) (a i)) (hR : CondR u) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ δ > 0, δ ≤ t ∧ δ ≤ 1 - t ∧ ∀ P : Fin K → ℝ, (∀ k, |P k - t| < δ) → ∀ j : Fin K,
      ∀ μ : Fin n → ℝ, (∀ k, k ≠ j → ∑ i, μ i * (gap (u i) k * a i (P k)) = 0) → μ = 0 := by
  set f : Fin K → (Fin K → ℝ) → Fin n → Fin K → ℝ :=
    fun j P i k => if k = j then 0 else gap (u i) k * a i (P k) with hf
  have sumf : ∀ (j : Fin K) (P : Fin K → ℝ) (μ : Fin n → ℝ) (k : Fin K),
      (∑ i, μ i • f j P i) k = if k = j then 0 else ∑ i, μ i * (gap (u i) k * a i (P k)) := by
    intro j P μ k
    rw [Finset.sum_apply]
    split_ifs with h
    · exact sum_eq_zero (fun i _ => by simp [hf, h])
    · exact sum_congr rfl (fun i _ => by simp [hf, h])
  have li : ∀ j, LinearIndependent ℝ (f j (fun _ => t)) := by
    intro j
    rw [Fintype.linearIndependent_iff]
    intro μ hμ
    have h2 : (fun i => μ i * a i t) = 0 := by
      apply R_inj hR j
      intro k hk
      have := congrFun hμ k
      rw [sumf, if_neg hk] at this
      rw [Pi.zero_apply] at this
      rw [← this]
      exact sum_congr rfl (fun i _ => by ring)
    intro i
    rcases mul_eq_zero.mp (congrFun h2 i) with h | h
    · exact h
    · exact absurd h ((hw i).pos t ht).ne'
  have ev : ∀ᶠ P in 𝓝 (fun _ : Fin K => t), ∀ j, LinearIndependent ℝ (f j P) := by
    rw [Filter.eventually_all]
    intro j
    have cont : ContinuousAt (f j) (fun _ => t) := by
      refine continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (fun k => ?_))
      simp only [hf]
      split_ifs
      · exact continuousAt_const
      · refine continuousAt_const.mul ?_
        have h1 : ContinuousAt (a i) t := (hw i).dcont.continuousAt (isOpen_Ioo.mem_nhds ht)
        exact ContinuousAt.comp (g := a i) (f := fun P : Fin K → ℝ => P k) h1
          (continuous_apply k).continuousAt
    exact cont.eventually_mem (isOpen_setOf_linearIndependent.mem_nhds (li j))
  obtain ⟨δ, δpos, hδ⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨min δ (min t (1 - t)), lt_min δpos (lt_min ht.1 (by linarith [ht.2])),
    le_trans (min_le_right _ _) (min_le_left _ _), le_trans (min_le_right _ _) (min_le_right _ _),
    fun P hP j μ hμ => ?_⟩
  have hd : dist P (fun _ => t) < δ := by
    rw [dist_pi_lt_iff δpos]
    intro k
    exact lt_of_lt_of_le (hP k) (min_le_left _ _)
  have l := hδ hd j
  rw [Fintype.linearIndependent_iff] at l
  funext i
  refine l μ ?_ i
  funext k
  rw [sumf]
  split_ifs with h
  · rfl
  · exact hμ k h

/-- Steps 1-4 of the supplement's proof of Theorem T1: from Pareto indifference on the open
chamber one gets the coefficients `β` and equality of the weighting functions; also a point at
which the Jacobian has full rank. -/
theorem engine (hK : 0 < K) (hw : ∀ i, Reg (w i) (a i)) {w0 a0 : ℝ → ℝ} (h0 : Reg w0 a0)
    (hR : CondR u) (c : ℝ) (D : Fin K → ℝ)
    (PI : ∀ P ∈ Int K, ∀ Q ∈ Int K, F u w P = F u w Q →
      c + ∑ k, D k * w0 (P k) = c + ∑ k, D k * w0 (Q k)) :
    ∃ β : Fin n → ℝ, (∀ k, D k = ∑ i, β i * gap (u i) k) ∧
      (∀ i, β i ≠ 0 → Set.EqOn (w i) w0 (Set.Icc 0 1)) ∧
      ∃ P ∈ Int K, FullRank (u := u) (a := a) P := by
  have k0 : Fin K := ⟨0, hK⟩
  -- a point of the chamber near `t` through a prescribed value `s` in coordinate `k`
  have through : ∀ t δ : ℝ, 0 < δ → δ ≤ t → δ ≤ 1 - t → ∀ s, |s - t| < δ → ∀ k : Fin K,
      ∃ P : Fin K → ℝ, P ∈ Int K ∧ (∀ j, |P j - t| < δ) ∧ P k = s := by
    intro t δ δpos h1 h2 s hs k
    set h := (δ - |s - t|) / (K + 1) with hh
    have hpos : 0 < h := div_pos (by linarith) (by positivity)
    have hK1 : h * (K + 1) = δ - |s - t| := by rw [hh]; field_simp
    set P : Fin K → ℝ := fun j => s + ((j.val : ℝ) - k.val) * h with hP
    have near : ∀ j, |P j - t| < δ := by
      intro j
      have hj : |((j.val : ℝ) - k.val)| ≤ K := by
        have a1 : (j.val : ℝ) ≤ K := by exact_mod_cast j.isLt.le
        have a2 : (k.val : ℝ) ≤ K := by exact_mod_cast k.isLt.le
        rw [abs_le]
        constructor <;> linarith [(Nat.cast_nonneg j.val : (0:ℝ) ≤ j.val),
          (Nat.cast_nonneg k.val : (0:ℝ) ≤ k.val)]
      have e : P j - t = (s - t) + ((j.val : ℝ) - k.val) * h := by simp only [hP]; ring
      rw [e]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_pos hpos]
      have := mul_le_mul_of_nonneg_right hj hpos.le
      nlinarith
    refine ⟨P, ⟨fun x y hxy => ?_, fun j => ?_⟩, near, by simp [hP]⟩
    · have : (x.val : ℝ) < y.val := by exact_mod_cast hxy
      have := mul_lt_mul_of_pos_right (sub_lt_sub_right this (k.val : ℝ)) hpos
      simp only [hP]; linarith
    · have := abs_lt.mp (near j)
      exact ⟨by linarith, by linarith⟩
  -- Steps 1-3
  have local_ : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ δ > 0, δ ≤ t ∧ δ ≤ 1 - t ∧ ∃ lam : Fin n → ℝ,
      (∀ s, |s - t| < δ → ∀ k, D k * a0 s = ∑ i, lam i * (gap (u i) k * a i s)) ∧
      ∃ P ∈ Int K, FullRank (u := u) (a := a) P := by
    intro t ht
    obtain ⟨δ, δpos, h1, h2, hg⟩ := good_nbhd hw hR t ht
    set Gt : Set (Fin K → ℝ) := {P | StrictMono P ∧ ∀ k, |P k - t| < δ} with hGt
    have inInt : ∀ P ∈ Gt, P ∈ Int K := by
      intro P hP
      refine ⟨hP.1, fun k => ?_⟩
      have := abs_lt.mp (hP.2 k)
      exact ⟨by linarith, by linarith⟩
    have full : ∀ P ∈ Gt, FullRank (u := u) (a := a) P := fun P hP μ hμ =>
      hg P hP.2 k0 μ (fun k _ => hμ k)
    have sol : ∀ P ∈ Gt, ∃ lam, Sol u a D a0 P lam := fun P hP =>
      grad hw h0 c D PI P (inInt P hP) (full P hP)
    have uniq1 : ∀ P ∈ Gt, ∀ Q : Fin K → ℝ, ∀ j : Fin K, (∀ k, k ≠ j → P k = Q k) →
        ∀ l1 l2, Sol u a D a0 P l1 → Sol u a D a0 Q l2 → l1 = l2 := by
      intro P hP Q j hPQ l1 l2 s1 s2
      have : (fun i => l1 i - l2 i) = 0 := by
        apply hg P hP.2 j
        intro k hk
        have e1 := s1 k
        have e2 := s2 k
        rw [← hPQ k hk] at e2
        simp only [sub_mul, sum_sub_distrib]
        rw [← e1, ← e2, sub_self]
      funext i
      exact sub_eq_zero.mp (congrFun this i)
    -- from `P` to a coordinatewise larger point, one coordinate at a time
    have up : ∀ P ∈ Gt, ∀ M ∈ Gt, (∀ k, P k ≤ M k) → ∀ l1 l2, Sol u a D a0 P l1 →
        Sol u a D a0 M l2 → l1 = l2 := by
      intro P hP M hM hle l1 l2 s1 s2
      set H : ℕ → Fin K → ℝ := fun r k => if K - r ≤ k.val then M k else P k with hH
      have mem : ∀ r, H r ∈ Gt := by
        intro r
        refine ⟨fun x y hxy => ?_, fun k => ?_⟩
        · have hv : x.val < y.val := hxy
          simp only [hH]
          split_ifs with a1 a2 a2
          · exact hM.1 hxy
          · omega
          · exact lt_of_lt_of_le (hP.1 hxy) (hle y)
          · exact hP.1 hxy
        · simp only [hH]; split_ifs
          exacts [hM.2 k, hP.2 k]
      have ind : ∀ r, r ≤ K → ∀ l, Sol u a D a0 (H r) l → l1 = l := by
        intro r
        induction r with
        | zero =>
          intro _ l hl
          have e : H 0 = P := by
            funext k; simp only [hH, Nat.sub_zero]; rw [if_neg (not_le.mpr k.isLt)]
          rw [e] at hl
          exact uniq1 P hP P k0 (fun _ _ => rfl) l1 l s1 hl
        | succ r ih =>
          intro hr l hl
          obtain ⟨l', hl'⟩ := sol (H r) (mem r)
          have e1 := ih (by omega) l' hl'
          rw [e1]
          refine uniq1 (H r) (mem r) (H (r + 1)) ⟨K - (r + 1), by omega⟩ (fun k hk => ?_) l' l hl' hl
          have : k.val ≠ K - (r + 1) := fun h => hk (Fin.ext h)
          simp only [hH]
          split_ifs <;> first | rfl | (exfalso; omega)
      have e : H K = M := by
        funext k; simp [hH]
      exact ind K le_rfl l2 (by rw [e]; exact s2)
    have all : ∀ P ∈ Gt, ∀ Q ∈ Gt, ∀ l1 l2, Sol u a D a0 P l1 → Sol u a D a0 Q l2 → l1 = l2 := by
      intro P hP Q hQ l1 l2 s1 s2
      have hM : (fun k => max (P k) (Q k)) ∈ Gt := by
        refine ⟨fun x y hxy => max_lt_max (hP.1 hxy) (hQ.1 hxy), fun k => ?_⟩
        rcases max_choice (P k) (Q k) with h | h <;> simp only [h]
        exacts [hP.2 k, hQ.2 k]
      obtain ⟨lM, sM⟩ := sol _ hM
      rw [up P hP _ hM (fun k => le_max_left _ _) l1 lM s1 sM,
        up Q hQ _ hM (fun k => le_max_right _ _) l2 lM s2 sM]
    obtain ⟨P0, hP0i, hP0n, -⟩ := through t δ δpos h1 h2 t (by simpa using δpos) k0
    have hP0 : P0 ∈ Gt := ⟨hP0i.1, hP0n⟩
    obtain ⟨lam, hlam⟩ := sol P0 hP0
    refine ⟨δ, δpos, h1, h2, lam, fun s hs k => ?_, P0, inInt _ hP0, full _ hP0⟩
    obtain ⟨P, hPi, hPn, hPk⟩ := through t δ δpos h1 h2 s hs k
    have hP : P ∈ Gt := ⟨hPi.1, hPn⟩
    obtain ⟨l, hl⟩ := sol P hP
    have := all P hP P0 hP0 l lam hl hlam
    rw [this] at hl
    rw [← hPk]; exact hl k
  -- the coefficients
  have half : (1/2 : ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  obtain ⟨δ, δpos, -, -, lam, hlam, P1, hP1, hP1r⟩ := local_ _ half
  have a0pos := h0.pos _ half
  set β : Fin n → ℝ := fun i => lam i * a i (1/2) / a0 (1/2) with hβ
  have hD : ∀ k, D k = ∑ i, β i * gap (u i) k := by
    intro k
    have := hlam (1/2) (by simpa using δpos) k
    have e : ∑ i, β i * gap (u i) k
        = (∑ i, lam i * (gap (u i) k * a i (1/2))) / a0 (1/2) := by
      rw [sum_div]
      exact sum_congr rfl (fun i _ => by simp only [hβ]; ring)
    rw [e, ← this, mul_div_cancel_right₀ _ a0pos.ne']
  refine ⟨β, hD, fun i hi => ?_, P1, hP1, hP1r⟩
  -- Step 4
  have coef : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ δ > 0, δ ≤ t ∧ δ ≤ 1 - t ∧ ∃ lam : Fin n → ℝ,
      ∀ s, |s - t| < δ → lam i * a i s = β i * a0 s := by
    intro t ht
    obtain ⟨δ, δpos, h1, h2, lam, hlam, -⟩ := local_ t ht
    refine ⟨δ, δpos, h1, h2, lam, fun s hs => ?_⟩
    have : (fun i => lam i * a i s - β i * a0 s) = 0 := by
      apply R_inj hR k0
      intro k _
      have e1 := hlam s hs k
      have e2 : ∑ i, β i * a0 s * gap (u i) k = D k * a0 s := by
        rw [hD k, sum_mul]
        exact sum_congr rfl (fun i _ => by ring)
      have e3 : ∑ i, lam i * a i s * gap (u i) k = D k * a0 s := by
        rw [e1]
        exact sum_congr rfl (fun i _ => by ring)
      simp only [sub_mul, sum_sub_distrib]
      rw [e2, e3, sub_self]
    exact sub_eq_zero.mp (congrFun this i)
  set r : ℝ → ℝ := fun s => a i s / a0 s with hr
  have rloc : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt r 0 t := by
    intro t ht
    obtain ⟨δ, δpos, h1, h2, lam, h⟩ := coef t ht
    have lne : lam i ≠ 0 := by
      intro hz
      have := h t (by simpa using δpos)
      rw [hz, zero_mul] at this
      exact (mul_ne_zero hi (h0.pos t ht).ne') this.symm
    have : r =ᶠ[𝓝 t] fun _ => β i / lam i := by
      refine Metric.eventually_nhds_iff.mpr ⟨δ, δpos, fun s hs => ?_⟩
      rw [Real.dist_eq] at hs
      have e := h s hs
      have hs01 : s ∈ Set.Ioo (0:ℝ) 1 := by
        have := abs_lt.mp hs
        exact ⟨by linarith, by linarith⟩
      have := (h0.pos s hs01).ne'
      simp only [hr]
      rw [div_eq_div_iff this lne, mul_comm]
      exact e
    exact (hasDerivAt_const t (β i / lam i)).congr_of_eventuallyEq this
  have rconst : ∀ s ∈ Set.Ioo (0:ℝ) 1, r s = r (1/2) := by
    intro s hs
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (rloc t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (rloc t ht).deriv) hs half
  set κ := r (1/2) with hκ
  set g : ℝ → ℝ := fun s => w i s - κ * w0 s with hg
  have gd : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g 0 s := by
    intro s hs
    have := ((hw i).deriv s hs).sub ((h0.deriv s hs).const_mul κ)
    refine this.congr_deriv ?_
    have e := rconst s hs
    have h0s := (h0.pos s hs).ne'
    have : a i s = κ * a0 s := by
      rw [← e]; simp only [hr]; rw [div_mul_cancel₀ _ h0s]
    rw [this, sub_self]
  have gconst : Set.EqOn g (fun _ => g (1/2)) (Set.Ioo 0 1) := by
    intro s hs
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (gd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (gd t ht).deriv) hs half
  have gc : ContinuousOn g (Set.Icc 0 1) := (hw i).cont.sub (continuousOn_const.mul h0.cont)
  have gI : Set.EqOn g (fun _ => g (1/2)) (Set.Icc 0 1) :=
    gconst.of_subset_closure gc continuousOn_const Set.Ioo_subset_Icc_self
      (by rw [closure_Ioo (zero_ne_one)])
  have g0 : g 0 = 0 := by simp [hg, (hw i).zero, h0.zero]
  have c0 : g (1/2) = 0 := by rw [← g0]; exact (gI (Set.left_mem_Icc.mpr zero_le_one)).symm
  have κ1 : κ = 1 := by
    have := gI (Set.right_mem_Icc.mpr zero_le_one)
    simp only [c0] at this
    simp only [hg, (hw i).one, h0.one, mul_one] at this
    linarith
  intro s hs
  have := gI hs
  simp only [c0] at this
  simp only [hg, κ1, one_mul] at this
  linarith

end engine

/-! ## the theorems -/

lemma util_of_gaps (u : Fin n → Fin (K + 1) → ℝ) (u0 : Fin (K + 1) → ℝ) (β : Fin n → ℝ)
    (h : ∀ k, gap u0 k = ∑ i, β i * gap (u i) k) :
    ∀ x, u0 x = ∑ i, β i * u i x + (u0 (Fin.last K) - ∑ i, β i * u i (Fin.last K)) := by
  intro x
  induction x using Fin.reverseInduction with
  | last => ring
  | cast k ih =>
    have := h k
    unfold gap at this
    simp only [mul_sub, sum_sub_distrib] at this
    linarith

lemma gaps_of_util (u : Fin n → Fin (K + 1) → ℝ) (u0 : Fin (K + 1) → ℝ) (β : Fin n → ℝ) (b : ℝ)
    (h : ∀ x, u0 x = ∑ i, β i * u i x + b) : ∀ k, gap u0 k = ∑ i, β i * gap (u i) k := by
  intro k
  unfold gap
  rw [h, h]
  simp only [mul_sub, sum_sub_distrib]
  ring

section thm
variable {u : Fin n → Fin (K + 1) → ℝ} {w a : Fin n → ℝ → ℝ} {u0 : Fin (K + 1) → ℝ} {w0 a0 : ℝ → ℝ}

/-- the sufficiency computation: `V_0 = ∑ β_i V_i + b` on all lotteries -/
lemma identity (hu : ∀ i, StrictAnti (u i)) (hu0 : StrictAnti u0) (hw : ∀ i, Reg (w i) (a i))
    (h0 : Reg w0 a0) (β : Fin n → ℝ) (b : ℝ) (hb : ∀ x, u0 x = ∑ i, β i * u i x + b)
    (hww : ∀ i, β i ≠ 0 → Set.EqOn (w i) w0 (Set.Icc 0 1))
    (p : Fin (K + 1) → ℝ) (hp : IsLottery p) :
    V u0 w0 p = ∑ i, β i * V (u i) (w i) p + b := by
  rw [V_eq_Phi u0 hu0 w0 h0.zero h0.one p hp]
  have e : ∑ i, β i * V (u i) (w i) p
      = ∑ i, β i * u i (Fin.last K) + ∑ i, ∑ k, β i * (gap (u i) k * w0 (cum p k)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [V_eq_Phi (u i) (hu i) (w i) (hw i).zero (hw i).one p hp]
    unfold Phi
    rw [mul_add, mul_sum]
    congr 1
    refine sum_congr rfl (fun k _ => ?_)
    by_cases h : β i = 0
    · rw [h]; ring
    · rw [hww i h (cum_mem p hp k)]
  rw [e, sum_comm]
  unfold Phi
  have e2 : ∑ k, gap u0 k * w0 (cum p k)
      = ∑ k, ∑ i, β i * (gap (u i) k * w0 (cum p k)) := by
    refine sum_congr rfl (fun k _ => ?_)
    rw [gaps_of_util u u0 β b hb k, sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  rw [e2, hb]; ring

/-- Pareto indifference on lotteries gives it in chamber coordinates -/
lemma PI_chamber (hu : ∀ i, StrictAnti (u i)) (hu0 : StrictAnti u0) (hw : ∀ i, Reg (w i) (a i))
    (h0 : Reg w0 a0)
    (PI : ∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) p = V (u i) (w i) q) →
      V u0 w0 p = V u0 w0 q) :
    ∀ P ∈ Int K, ∀ Q ∈ Int K, F u w P = F u w Q →
      u0 (Fin.last K) + ∑ k, gap u0 k * w0 (P k) = u0 (Fin.last K) + ∑ k, gap u0 k * w0 (Q k) := by
  intro P hP Q hQ h
  obtain ⟨p, hp, rfl⟩ := exists_lot P hP
  obtain ⟨q, hq, rfl⟩ := exists_lot Q hQ
  have := PI p q hp hq (fun i => by
    rw [V_eq_Phi (u i) (hu i) (w i) (hw i).zero (hw i).one p hp,
      V_eq_Phi (u i) (hu i) (w i) (hw i).zero (hw i).one q hq]
    exact congrFun h i)
  rw [V_eq_Phi u0 hu0 w0 h0.zero h0.one p hp, V_eq_Phi u0 hu0 w0 h0.zero h0.one q hq] at this
  exact this

/-- uniqueness of the weights (rows of the gap matrix are independent) -/
lemma rep_unique (hK : 0 < K) (hR : CondR u) (β γ : Fin n → ℝ) (b c : ℝ)
    (h1 : ∀ x, u0 x = ∑ i, β i * u i x + b) (h2 : ∀ x, u0 x = ∑ i, γ i * u i x + c) : β = γ := by
  have : (fun i => β i - γ i) = 0 := by
    apply R_inj hR ⟨0, hK⟩
    intro k _
    simp only [sub_mul, sum_sub_distrib]
    rw [← gaps_of_util u u0 β b h1 k, ← gaps_of_util u u0 γ c h2 k, sub_self]
  funext i
  exact sub_eq_zero.mp (congrFun this i)

/-- agg:prop:PI (i) -/
theorem PI_i (hK : 0 < K) (hu : ∀ i, StrictAnti (u i)) (hu0 : StrictAnti u0)
    (hw : ∀ i, Reg (w i) (a i)) (h0 : Reg w0 a0) (hR : CondR u) :
    (∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) p = V (u i) (w i) q) →
        V u0 w0 p = V u0 w0 q) ↔
    ∃ (β : Fin n → ℝ) (b : ℝ),
      (∀ p, IsLottery p → V u0 w0 p = ∑ i, β i * V (u i) (w i) p + b) ∧
      (∀ i, β i ≠ 0 → Set.EqOn (w i) w0 (Set.Icc 0 1)) := by
  constructor
  · intro PI
    obtain ⟨β, hD, hww, -⟩ := engine hK hw h0 hR _ _ (PI_chamber hu hu0 hw h0 PI)
    exact ⟨β, _, identity hu hu0 hw h0 β _ (util_of_gaps u u0 β hD) hww, hww⟩
  · rintro ⟨β, b, h, -⟩ p q hp hq hi
    rw [h p hp, h q hq]
    simp only [hi]

/-- agg:thm:T1 (a) -/
theorem T1a (hK : 0 < K) (hu : ∀ i, StrictAnti (u i)) (hw : ∀ i, Reg (w i) (a i))
    (h0 : Reg w0 a0) (hR : CondR u) :
    ((∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) p = V (u i) (w i) q) →
        V u0 w0 p = V u0 w0 q) ∧
     (∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) q < V (u i) (w i) p) →
        V u0 w0 q < V u0 w0 p)) ↔
    ∃ (β : Fin n → ℝ) (b : ℝ), (∀ i, 0 ≤ β i) ∧ β ≠ 0 ∧ (∀ x, u0 x = ∑ i, β i * u i x + b) ∧
      (∀ i, 0 < β i → Set.EqOn (w i) w0 (Set.Icc 0 1)) := by
  constructor
  · rintro ⟨PI, WP⟩
    -- society's ranking (WP on sure lotteries)
    have dirac : ∀ (z : Fin (K+1) → ℝ) (v : ℝ → ℝ), v 0 = 0 → v 1 = 1 → ∀ x,
        V z v (fun y => if y = x then 1 else 0) = z x := by
      intro z v v0 v1 x
      classical
      unfold V
      have s : ∀ (S : Finset (Fin (K+1))), ∑ y ∈ S, (if y = x then (1:ℝ) else 0)
          = if x ∈ S then 1 else 0 := fun S => sum_ite_eq' S x (fun _ => 1)
      have : ∀ c ∈ univ.image z,
          c * (v (∑ y ∈ univ.filter (fun y => c ≤ z y), if y = x then (1:ℝ) else 0)
            - v (∑ y ∈ univ.filter (fun y => c < z y), if y = x then (1:ℝ) else 0))
          = if c = z x then c else 0 := by
        intro c _
        rw [s, s]
        simp only [mem_filter, mem_univ, true_and]
        rcases lt_trichotomy c (z x) with h | h | h
        · rw [if_pos h.le, if_pos h, if_neg h.ne, sub_self, mul_zero]
        · rw [if_pos h.le, if_neg (by rw [h]; exact lt_irrefl _), if_pos h, v1, v0]; ring
        · rw [if_neg (not_le.mpr h), if_neg (not_lt.mpr h.le), if_neg h.ne', sub_self, mul_zero]
      rw [sum_congr rfl this, sum_ite_eq', if_pos (mem_image_of_mem _ (mem_univ x))]
    have lot : ∀ x : Fin (K+1), IsLottery (fun y => if y = x then (1:ℝ) else 0) := by
      intro x
      refine ⟨fun y => ?_, by simp⟩
      show (0:ℝ) ≤ if y = x then 1 else 0
      split_ifs <;> norm_num
    have hu0 : StrictAnti u0 := by
      intro x y hxy
      have := WP _ _ (lot x) (lot y) (fun i => by
        rw [dirac _ _ (hw i).zero (hw i).one, dirac _ _ (hw i).zero (hw i).one]
        exact hu i hxy)
      rwa [dirac _ _ h0.zero h0.one, dirac _ _ h0.zero h0.one] at this
    obtain ⟨β, hD, hww, P0, hP0, hfull⟩ := engine hK hw h0 hR _ _ (PI_chamber hu hu0 hw h0 PI)
    have hb := util_of_gaps u u0 β hD
    have iden := identity hu hu0 hw h0 β _ hb hww
    have βne : β ≠ 0 := by
      intro h
      have h1 := hD ⟨0, hK⟩
      rw [h] at h1
      simp only [Pi.zero_apply, zero_mul, sum_const_zero] at h1
      have h2 : u0 (Fin.succ ⟨0, hK⟩) < u0 (Fin.castSucc ⟨0, hK⟩) := hu0 Fin.castSucc_lt_succ
      unfold gap at h1
      linarith
    refine ⟨β, _, fun l => ?_, βne, hb, fun i hi => hww i hi.ne'⟩
    -- Step 5
    by_contra hneg
    push Not at hneg
    set S := ∑ i, |β i| with hS
    have S0 : 0 ≤ S := sum_nonneg (fun _ _ => abs_nonneg _)
    set ε : ℝ := -β l / (2 * (S + 1)) with hε
    have εpos : 0 < ε := div_pos (by linarith) (by linarith)
    set v : Fin n → ℝ := fun i => if i = l then 1 else ε with hv
    have vpos : ∀ i, 0 < v i := fun i => by simp only [hv]; split_ifs <;> [norm_num; exact εpos]
    have βv : ∑ i, β i * v i < 0 := by
      have e : ∀ i, β i * v i ≤ ε * |β i| + (if i = l then β l else 0) := by
        intro i
        simp only [hv]
        split_ifs with h
        · rw [h, mul_one]
          have := mul_nonneg εpos.le (abs_nonneg (β l))
          linarith
        · rw [add_zero, mul_comm]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) εpos.le
      refine lt_of_le_of_lt (sum_le_sum (fun i _ => e i)) ?_
      rw [sum_add_distrib, ← mul_sum, ← hS, sum_ite_eq', if_pos (mem_univ _)]
      have : ε * (2 * (S + 1)) = -β l := by rw [hε]; field_simp
      nlinarith
    have himg : F u w '' Int K ∈ 𝓝 (F u w P0) := by
      rw [← (strict_F hw P0 hP0).map_nhds_eq_of_surj (dF_surj P0 hfull)]
      exact Filter.image_mem_map (isOpen_Int.mem_nhds hP0)
    have : ∀ᶠ τ in 𝓝 (0:ℝ), F u w P0 + τ • v ∈ F u w '' Int K := by
      have cont : Continuous (fun τ : ℝ => F u w P0 + τ • v) := by fun_prop
      have t := cont.tendsto 0
      simp only [zero_smul, add_zero] at t
      exact t himg
    obtain ⟨τ, ⟨Q, hQ, hQe⟩, hτ⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Set.Ioi (0:ℝ))).exists
    have τpos : (0:ℝ) < τ := hτ
    obtain ⟨p, hp, hpP⟩ := exists_lot P0 hP0
    obtain ⟨q, hq, hqQ⟩ := exists_lot Q hQ
    have val : ∀ i r, IsLottery r → V (u i) (w i) r = F u w (cum r) i := fun i r hr =>
      V_eq_Phi (u i) (hu i) (w i) (hw i).zero (hw i).one r hr
    have diff : ∀ i, V (u i) (w i) q = V (u i) (w i) p + τ * v i := by
      intro i
      rw [val i q hq, val i p hp, hqQ, hpP, hQe]
      simp
    have := WP q p hq hp (fun i => by
      rw [diff i]; have := mul_pos τpos (vpos i); linarith)
    rw [iden q hq, iden p hp] at this
    have e : ∑ i, β i * V (u i) (w i) q = ∑ i, β i * V (u i) (w i) p + τ * ∑ i, β i * v i := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by rw [diff i]; ring)
    have := mul_neg_of_pos_of_neg τpos βv
    linarith
  · rintro ⟨β, b, hβ, hne, hb, hww⟩
    have hww' : ∀ i, β i ≠ 0 → Set.EqOn (w i) w0 (Set.Icc 0 1) := fun i hi =>
      hww i (lt_of_le_of_ne (hβ i) (Ne.symm hi))
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
    have lpos : 0 < β l := lt_of_le_of_ne (hβ l) (Ne.symm hl)
    have hu0 : StrictAnti u0 := by
      intro x y hxy
      rw [hb x, hb y]
      have : ∑ i, β i * u i y < ∑ i, β i * u i x :=
        sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i hxy).le (hβ i))
          ⟨l, mem_univ _, mul_lt_mul_of_pos_left (hu l hxy) lpos⟩
      linarith
    have iden := identity hu hu0 hw h0 β b hb hww'
    refine ⟨fun p q hp hq hi => by rw [iden p hp, iden q hq]; simp only [hi],
      fun p q hp hq hi => ?_⟩
    rw [iden p hp, iden q hq]
    have : ∑ i, β i * V (u i) (w i) q < ∑ i, β i * V (u i) (w i) p :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i).le (hβ i))
        ⟨l, mem_univ _, mul_lt_mul_of_pos_left (hi l) lpos⟩
    linarith

/-- the representation in (a) gives `V_0 = ∑ a_i V_i + b` and `a` is unique -/
theorem T1_unique (hK : 0 < K) (hu : ∀ i, StrictAnti (u i)) (hw : ∀ i, Reg (w i) (a i))
    (h0 : Reg w0 a0) (hR : CondR u) (β : Fin n → ℝ) (b : ℝ) (hβ : ∀ i, 0 ≤ β i) (hne : β ≠ 0)
    (hb : ∀ x, u0 x = ∑ i, β i * u i x + b)
    (hww : ∀ i, 0 < β i → Set.EqOn (w i) w0 (Set.Icc 0 1)) :
    (∀ p, IsLottery p → V u0 w0 p = ∑ i, β i * V (u i) (w i) p + b) ∧
    (∀ (γ : Fin n → ℝ) (c : ℝ), (∀ x, u0 x = ∑ i, γ i * u i x + c) → γ = β) := by
  have hww' : ∀ i, β i ≠ 0 → Set.EqOn (w i) w0 (Set.Icc 0 1) := fun i hi =>
    hww i (lt_of_le_of_ne (hβ i) (Ne.symm hi))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  have lpos : 0 < β l := lt_of_le_of_ne (hβ l) (Ne.symm hl)
  have hu0 : StrictAnti u0 := by
    intro x y hxy
    rw [hb x, hb y]
    have : ∑ i, β i * u i y < ∑ i, β i * u i x :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i hxy).le (hβ i))
        ⟨l, mem_univ _, mul_lt_mul_of_pos_left (hu l hxy) lpos⟩
    linarith
  exact ⟨identity hu hu0 hw h0 β b hb hww', fun γ c hγ => rep_unique hK hR γ β c b hγ hb⟩

/-- agg:thm:T1 (b) -/
theorem T1b (hK : 0 < K) (hu : ∀ i, StrictAnti (u i)) (hw : ∀ i, Reg (w i) (a i))
    (h0 : Reg w0 a0) (hR : CondR u) (hn : 0 < n) :
    ((∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) p = V (u i) (w i) q) →
        V u0 w0 p = V u0 w0 q) ∧
     (∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) q ≤ V (u i) (w i) p) →
        (∃ i, V (u i) (w i) q < V (u i) (w i) p) → V u0 w0 q < V u0 w0 p)) ↔
    ∃ (β : Fin n → ℝ) (b : ℝ), (∀ i, 0 < β i) ∧ (∀ x, u0 x = ∑ i, β i * u i x + b) ∧
      (∀ i, Set.EqOn (w i) w0 (Set.Icc 0 1)) := by
  constructor
  · rintro ⟨PI, SP⟩
    have WP : ∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) q < V (u i) (w i) p) →
        V u0 w0 q < V u0 w0 p := fun p q hp hq h =>
      SP p q hp hq (fun i => (h i).le) ⟨⟨0, hn⟩, h _⟩
    obtain ⟨β, b, hβ, hne, hb, hww⟩ := (T1a hK hu hw h0 hR).mp ⟨PI, WP⟩
    have iden := (T1_unique hK hu hw h0 hR β b hβ hne hb hww).1
    have pos : ∀ i, 0 < β i := by
      intro l
      refine lt_of_le_of_ne (hβ l) (fun hl => ?_)
      have hww' : ∀ i, β i ≠ 0 → Set.EqOn (w i) w0 (Set.Icc 0 1) := fun i hi =>
        hww i (lt_of_le_of_ne (hβ i) (Ne.symm hi))
      obtain ⟨l1, hl1⟩ := Function.ne_iff.mp hne
      have hu0 : StrictAnti u0 := by
        intro x y hxy
        rw [hb x, hb y]
        have : ∑ i, β i * u i y < ∑ i, β i * u i x :=
          sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i hxy).le (hβ i))
            ⟨l1, mem_univ _, mul_lt_mul_of_pos_left (hu l1 hxy)
              (lt_of_le_of_ne (hβ l1) (Ne.symm hl1))⟩
        linarith
      obtain ⟨-, -, -, P0, hP0, hfull⟩ := engine hK hw h0 hR _ _ (PI_chamber hu hu0 hw h0 PI)
      have himg : F u w '' Int K ∈ 𝓝 (F u w P0) := by
        rw [← (strict_F hw P0 hP0).map_nhds_eq_of_surj (dF_surj P0 hfull)]
        exact Filter.image_mem_map (isOpen_Int.mem_nhds hP0)
      set v : Fin n → ℝ := Pi.single l 1 with hv
      have : ∀ᶠ τ in 𝓝 (0:ℝ), F u w P0 + τ • v ∈ F u w '' Int K := by
        have cont : Continuous (fun τ : ℝ => F u w P0 + τ • v) := by fun_prop
        have t := cont.tendsto 0
        simp only [zero_smul, add_zero] at t
        exact t himg
      obtain ⟨τ, ⟨Q, hQ, hQe⟩, hτ⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Set.Ioi (0:ℝ))).exists
      have τpos : (0:ℝ) < τ := hτ
      obtain ⟨p, hp, hpP⟩ := exists_lot P0 hP0
      obtain ⟨q, hq, hqQ⟩ := exists_lot Q hQ
      have val : ∀ i r, IsLottery r → V (u i) (w i) r = F u w (cum r) i := fun i r hr =>
        V_eq_Phi (u i) (hu i) (w i) (hw i).zero (hw i).one r hr
      have diff : ∀ i, V (u i) (w i) q = V (u i) (w i) p + τ * v i := by
        intro i
        rw [val i q hq, val i p hp, hqQ, hpP, hQe]
        simp
      have vnn : ∀ i, 0 ≤ v i := fun i => by
        simp only [hv, Pi.single_apply]; split_ifs <;> norm_num
      have := SP q p hq hp (fun i => by
        rw [diff i]; have := mul_nonneg τpos.le (vnn i); linarith)
        ⟨l, by rw [diff l]; simp [hv, τpos]⟩
      rw [iden q hq, iden p hp] at this
      have e : ∑ i, β i * V (u i) (w i) q = ∑ i, β i * V (u i) (w i) p := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [diff i]
        by_cases h : i = l
        · rw [h, ← hl, zero_mul, zero_mul]
        · simp [hv, h]
      linarith
    exact ⟨β, b, pos, hb, fun i => hww i (pos i)⟩
  · rintro ⟨β, b, hβ, hb, hww⟩
    have hu0 : StrictAnti u0 := by
      intro x y hxy
      rw [hb x, hb y]
      have : ∑ i, β i * u i y < ∑ i, β i * u i x :=
        sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i hxy).le (hβ i).le)
          ⟨⟨0, hn⟩, mem_univ _, mul_lt_mul_of_pos_left (hu _ hxy) (hβ _)⟩
      linarith
    have iden := identity hu hu0 hw h0 β b hb (fun i _ => hww i)
    refine ⟨fun p q hp hq hi => by rw [iden p hp, iden q hq]; simp only [hi],
      fun p q hp hq hle ⟨l, hl⟩ => ?_⟩
    rw [iden p hp, iden q hq]
    have : ∑ i, β i * V (u i) (w i) q < ∑ i, β i * V (u i) (w i) p :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hβ i).le)
        ⟨l, mem_univ _, mul_lt_mul_of_pos_left hl (hβ l)⟩
    linarith

/-- the dual weighting function -/
def dual (w : ℝ → ℝ) : ℝ → ℝ := fun t => 1 - w (1 - t)

lemma Reg_dual (h0 : Reg w0 a0) : Reg (dual w0) (fun t => a0 (1 - t)) := by
  have m : ∀ s ∈ Set.Ioo (0:ℝ) 1, 1 - s ∈ Set.Ioo (0:ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨by simp [dual, h0.one], by simp [dual, h0.zero], ?_, ?_, ?_, fun s hs => h0.pos _ (m s hs)⟩
  · refine continuousOn_const.sub (h0.cont.comp (continuousOn_const.sub continuousOn_id) ?_)
    intro s hs
    show 1 - s ∈ Set.Icc (0:ℝ) 1
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · intro s hs
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
    have h2 := (HasDerivAt.comp s (h0.deriv _ (m s hs)) h1).const_sub 1
    exact h2.congr_deriv (by ring)
  · refine h0.dcont.comp (continuousOn_const.sub continuousOn_id) ?_
    intro s hs
    exact m s hs

/-- duality of rank-dependent values -/
lemma V_dual {ι : Type*} [Fintype ι] (z : ι → ℝ) (v : ℝ → ℝ) (p : ι → ℝ) (hp : ∑ x, p x = 1) :
    V z (dual v) p = - V (fun x => - z x) v p := by
  classical
  have him : univ.image (fun x => -z x) = (univ.image z).image (fun c => -c) := by
    rw [image_image]; rfl
  unfold V
  rw [him, sum_image (fun a _ b _ h => neg_injective h), ← sum_neg_distrib]
  refine sum_congr rfl (fun c _ => ?_)
  have c1 : ∑ x ∈ univ.filter (fun x => -c ≤ -z x), p x
      = 1 - ∑ x ∈ univ.filter (fun x => c < z x), p x := by
    rw [← hp, eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not univ (fun x => c < z x) p, add_comm]
    congr 1
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x; simp [not_lt]
  have c2 : ∑ x ∈ univ.filter (fun x => -c < -z x), p x
      = 1 - ∑ x ∈ univ.filter (fun x => c ≤ z x), p x := by
    rw [← hp, eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not univ (fun x => c ≤ z x) p, add_comm]
    congr 1
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x; simp [not_le]
  rw [c1, c2]; unfold dual; ring

/-- agg:prop:PI (ii) -/
theorem PI_ii (hK : 0 < K) (hu : ∀ i, StrictAnti (u i)) (hu0 : StrictMono u0)
    (hw : ∀ i, Reg (w i) (a i)) (h0 : Reg w0 a0) (hR : CondR u) :
    (∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) p = V (u i) (w i) q) →
        V u0 w0 p = V u0 w0 q) ↔
    ∃ (β : Fin n → ℝ) (b : ℝ), (∀ x, u0 x = -(∑ i, β i * u i x) + b) ∧
      (∀ i, β i ≠ 0 → Set.EqOn (w i) (dual w0) (Set.Icc 0 1)) := by
  have hz : StrictAnti (fun x => - u0 x) := fun x y h => neg_lt_neg (hu0 h)
  have hd := Reg_dual h0
  have dd : dual (dual w0) = w0 := by
    funext t; simp [dual]
  have V0 : ∀ p, IsLottery p → V u0 w0 p = - V (fun x => - u0 x) (dual w0) p := by
    intro p hp
    have := V_dual u0 (dual w0) p hp.2
    rwa [dd] at this
  have PIeq : (∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) p = V (u i) (w i) q) →
        V u0 w0 p = V u0 w0 q) ↔
      (∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) p = V (u i) (w i) q) →
        V (fun x => - u0 x) (dual w0) p = V (fun x => - u0 x) (dual w0) q) := by
    refine forall_congr' (fun p => forall_congr' (fun q => forall_congr' (fun hp =>
      forall_congr' (fun hq => forall_congr' (fun _ => ?_)))))
    rw [V0 p hp, V0 q hq, neg_inj]
  rw [PIeq, PI_i hK hu hz hw hd hR]
  constructor
  · rintro ⟨β, b, h, hww⟩
    obtain ⟨β', hD, hww', -⟩ := engine hK hw hd hR _ _ (PI_chamber hu hz hw hd
      (fun p q hp hq hi => by rw [h p hp, h q hq]; simp only [hi]))
    have hb := util_of_gaps u _ β' hD
    refine ⟨β', -(-u0 (Fin.last K) - ∑ i, β' i * u i (Fin.last K)), fun x => ?_, hww'⟩
    have := hb x
    linarith
  · rintro ⟨β, b, hb, hww⟩
    refine ⟨β, -b, identity hu hz hw hd β (-b) (fun x => ?_) hww, hww⟩
    rw [hb x]; ring

end thm

/-- Edge case m = 1 (K = 0): the hypotheses of T1 (a) hold, PI and WP hold, but the
representation fails.  So T1 (a) is false without m >= 2. -/
theorem T1a_false_m1 :
    ∃ (u : Fin 1 → Fin 1 → ℝ) (u0 : Fin 1 → ℝ) (w a : Fin 1 → ℝ → ℝ) (w0 a0 : ℝ → ℝ),
      (∀ i, StrictAnti (u i)) ∧ (∀ i, Reg (w i) (a i)) ∧ Reg w0 a0 ∧ CondR (K := 0) u ∧
      (∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) p = V (u i) (w i) q) →
        V u0 w0 p = V u0 w0 q) ∧
      (∀ p q, IsLottery p → IsLottery q → (∀ i, V (u i) (w i) q < V (u i) (w i) p) →
        V u0 w0 q < V u0 w0 p) ∧
      ¬ ∃ (β : Fin 1 → ℝ) (b : ℝ), (∀ i, 0 ≤ β i) ∧ β ≠ 0 ∧ (∀ x, u0 x = ∑ i, β i * u i x + b) ∧
        (∀ i, 0 < β i → Set.EqOn (w i) w0 (Set.Icc 0 1)) := by
  have one : ∀ p : Fin 1 → ℝ, IsLottery p → p = fun _ => 1 := by
    intro p hp
    funext x
    have := hp.2
    rw [Fin.sum_univ_one] at this
    rw [Subsingleton.elim x 0, this]
  refine ⟨fun _ _ => 0, fun _ => 0, fun _ t => t, fun _ _ => 1, fun t => t ^ 2, fun t => 2 * t,
    fun _ x y h => absurd h (by rw [Subsingleton.elim x y]; exact lt_irrefl _),
    fun _ => ⟨rfl, rfl, continuousOn_id, fun s _ => hasDerivAt_id s, continuousOn_const,
      fun _ _ => one_pos⟩,
    ⟨by norm_num, by norm_num, (continuous_pow 2).continuousOn,
      fun s _ => by simpa using hasDerivAt_pow 2 s,
      (continuous_const.mul continuous_id).continuousOn,
      fun s hs => by have := hs.1; positivity⟩,
    fun k => k.elim0, ?_, ?_, ?_⟩
  · intro p q hp hq _
    rw [one p hp, one q hq]
  · intro p q hp hq h
    have := h 0
    rw [one p hp, one q hq] at this
    exact absurd this (lt_irrefl _)
  · rintro ⟨β, b, hβ, hne, _, hww⟩
    have pos : 0 < β 0 := by
      refine lt_of_le_of_ne (hβ 0) (fun h => hne (funext (fun i => ?_)))
      rw [Subsingleton.elim i 0, ← h]; rfl
    have := hww 0 pos (show (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 by norm_num)
    norm_num at this

end AggT1

#print axioms AggT1.T1a_false_m1

#print axioms AggT1.T1a
#print axioms AggT1.T1b
#print axioms AggT1.T1_unique
#print axioms AggT1.PI_i
#print axioms AggT1.PI_ii
