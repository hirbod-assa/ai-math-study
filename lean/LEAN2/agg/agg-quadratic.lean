/-
Subject agg, Lean wave 2: the quadratic family w_c(t) = t + c t(1-t) on a finite outcome set.
Claims:
 * agg:prop:T3b  V0 = sum a_i V_i + b on all lotteries iff u0 = sum a_i u_i + b and
                 sum a_i c_i |du_i| = c0 |du0| on all pairs.                       AggQuad.T3b
 * agg:ex:D      X={0..4}, the four utilities and c of the claim, EU society sum u_i: strict
                 rankings not all equal, affine independence, V0 = sum V_i, SP.    AggQuad.exD
 * agg:ex:RS     (i) V0=V1+V2 with an RDU society; (ii) SP with an EU society although the identity
                 is impossible.                                        AggQuad.RS_i, AggQuad.RS_ii
 * agg:prop:min  minimality in both readings.                                      AggQuad.prop_min
Definitions against the document:
 * `AggRDU.V u w p` is the rank-dependent value of the lottery p (see the lemmas V_ordered, V_gaps:
   it is the document's formula). `AggQuad.wc c` is w_c.
 * `AggQuad.meandiff` DERIVES the mean-difference formula from that definition; the LP-C theorems
   (Part 1, copied unchanged) that took it as the hypothesis `GiniRep` are applied to the
   rank-dependent values themselves, so no hypothesis remains.
 * `AffIndepU u`: [u_1;...;u_n;1] linearly independent. `NotAllRankingsEqual`: some i, j, x, y with
   u_i x <= u_i y but not u_j x <= u_j y. `SP`: PI and strong dominance, over all lotteries.
 * A strict ranking is `Function.Injective (u i)`.
Differences: none in substance. In RS(ii) the identity is refuted for all real a, b (no sign
restriction). prop_min states each clause of the claim as a separate conjunct.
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

/-! ## Part 1: copied from PROOF/LEAN/LP-C/Gini_3_12_3_16.lean (theorems with the hypothesis GiniRep) -/
namespace LPC.Gini

open Finset

variable {N n : ℕ}

/-- a lottery on `X = Fin N` -/
def IsLottery (p : Fin N → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- the Gini formula `E_p u + (c/2) E|u(Y) - u(Y')|` -/
noncomputable def gini (u : Fin N → ℝ) (c : ℝ) (p : Fin N → ℝ) : ℝ :=
  ∑ x, p x * u x + c / 2 * ∑ x, ∑ y, p x * p y * |u x - u y|

/-- `V` is the RDU value of `(u, w_c)` on lotteries, as given by the standard Gini formula. -/
def GiniRep (V : (Fin N → ℝ) → ℝ) (u : Fin N → ℝ) (c : ℝ) : Prop :=
  ∀ p, IsLottery p → V p = gini u c p

/-- the algebraic identity behind Proposition 3.12 -/
lemma diff_formula (u0 : Fin N → ℝ) (c0 : ℝ) (u : Fin n → Fin N → ℝ) (c : Fin n → ℝ)
    (a : Fin n → ℝ) (b : ℝ) (p : Fin N → ℝ) (hp : ∑ x, p x = 1) :
    gini u0 c0 p - (∑ i, a i * gini (u i) (c i) p + b) =
      ∑ x, p x * (u0 x - ∑ i, a i * u i x - b) +
      1 / 2 * ∑ x, ∑ y, p x * p y *
        (c0 * |u0 x - u0 y| - ∑ i, a i * c i * |u i x - u i y|) := by
  have hb : ∑ x, p x * b = b := by rw [← sum_mul, hp, one_mul]
  have hc : ∑ x, p x * ∑ i, a i * u i x = ∑ i, a i * ∑ x, p x * u i x := by
    simp only [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro x _; ring
  have A : ∑ x, p x * (u0 x - ∑ i, a i * u i x - b) =
      ∑ x, p x * u0 x - ∑ i, a i * ∑ x, p x * u i x - b := by
    simp only [mul_sub, sum_sub_distrib, hb, hc]
  have B : ∑ x, ∑ y, p x * p y * (c0 * |u0 x - u0 y| - ∑ i, a i * c i * |u i x - u i y|) =
      c0 * ∑ x, ∑ y, p x * p y * |u0 x - u0 y| -
        ∑ i, a i * c i * ∑ x, ∑ y, p x * p y * |u i x - u i y| := by
    have : ∀ x y, p x * p y * (c0 * |u0 x - u0 y| - ∑ i, a i * c i * |u i x - u i y|) =
        c0 * (p x * p y * |u0 x - u0 y|) - ∑ i, a i * c i * (p x * p y * |u i x - u i y|) := by
      intro x y; rw [mul_sub, mul_sum]; congr 1; ring; apply sum_congr rfl; intro i _; ring
    simp only [this, sum_sub_distrib, ← mul_sum]
    congr 1
    have e1 : ∀ x, ∑ y, ∑ i, a i * c i * (p x * p y * |u i x - u i y|) =
        ∑ i, ∑ y, a i * c i * (p x * p y * |u i x - u i y|) := fun x => sum_comm
    simp only [e1]; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [mul_sum]
    apply sum_congr rfl; intro x _; rw [mul_sum]
  rw [A, B]
  unfold gini
  simp only [mul_add, sum_add_distrib]
  have C : ∑ i, a i * (c i / 2 * ∑ x, ∑ y, p x * p y * |u i x - u i y|) =
      1 / 2 * ∑ i, a i * c i * ∑ x, ∑ y, p x * p y * |u i x - u i y| := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [C]; ring

/-- **Proposition 3.12 (the utilitarian identity).** -/
theorem utilitarian_identity (V0 : (Fin N → ℝ) → ℝ) (V : Fin n → (Fin N → ℝ) → ℝ)
    (u0 : Fin N → ℝ) (c0 : ℝ) (u : Fin n → Fin N → ℝ) (c : Fin n → ℝ)
    (h0 : GiniRep V0 u0 c0) (h : ∀ i, GiniRep (V i) (u i) (c i)) (a : Fin n → ℝ) (b : ℝ) :
    (∀ p, IsLottery p → V0 p = ∑ i, a i * V i p + b) ↔
      (∀ x, u0 x = ∑ i, a i * u i x + b) ∧
      (∀ x y, ∑ i, a i * c i * |u i x - u i y| = c0 * |u0 x - u0 y|) := by
  classical
  -- reduce to the Gini expressions
  have red : ∀ p, IsLottery p →
      (V0 p = ∑ i, a i * V i p + b ↔
        gini u0 c0 p - (∑ i, a i * gini (u i) (c i) p + b) = 0) := by
    intro p hp
    rw [h0 p hp, sub_eq_zero]
    simp only [h _ p hp]
  set e : Fin N → ℝ := fun x => u0 x - ∑ i, a i * u i x - b with he
  set hh : Fin N → Fin N → ℝ :=
    fun x y => c0 * |u0 x - u0 y| - ∑ i, a i * c i * |u i x - u i y| with hhh
  have hdiag : ∀ x, hh x x = 0 := by intro x; simp [hh]
  have hsymm : ∀ x y, hh x y = hh y x := by
    intro x y; simp only [hh, abs_sub_comm]
  constructor
  · intro H
    -- Dirac lotteries
    have dirac : ∀ x, e x = 0 := by
      intro x
      let p : Fin N → ℝ := fun z => if z = x then 1 else 0
      have hp : IsLottery p := ⟨fun z => by simp only [p]; split_ifs <;> norm_num, by simp [p]⟩
      have := (red p hp).mp (H p hp)
      rw [diff_formula u0 c0 u c a b p hp.2] at this
      simpa [p, hdiag, ite_mul, mul_ite] using this
    refine ⟨fun x => by have := dirac x; simp only [e] at this; linarith, ?_⟩
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    -- two-point lottery
    let p : Fin N → ℝ := fun z => (if z = x then 1 / 2 else 0) + (if z = y then 1 / 2 else 0)
    have hp : IsLottery p := by
      refine ⟨fun z => by simp only [p]; split_ifs <;> norm_num, ?_⟩
      simp only [p, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; norm_num
    have := (red p hp).mp (H p hp)
    rw [diff_formula u0 c0 u c a b p hp.2] at this
    have e0 : ∀ z, e z = 0 := dirac
    have hfirst : ∑ z, p z * (u0 z - ∑ i, a i * u i z - b) = 0 := by
      apply sum_eq_zero; intro z _; have := e0 z; simp only [e] at this; rw [this, mul_zero]
    rw [hfirst, zero_add] at this
    have hsum : ∑ z, ∑ w, p z * p w * hh z w = 1 / 4 * (hh x y + hh y x) := by
      have hyx : y ≠ x := Ne.symm hxy
      simp only [p, add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero, sum_add_distrib,
        sum_ite_eq', mem_univ, if_true, hdiag]
      ring
    have h2 : ∑ z, ∑ w, p z * p w * hh z w = 0 := by
      have : (1 : ℝ) / 2 * ∑ z, ∑ w, p z * p w * hh z w = 0 := this
      linarith
    rw [hsum, ← hsymm x y] at h2
    have : hh x y = 0 := by linarith
    simp only [hh] at this; linarith
  · rintro ⟨h1, h2⟩ p hp
    rw [red p hp, diff_formula u0 c0 u c a b p hp.2]
    have t1 : ∑ x, p x * (u0 x - ∑ i, a i * u i x - b) = 0 := by
      apply sum_eq_zero; intro x _; rw [h1 x]; ring
    have t2 : ∑ x, ∑ y, p x * p y * (c0 * |u0 x - u0 y| - ∑ i, a i * c i * |u i x - u i y|) =
        0 := by
      apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _; rw [h2 x y]; ring
    rw [t1, t2]; ring

/-! ## Proposition 3.16 (minimality) -/

/-- affinely independent utilities in the note's sense (l.765: `[u_1;…;u_n;1]` has full rank):
`∑ a_i u_i + b 1 = 0` forces `a = 0`, `b = 0`. -/
def AffIndepU (u : Fin n → Fin N → ℝ) : Prop :=
  ∀ (a : Fin n → ℝ) (b : ℝ), (∀ x, ∑ i, a i * u i x + b = 0) → (∀ i, a i = 0) ∧ b = 0

/-- not all rankings (weak orders on `X` induced by the `u_i`) are equal -/
def NotAllRankingsEqual (u : Fin n → Fin N → ℝ) : Prop :=
  ∃ i j x y, u i x ≤ u i y ∧ ¬ u j x ≤ u j y

/-- strong Pareto on lotteries -/
def SP (V0 : (Fin N → ℝ) → ℝ) (V : Fin n → (Fin N → ℝ) → ℝ) : Prop :=
  ∀ p q, IsLottery p → IsLottery q →
    ((∀ i, V i p = V i q) → V0 p = V0 q) ∧
    ((∀ i, V i q ≤ V i p) → (∃ i, V i q < V i p) → V0 q < V0 p)

/-- line-metric lemma (note Lemma linemetric, l.861-874) -/
theorem line_metric {ι : Type*} [Fintype ι] (f : Fin N → ℝ) (g : ι → Fin N → ℝ)
    (h : ∀ x y, |f x - f y| = ∑ j, |g j x - g j y|) :
    ∃ ε : ι → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ ∃ κ, ∀ x, f x = ∑ j, ε j * g j x + κ := by
  classical
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact ⟨fun _ => 1, fun _ => Or.inl rfl, 0, fun x => x.elim0⟩
  obtain ⟨xs, -, hxs⟩ := Finset.exists_min_image univ f ⟨⟨0, hN⟩, mem_univ _⟩
  have hmin : ∀ x, f xs ≤ f x := fun x => hxs x (mem_univ x)
  -- no coordinate goes both up and down from xs
  have claim : ∀ j x y, f y ≤ f x → ¬ (g j xs < g j x ∧ g j y < g j xs) := by
    intro j x y hyx ⟨h1, h2⟩
    have ex : f x - f xs = ∑ k, |g k x - g k xs| := by
      rw [← h x xs, abs_of_nonneg (by linarith [hmin x])]
    have ey : f y - f xs = ∑ k, |g k y - g k xs| := by
      rw [← h y xs, abs_of_nonneg (by linarith [hmin y])]
    have exy : f x - f y = ∑ k, |g k x - g k y| := by
      rw [← h x y, abs_of_nonneg (by linarith)]
    have hlt : ∑ k, (|g k x - g k xs| - |g k y - g k xs|) < ∑ k, |g k x - g k y| := by
      apply Finset.sum_lt_sum
      · intro k _
        have := abs_sub_abs_le_abs_sub (g k x - g k xs) (g k y - g k xs)
        have e : g k x - g k xs - (g k y - g k xs) = g k x - g k y := by ring
        rw [e] at this; exact this
      · refine ⟨j, mem_univ _, ?_⟩
        rw [abs_of_pos (by linarith : 0 < g j x - g j xs),
          abs_of_neg (by linarith : g j y - g j xs < 0), abs_of_pos (by linarith : 0 < g j x - g j y)]
        linarith
    rw [sum_sub_distrib, ← ex, ← ey] at hlt
    linarith
  let ε : ι → ℝ := fun j => if ∃ y, g j y < g j xs then -1 else 1
  have hε : ∀ j x, ε j * (g j x - g j xs) = |g j x - g j xs| := by
    intro j x
    simp only [ε]
    split_ifs with hj
    · obtain ⟨y, hy⟩ := hj
      have : g j x ≤ g j xs := by
        by_contra hc; push Not at hc
        rcases le_total (f y) (f x) with hfy | hfy
        · exact claim j x y hfy ⟨hc, hy⟩
        · -- swap roles: f x ≤ f y
          have := claim j x y
          have hb : ¬ (g j xs < g j x ∧ g j y < g j xs) → False := fun hh => hh ⟨hc, hy⟩
          -- use the symmetric argument with the triangle on the other side
          have ex : f x - f xs = ∑ k, |g k x - g k xs| := by
            rw [← h x xs, abs_of_nonneg (by linarith [hmin x])]
          have ey : f y - f xs = ∑ k, |g k y - g k xs| := by
            rw [← h y xs, abs_of_nonneg (by linarith [hmin y])]
          have exy : f y - f x = ∑ k, |g k y - g k x| := by
            rw [← h y x, abs_of_nonneg (by linarith)]
          have hlt : ∑ k, (|g k y - g k xs| - |g k x - g k xs|) < ∑ k, |g k y - g k x| := by
            apply Finset.sum_lt_sum
            · intro k _
              have := abs_sub_abs_le_abs_sub (g k y - g k xs) (g k x - g k xs)
              have e : g k y - g k xs - (g k x - g k xs) = g k y - g k x := by ring
              rw [e] at this; exact this
            · refine ⟨j, mem_univ _, ?_⟩
              rw [abs_of_pos (by linarith : 0 < g j x - g j xs),
                abs_of_neg (by linarith : g j y - g j xs < 0),
                abs_of_neg (by linarith : g j y - g j x < 0)]
              linarith
          rw [sum_sub_distrib, ← ex, ← ey] at hlt
          linarith
      rw [abs_of_nonpos (by linarith)]; ring
    · push Not at hj
      rw [abs_of_nonneg (by linarith [hj x])]; ring
  refine ⟨ε, fun j => by simp only [ε]; split_ifs <;> simp, f xs - ∑ j, ε j * g j xs, fun x => ?_⟩
  have hx : f x - f xs = ∑ j, ε j * (g j x - g j xs) := by
    rw [← abs_of_nonneg (by linarith [hmin x] : 0 ≤ f x - f xs), h x xs]
    apply sum_congr rfl; intro j _; rw [hε]
  simp only [mul_sub, sum_sub_distrib] at hx
  linarith

lemma sign_cases3 (hn : n ≤ 3) (e : Fin n → ℝ) (he : ∀ i, e i ≠ 0) :
    (∀ i j, 0 < e i * e j) ∨ ∃ i0, ∀ i, i ≠ i0 → e i * e i0 < 0 := by
  have key : ∀ i, 0 < e i ∨ e i < 0 := fun i => lt_or_gt_of_ne (he i) |>.symm
  interval_cases n
  · left; intro i; exact i.elim0
  · left; intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj; rcases key 0 with h | h <;> nlinarith
  · rcases key 0 with h0 | h0 <;> rcases key 1 with h1 | h1
    · left; intro i j; fin_cases i <;> fin_cases j <;> simp <;> nlinarith
    · right; refine ⟨1, fun i hi => ?_⟩; fin_cases i
      · simp; nlinarith
      · exact absurd rfl hi
    · right; refine ⟨1, fun i hi => ?_⟩; fin_cases i
      · simp; nlinarith
      · exact absurd rfl hi
    · left; intro i j; fin_cases i <;> fin_cases j <;> simp <;> nlinarith
  · rcases key 0 with h0 | h0 <;> rcases key 1 with h1 | h1 <;> rcases key 2 with h2 | h2
    · left; intro i j; fin_cases i <;> fin_cases j <;> simp <;> nlinarith
    · right; refine ⟨2, fun i hi => ?_⟩; fin_cases i <;> simp at hi ⊢ <;> nlinarith
    · right; refine ⟨1, fun i hi => ?_⟩; fin_cases i <;> simp at hi ⊢ <;> nlinarith
    · right; refine ⟨0, fun i hi => ?_⟩; fin_cases i <;> simp at hi ⊢ <;> nlinarith
    · right; refine ⟨0, fun i hi => ?_⟩; fin_cases i <;> simp at hi ⊢ <;> nlinarith
    · right; refine ⟨1, fun i hi => ?_⟩; fin_cases i <;> simp at hi ⊢ <;> nlinarith
    · right; refine ⟨2, fun i hi => ?_⟩; fin_cases i <;> simp at hi ⊢ <;> nlinarith
    · left; intro i j; fin_cases i <;> fin_cases j <;> simp <;> nlinarith

/-- the core of Proposition 3.16(ii): `∑ e_i |Δu_i| ≡ 0` with all `e_i ≠ 0` and `1 ≤ n ≤ 3`
forces affine dependence. -/
theorem not_affIndep_of_metric (hn1 : 1 ≤ n) (hn : n ≤ 3) (u : Fin n → Fin N → ℝ)
    (e : Fin n → ℝ) (he : ∀ i, e i ≠ 0)
    (hz : ∀ x y, ∑ i, e i * |u i x - u i y| = 0) : ¬ AffIndepU u := by
  classical
  intro hA
  rcases sign_cases3 hn e he with hsame | ⟨i0, hi0⟩
  · -- all of one sign: every u_i is constant
    let i0 : Fin n := ⟨0, hn1⟩
    have hconst : ∀ x y, |u i0 x - u i0 y| = 0 := by
      intro x y
      have hs : ∀ i, 0 < e i * e i0 := fun i => hsame i i0
      have hz' : ∑ i, e i * e i0 * |u i x - u i y| = 0 := by
        have := congrArg (· * e i0) (hz x y); simp only [sum_mul, zero_mul] at this
        rw [← this]; apply sum_congr rfl; intro i _; ring
      have hnn : ∀ i ∈ univ, 0 ≤ e i * e i0 * |u i x - u i y| :=
        fun i _ => mul_nonneg (hs i).le (abs_nonneg _)
      have := (sum_eq_zero_iff_of_nonneg hnn).mp hz' i0 (mem_univ _)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (ne_of_gt (hs i0))
      · exact h
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have := (hA (fun i => if i = i0 then 1 else 0) 0 (fun x => x.elim0)).1 i0
      simp at this
    have := (hA (fun i => if i = i0 then 1 else 0) (-u i0 ⟨0, hN⟩) (fun x => by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
      have := hconst x ⟨0, hN⟩; rw [abs_eq_zero] at this; linarith)).1 i0
    simp at this
  · -- index i0 has the sign opposite to all others
    let f : Fin N → ℝ := fun x => |e i0| * u i0 x
    let g : Fin n → Fin N → ℝ := fun i x => if i = i0 then 0 else |e i| * u i x
    have hfg : ∀ x y, |f x - f y| = ∑ i, |g i x - g i y| := by
      intro x y
      have hz' : ∑ i, e i * e i0 * |u i x - u i y| = 0 := by
        have := congrArg (· * e i0) (hz x y); simp only [sum_mul, zero_mul] at this
        rw [← this]; apply sum_congr rfl; intro i _; ring
      have term : ∀ i, e i * e i0 * |u i x - u i y| =
          (if i = i0 then |e i0| * |f x - f y| else 0) - |e i0| * |g i x - g i y| := by
        intro i
        by_cases hi : i = i0
        · subst hi
          simp only [f, g, if_true, sub_self, abs_zero, mul_zero, sub_zero]
          rw [← mul_sub, abs_mul, abs_abs, ← mul_assoc, ← abs_mul_abs_self (e i), abs_mul_abs_self]
        · simp only [g, hi, if_false]
          rw [← mul_sub, abs_mul, abs_abs, zero_sub]
          have hneg := hi0 i hi
          have : e i * e i0 = -(|e i0| * |e i|) := by
            rw [← abs_mul, mul_comm (e i0), abs_of_neg hneg]; ring
          rw [this]; ring
      simp only [term, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum] at hz'
      have hpos : 0 < |e i0| := abs_pos.mpr (he i0)
      have := mul_left_cancel₀ (ne_of_gt hpos) (sub_eq_zero.mp hz')
      exact this
    obtain ⟨ε, -, κ, hκ⟩ := line_metric f g hfg
    have := (hA (fun i => if i = i0 then |e i0| else -(ε i * |e i|)) (-κ) (fun x => by
      have hsplit : ∑ i, (if i = i0 then |e i0| else -(ε i * |e i|)) * u i x =
          ∑ i, ((if i = i0 then |e i0| * u i0 x else 0) - ε i * g i x) := by
        apply sum_congr rfl; intro i _
        by_cases hi : i = i0
        · subst hi; simp [g]
        · simp [g, hi]; ring
      rw [hsplit, sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _)]
      have := hκ x; simp only [f] at this; linarith)).1 i0
    simp only [if_true] at this
    exact absurd (abs_eq_zero.mp this) (he i0)

/-- affine independence forces `|X| ≥ n + 1` -/
theorem card_ge_of_affIndep (u : Fin n → Fin N → ℝ) (hA : AffIndepU u) : n + 1 ≤ N := by
  let F : Fin (n + 1) → (Fin N → ℝ) := Fin.cons (fun _ => 1) u
  have hli : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hx : ∀ x, ∑ i, g i.succ * u i x + g 0 = 0 := by
      intro x
      have := congrFun hg x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, F,
        Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_one] at this
      linarith
    obtain ⟨h1, h2⟩ := hA (fun i => g i.succ) (g 0) hx
    intro i
    refine Fin.cases h2 (fun j => h1 j) i
  have := hli.fintype_card_le_finrank
  simpa using this

/-- two different rankings need two individuals -/
theorem two_le_of_notAllEqual (u : Fin n → Fin N → ℝ) (hR : NotAllRankingsEqual u) : 2 ≤ n := by
  obtain ⟨i, j, x, y, h1, h2⟩ := hR
  have hij : i ≠ j := by rintro rfl; exact h2 h1
  by_contra h
  push Not at h
  interval_cases n
  · exact i.elim0
  · exact hij (Subsingleton.elim _ _)

/-- **Proposition 3.16(ii), impossibility part.** For an EU society (`c_0 = 0`), affinely
independent `u_1,…,u_n`, not all rankings equal, all `c_i ≠ 0` and `n ≤ 3`, the identity
`V_0 = ∑ a_i V_i + b` with all `a_i ≠ 0` is impossible (any finite `X`, ties allowed). -/
theorem EU_identity_impossible (hn : n ≤ 3) (u : Fin n → Fin N → ℝ) (c : Fin n → ℝ)
    (hR : NotAllRankingsEqual u) (hA : AffIndepU u) (hc : ∀ i, c i ≠ 0)
    (V0 : (Fin N → ℝ) → ℝ) (V : Fin n → (Fin N → ℝ) → ℝ) (u0 : Fin N → ℝ)
    (h0 : GiniRep V0 u0 0) (h : ∀ i, GiniRep (V i) (u i) (c i))
    (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) (b : ℝ) :
    ¬ (∀ p, IsLottery p → V0 p = ∑ i, a i * V i p + b) := by
  intro H
  have hn1 : 1 ≤ n := le_trans (by norm_num) (two_le_of_notAllEqual u hR)
  obtain ⟨-, h2⟩ := (utilitarian_identity V0 V u0 0 u c h0 h a b).mp H
  apply not_affIndep_of_metric hn1 hn u (fun i => a i * c i) (fun i => mul_ne_zero (ha i) (hc i))
    (fun x y => by rw [h2 x y]; ring) hA

/-- **Proposition 3.16(ii), size part.** With `n = 4` affinely independent utilities, `|X| ≥ 5`. -/
theorem four_needs_five (u : Fin 4 → Fin N → ℝ) (hA : AffIndepU u) : 5 ≤ N :=
  card_ge_of_affIndep u hA

/-! ### Instance D (Proposition 3.13) attains `(n,|X|) = (4,5)` -/

def uD : Fin 4 → Fin 5 → ℝ := ![![4, 3, 2, 1, 0], ![5, 0, 4, 2, 3], ![5, 0, 3, 1, 2], ![3, 4, 2, 1, 0]]
noncomputable def cD : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
def u0D : Fin 5 → ℝ := ![17, 7, 11, 5, 5]

theorem instanceD (V0 : (Fin 5 → ℝ) → ℝ) (V : Fin 4 → (Fin 5 → ℝ) → ℝ)
    (h0 : GiniRep V0 u0D 0) (h : ∀ i, GiniRep (V i) (uD i) (cD i)) :
    AffIndepU uD ∧ NotAllRankingsEqual uD ∧ (∀ i, cD i ≠ 0) ∧
      (∀ p, IsLottery p → V0 p = ∑ i, 1 * V i p + 0) ∧ SP V0 V := by
  have hid : ∀ p, IsLottery p → V0 p = ∑ i, 1 * V i p + 0 := by
    rw [utilitarian_identity V0 V u0D 0 uD cD h0 h]
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · fin_cases x <;> simp [uD, u0D, Fin.sum_univ_four] <;> norm_num
    · fin_cases x <;> fin_cases y <;> simp [uD, cD, Fin.sum_univ_four] <;> norm_num [abs_of_pos, abs_of_neg]
  refine ⟨?_, ⟨3, 0, 0, 1, by norm_num [uD], by norm_num [uD]⟩, fun i => by fin_cases i <;> simp [cD], hid, ?_⟩
  · intro a b hx
    have e0 := hx 0; have e1 := hx 1; have e2 := hx 2; have e3 := hx 3; have e4 := hx 4
    simp [uD, Fin.sum_univ_four] at e0 e1 e2 e3 e4
    have ha0 : a 0 = 0 := by linarith
    have ha1 : a 1 = 0 := by linarith
    have ha2 : a 2 = 0 := by linarith
    have ha3 : a 3 = 0 := by linarith
    refine ⟨fun i => ?_, by linarith⟩
    fin_cases i <;> simp [ha0, ha1, ha2, ha3]
  · intro p q hp hq
    rw [hid p hp, hid q hq]
    refine ⟨fun hpq => by simp [hpq], fun hle ⟨i, hi⟩ => ?_⟩
    simp only [one_mul, add_zero]
    exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ _, hi⟩

/-! ### Example R (Proposition 3.14(i)): SP with an RDU society at `(2,3)` -/

def uR : Fin 2 → Fin 3 → ℝ := ![![6, 3, 0], ![0, 1, 3]]
def u0R : Fin 3 → ℝ := ![6, 4, 3]

theorem exampleR (cc : ℝ) (hcc : cc ≠ 0) (V0 : (Fin 3 → ℝ) → ℝ) (V : Fin 2 → (Fin 3 → ℝ) → ℝ)
    (h0 : GiniRep V0 u0R cc) (h : ∀ i, GiniRep (V i) (uR i) (![cc, -cc] i)) :
    AffIndepU uR ∧ NotAllRankingsEqual uR ∧ (∀ i, ![cc, -cc] i ≠ 0) ∧
      (∀ p, IsLottery p → V0 p = ∑ i, 1 * V i p + 0) ∧ SP V0 V := by
  have hid : ∀ p, IsLottery p → V0 p = ∑ i, 1 * V i p + 0 := by
    rw [utilitarian_identity V0 V u0R cc uR ![cc, -cc] h0 h]
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · fin_cases x <;> simp [uR, u0R] <;> norm_num
    · fin_cases x <;> fin_cases y <;> simp [uR, u0R] <;> norm_num [abs_of_pos, abs_of_neg] <;> ring
  refine ⟨?_, ⟨1, 0, 0, 1, by norm_num [uR], by norm_num [uR]⟩,
    fun i => by fin_cases i <;> simp [hcc], hid, ?_⟩
  · intro a b hx
    have e0 := hx 0; have e1 := hx 1; have e2 := hx 2
    simp [uR] at e0 e1 e2
    have ha0 : a 0 = 0 := by linarith
    have ha1 : a 1 = 0 := by linarith
    refine ⟨fun i => ?_, by linarith⟩
    fin_cases i <;> simp [ha0, ha1]
  · intro p q hp hq
    rw [hid p hp, hid q hq]
    refine ⟨fun hpq => by simp [hpq], fun hle ⟨i, hi⟩ => ?_⟩
    simp only [one_mul, add_zero]
    exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ _, hi⟩

/-- **Proposition 3.16(i)**: `(n,|X|) = (2,3)` is the minimum conceivable size (any admissible
configuration has `n ≥ 2`, `|X| ≥ n+1 ≥ 3`) and it already admits SP with an RDU society. -/
theorem minimality_i :
    (∀ (n N : ℕ) (u : Fin n → Fin N → ℝ), NotAllRankingsEqual u → AffIndepU u → 2 ≤ n ∧ 3 ≤ N) ∧
    (∀ cc : ℝ, cc ≠ 0 → ∀ (V0 : (Fin 3 → ℝ) → ℝ) (V : Fin 2 → (Fin 3 → ℝ) → ℝ),
      GiniRep V0 u0R cc → (∀ i, GiniRep (V i) (uR i) (![cc, -cc] i)) →
      AffIndepU uR ∧ NotAllRankingsEqual uR ∧ (∀ i, ![cc, -cc] i ≠ 0) ∧ SP V0 V) := by
  refine ⟨fun n N u hR hA => ?_, fun cc hcc V0 V h0 h => ?_⟩
  · have h2 := two_le_of_notAllEqual u hR
    have h3 := card_ge_of_affIndep u hA
    exact ⟨h2, by omega⟩
  · obtain ⟨a, b, c, -, d⟩ := exampleR cc hcc V0 V h0 h
    exact ⟨a, b, c, d⟩

end LPC.Gini


/-! ## Part 2: the mean-difference formula is derived from the rank-dependent definition -/
namespace AggQuad
open AggRDU (V V_id V_ordered)
open LPC.Gini Finset

/-- the quadratic weighting function `w_c` -/
def wc (c : ℝ) : ℝ → ℝ := fun t => t + c * t * (1 - t)

variable {N n : ℕ}

/-- supplement Lemma meandiff: `V_{u,w_c}(p) = E_p u + (c/2) E|u(Y)-u(Y')|` -/
theorem meandiff (u : Fin N → ℝ) (c : ℝ) : GiniRep (V u (wc c)) u c := by
  intro p hp
  classical
  have h1 : V u (wc c) p = ∑ x, p x * u x + c * ∑ x, ∑ y, p x * p y * (u x *
      (1 - (∑ z ∈ univ.filter (fun z => u x ≤ u z), p z)
         - (∑ z ∈ univ.filter (fun z => u x < u z), p z)) / ∑ z, p z) := by
    have hfib : ∀ v : ℝ,
        (∑ z ∈ univ.filter (fun z => v ≤ u z), p z) - (∑ z ∈ univ.filter (fun z => v < u z), p z)
          = ∑ z ∈ univ.filter (fun z => u z = v), p z := by
      intro v
      rw [sub_eq_iff_eq_add]
      have hsplit : univ.filter (fun k => v ≤ u k)
          = univ.filter (fun k => u k = v) ∪ univ.filter (fun k => v < u k) := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_union, le_iff_lt_or_eq]
        rw [or_comm, eq_comm]
      have hdisj : Disjoint (univ.filter (fun k => u k = v)) (univ.filter (fun k => v < u k)) := by
        rw [disjoint_filter]; intro k _ h; rw [h]; exact lt_irrefl _
      rw [hsplit, sum_union hdisj]
    have e0 : V u (wc c) p = V u (fun t => t) p + c * ∑ v ∈ univ.image u,
        v * (∑ z ∈ univ.filter (fun z => u z = v), p z)
          * (1 - (∑ z ∈ univ.filter (fun z => v ≤ u z), p z)
               - (∑ z ∈ univ.filter (fun z => v < u z), p z)) := by
      unfold V
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      rw [← hfib v]; unfold wc; ring
    rw [e0, V_id]
    congr 2
    rw [← sum_fiberwise_of_maps_to (g := u) (t := univ.image u)
      (fun k _ => mem_image_of_mem _ (mem_univ k))
      (f := fun x => ∑ y, p x * p y * (u x *
        (1 - (∑ z ∈ univ.filter (fun z => u x ≤ u z), p z)
           - (∑ z ∈ univ.filter (fun z => u x < u z), p z)) / ∑ z, p z))]
    apply sum_congr rfl
    intro v _
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2, ← sum_mul, ← mul_sum, hp.2]
    ring
  rw [h1]
  unfold gini
  congr 1
  rw [hp.2]
  simp only [div_one]
  have hs : ∀ x, 1 - (∑ z ∈ univ.filter (fun z => u x ≤ u z), p z)
        - (∑ z ∈ univ.filter (fun z => u x < u z), p z)
      = ∑ z, p z * ((if u z < u x then 1 else 0) - (if u x < u z then 1 else 0)) := by
    intro x
    have a : 1 - (∑ z ∈ univ.filter (fun z => u x ≤ u z), p z)
        = ∑ z, p z * (if u z < u x then 1 else 0) := by
      rw [← hp.2, sum_filter, ← sum_sub_distrib]
      apply sum_congr rfl; intro z _
      by_cases h : u x ≤ u z
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h, hp.2]
    rw [a, sum_filter]
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  set S := ∑ x, ∑ y, p x * p y * (u x * ((if u y < u x then (1:ℝ) else 0)
    - (if u x < u y then 1 else 0))) with hS
  have e1 : ∑ x, ∑ y, p x * p y * (u x *
      (1 - (∑ z ∈ univ.filter (fun z => u x ≤ u z), p z)
         - (∑ z ∈ univ.filter (fun z => u x < u z), p z))) = S := by
    rw [hS]
    apply sum_congr rfl; intro x _
    rw [hs x, ← sum_mul, ← mul_sum, hp.2, mul_one]
    simp only [mul_sum]
    apply sum_congr rfl; intro y _; ring
  have e2 : S + S = ∑ x, ∑ y, p x * p y * |u x - u y| := by
    have : S = ∑ x, ∑ y, p y * p x * (u y * ((if u x < u y then (1:ℝ) else 0)
        - (if u y < u x then 1 else 0))) := by
      rw [hS, sum_comm]
    conv_lhs => arg 2; rw [this]
    rw [hS, ← sum_add_distrib]
    apply sum_congr rfl; intro x _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro y _
    rcases lt_trichotomy (u x) (u y) with h | h | h
    · rw [abs_of_neg (sub_neg.mpr h), if_neg (not_lt.mpr h.le), if_pos h]; ring
    · rw [h]; simp
    · rw [abs_of_pos (sub_pos.mpr h), if_pos h, if_neg (not_lt.mpr h.le)]; ring
  rw [e1, ← e2]; ring

/-- `w_0 = id`: the society with `c_0 = 0` is expected utility -/
theorem V_wc_zero (u p : Fin N → ℝ) : V u (wc 0) p = ∑ x, p x * u x := by
  have : wc 0 = fun t => t := by funext t; simp [wc]
  rw [this, V_id]

/-- agg:prop:T3b for the rank-dependent values themselves -/
theorem T3b (u0 : Fin N → ℝ) (c0 : ℝ) (u : Fin n → Fin N → ℝ) (c a : Fin n → ℝ) (b : ℝ) :
    (∀ p, IsLottery p → V u0 (wc c0) p = ∑ i, a i * V (u i) (wc (c i)) p + b) ↔
      (∀ x, u0 x = ∑ i, a i * u i x + b) ∧
      (∀ x y, ∑ i, a i * c i * |u i x - u i y| = c0 * |u0 x - u0 y|) :=
  utilitarian_identity _ _ u0 c0 u c (meandiff u0 c0) (fun i => meandiff (u i) (c i)) a b

/-- agg:ex:D, complete: strict rankings, not all equal, affine independence, `V_0 = ∑ V_i` for the
EU society `u_0 = ∑ u_i`, and SP -/
theorem exD :
    (∀ i, Function.Injective (uD i)) ∧ NotAllRankingsEqual uD ∧ AffIndepU uD ∧
    (∀ x, u0D x = ∑ i, uD i x) ∧
    (∀ p, IsLottery p → V u0D (wc 0) p = ∑ i, V (uD i) (wc (cD i)) p) ∧
    SP (V u0D (wc 0)) (fun i => V (uD i) (wc (cD i))) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := instanceD (V u0D (wc 0)) (fun i => V (uD i) (wc (cD i)))
    (meandiff _ _) (fun i => meandiff _ _)
  refine ⟨?_, h2, h1, ?_, fun p hp => ?_, h5⟩
  · intro i x y h
    fin_cases i <;> fin_cases x <;> fin_cases y <;> first
      | rfl
      | (exfalso; simp [uD] at h)
  · intro x; fin_cases x <;> simp [uD, u0D, Fin.sum_univ_four] <;> norm_num
  · rw [h4 p hp]; simp

/-! ### agg:ex:RS -/

theorem RS_i (cc : ℝ) (hcc : cc ≠ 0) :
    (∀ p, IsLottery p → V u0R (wc cc) p = V (uR 0) (wc cc) p + V (uR 1) (wc (-cc)) p) ∧
    AffIndepU uR ∧ NotAllRankingsEqual uR ∧
    SP (V u0R (wc cc)) (fun i => V (uR i) (wc (![cc, -cc] i))) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := exampleR cc hcc (V u0R (wc cc)) (fun i => V (uR i) (wc (![cc, -cc] i)))
    (meandiff _ _) (fun i => meandiff _ _)
  refine ⟨fun p hp => ?_, h1, h2, h5⟩
  rw [h4 p hp]; simp [Fin.sum_univ_two]

def uS : Fin 2 → Fin 3 → ℝ := ![![2, 1, 0], ![0, 2, 1]]
def u0S : Fin 3 → ℝ := ![2, 3, 1]
noncomputable def cS : Fin 2 → ℝ := ![1 / 10, 1 / 10]

lemma S_affIndep : AffIndepU uS := by
  intro a b hx
  have e0 := hx 0; have e1 := hx 1; have e2 := hx 2
  simp [uS] at e0 e1 e2
  have ha0 : a 0 = 0 := by linarith
  have ha1 : a 1 = 0 := by linarith
  refine ⟨fun i => ?_, by linarith⟩
  fin_cases i <;> simp [ha0, ha1]

lemma gini3 (u p : Fin 3 → ℝ) (c : ℝ) :
    gini u c p = p 0 * u 0 + p 1 * u 1 + p 2 * u 2
      + c * (p 0 * p 1 * |u 0 - u 1| + p 0 * p 2 * |u 0 - u 2| + p 1 * p 2 * |u 1 - u 2|) := by
  unfold gini
  simp only [Fin.sum_univ_three, sub_self, abs_zero, mul_zero, abs_sub_comm (u 1) (u 0),
    abs_sub_comm (u 2) (u 0), abs_sub_comm (u 2) (u 1)]
  ring

theorem S_SP : SP (V u0S (wc 0)) (fun i => V (uS i) (wc (cS i))) := by
  intro p q hp hq
  have e : ∀ r : Fin 3 → ℝ, IsLottery r →
      V u0S (wc 0) r = 2 * r 0 + 3 * r 1 + (1 - r 0 - r 1) ∧
      V (uS 0) (wc (cS 0)) r = 2 * r 0 + r 1
        + (1/10) * (r 0 * r 1 + r 0 * (1 - r 0 - r 1) * 2 + r 1 * (1 - r 0 - r 1)) ∧
      V (uS 1) (wc (cS 1)) r = 2 * r 1 + (1 - r 0 - r 1)
        + (1/10) * (r 0 * r 1 * 2 + r 0 * (1 - r 0 - r 1) + r 1 * (1 - r 0 - r 1)) := by
    intro r hr
    have h2 : r 2 = 1 - r 0 - r 1 := by
      have := hr.2; rw [Fin.sum_univ_three] at this; linarith
    have a : u0S 0 = 2 ∧ u0S 1 = 3 ∧ u0S 2 = 1 := ⟨rfl, rfl, rfl⟩
    have b : uS 0 0 = 2 ∧ uS 0 1 = 1 ∧ uS 0 2 = 0 := ⟨rfl, rfl, rfl⟩
    have c : uS 1 0 = 0 ∧ uS 1 1 = 2 ∧ uS 1 2 = 1 := ⟨rfl, rfl, rfl⟩
    have d : cS 0 = 1 / 10 ∧ cS 1 = 1 / 10 := ⟨rfl, rfl⟩
    rw [meandiff _ _ r hr, meandiff _ _ r hr, meandiff _ _ r hr, gini3, gini3, gini3,
      a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, c.1, c.2.1, c.2.2, d.1, d.2, h2]
    norm_num [abs_of_nonneg, abs_of_nonpos]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  obtain ⟨p0, p1, p2⟩ := e p hp
  obtain ⟨q0, q1, q2⟩ := e q hq
  set m0 := (p 0 + q 0) / 2 with hm0
  set m1 := (p 1 + q 1) / 2 with hm1
  have lot : ∀ r : Fin 3 → ℝ, IsLottery r → 0 ≤ r 0 ∧ 0 ≤ r 1 ∧ r 0 + r 1 ≤ 1 := by
    intro r hr
    have := hr.2; rw [Fin.sum_univ_three] at this
    have := hr.1 2
    exact ⟨hr.1 0, hr.1 1, by linarith⟩
  have M0 : 0 ≤ m0 := by have := (lot p hp).1; have := (lot q hq).1; rw [hm0]; linarith
  have M1 : 0 ≤ m1 := by have := (lot p hp).2.1; have := (lot q hq).2.1; rw [hm1]; linarith
  have M2 : m0 + m1 ≤ 1 := by
    have := (lot p hp).2.2; have := (lot q hq).2.2; rw [hm0, hm1]; linarith
  set det : ℝ := 341/100 - (2/5) * m0 - (21/25) * m1 + (- m0^2 + m0 * m1 + m1^2) / 25 with hdet
  set N1 : ℝ := 29/10 + (2/5) * m0 - (1/5) * m1 with hN1
  set N2 : ℝ := 33/10 - (3/5) * m0 - (1/5) * m1 with hN2
  have dpos : 0 < det := by
    have : m0 ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ m0 * m1 := mul_nonneg M0 M1
    rw [hdet]; nlinarith [sq_nonneg m1]
  have n1 : 0 < N1 := by rw [hN1]; linarith
  have n2 : 0 < N2 := by rw [hN2]; linarith
  have key : det * (V u0S (wc 0) p - V u0S (wc 0) q)
      = N1 * (V (uS 0) (wc (cS 0)) p - V (uS 0) (wc (cS 0)) q)
        + N2 * (V (uS 1) (wc (cS 1)) p - V (uS 1) (wc (cS 1)) q) := by
    rw [p0, p1, p2, q0, q1, q2, hdet, hN1, hN2, hm0, hm1]; ring
  constructor
  · intro h
    have a := h 0; have b := h 1
    simp only at a b
    rw [a, b, sub_self, sub_self, mul_zero, mul_zero, add_zero] at key
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' dpos.ne'
    · linarith
  · intro hle hlt
    have a := hle 0; have b := hle 1
    simp only at a b
    have pos : 0 < N1 * (V (uS 0) (wc (cS 0)) p - V (uS 0) (wc (cS 0)) q)
        + N2 * (V (uS 1) (wc (cS 1)) p - V (uS 1) (wc (cS 1)) q) := by
      obtain ⟨i, hi⟩ := hlt
      simp only at hi
      have x := mul_nonneg n1.le (sub_nonneg.mpr a)
      have y := mul_nonneg n2.le (sub_nonneg.mpr b)
      fin_cases i
      · have := mul_pos n1 (sub_pos.mpr hi); simp only [Fin.zero_eta] at this; linarith
      · have := mul_pos n2 (sub_pos.mpr hi); simp only [Fin.mk_one] at this; linarith
    rw [← key] at pos
    have := pos_of_mul_pos_right pos dpos.le
    linarith

/-- agg:ex:RS(ii): SP with an EU society, and the utilitarian identity is impossible -/
theorem RS_ii :
    (∀ x, u0S x = uS 0 x + uS 1 x) ∧ AffIndepU uS ∧ NotAllRankingsEqual uS ∧
    SP (V u0S (wc 0)) (fun i => V (uS i) (wc (cS i))) ∧
    ¬ ∃ (a : Fin 2 → ℝ) (b : ℝ), ∀ p, IsLottery p →
        V u0S (wc 0) p = ∑ i, a i * V (uS i) (wc (cS i)) p + b := by
  have hsum : ∀ x, u0S x = uS 0 x + uS 1 x := by
    intro x; fin_cases x <;> simp [u0S, uS] <;> norm_num
  refine ⟨hsum, S_affIndep, ⟨0, 1, 1, 0, by norm_num [uS], by norm_num [uS]⟩, S_SP, ?_⟩
  rintro ⟨a, b, h⟩
  obtain ⟨h1, h2⟩ := (T3b u0S 0 uS cS a b).mp h
  have hz := S_affIndep (fun i => a i - ![1, 1] i) b (fun x => by
    have := h1 x
    rw [hsum x, Fin.sum_univ_two] at this
    simp [Fin.sum_univ_two]; linarith)
  have a0 : a 0 = 1 := by have := hz.1 0; simp at this; linarith
  have a1 : a 1 = 1 := by have := hz.1 1; simp at this; linarith
  have := h2 0 1
  rw [Fin.sum_univ_two, a0, a1] at this
  simp [uS, cS] at this
  norm_num at this

/-- agg:prop:min, both parts, for the rank-dependent values -/
theorem prop_min :
    -- (i) (2,3) is the smallest conceivable size ...
    (∀ (n N : ℕ) (u : Fin n → Fin N → ℝ), NotAllRankingsEqual u → AffIndepU u → 2 ≤ n ∧ 3 ≤ N) ∧
    -- ... attained with an RDU society and with an EU society
    (AffIndepU uR ∧ NotAllRankingsEqual uR ∧
      SP (V u0R (wc (1/10))) (fun i => V (uR i) (wc (![1/10, -(1/10)] i)))) ∧
    (AffIndepU uS ∧ NotAllRankingsEqual uS ∧ (∀ i, cS i ≠ 0) ∧
      SP (V u0S (wc 0)) (fun i => V (uS i) (wc (cS i)))) ∧
    -- (ii) n ≤ 3 impossible
    (∀ (n N : ℕ), n ≤ 3 → ∀ (u : Fin n → Fin N → ℝ) (c : Fin n → ℝ), NotAllRankingsEqual u →
      AffIndepU u → (∀ i, c i ≠ 0) → ∀ (u0 : Fin N → ℝ) (a : Fin n → ℝ), (∀ i, a i ≠ 0) → ∀ b,
      ¬ ∀ p, IsLottery p → V u0 (wc 0) p = ∑ i, a i * V (u i) (wc (c i)) p + b) ∧
    -- n = 4 needs |X| ≥ 5, attained
    (∀ (N : ℕ) (u : Fin 4 → Fin N → ℝ), AffIndepU u → 5 ≤ N) ∧
    (AffIndepU uD ∧ NotAllRankingsEqual uD ∧ (∀ i, cD i ≠ 0) ∧
      ∀ p, IsLottery p → V u0D (wc 0) p = ∑ i, 1 * V (uD i) (wc (cD i)) p + 0) := by
  obtain ⟨-, r2, r3, r4⟩ := RS_i (1/10) (by norm_num)
  obtain ⟨-, s2, s3, s4, -⟩ := RS_ii
  refine ⟨minimality_i.1, ⟨r2, r3, r4⟩, ⟨s2, s3, fun i => by fin_cases i <;> simp [cS], s4⟩,
    ?_, fun N u hA => four_needs_five u hA, ?_⟩
  · intro n N hn u c hR hA hc u0 a ha b
    exact EU_identity_impossible hn u c hR hA hc _ _ u0 (meandiff _ _) (fun i => meandiff _ _) a ha b
  · refine ⟨exD.2.2.1, exD.2.1, fun i => by fin_cases i <;> simp [cD], fun p hp => ?_⟩
    rw [exD.2.2.2.2.1 p hp]; simp

end AggQuad

#print axioms AggQuad.meandiff
#print axioms AggQuad.T3b
#print axioms AggQuad.exD
#print axioms AggQuad.RS_i
#print axioms AggQuad.RS_ii
#print axioms AggQuad.prop_min
