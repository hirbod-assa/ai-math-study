/-
Subject agg (aggregating rank-dependent and Choquet preferences), Lean wave 2.
Claims in this file:
 * agg:ex:noR      -- n=2, u1=u2=(3,2,1,0), w1=id, w2=t^2, u0=u1, w0=(w1+w2)/2: V0=(V1+V2)/2, so
                      SP holds, yet w0 differs from w1 and from w2.            AggSmall.NoR.noR
 * agg:ex:mn1      -- n=2, m=3, u1=(3,1,0), u2=(3,2,0), w1=w2=id, u0=u1+u2, w0=t+c t(1-t), c=+-1/5:
                      SP, u0=u1+u2 is the only affine representation, w0<>id.  AggSmall.Mn1.mn1
 * agg:ex:PIspan   -- n=3, m=5: gaps span R^3, (R) fails, V0=V3+sqrt(V1-V2), PI, not affine, WP
                      fails on the exact pair of the supplement.               AggSmall.PIspan.PIspan
 * agg:prop:T2sharp-- (i) |X|=2: SP for every strictly increasing w0; (ii) two-outcome lotteries do
                      not suffice.                        AggSmall.T2sharp.part_i, part_ii_*
 * agg:ex:binary   -- X={0,1}^2, u_i=x_i, w1=t^2, w2=(t+t^2)/2, EU society x1+x2: SP.
                                                                               AggSmall.Binary.binary
 * agg:prop:mirror -- u0,u1 anticomonotone, u2=u0-u1: V_{u0,w}=V_{u1,dual w}+V_{u2,w}.
                                                                               AggSmall.Mirror.mirror
Definitions against the document:
 * A lottery on a finite outcome set is p >= 0 with sum 1 (`IsLottery`); outcomes of zero
   probability are allowed.
 * `AggRDU.V u w p` is the rank-dependent value written without choosing an ordering:
   sum over utility levels v of v*(w(P(u>=v)) - w(P(u>v))). `V_ordered` proves it equals the
   increment form along ANY ordering with u nonincreasing, `V_gaps` that it equals the document's
   defining formula u(y_r)+sum (u(y_k)-u(y_{k+1})) w(P_k), and `V_equiv` that relabelling does not
   matter.
 * PI, WP, SP are written out in each statement, over all lotteries on the finite X.
Differences from the documents:
 * mn1: the proof avoids the integral of the gradient (exact secant identity instead).
 * mn1/noR/PIspan/binary: nothing weaker; the instance data are those of the claim.
 * PIspan: "not affine" is proved as: no beta, b satisfy the identity on all lotteries.
 * T2sharp(i): proved for every n; PI part uses n>=1. T2sharp(ii): a two-outcome lottery is a pair
   of outcomes x>=y (any reals, so in particular in [0,1]) with probabilities p; sure outcomes are
   included. WP is also proved.
 * mirror: proved for an arbitrary function w (monotonicity and w(0)=0, w(1)=1 are not used).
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

namespace AggSmall
open AggRDU Finset

/-! ## agg:ex:noR -/
namespace NoR
def u : Fin 4 → ℝ := ![3, 2, 1, 0]
def w1 : ℝ → ℝ := fun t => t
def w2 : ℝ → ℝ := fun t => t ^ 2
noncomputable def w0 : ℝ → ℝ := fun t => (1 / 2) * (w1 t + w2 t)

theorem noR :
    (∀ p : Fin 4 → ℝ, V u w0 p = (1 / 2) * (V u w1 p + V u w2 p)) ∧
    (∀ p q : Fin 4 → ℝ, V u w1 p = V u w1 q → V u w2 p = V u w2 q → V u w0 p = V u w0 q) ∧
    (∀ p q : Fin 4 → ℝ, V u w1 q ≤ V u w1 p → V u w2 q ≤ V u w2 p →
      (V u w1 q < V u w1 p ∨ V u w2 q < V u w2 p) → V u w0 q < V u w0 p) ∧
    (∃ t ∈ Set.Icc (0:ℝ) 1, w0 t ≠ w1 t) ∧ (∃ t ∈ Set.Icc (0:ℝ) 1, w0 t ≠ w2 t) := by
  have h : ∀ p : Fin 4 → ℝ, V u w0 p = (1 / 2) * (V u w1 p + V u w2 p) := by
    intro p
    have : w0 = fun t => (1 / 2) * w1 t + (1 / 2) * w2 t := by
      funext t; unfold w0; ring
    rw [this, V_mix]; ring
  refine ⟨h, fun p q a b => by rw [h, h, a, b], fun p q a b c => ?_,
    ⟨1 / 2, by norm_num, by norm_num [w0, w1, w2]⟩, ⟨1 / 2, by norm_num, by norm_num [w0, w1, w2]⟩⟩
  rw [h, h]; rcases c with c | c <;> linarith
end NoR

/-! ## agg:ex:mn1 -/
namespace Mn1
def u1 : Fin 3 → ℝ := ![3, 1, 0]
def u2 : Fin 3 → ℝ := ![3, 2, 0]
def u0 : Fin 3 → ℝ := ![6, 3, 0]
def wid : ℝ → ℝ := fun t => t
def w0 (c : ℝ) : ℝ → ℝ := fun t => t + c * t * (1 - t)

lemma val (u : Fin 3 → ℝ) (hu : Antitone u) (w : ℝ → ℝ) (h0 : w 0 = 0) (h1 : w 1 = 1)
    (p : Fin 3 → ℝ) (hp : IsLottery p) :
    V u w p = u 2 + (u 0 - u 1) * w (p 0) + (u 1 - u 2) * w (p 0 + p 1) := by
  rw [V_gaps u hu w h0 h1 p hp.2, Fin.sum_univ_two]
  have a : univ.filter (· ≤ (0 : Fin 2).castSucc) = ({0} : Finset (Fin 3)) := by decide
  have b : univ.filter (· ≤ (1 : Fin 2).castSucc) = ({0, 1} : Finset (Fin 3)) := by decide
  rw [a, b, sum_singleton, sum_pair (by decide : (0 : Fin 3) ≠ 1), add_assoc]
  rfl

lemma anti3 (a b c : ℝ) (h1 : b ≤ a) (h2 : c ≤ b) : Antitone (![a, b, c] : Fin 3 → ℝ) := by
  rw [Fin.antitone_iff_succ_le]
  intro i; fin_cases i <;> simpa

theorem mn1 (c : ℝ) (hc : c = 1 / 5 ∨ c = -(1 / 5)) :
    (∀ p q : Fin 3 → ℝ, IsLottery p → IsLottery q →
      (V u1 wid p = V u1 wid q → V u2 wid p = V u2 wid q → V u0 (w0 c) p = V u0 (w0 c) q) ∧
      (V u1 wid q ≤ V u1 wid p → V u2 wid q ≤ V u2 wid p →
        (V u1 wid q < V u1 wid p ∨ V u2 wid q < V u2 wid p) →
        V u0 (w0 c) q < V u0 (w0 c) p)) ∧
    (∀ x, u0 x = u1 x + u2 x) ∧
    (∀ a1 a2 b : ℝ, (∀ x, u0 x = a1 * u1 x + a2 * u2 x + b) → a1 = 1 ∧ a2 = 1 ∧ b = 0) ∧
    (∃ t ∈ Set.Icc (0:ℝ) 1, w0 c t ≠ wid t) ∧
    (w0 c 0 = 0 ∧ w0 c 1 = 1 ∧ StrictMonoOn (w0 c) (Set.Icc 0 1)) := by
  have hcb : -(1 / 5) ≤ c ∧ c ≤ 1 / 5 := by rcases hc with h | h <;> subst h <;> norm_num
  have hbound : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → 4 / 5 ≤ 1 + c * (1 - s) ∧ 1 + c * (1 - s) ≤ 6 / 5 := by
    intro s h0 h2
    rcases hc with h | h <;> subst h <;> constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq
    have h00 : w0 c 0 = 0 := by simp [w0]
    have h01 : w0 c 1 = 1 := by simp [w0]
    have a1 : Antitone u1 := anti3 _ _ _ (by norm_num) (by norm_num)
    have a2 : Antitone u2 := anti3 _ _ _ (by norm_num) (by norm_num)
    have a0 : Antitone u0 := anti3 _ _ _ (by norm_num) (by norm_num)
    have e : ∀ r, IsLottery r → V u1 wid r = 2 * r 0 + (r 0 + r 1) ∧
        V u2 wid r = r 0 + 2 * (r 0 + r 1) ∧
        V u0 (w0 c) r = 3 * w0 c (r 0) + 3 * w0 c (r 0 + r 1) := by
      intro r hr
      rw [val u1 a1 wid rfl rfl r hr, val u2 a2 wid rfl rfl r hr, val u0 a0 _ h00 h01 r hr]
      simp [u1, u2, u0, wid]; norm_num
    obtain ⟨p1, p2, p0⟩ := e p hp
    obtain ⟨q1, q2, q0⟩ := e q hq
    have rng : ∀ r : Fin 3 → ℝ, IsLottery r → 0 ≤ r 0 ∧ r 0 ≤ 1 ∧ 0 ≤ r 0 + r 1 ∧ r 0 + r 1 ≤ 1 := by
      intro r hr
      have h := hr.2; rw [Fin.sum_univ_three] at h
      have := hr.1 0; have := hr.1 1; have := hr.1 2
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨r1, r2, r3, r4⟩ := rng p hp
    obtain ⟨s1, s2, s3, s4⟩ := rng q hq
    set P1 := p 0; set P2 := p 0 + p 1; set Q1 := q 0; set Q2 := q 0 + q 1
    have key : V u0 (w0 c) p - V u0 (w0 c) q
        = (1 + c * (1 - (P1 + Q1))) * (3 * (P1 - Q1))
          + (1 + c * (1 - (P2 + Q2))) * (3 * (P2 - Q2)) := by
      rw [p0, q0]; unfold w0; ring
    obtain ⟨x1, x2⟩ := hbound (P1 + Q1) (by linarith) (by linarith)
    obtain ⟨y1, y2⟩ := hbound (P2 + Q2) (by linarith) (by linarith)
    set α := 1 + c * (1 - (P1 + Q1))
    set β := 1 + c * (1 - (P2 + Q2))
    have key2 : V u0 (w0 c) p - V u0 (w0 c) q
        = (2 * α - β) * (V u1 wid p - V u1 wid q) + (2 * β - α) * (V u2 wid p - V u2 wid q) := by
      rw [key, p1, p2, q1, q2]; ring
    have hα : 0 < 2 * α - β := by linarith
    have hβ : 0 < 2 * β - α := by linarith
    constructor
    · intro h1 h2
      rw [h1, h2] at key2; simp at key2; linarith
    · intro h1 h2 h3
      have m1 := mul_nonneg hα.le (sub_nonneg.mpr h1)
      have m2 := mul_nonneg hβ.le (sub_nonneg.mpr h2)
      rcases h3 with h3 | h3
      · have := mul_pos hα (sub_pos.mpr h3); linarith
      · have := mul_pos hβ (sub_pos.mpr h3); linarith
  · intro x; fin_cases x <;> simp [u0, u1, u2] <;> norm_num
  · intro a1 a2 b h
    have e0 := h 0; have e1 := h 1; have e2 := h 2
    simp [u0, u1, u2] at e0 e1 e2
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨1 / 2, by norm_num, ?_⟩
    rcases hc with h | h <;> subst h <;> norm_num [w0, wid]
  · refine ⟨by simp [w0], by simp [w0], ?_⟩
    intro s hs t ht hst
    have := (hbound (s + t) (by linarith [hs.1, ht.1]) (by linarith [hs.2, ht.2])).1
    have e : w0 c t - w0 c s = (t - s) * (1 + c * (1 - (s + t))) := by unfold w0; ring
    have := mul_pos (sub_pos.mpr hst) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4 / 5) this)
    linarith
end Mn1

/-! ## agg:ex:PIspan -/
namespace PIspan
def u1 : Fin 5 → ℝ := ![5, 4, 3, 2, 0]
def u2 : Fin 5 → ℝ := ![4, 3, 2, 1, 0]
def u3 : Fin 5 → ℝ := ![7, 6, 4, 1, 0]
def u0 : Fin 5 → ℝ := ![8, 7, 5, 2, 0]
def sq : ℝ → ℝ := fun t => t ^ 2
def wid : ℝ → ℝ := fun t => t

lemma anti5 (a b c d e : ℝ) (h1 : b ≤ a) (h2 : c ≤ b) (h3 : d ≤ c) (h4 : e ≤ d) :
    Antitone (![a, b, c, d, e] : Fin 5 → ℝ) := by
  rw [Fin.antitone_iff_succ_le]
  intro i; fin_cases i <;> simpa

/-- decumulative probabilities -/
def P (p : Fin 5 → ℝ) : Fin 4 → ℝ := ![p 0, p 0 + p 1, p 0 + p 1 + p 2, p 0 + p 1 + p 2 + p 3]

lemma val (u : Fin 5 → ℝ) (hu : Antitone u) (w : ℝ → ℝ) (h0 : w 0 = 0) (h1 : w 1 = 1)
    (p : Fin 5 → ℝ) (hp : IsLottery p) :
    V u w p = u 4 + (u 0 - u 1) * w (P p 0) + (u 1 - u 2) * w (P p 1)
      + (u 2 - u 3) * w (P p 2) + (u 3 - u 4) * w (P p 3) := by
  rw [V_gaps u hu w h0 h1 p hp.2, Fin.sum_univ_four]
  have a : univ.filter (· ≤ (0 : Fin 4).castSucc) = ({0} : Finset (Fin 5)) := by decide
  have b : univ.filter (· ≤ (1 : Fin 4).castSucc) = ({0, 1} : Finset (Fin 5)) := by decide
  have c : univ.filter (· ≤ (2 : Fin 4).castSucc) = ({0, 1, 2} : Finset (Fin 5)) := by decide
  have d : univ.filter (· ≤ (3 : Fin 4).castSucc) = ({0, 1, 2, 3} : Finset (Fin 5)) := by decide
  have s2 : ∑ j ∈ ({0, 1} : Finset (Fin 5)), p j = p 0 + p 1 := sum_pair (by decide)
  have s3 : ∑ j ∈ ({0, 1, 2} : Finset (Fin 5)), p j = p 0 + p 1 + p 2 := by
    rw [sum_insert (by decide), sum_pair (by decide)]; ring
  have s4 : ∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), p j = p 0 + p 1 + p 2 + p 3 := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]; ring
  rw [a, b, c, d, sum_singleton, s2, s3, s4, ← add_assoc, ← add_assoc, ← add_assoc]
  rfl

lemma vals (p : Fin 5 → ℝ) (hp : IsLottery p) :
    V u1 sq p = P p 0 ^ 2 + P p 1 ^ 2 + P p 2 ^ 2 + 2 * P p 3 ^ 2 ∧
    V u2 sq p = P p 0 ^ 2 + P p 1 ^ 2 + P p 2 ^ 2 + P p 3 ^ 2 ∧
    V u3 wid p = P p 0 + 2 * P p 1 + 3 * P p 2 + P p 3 ∧
    V u0 wid p = P p 0 + 2 * P p 1 + 3 * P p 2 + 2 * P p 3 := by
  have a1 : Antitone u1 := anti5 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 : Antitone u2 := anti5 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 : Antitone u3 := anti5 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a0 : Antitone u0 := anti5 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [val u1 a1 sq (by simp [sq]) (by simp [sq]) p hp, val u2 a2 sq (by simp [sq]) (by simp [sq]) p hp,
    val u3 a3 wid rfl rfl p hp, val u0 a0 wid rfl rfl p hp]
  have e1 : u1 0 = 5 ∧ u1 1 = 4 ∧ u1 2 = 3 ∧ u1 3 = 2 ∧ u1 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have e2 : u2 0 = 4 ∧ u2 1 = 3 ∧ u2 2 = 2 ∧ u2 3 = 1 ∧ u2 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have e3 : u3 0 = 7 ∧ u3 1 = 6 ∧ u3 2 = 4 ∧ u3 3 = 1 ∧ u3 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have e0 : u0 0 = 8 ∧ u0 1 = 7 ∧ u0 2 = 5 ∧ u0 3 = 2 ∧ u0 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [e1.1, e1.2.1, e1.2.2.1, e1.2.2.2.1, e1.2.2.2.2, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2.1,
    e2.2.2.2.2, e3.1, e3.2.1, e3.2.2.1, e3.2.2.2.1, e3.2.2.2.2, e0.1, e0.2.1, e0.2.2.1,
    e0.2.2.2.1, e0.2.2.2.2, sq, wid]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- a lottery from decumulative probabilities -/
def ofP (a b c d : ℝ) : Fin 5 → ℝ := ![a, b - a, c - b, d - c, 1 - d]
lemma ofP_lot (a b c d : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ 1) :
    IsLottery (ofP a b c d) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [ofP] <;> linarith
  · simp [ofP, Fin.sum_univ_five]
lemma ofP_P (a b c d : ℝ) :
    P (ofP a b c d) 0 = a ∧ P (ofP a b c d) 1 = b ∧ P (ofP a b c d) 2 = c ∧ P (ofP a b c d) 3 = d := by
  simp [P, ofP]

/-- gap vector of step `k` -/
def gap (k : Fin 4) : Fin 3 → ℝ :=
  ![u1 k.castSucc - u1 k.succ, u2 k.castSucc - u2 k.succ, u3 k.castSucc - u3 k.succ]

theorem PIspan :
    -- the gap vectors span ℝ³
    (∀ y : Fin 3 → ℝ, ∃ c : Fin 4 → ℝ, ∑ k, c k • gap k = y) ∧
    -- but (R) fails: without the last one they do not span
    (¬ ∀ y : Fin 3 → ℝ, ∃ c : Fin 4 → ℝ, c 3 = 0 ∧ ∑ k, c k • gap k = y) ∧
    (∀ x, u0 x = u1 x - u2 x + u3 x) ∧
    (∀ p, IsLottery p → V u0 wid p = V u3 wid p + Real.sqrt (V u1 sq p - V u2 sq p)) ∧
    (∀ p q, IsLottery p → IsLottery q → V u1 sq p = V u1 sq q → V u2 sq p = V u2 sq q →
      V u3 wid p = V u3 wid q → V u0 wid p = V u0 wid q) ∧
    (¬ ∃ β1 β2 β3 b : ℝ, ∀ p, IsLottery p →
      V u0 wid p = β1 * V u1 sq p + β2 * V u2 sq p + β3 * V u3 wid p + b) ∧
    (∃ p q, IsLottery p ∧ IsLottery q ∧ V u1 sq p < V u1 sq q ∧ V u2 sq p < V u2 sq q ∧
      V u3 wid p < V u3 wid q ∧ V u0 wid q < V u0 wid p) := by
  have g0 : gap 0 = ![1, 1, 1] := by funext i; fin_cases i <;> simp [gap, u1, u2, u3] <;> norm_num
  have g1 : gap 1 = ![1, 1, 2] := by funext i; fin_cases i <;> simp [gap, u1, u2, u3] <;> norm_num
  have g2 : gap 2 = ![1, 1, 3] := by
    funext i; fin_cases i <;> simp [gap, u1, u2, u3, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] <;> norm_num
  have g3 : gap 3 = ![2, 1, 1] := by
    funext i; fin_cases i <;> simp [gap, u1, u2, u3, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] <;> norm_num
  have id1 : ∀ p, IsLottery p → V u0 wid p = V u3 wid p + Real.sqrt (V u1 sq p - V u2 sq p) := by
    intro p hp
    obtain ⟨h1, h2, h3, h0⟩ := vals p hp
    have hP : 0 ≤ P p 3 := by
      show 0 ≤ p 0 + p 1 + p 2 + p 3
      have := hp.1 0; have := hp.1 1; have := hp.1 2; have := hp.1 3; linarith
    have : V u1 sq p - V u2 sq p = P p 3 ^ 2 := by rw [h1, h2]; ring
    rw [this, Real.sqrt_sq hP, h0, h3]; ring
  refine ⟨?_, ?_, ?_, id1, ?_, ?_, ?_⟩
  · intro y
    -- solve c0*g0 + c1*g1 + c3*g3 = y
    refine ⟨![2 * y 1 - y 2 - (y 0 - y 1), y 2 - y 1, 0, y 0 - y 1], ?_⟩
    funext i
    rw [Fin.sum_univ_four, g0, g1, g2, g3]
    fin_cases i <;> simp <;> ring
  · intro h
    obtain ⟨c, hc3, hc⟩ := h ![1, 0, 0]
    rw [Fin.sum_univ_four, g0, g1, g2, g3, hc3] at hc
    have a := congrFun hc 0
    have b := congrFun hc 1
    simp at a b
    linarith
  · intro x; fin_cases x <;> simp [u0, u1, u2, u3] <;> norm_num
  · intro p q hp hq a b c
    rw [id1 p hp, id1 q hq, a, b, c]
  · rintro ⟨β1, β2, β3, b, h⟩
    have key : ∀ a b' c d : ℝ, 0 ≤ a → a ≤ b' → b' ≤ c → c ≤ d → d ≤ 1 →
        a + 2 * b' + 3 * c + 2 * d = β1 * (a ^ 2 + b' ^ 2 + c ^ 2 + 2 * d ^ 2)
          + β2 * (a ^ 2 + b' ^ 2 + c ^ 2 + d ^ 2) + β3 * (a + 2 * b' + 3 * c + d) + b := by
      intro a b' c d x0 x1 x2 x3 x4
      have hl := ofP_lot a b' c d x0 x1 x2 x3 x4
      obtain ⟨h1, h2, h3, h0⟩ := vals _ hl
      obtain ⟨q0, q1, q2, q3⟩ := ofP_P a b' c d
      have := h _ hl
      rwa [h0, h1, h2, h3, q0, q1, q2, q3] at this
    have z := key 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t1 := key 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t2 := key 0 0 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have s1 := key 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have s2 := key (1/2) (1/2) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at z t1 t2 s1 s2
    linarith
  · have hl1 := ofP_lot (1/7) (2/5) (1/2) (4/5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hl2 := ofP_lot (17599237/133000000) (792587/1900000) (4676739/9500000) (1279/1600)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨_, _, hl1, hl2, ?_⟩
    obtain ⟨a1, a2, a3, a0⟩ := vals _ hl1
    obtain ⟨b1, b2, b3, b0⟩ := vals _ hl2
    obtain ⟨p0, p1, p2, p3⟩ := ofP_P (1/7) (2/5) (1/2) (4/5)
    obtain ⟨q0, q1, q2, q3⟩ := ofP_P (17599237/133000000) (792587/1900000) (4676739/9500000) (1279/1600)
    rw [a1, a2, a3, a0, b1, b2, b3, b0, p0, p1, p2, p3, q0, q1, q2, q3]
    norm_num
end PIspan

/-! ## agg:prop:T2sharp -/
namespace T2sharp

lemma val2 (u : Fin 2 → ℝ) (hu : u 1 ≤ u 0) (w : ℝ → ℝ) (h0 : w 0 = 0) (h1 : w 1 = 1)
    (p : Fin 2 → ℝ) (hp : IsLottery p) : V u w p = u 1 + (u 0 - u 1) * w (p 0) := by
  have a : Antitone u := by
    rw [Fin.antitone_iff_succ_le]; intro i; fin_cases i; simpa using hu
  rw [V_gaps u a w h0 h1 p hp.2, Fin.sum_univ_one]
  have e : univ.filter (· ≤ (0 : Fin 1).castSucc) = ({0} : Finset (Fin 2)) := by decide
  rw [e, sum_singleton]; rfl

lemma p0_mem (p : Fin 2 → ℝ) (hp : IsLottery p) : p 0 ∈ Set.Icc (0:ℝ) 1 := by
  have h := hp.2; rw [Fin.sum_univ_two] at h
  have := hp.1 0; have := hp.1 1
  exact ⟨by linarith, by linarith⟩

/-- part (i): `|X| = 2`; agent `0` is society, individuals are `i : Fin n` (index `succ`) -/
theorem part_i {n : ℕ} (u : Fin (n + 1) → Fin 2 → ℝ) (hu : ∀ j, u j 1 < u j 0)
    (w : Fin (n + 1) → ℝ → ℝ) (h0 : ∀ j, w j 0 = 0) (h1 : ∀ j, w j 1 = 1)
    (hw : ∀ j, StrictMonoOn (w j) (Set.Icc 0 1))
    (p q : Fin 2 → ℝ) (hp : IsLottery p) (hq : IsLottery q) :
    ((∀ i : Fin n, V (u i.succ) (w i.succ) p = V (u i.succ) (w i.succ) q) → 0 < n →
        V (u 0) (w 0) p = V (u 0) (w 0) q) ∧
    ((∀ i : Fin n, V (u i.succ) (w i.succ) q ≤ V (u i.succ) (w i.succ) p) →
      (∃ i : Fin n, V (u i.succ) (w i.succ) q < V (u i.succ) (w i.succ) p) →
        V (u 0) (w 0) q < V (u 0) (w 0) p) := by
  have val : ∀ j r, IsLottery r → V (u j) (w j) r = u j 1 + (u j 0 - u j 1) * w j (r 0) :=
    fun j r hr => val2 (u j) (hu j).le (w j) (h0 j) (h1 j) r hr
  have mp := p0_mem p hp
  have mq := p0_mem q hq
  have lt_iff : ∀ j, V (u j) (w j) q < V (u j) (w j) p ↔ q 0 < p 0 := by
    intro j
    rw [val j p hp, val j q hq, add_lt_add_iff_left,
      mul_lt_mul_iff_right₀ (sub_pos.mpr (hu j))]
    exact (hw j).lt_iff_lt mq mp
  have eq_iff : ∀ j, V (u j) (w j) p = V (u j) (w j) q ↔ p 0 = q 0 := by
    intro j
    rw [val j p hp, val j q hq, add_right_inj,
      mul_right_inj' (sub_pos.mpr (hu j)).ne']
    exact ⟨fun h => (hw j).injOn mp mq h, fun h => by rw [h]⟩
  constructor
  · intro h hn
    exact (eq_iff 0).mpr ((eq_iff (Fin.succ ⟨0, hn⟩)).mp (h ⟨0, hn⟩))
  · rintro _ ⟨i, hi⟩
    exact (lt_iff 0).mpr ((lt_iff i.succ).mp hi)

def w1 : ℝ → ℝ := fun t => t
noncomputable def w2 : ℝ → ℝ := fun t => t + (1 / 2) * t * (1 - t) * (1 - 2 * t)
noncomputable def w0 : ℝ → ℝ := fun t =>
  if t ≤ 1 / 2 then (3 / 4) * w1 t + (1 / 4) * w2 t else (1 / 4) * w1 t + (3 / 4) * w2 t

lemma w2_mono : StrictMono w2 := by
  intro a b hab
  have e : w2 b - w2 a = (b - a) * (3 / 4 + (b ^ 2 + a * b + a ^ 2 - (3 / 2) * (a + b) + 3 / 4)) := by
    unfold w2; ring
  have : 0 ≤ b ^ 2 + a * b + a ^ 2 - (3 / 2) * (a + b) + 3 / 4 := by
    nlinarith [sq_nonneg (a + b - 1), sq_nonneg (a - b), sq_nonneg (a - 1/2), sq_nonneg (b - 1/2)]
  have := mul_pos (sub_pos.mpr hab) (show 0 < 3 / 4 + (b ^ 2 + a * b + a ^ 2 - (3 / 2) * (a + b) + 3 / 4) by linarith)
  linarith

lemma w2_ge_iff (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (t ≤ 1 / 2 → w1 t ≤ w2 t) ∧ (1 / 2 < t → w2 t ≤ w1 t) := by
  have h0 := ht.1; have h1 := ht.2
  constructor
  · intro h
    have : 0 ≤ t * (1 - t) * (1 - 2 * t) :=
      mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
    unfold w1 w2; nlinarith
  · intro h
    have : t * (1 - t) * (1 - 2 * t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 (by linarith)) (by linarith)
    unfold w1 w2; nlinarith

lemma w0_minmax (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    w0 t = (3 / 4) * min (w1 t) (w2 t) + (1 / 4) * max (w1 t) (w2 t) := by
  unfold w0
  split_ifs with h
  · have := (w2_ge_iff t ht).1 h
    rw [min_eq_left this, max_eq_right this]
  · have := (w2_ge_iff t ht).2 (not_le.mp h)
    rw [min_eq_right this, max_eq_left this]; ring

lemma w0_strict : StrictMonoOn w0 (Set.Icc 0 1) := by
  intro a ha b hb hab
  rw [w0_minmax a ha, w0_minmax b hb]
  have h1 : w1 a < w1 b := hab
  have h2 : w2 a < w2 b := w2_mono hab
  have m : min (w1 a) (w2 a) < min (w1 b) (w2 b) := min_lt_min h1 h2
  have M : max (w1 a) (w2 a) < max (w1 b) (w2 b) := max_lt_max h1 h2
  linarith

/-- two-outcome lottery: outcome `x` with probability `p 0`, outcome `y ≤ x` otherwise -/
def U (x y : ℝ) : Fin 2 → ℝ := ![x, y]

theorem two_outcome (x y : ℝ) (h : y ≤ x) (p : Fin 2 → ℝ) (hp : IsLottery p) :
    V (U x y) w0 p = (3 / 4) * min (V (U x y) w1 p) (V (U x y) w2 p)
      + (1 / 4) * max (V (U x y) w1 p) (V (U x y) w2 p) := by
  have hU : U x y 1 ≤ U x y 0 := h
  have e0 : w0 0 = 0 ∧ w0 1 = 1 := by norm_num [w0, w1, w2]
  rw [val2 _ hU w0 e0.1 e0.2 p hp, val2 _ hU w1 rfl rfl p hp,
    val2 _ hU w2 (by norm_num [w2]) (by norm_num [w2]) p hp, w0_minmax _ (p0_mem p hp)]
  have hg : 0 ≤ U x y 0 - U x y 1 := sub_nonneg.mpr hU
  rw [min_add_add_left, max_add_add_left, ← mul_min_of_nonneg _ _ hg, ← mul_max_of_nonneg _ _ hg]
  ring

/-- PI, WP, SP on all two-outcome lotteries (any two lotteries, each with its own outcomes) -/
theorem part_ii_pareto (x y x' y' : ℝ) (h : y ≤ x) (h' : y' ≤ x') (p q : Fin 2 → ℝ)
    (hp : IsLottery p) (hq : IsLottery q) :
    (V (U x y) w1 p = V (U x' y') w1 q → V (U x y) w2 p = V (U x' y') w2 q →
      V (U x y) w0 p = V (U x' y') w0 q) ∧
    (V (U x' y') w1 q < V (U x y) w1 p → V (U x' y') w2 q < V (U x y) w2 p →
      V (U x' y') w0 q < V (U x y) w0 p) ∧
    (V (U x' y') w1 q ≤ V (U x y) w1 p → V (U x' y') w2 q ≤ V (U x y) w2 p →
      (V (U x' y') w1 q < V (U x y) w1 p ∨ V (U x' y') w2 q < V (U x y) w2 p) →
      V (U x' y') w0 q < V (U x y) w0 p) := by
  have e := two_outcome x y h p hp
  have e' := two_outcome x' y' h' q hq
  have SPaux : ∀ a b c d : ℝ, c ≤ a → d ≤ b → (c < a ∨ d < b) →
      (3 / 4) * min c d + (1 / 4) * max c d < (3 / 4) * min a b + (1 / 4) * max a b := by
    intro a b c d h1 h2 h3
    have s : min c d + max c d < min a b + max a b := by
      rw [min_add_max, min_add_max]; rcases h3 with h3 | h3 <;> linarith
    have m : min c d ≤ min a b := min_le_min h1 h2
    have M : max c d ≤ max a b := max_le_max h1 h2
    rcases lt_or_eq_of_le M with M | M <;> linarith
  refine ⟨fun a b => by rw [e, e', a, b], fun a b => ?_, fun a b c => ?_⟩
  · rw [e, e']; exact SPaux _ _ _ _ a.le b.le (Or.inl a)
  · rw [e, e']; exact SPaux _ _ _ _ a b c

theorem part_ii_not_mixture : ¬ ∃ l : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, w0 t = (1 - l) * w1 t + l * w2 t := by
  rintro ⟨l, h⟩
  have a := h (1 / 4) (by norm_num)
  have b := h (3 / 4) (by norm_num)
  norm_num [w0, w1, w2] at a b
  linarith

noncomputable def uL : Fin 3 → ℝ := ![1, 3 / 4, 1 / 4]
noncomputable def pL : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
noncomputable def uM : Fin 2 → ℝ := ![67 / 80, 7 / 16]
noncomputable def pM : Fin 2 → ℝ := ![5 / 8, 3 / 8]

theorem part_ii_PI_fails :
    IsLottery pL ∧ IsLottery pM ∧ V uL w1 pL = V uM w1 pM ∧ V uL w2 pL = V uM w2 pM ∧
      V uL w0 pL ≠ V uM w0 pM := by
  have l1 : IsLottery pL := by
    refine ⟨fun i => by fin_cases i <;> norm_num [pL], by norm_num [pL, Fin.sum_univ_three]⟩
  have l2 : IsLottery pM := by
    refine ⟨fun i => by fin_cases i <;> norm_num [pM], by norm_num [pM, Fin.sum_univ_two]⟩
  have a3 : Antitone uL := Mn1.anti3 _ _ _ (by norm_num) (by norm_num)
  have h2 : uM 1 ≤ uM 0 := by norm_num [uM]
  have e0 : w0 0 = 0 ∧ w0 1 = 1 := by norm_num [w0, w1, w2]
  have f0 : w2 0 = 0 ∧ w2 1 = 1 := by norm_num [w2]
  refine ⟨l1, l2, ?_⟩
  rw [Mn1.val uL a3 w1 rfl rfl pL l1, Mn1.val uL a3 w2 f0.1 f0.2 pL l1,
    Mn1.val uL a3 w0 e0.1 e0.2 pL l1, val2 uM h2 w1 rfl rfl pM l2,
    val2 uM h2 w2 f0.1 f0.2 pM l2, val2 uM h2 w0 e0.1 e0.2 pM l2]
  have x : uL 0 = 1 ∧ uL 1 = 3 / 4 ∧ uL 2 = 1 / 4 := ⟨rfl, rfl, rfl⟩
  have y : pL 0 = 1 / 4 ∧ pL 1 = 1 / 2 := ⟨rfl, rfl⟩
  have z : uM 0 = 67 / 80 ∧ uM 1 = 7 / 16 ∧ pM 0 = 5 / 8 := ⟨rfl, rfl, rfl⟩
  rw [x.1, x.2.1, x.2.2, y.1, y.2, z.1, z.2.1, z.2.2]
  norm_num [w0, w1, w2]

end T2sharp

/-! ## agg:ex:binary -/
namespace Binary
abbrev X := Fin 2 × Fin 2
noncomputable def u1 : X → ℝ := fun x => ((x.1 : ℕ) : ℝ)
noncomputable def u2 : X → ℝ := fun x => ((x.2 : ℕ) : ℝ)
noncomputable def u0 : X → ℝ := fun x => u1 x + u2 x
def w1 : ℝ → ℝ := fun t => t ^ 2
noncomputable def w2 : ℝ → ℝ := fun t => (t + t ^ 2) / 2
def wid : ℝ → ℝ := fun t => t

lemma V01 {ι : Type*} [Fintype ι] (u : ι → ℝ) (hu : ∀ x, u x = 0 ∨ u x = 1) (w : ℝ → ℝ)
    (h0 : w 0 = 0) (p : ι → ℝ) : V u w p = w (∑ x, p x * u x) := by
  classical
  have e : ∑ x, p x * u x = ∑ x ∈ univ.filter (fun x => (1:ℝ) ≤ u x), p x := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    rcases hu x with h | h <;> simp [h]
  rw [e]
  have e2 : univ.filter (fun x => (1:ℝ) < u x) = ∅ := by
    rw [filter_eq_empty_iff]; intro x _; rcases hu x with h | h <;> simp [h]
  unfold V
  have : ∑ v ∈ univ.image u, v * (w (∑ x ∈ univ.filter (fun x => v ≤ u x), p x)
        - w (∑ x ∈ univ.filter (fun x => v < u x), p x))
      = ∑ v ∈ univ.image u, if v = 1 then
          w (∑ x ∈ univ.filter (fun x => (1:ℝ) ≤ u x), p x) else 0 := by
    apply sum_congr rfl
    intro v hv
    obtain ⟨x, -, rfl⟩ := mem_image.mp hv
    rcases hu x with h | h
    · simp [h]
    · simp [h, e2, h0]
  rw [this, sum_ite_eq']
  split_ifs with h
  · rfl
  · have : univ.filter (fun x => (1:ℝ) ≤ u x) = ∅ := by
      rw [filter_eq_empty_iff]; intro x _ hx
      apply h
      rcases hu x with h' | h'
      · rw [h'] at hx; norm_num at hx
      · exact mem_image.mpr ⟨x, mem_univ _, h'⟩
    rw [this, sum_empty, h0]

theorem binary :
    (∀ p q : X → ℝ, IsLottery p → IsLottery q →
      (V u1 w1 p = V u1 w1 q → V u2 w2 p = V u2 w2 q → V u0 wid p = V u0 wid q) ∧
      (V u1 w1 q ≤ V u1 w1 p → V u2 w2 q ≤ V u2 w2 p →
        (V u1 w1 q < V u1 w1 p ∨ V u2 w2 q < V u2 w2 p) → V u0 wid q < V u0 wid p)) ∧
    (∃ t ∈ Set.Icc (0:ℝ) 1, w1 t ≠ t) ∧ (∃ t ∈ Set.Icc (0:ℝ) 1, w2 t ≠ t) := by
  refine ⟨?_, ⟨1 / 2, by norm_num, by norm_num [w1]⟩, ⟨1 / 2, by norm_num, by norm_num [w2]⟩⟩
  intro p q hp hq
  have h1 : ∀ x, u1 x = 0 ∨ u1 x = 1 := by
    rintro ⟨a, b⟩; fin_cases a <;> simp [u1]
  have h2 : ∀ x, u2 x = 0 ∨ u2 x = 1 := by
    rintro ⟨a, b⟩; fin_cases b <;> simp [u2]
  have v1 : ∀ r, V u1 w1 r = w1 (∑ x, r x * u1 x) := fun r => V01 u1 h1 w1 (by simp [w1]) r
  have v2 : ∀ r, V u2 w2 r = w2 (∑ x, r x * u2 x) := fun r => V01 u2 h2 w2 (by simp [w2]) r
  have v0 : ∀ r, V u0 wid r = (∑ x, r x * u1 x) + (∑ x, r x * u2 x) := by
    intro r
    show V u0 (fun t => t) r = _
    rw [V_id, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by unfold u0; ring)
  have nn : ∀ (u : X → ℝ), (∀ x, u x = 0 ∨ u x = 1) → ∀ r, IsLottery r → 0 ≤ ∑ x, r x * u x := by
    intro u hu r hr
    exact sum_nonneg (fun x _ => mul_nonneg (hr.1 x) (by rcases hu x with h | h <;> simp [h]))
  have m1 : StrictMonoOn w1 (Set.Ici 0) := by
    intro a ha b _ hab
    have : 0 ≤ a := ha
    unfold w1; nlinarith
  have m2 : StrictMonoOn w2 (Set.Ici 0) := by
    intro a ha b _ hab
    have : 0 ≤ a := ha
    unfold w2; nlinarith
  have P1 := nn u1 h1 p hp
  have P2 := nn u2 h2 p hp
  have Q1 := nn u1 h1 q hq
  have Q2 := nn u2 h2 q hq
  rw [v1 p, v1 q, v2 p, v2 q, v0 p, v0 q]
  constructor
  · intro a b
    rw [m1.injOn P1 Q1 a, m2.injOn P2 Q2 b]
  · intro a b c
    have a' := (m1.le_iff_le Q1 P1).mp a
    have b' := (m2.le_iff_le Q2 P2).mp b
    rcases c with c | c
    · have := (m1.lt_iff_lt Q1 P1).mp c; linarith
    · have := (m2.lt_iff_lt Q2 P2).mp c; linarith
end Binary

/-! ## agg:prop:mirror -/
namespace Mirror
variable {ι : Type*} [Fintype ι]

/-- the dual weighting function -/
def dual (w : ℝ → ℝ) : ℝ → ℝ := fun t => 1 - w (1 - t)

/-- duality (supplement Lemma rdu(v)) -/
theorem V_dual (u : ι → ℝ) (w : ℝ → ℝ) (p : ι → ℝ) (hp : ∑ x, p x = 1) :
    V u (dual w) p = - V (fun x => - u x) w p := by
  classical
  have him : univ.image (fun x => -u x) = (univ.image u).image (fun v => -v) := by
    rw [image_image]; rfl
  unfold V
  rw [him, sum_image (fun a _ b _ h => neg_injective h), ← sum_neg_distrib]
  apply sum_congr rfl
  intro v _
  have c1 : ∑ x ∈ univ.filter (fun x => -v ≤ -u x), p x
      = 1 - ∑ x ∈ univ.filter (fun x => v < u x), p x := by
    rw [← hp, eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not univ (fun x => v < u x) p, add_comm]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext x; simp [not_lt]
  have c2 : ∑ x ∈ univ.filter (fun x => -v < -u x), p x
      = 1 - ∑ x ∈ univ.filter (fun x => v ≤ u x), p x := by
    rw [← hp, eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not univ (fun x => v ≤ u x) p, add_comm]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext x; simp [not_le]
  rw [c1, c2]; unfold dual; ring

/-- comonotonic additivity (supplement Lemma rdu(iv)) for a pair with `u` and `-u'` ordered alike -/
theorem V_sub_anti (u0 u1 : ι → ℝ) (h : ∀ x y, (u0 x - u0 y) * (u1 x - u1 y) ≤ 0)
    (w : ℝ → ℝ) (p : ι → ℝ) :
    V (fun x => u0 x - u1 x) w p = V u0 w p + V (fun x => - u1 x) w p := by
  classical
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he
  set f : Fin (Fintype.card ι) → ℝ ×ₗ ℝ := fun i => toLex (-u0 (e i), u1 (e i)) with hf
  set σ := Tuple.sort f with hσ
  set g : Fin (Fintype.card ι) ≃ ι := σ.trans e with hg
  have mono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have key : ∀ i j, i ≤ j → u0 (g j) ≤ u0 (g i) ∧ u1 (g i) ≤ u1 (g j) := by
    intro i j hij
    have := mono hij
    simp only [Function.comp, hf, Prod.Lex.le_iff, ofLex_toLex] at this
    show u0 (e (σ j)) ≤ u0 (e (σ i)) ∧ u1 (e (σ i)) ≤ u1 (e (σ j))
    rcases this with h1 | ⟨h1, h2⟩
    · have h1' : u0 (e (σ j)) < u0 (e (σ i)) := neg_lt_neg_iff.mp h1
      refine ⟨h1'.le, ?_⟩
      by_contra hc
      have := h (e (σ i)) (e (σ j))
      have := mul_pos (sub_pos.mpr h1') (sub_pos.mpr (not_le.mp hc))
      linarith
    · exact ⟨le_of_eq (neg_injective h1).symm, h2⟩
  have A0 : Antitone (u0 ∘ g) := fun i j hij => (key i j hij).1
  have A1 : Antitone ((fun x => - u1 x) ∘ g) := fun i j hij => neg_le_neg (key i j hij).2
  have A2 : Antitone ((fun x => u0 x - u1 x) ∘ g) := fun i j hij => by
    have := key i j hij
    simp only [Function.comp]; linarith [this.1, this.2]
  rw [← V_equiv g (fun x => u0 x - u1 x), ← V_equiv g u0, ← V_equiv g (fun x => - u1 x),
    V_ordered _ A2, V_ordered _ A0, V_ordered _ A1, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [Function.comp]; ring

/-- agg:prop:mirror -/
theorem mirror (w : ℝ → ℝ) (u0 u1 : ι → ℝ) (h : ∀ x y, (u0 x - u0 y) * (u1 x - u1 y) ≤ 0)
    (p : ι → ℝ) (hp : IsLottery p) :
    V u0 w p = V u1 (dual w) p + V (fun x => u0 x - u1 x) w p := by
  rw [V_dual u1 w p hp.2, V_sub_anti u0 u1 h]; ring
end Mirror

end AggSmall

#print axioms AggSmall.NoR.noR
#print axioms AggSmall.Mn1.mn1
#print axioms AggSmall.PIspan.PIspan
#print axioms AggSmall.T2sharp.part_i
#print axioms AggSmall.T2sharp.part_ii_pareto
#print axioms AggSmall.T2sharp.part_ii_not_mixture
#print axioms AggSmall.T2sharp.part_ii_PI_fails
#print axioms AggSmall.Binary.binary
#print axioms AggSmall.Mirror.mirror
#print axioms AggRDU.V_ordered
#print axioms AggRDU.V_gaps
