/-
Subject agg, Lean wave 2: agg:thm:T2 (dual aggregation theorem) and agg:cor:T2c.
agg:thm:T2  X=[0,1], individuals V_{id,w_i}, society V_{u0,w0}, u0 continuous, all w continuous and
  strictly increasing. (a) PI and WP iff u0 = alpha x + beta, alpha>0, and w0 = sum a_i w_i with a in
  the simplex. (b) SP iff this is possible with all a_i>0.                     AggT2.T2_a, T2_b
agg:cor:T2c  u : X -> R with a nondegenerate interval as range, u0 arbitrary: PI and WP iff
  u0 = alpha u + beta, alpha>0, and w0 in conv{w_i}; SP iff positive weights.  AggT2.T2c_a, T2c_b
Definitions against the document:
 * A finitely supported lottery on X is a finite family of outcomes x : Fin r -> X with
   probabilities p (repetitions allowed; the value depends only on the induced distribution).
 * `AggRDU.V (u o x) w p` is its rank-dependent value (see AggRDU.V_ordered: the increment form).
 * `CW w`: w(0)=0, w(1)=1, continuous and strictly increasing on [0,1].
 * `PIX`, `WPX`, `SPX` (= PI and the strict part) are the Pareto conditions on all such lotteries.
 * `Rep ... a`: u0 = alpha u + beta (alpha>0), a in the standard simplex, w0 = sum a_i w_i on [0,1].
Differences:
 * T2 is obtained as the special case of T2c; continuity of u0 is not used.
 * (b) assumes n >= 1.
Proof route: as in the supplement; local affinity uses LP-C Lemma A (copied below); Farkas is
replaced by Hahn-Banach separation; Step 4 by the finite intersection property; for (b) the vector
y is written directly as a finite combination of (w_i(t))_i and a grid containing these points is
used (no kernel-minimising grid).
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

/-! copy of PROOF/LEAN/LP-C/LemmaA_3_28.lean -/
namespace LPC.LemmaA

open Set

/-- Functional equation of Lemma A on `J`. -/
def FE (J : Set ℝ) (g : ℝ → ℝ) (q q0 : ℝ) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, a ≤ b → g ((1 - q) * a + q * b) = (1 - q0) * g a + q0 * g b

/-- `g` agrees with an affine function on `[a,b]`. -/
def AffOn (g : ℝ → ℝ) (a b : ℝ) : Prop := ∃ κ ρ : ℝ, ∀ x ∈ Icc a b, g x = κ + ρ * x

/-- Step 1 of the note: local midpoint affinity. -/
theorem step1 {J : Set ℝ} (hJc : J.OrdConnected) {g : ℝ → ℝ} {q q0 : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hfe : FE J g q q0) {x y : ℝ} (hxy : x < y)
    (hs : x - q ^ 2 * ((y - x) / (2 * q * (1 - q))) ∈ J)
    (ht : x - q ^ 2 * ((y - x) / (2 * q * (1 - q))) + (y - x) / (2 * q * (1 - q)) ∈ J) :
    g ((x + y) / 2) = (g x + g y) / 2 := by
  obtain ⟨hq0, hq1⟩ := hq
  set δ := (y - x) / (2 * q * (1 - q)) with hδ
  set s := x - q ^ 2 * δ with hsdef
  set t := s + δ with htdef
  have h1q : 0 < 1 - q := by linarith
  have hden : 0 < 2 * q * (1 - q) := by positivity
  have hδpos : 0 < δ := div_pos (by linarith) hden
  have hyx : y - x = 2 * q * (1 - q) * δ := by
    rw [hδ]; field_simp
  set mm := (1 - q) * s + q * t with hmm
  have hst : s ≤ t := by rw [htdef]; linarith
  have hsm : s ≤ mm := by rw [hmm, htdef]; nlinarith
  have hmt : mm ≤ t := by rw [hmm, htdef]; nlinarith
  have hmJ : mm ∈ J := hJc.out hs ht ⟨hsm, hmt⟩
  have e1 := hfe s hs t ht hst
  have e2 := hfe s hs mm hmJ hsm
  have e3 := hfe mm hmJ t ht hmt
  have hx' : (1 - q) * s + q * mm = x := by
    rw [hmm, htdef, hsdef]; ring
  have hy' : (1 - q) * mm + q * t = y := by
    rw [hmm, htdef, hsdef]; nlinarith [hyx]
  have hmid : mm = (x + y) / 2 := by
    rw [hmm, htdef, hsdef]; nlinarith [hyx]
  rw [hx'] at e2
  rw [hy'] at e3
  rw [← hmid]
  rw [← hmm] at e1
  linarith

/-- Step 2 of the note: midpoint affinity on `[c,d]` plus monotonicity gives affinity. -/
theorem step2 {g : ℝ → ℝ} {c d : ℝ} (hcd : c < d) (hmono : MonotoneOn g (Icc c d))
    (hmid : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x < y → g ((x + y) / 2) = (g x + g y) / 2) :
    AffOn g c d := by
  have hdc : 0 < d - c := by linarith
  -- dyadic points
  have dy : ∀ j : ℕ, ∀ k : ℕ, k ≤ 2 ^ j →
      g (c + (k / 2 ^ j : ℝ) * (d - c)) = g c + (k / 2 ^ j : ℝ) * (g d - g c) := by
    intro j
    induction j with
    | zero =>
      intro k hk
      interval_cases k <;> simp
    | succ j ih =>
      intro k hk
      obtain ⟨k', rfl | rfl⟩ := Nat.even_or_odd' k
      · have hk' : k' ≤ 2 ^ j := by rw [pow_succ] at hk; omega
        have := ih k' hk'
        have e : ((2 * k' : ℕ) : ℝ) / 2 ^ (j + 1) = (k' : ℝ) / 2 ^ j := by
          push_cast; rw [pow_succ]; field_simp
        rw [e]; exact this
      · have hk' : k' + 1 ≤ 2 ^ j := by rw [pow_succ] at hk; omega
        have h1 := ih k' (by omega)
        have h2 := ih (k' + 1) hk'
        have hp : (0 : ℝ) < 2 ^ j := by positivity
        have hxI : c + (k' / 2 ^ j : ℝ) * (d - c) ∈ Icc c d := by
          constructor
          · have : (0 : ℝ) ≤ k' / 2 ^ j := by positivity
            nlinarith
          · have : (k' : ℝ) / 2 ^ j ≤ 1 := by
              rw [div_le_one hp]; exact_mod_cast (by omega : k' ≤ 2 ^ j)
            nlinarith
        have hyI : c + (((k' + 1 : ℕ) : ℝ) / 2 ^ j) * (d - c) ∈ Icc c d := by
          constructor
          · have : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) / 2 ^ j := by positivity
            nlinarith
          · have : ((k' + 1 : ℕ) : ℝ) / 2 ^ j ≤ 1 := by
              rw [div_le_one hp]; exact_mod_cast hk'
            nlinarith
        have hlt : c + (k' / 2 ^ j : ℝ) * (d - c) < c + (((k' + 1 : ℕ) : ℝ) / 2 ^ j) * (d - c) := by
          have : (k' : ℝ) / 2 ^ j < ((k' + 1 : ℕ) : ℝ) / 2 ^ j := by
            apply div_lt_div_of_pos_right _ hp; push_cast; linarith
          nlinarith
        have hm := hmid _ hxI _ hyI hlt
        have e : c + (((2 * k' + 1 : ℕ) : ℝ) / 2 ^ (j + 1)) * (d - c) =
            (c + (k' / 2 ^ j : ℝ) * (d - c) + (c + (((k' + 1 : ℕ) : ℝ) / 2 ^ j) * (d - c))) / 2 := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [e, hm, h1, h2]; push_cast; rw [pow_succ]; field_simp; ring
  -- squeeze
  have key : ∀ r ∈ Icc (0 : ℝ) 1, g (c + r * (d - c)) = g c + r * (g d - g c) := by
    intro r ⟨hr0, hr1⟩
    have hΔ : 0 ≤ g d - g c := by
      have := hmono ⟨le_refl c, hcd.le⟩ ⟨hcd.le, le_refl d⟩ hcd.le; linarith
    rcases eq_or_lt_of_le hr1 with rfl | hr1'
    · simp
    have hrI : c + r * (d - c) ∈ Icc c d := ⟨by nlinarith, by nlinarith⟩
    have bound : ∀ j : ℕ, |g (c + r * (d - c)) - (g c + r * (g d - g c))| ≤ (g d - g c) / 2 ^ j := by
      intro j
      have hp : (0 : ℝ) < 2 ^ j := by positivity
      set k := ⌊r * 2 ^ j⌋₊ with hk
      have hk1 : (k : ℝ) ≤ r * 2 ^ j := Nat.floor_le (by positivity)
      have hk2 : r * 2 ^ j < k + 1 := Nat.lt_floor_add_one _
      have hkle : k + 1 ≤ 2 ^ j := by
        have : (k : ℝ) < 2 ^ j := by nlinarith
        have : k < 2 ^ j := by exact_mod_cast this
        omega
      have lo := dy j k (by omega)
      have hi := dy j (k + 1) hkle
      have hkr : (k : ℝ) / 2 ^ j ≤ r := by rw [div_le_iff₀ hp]; linarith
      have hrk : r ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ j := by
        rw [le_div_iff₀ hp]; push_cast; linarith
      have hloI : c + ((k : ℝ) / 2 ^ j) * (d - c) ∈ Icc c d := by
        constructor
        · have : (0 : ℝ) ≤ k / 2 ^ j := by positivity
          nlinarith
        · nlinarith
      have hhiI : c + (((k + 1 : ℕ) : ℝ) / 2 ^ j) * (d - c) ∈ Icc c d := by
        constructor
        · have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ j := by positivity
          nlinarith
        · have : ((k + 1 : ℕ) : ℝ) / 2 ^ j ≤ 1 := by
            rw [div_le_one hp]; exact_mod_cast hkle
          nlinarith
      have m1 := hmono hloI hrI (by nlinarith)
      have m2 := hmono hrI hhiI (by nlinarith)
      rw [lo] at m1; rw [hi] at m2
      have w1 : ((k + 1 : ℕ) : ℝ) / 2 ^ j - r ≤ 1 / 2 ^ j := by
        rw [div_sub' (ne_of_gt hp), div_le_div_iff_of_pos_right hp]; push_cast; linarith
      have w2 : r - (k : ℝ) / 2 ^ j ≤ 1 / 2 ^ j := by
        rw [sub_div' (ne_of_gt hp), div_le_div_iff_of_pos_right hp]; linarith
      rw [abs_le]
      constructor
      · have : (r - (k : ℝ) / 2 ^ j) * (g d - g c) ≤ 1 / 2 ^ j * (g d - g c) :=
          mul_le_mul_of_nonneg_right w2 hΔ
        have e : (g d - g c) / 2 ^ j = 1 / 2 ^ j * (g d - g c) := by ring
        rw [e]; nlinarith
      · have : (((k + 1 : ℕ) : ℝ) / 2 ^ j - r) * (g d - g c) ≤ 1 / 2 ^ j * (g d - g c) :=
          mul_le_mul_of_nonneg_right w1 hΔ
        have e : (g d - g c) / 2 ^ j = 1 / 2 ^ j * (g d - g c) := by ring
        rw [e]; nlinarith
    by_contra hne
    have hpos : 0 < |g (c + r * (d - c)) - (g c + r * (g d - g c))| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((g d - g c) / |g (c + r * (d - c)) - (g c + r * (g d - g c))|)
      (by norm_num : (1 : ℝ) < 2)
    have hb := bound j
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    rw [div_lt_iff₀ hpos] at hj
    rw [le_div_iff₀ hp] at hb
    nlinarith
  refine ⟨g c - (g d - g c) / (d - c) * c, (g d - g c) / (d - c), fun x hx => ?_⟩
  have hr : (x - c) / (d - c) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [hx.1]) hdc.le
    · rw [div_le_one hdc]; linarith [hx.2]
  have := key _ hr
  have e : c + (x - c) / (d - c) * (d - c) = x := by field_simp; ring
  rw [e] at this
  rw [this]; field_simp; ring

/-- Patching two overlapping affine pieces. -/
theorem patch {g : ℝ → ℝ} {a b c d : ℝ} (hac : a ≤ c) (hcb : c < b) (hbd : b ≤ d)
    (h1 : AffOn g a b) (h2 : AffOn g c d) : AffOn g a d := by
  obtain ⟨κ1, ρ1, e1⟩ := h1
  obtain ⟨κ2, ρ2, e2⟩ := h2
  have c1 := e1 c ⟨hac, hcb.le⟩
  have c2 := e2 c ⟨le_refl c, hcb.le.trans hbd⟩
  have b1 := e1 b ⟨hac.trans hcb.le, le_refl b⟩
  have b2 := e2 b ⟨hcb.le, hbd⟩
  have hρ : ρ1 = ρ2 := by
    have : (ρ1 - ρ2) * (b - c) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (by linarith)
  have hκ : κ1 = κ2 := by rw [hρ] at c1; linarith
  refine ⟨κ1, ρ1, fun x hx => ?_⟩
  rcases le_or_gt x b with h | h
  · exact e1 x ⟨hx.1, h⟩
  · rw [hκ, hρ]; exact e2 x ⟨by linarith, hx.2⟩

/-- Steps 1-3: affinity on a compact subinterval with a margin inside `J`. -/
theorem affOn_of_margin {J : Set ℝ} (hJc : J.OrdConnected) {g : ℝ → ℝ} {q q0 : ℝ}
    (hg : MonotoneOn g J) (hq : q ∈ Ioo (0 : ℝ) 1) (hfe : FE J g q q0)
    {α β δ0 : ℝ} (hαβ : α < β) (hδ0 : 0 < δ0) (hm1 : α - δ0 ∈ J) (hm2 : β + δ0 ∈ J) :
    AffOn g α β := by
  obtain ⟨hq0, hq1⟩ := hq
  have hsub : Icc (α - δ0) (β + δ0) ⊆ J := hJc.out hm1 hm2
  set L := δ0 * (q * (1 - q)) with hL
  have hqq : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hLpos : 0 < L := mul_pos hδ0 hqq
  -- short subintervals are affine
  have short : ∀ c d, α ≤ c → c < d → d ≤ β → d - c ≤ L → AffOn g c d := by
    intro c d hαc hcd hdβ hlen
    apply step2 hcd (hg.mono (fun z hz => hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    intro x hx y hy hxy
    have hden : 0 < 2 * q * (1 - q) := by nlinarith
    set δ := (y - x) / (2 * q * (1 - q)) with hδ
    have hδpos : 0 < δ := div_pos (by linarith) hden
    have hδle : δ ≤ δ0 / 2 := by
      rw [hδ, div_le_iff₀ hden]
      nlinarith [hx.1, hy.2]
    have hq2 : q ^ 2 ≤ 1 := by nlinarith
    apply step1 hJc ⟨hq0, hq1⟩ hfe hxy
    · apply hsub; constructor
      · nlinarith [hx.1]
      · nlinarith [hx.2]
    · apply hsub; constructor
      · nlinarith [hx.1]
      · nlinarith [hx.2]
  -- cover
  set N : ℕ := ⌈2 * (β - α) / L⌉₊ + 2 with hN
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set h := (β - α) / N with hh
  have hhpos : 0 < h := div_pos (by linarith) hNpos
  have h2h : 2 * h ≤ L := by
    have hc : 2 * (β - α) / L ≤ N := by
      have := Nat.le_ceil (2 * (β - α) / L)
      have : (⌈2 * (β - α) / L⌉₊ : ℝ) ≤ N := by rw [hN]; push_cast; linarith
      linarith
    rw [div_le_iff₀ hLpos] at hc
    rw [hh, ← mul_div_assoc, div_le_iff₀ hNpos]; nlinarith
  have hNh : (N : ℝ) * h = β - α := by rw [hh]; field_simp
  have ind : ∀ k : ℕ, 2 ≤ k → k ≤ N → AffOn g α (α + k * h) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h2N
      apply short
      · exact le_refl _
      · push_cast; linarith
      · have : (2 : ℝ) ≤ N := by exact_mod_cast h2N
        push_cast; nlinarith
      · push_cast; linarith
    | succ k hk ih =>
      intro hkN
      have hk1 : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hkN
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have A := ih (by omega)
      have B : AffOn g (α + ((k : ℝ) - 1) * h) (α + ((k : ℝ) + 1) * h) := by
        apply short
        · nlinarith
        · nlinarith
        · nlinarith
        · nlinarith
      have := patch (a := α) (b := α + k * h) (c := α + ((k : ℝ) - 1) * h)
        (d := α + ((k : ℝ) + 1) * h) (by nlinarith) (by nlinarith) (by nlinarith) A B
      push_cast; exact this
  have := ind N hN2 le_rfl
  rw [hNh] at this
  simpa using this

/-- **Lemma A (CREDIT Part C, Lemma 3.28).** -/
theorem lemmaA {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) {g : ℝ → ℝ} {q q0 : ℝ}
    (hg : MonotoneOn g J) (hq : q ∈ Ioo (0 : ℝ) 1) (_hq0 : q0 ∈ Ioo (0 : ℝ) 1)
    (hfe : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → g ((1 - q) * a + q * b) = (1 - q0) * g a + q0 * g b) :
    (∃ κ ρ : ℝ, ∀ x ∈ J, g x = κ + ρ * x) ∧
      ((∃ x ∈ J, ∃ y ∈ J, g x ≠ g y) → q = q0) := by
  have hfe' : FE J g q q0 := hfe
  -- margin lemma for a point of an open set
  have margin : ∀ z ∈ J, ∃ ε > 0, Icc (z - ε) (z + ε) ⊆ J := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJo z hz
    refine ⟨ε / 2, by linarith, fun w hw => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  have haff : ∃ κ ρ : ℝ, ∀ x ∈ J, g x = κ + ρ * x := by
    rcases J.eq_empty_or_nonempty with hJe | ⟨x0, hx0⟩
    · exact ⟨0, 0, by simp [hJe]⟩
    obtain ⟨ε, hε, hεJ⟩ := margin x0 hx0
    set x1 := x0 + ε with hx1
    have hx1J : x1 ∈ J := hεJ ⟨by linarith, le_refl _⟩
    have hx01 : x0 < x1 := by linarith
    refine ⟨g x0 - (g x1 - g x0) / (x1 - x0) * x0, (g x1 - g x0) / (x1 - x0), fun x hx => ?_⟩
    set α := min x x0 with hαd
    set β := max x x1 with hβd
    have hαJ : α ∈ J := by
      rcases min_choice x x0 with h | h <;> rw [hαd, h] <;> assumption
    have hβJ : β ∈ J := by
      rcases max_choice x x1 with h | h <;> rw [hβd, h] <;> assumption
    have hαβ : α < β := lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hx01 (le_max_right _ _))
    obtain ⟨εa, hεa, hεaJ⟩ := margin α hαJ
    obtain ⟨εb, hεb, hεbJ⟩ := margin β hβJ
    have hmin := lt_min hεa hεb
    have hA := affOn_of_margin hJc hg hq hfe' hαβ hmin
      (hεaJ ⟨by linarith [min_le_left εa εb], by linarith [min_le_left εa εb]⟩)
      (hεbJ ⟨by linarith [min_le_right εa εb], by linarith [min_le_right εa εb]⟩)
    obtain ⟨κ, ρ, e⟩ := hA
    have e0 := e x0 ⟨min_le_right _ _, le_trans hx01.le (le_max_right _ _)⟩
    have e1 := e x1 ⟨le_trans (min_le_right _ _) hx01.le, le_max_right _ _⟩
    have ex := e x ⟨min_le_left _ _, le_max_left _ _⟩
    have hρ : (g x1 - g x0) / (x1 - x0) = ρ := by
      rw [e0, e1, div_eq_iff (by linarith)]; ring
    rw [hρ, ex, e0]; ring
  refine ⟨haff, ?_⟩
  rintro ⟨x, hx, y, hy, hxy⟩
  obtain ⟨κ, ρ, e⟩ := haff
  have hρ : ρ ≠ 0 := by
    intro h0; apply hxy; rw [e x hx, e y hy, h0]; ring
  have hne : x ≠ y := fun h => hxy (h ▸ rfl)
  set a := min x y with had
  set b := max x y with hbd
  have haJ : a ∈ J := by rcases min_choice x y with h | h <;> rw [had, h] <;> assumption
  have hbJ : b ∈ J := by rcases max_choice x y with h | h <;> rw [hbd, h] <;> assumption
  have hab : a < b := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
    · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
  have hmJ : (1 - q) * a + q * b ∈ J := by
    apply hJc.out haJ hbJ; obtain ⟨h0, h1⟩ := hq; constructor <;> nlinarith
  have := hfe a haJ b hbJ hab.le
  rw [e _ hmJ, e a haJ, e b hbJ] at this
  have h2 : ρ * (b - a) * (q - q0) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hρ
    · exact absurd h (by linarith)
  · linarith

end LPC.LemmaA


namespace AggT2
open AggRDU Finset
open scoped Topology

variable {n : ℕ}

/-- continuous, strictly increasing weighting function -/
structure CW (w : ℝ → ℝ) : Prop where
  zero : w 0 = 0
  one : w 1 = 1
  cont : ContinuousOn w (Set.Icc 0 1)
  mono : StrictMonoOn w (Set.Icc 0 1)

/-! ## facts about the value -/

lemma prob_mem {r : ℕ} (p : Fin r → ℝ) (hp : IsLottery p) (S : Finset (Fin r)) :
    ∑ x ∈ S, p x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg (fun x _ => hp.1 x), by
    rw [← hp.2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hp.1 x)⟩

/-- the value depends on `w` only through `[0,1]` and is linear in it -/
lemma V_mixture {r : ℕ} (u p : Fin r → ℝ) (hp : IsLottery p) (w0 : ℝ → ℝ) (w : Fin n → ℝ → ℝ)
    (a : Fin n → ℝ) (h : ∀ t ∈ Set.Icc (0:ℝ) 1, w0 t = ∑ i, a i * w i t) :
    V u w0 p = ∑ i, a i * V u (w i) p := by
  unfold V
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => ?_)
  rw [h _ (prob_mem p hp _), h _ (prob_mem p hp _), ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

lemma exists_sort {r : ℕ} (u : Fin r → ℝ) : ∃ e : Fin r ≃ Fin r, Antitone (u ∘ e) := by
  refine ⟨Tuple.sort (fun i => -u i), fun i j hij => ?_⟩
  have := Tuple.monotone_sort (fun i => -u i) hij
  simpa using this

lemma V_affine {r : ℕ} (u p : Fin r → ℝ) (hp : IsLottery p) (w : ℝ → ℝ) (h0 : w 0 = 0)
    (h1 : w 1 = 1) (α β : ℝ) (hα : 0 ≤ α) :
    V (fun x => α * u x + β) w p = α * V u w p + β := by
  obtain ⟨e, he⟩ := exists_sort u
  have he' : Antitone ((fun x => α * u x + β) ∘ e) := fun i j h => by
    have := mul_le_mul_of_nonneg_left (he h) hα
    simp only [Function.comp] at this ⊢; linarith
  rw [← V_equiv e (fun x => α * u x + β), ← V_equiv e u, V_ordered _ he', V_ordered _ he]
  have tot : ∑ k, (w (∑ j ∈ univ.filter (· ≤ k), (p ∘ e) j)
      - w (∑ j ∈ univ.filter (· < k), (p ∘ e) j)) = 1 := by
    rw [sum_initial w (p ∘ e) univ (fun _ _ _ _ => mem_univ _)]
    have : ∑ j, (p ∘ e) j = 1 := by rw [← hp.2]; exact e.sum_comp p
    rw [this, h0, h1, sub_zero]
  rw [mul_sum]
  have : β = β * ∑ k, (w (∑ j ∈ univ.filter (· ≤ k), (p ∘ e) j)
      - w (∑ j ∈ univ.filter (· < k), (p ∘ e) j)) := by rw [tot, mul_one]
  conv_rhs => rw [this]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun k _ => by simp only [Function.comp]; ring)

lemma V_sure (z : ℝ) (w : ℝ → ℝ) (h0 : w 0 = 0) (h1 : w 1 = 1) :
    V (fun _ : Fin 1 => z) w (fun _ => 1) = z := by
  rw [V_ordered _ (fun _ _ _ => le_rfl)]
  simp [h0, h1, show univ.filter (· ≤ (0 : Fin 1)) = univ from by decide,
    show univ.filter (· < (0 : Fin 1)) = ∅ from by decide]

/-! ## grid lotteries -/

/-- a probability grid `0 = t_0 < t_1 < … < t_N = 1` -/
structure Grid (N : ℕ) (t : ℕ → ℝ) : Prop where
  zero : t 0 = 0
  one : t N = 1
  mono : ∀ i j, i < j → j ≤ N → t i < t j

def gp {N : ℕ} (t : ℕ → ℝ) (k : Fin N) : ℝ := t (k.val + 1) - t k.val

/-- `π_k(w) = w(t_{k+1}) - w(t_k)` -/
def pw {N : ℕ} (w : ℝ → ℝ) (t : ℕ → ℝ) (k : Fin N) : ℝ := w (t (k.val + 1)) - w (t k.val)

lemma Grid.mem {N : ℕ} {t : ℕ → ℝ} (h : Grid N t) {j : ℕ} (hj : j ≤ N) : t j ∈ Set.Icc (0:ℝ) 1 := by
  have le : ∀ a b, a ≤ b → b ≤ N → t a ≤ t b := by
    intro a b hab hb
    rcases eq_or_lt_of_le hab with h' | h'
    · rw [h']
    · exact (h.mono a b h' hb).le
  constructor
  · rw [← h.zero]; exact le 0 j (Nat.zero_le _) hj
  · rw [← h.one]; exact le j N hj le_rfl

lemma sum_range_fin {N : ℕ} (f : ℕ → ℝ) (m : ℕ) (hm : m ≤ N) :
    ∑ j ∈ univ.filter (fun j : Fin N => j.val < m), f j.val = ∑ i ∈ range m, f i := by
  refine sum_bij (fun a _ => a.val) (fun a ha => ?_) (fun a _ b _ h => Fin.ext h)
    (fun b hb => ?_) (fun a _ => rfl)
  · exact mem_range.mpr (mem_filter.mp ha).2
  · have hb' := mem_range.mp hb
    exact ⟨⟨b, by omega⟩, mem_filter.mpr ⟨mem_univ _, hb'⟩, rfl⟩

lemma grid_cum {N : ℕ} {t : ℕ → ℝ} (h : Grid N t) (m : ℕ) (hm : m ≤ N) :
    ∑ j ∈ univ.filter (fun j : Fin N => j.val < m), gp t j = t m := by
  unfold gp
  rw [sum_range_fin (fun i => t (i+1) - t i) m hm, sum_range_sub t, h.zero, sub_zero]

lemma grid_lot {N : ℕ} {t : ℕ → ℝ} (h : Grid N t) : IsLottery (gp (N := N) t) := by
  refine ⟨fun k => ?_, ?_⟩
  · exact sub_nonneg.mpr (h.mono _ _ (Nat.lt_succ_self _) k.isLt).le
  · have := grid_cum h N le_rfl
    rw [filter_true_of_mem (fun a _ => a.isLt), h.one] at this
    exact this

lemma grid_value {N : ℕ} {t : ℕ → ℝ} (h : Grid N t) (w : ℝ → ℝ) (z : Fin N → ℝ) (hz : Antitone z) :
    V z w (gp t) = ∑ k, pw w t k * z k := by
  rw [V_ordered z hz]
  refine sum_congr rfl (fun k _ => ?_)
  have a : univ.filter (· ≤ k) = univ.filter (fun j : Fin N => j.val < k.val + 1) := by
    ext j; simp only [mem_filter, mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
  have b : univ.filter (· < k) = univ.filter (fun j : Fin N => j.val < k.val) := by
    ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
  rw [a, b, grid_cum h _ k.isLt, grid_cum h _ k.isLt.le, mul_comm]
  rfl

lemma pw_sum {N : ℕ} {t : ℕ → ℝ} (h : Grid N t) (w : ℝ → ℝ) (h0 : w 0 = 0) (h1 : w 1 = 1) :
    ∑ k : Fin N, pw w t k = 1 := by
  unfold pw
  rw [Fin.sum_univ_eq_sum_range (fun i => w (t (i+1)) - w (t i)),
    sum_range_sub (fun i => w (t i)), h.zero, h.one, h0, h1, sub_zero]

/-- a grid containing any finite set of probabilities -/
lemma exists_grid (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Set.Icc (0:ℝ) 1) :
    ∃ (N : ℕ) (t : ℕ → ℝ), Grid N t ∧ ∀ x ∈ T, ∃ j, j ≤ N ∧ t j = x := by
  set S := insert (0:ℝ) (insert 1 T) with hS
  have mS : ∀ x ∈ S, x ∈ Set.Icc (0:ℝ) 1 := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; norm_num
    rcases mem_insert.mp h with h | h
    · rw [h]; norm_num
    exact hT x h
  have two : 2 ≤ S.card := by
    have : ({0, 1} : Finset ℝ) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · rw [h]; exact mem_insert_self _ _
      · rw [mem_singleton.mp h]; exact mem_insert_of_mem (mem_insert_self _ _)
    simpa using card_le_card this
  set e := S.orderEmbOfFin rfl with he
  set t : ℕ → ℝ := fun j => if h : j < S.card then e ⟨j, h⟩ else 1 with ht
  have te : ∀ j (h : j < S.card), t j = e ⟨j, h⟩ := fun j h => by simp only [ht, dif_pos h]
  have onto : ∀ x ∈ S, ∃ j, ∃ h : j < S.card, e ⟨j, h⟩ = x := by
    intro x hx
    have : x ∈ Set.range e := by rw [he, range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := this
    exact ⟨i.val, i.isLt, hi⟩
  have emem : ∀ i, e i ∈ S := fun i => orderEmbOfFin_mem _ _ _
  refine ⟨S.card - 1, t, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [te 0 (by omega)]
    obtain ⟨j, hj, hje⟩ := onto 0 (mem_insert_self _ _)
    refine le_antisymm ?_ (mS _ (emem _)).1
    rw [← hje]
    exact e.monotone (Nat.zero_le j)
  · rw [te (S.card - 1) (by omega)]
    obtain ⟨j, hj, hje⟩ := onto 1 (mem_insert_of_mem (mem_insert_self _ _))
    refine le_antisymm (mS _ (emem _)).2 ?_
    rw [← hje]
    exact e.monotone (show j ≤ S.card - 1 by omega)
  · intro i j hij hj
    rw [te i (by omega), te j (by omega)]
    exact e.strictMono hij
  · intro x hx
    obtain ⟨j, hj, hje⟩ := onto x (mem_insert_of_mem (mem_insert_of_mem hx))
    exact ⟨j, by omega, by rw [te j hj, hje]⟩

/-! ## the reduced problem: outcomes in an interval `J`, individual utility `id` -/

variable (J : Set ℝ) (φ : ℝ → ℝ) (w0 : ℝ → ℝ) (w : Fin n → ℝ → ℝ)

/-- Pareto indifference -/
def PI : Prop := ∀ (r r' : ℕ) (z p : Fin r → ℝ) (z' p' : Fin r' → ℝ),
  (∀ k, z k ∈ J) → (∀ k, z' k ∈ J) → IsLottery p → IsLottery p' →
  (∀ i, V z (w i) p = V z' (w i) p') → V (φ ∘ z) w0 p = V (φ ∘ z') w0 p'

/-- weak Pareto -/
def WP : Prop := ∀ (r r' : ℕ) (z p : Fin r → ℝ) (z' p' : Fin r' → ℝ),
  (∀ k, z k ∈ J) → (∀ k, z' k ∈ J) → IsLottery p → IsLottery p' →
  (∀ i, V z' (w i) p' < V z (w i) p) → V (φ ∘ z') w0 p' < V (φ ∘ z) w0 p

/-- strong Pareto (the strict part) -/
def SPs : Prop := ∀ (r r' : ℕ) (z p : Fin r → ℝ) (z' p' : Fin r' → ℝ),
  (∀ k, z k ∈ J) → (∀ k, z' k ∈ J) → IsLottery p → IsLottery p' →
  (∀ i, V z' (w i) p' ≤ V z (w i) p) → (∃ i, V z' (w i) p' < V z (w i) p) →
  V (φ ∘ z') w0 p' < V (φ ∘ z) w0 p

variable {J φ w0 w}

lemma sure_mono (h0 : CW w0) (hw : ∀ i, CW (w i)) (hWP : WP J φ w0 w) : StrictMonoOn φ J := by
  intro x hx y hy hxy
  have := hWP 1 1 (fun _ => y) (fun _ => 1) (fun _ => x) (fun _ => 1) (fun _ => hy) (fun _ => hx)
    ⟨fun _ => zero_le_one, by simp⟩ ⟨fun _ => zero_le_one, by simp⟩ (fun i => by
      rw [V_sure _ _ (hw i).zero (hw i).one, V_sure _ _ (hw i).zero (hw i).one]; exact hxy)
  have e : ∀ c : ℝ, (φ ∘ fun _ : Fin 1 => c) = fun _ => φ c := fun c => rfl
  rwa [e, e, V_sure _ _ h0.zero h0.one, V_sure _ _ h0.zero h0.one] at this

lemma pos_n (h0 : CW w0) (hw : ∀ i, CW (w i)) (hWP : WP J φ w0 w) (y : ℝ) (hy : y ∈ J) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have := hWP 1 1 (fun _ => y) (fun _ => 1) (fun _ => y) (fun _ => 1) (fun _ => hy) (fun _ => hy)
      ⟨fun _ => zero_le_one, by simp⟩ ⟨fun _ => zero_le_one, by simp⟩ (fun i => i.elim0)
    exact absurd this (lt_irrefl _)
  · exact h

/-- grid values of society, `φ` increasing and `z` nonincreasing -/
lemma soc_value {N : ℕ} {t : ℕ → ℝ} (hg : Grid N t) (hφ : MonotoneOn φ J) (z : Fin N → ℝ)
    (hz : Antitone z) (hzJ : ∀ k, z k ∈ J) : V (φ ∘ z) w0 (gp t) = ∑ k, pw w0 t k * φ (z k) :=
  grid_value hg w0 (φ ∘ z) (fun i j h => hφ (hzJ _) (hzJ _) (hz h))

/-- Step 2: `φ` is affine near every point of the interior of `J` -/
lemma locally_affine (h0 : CW w0) (hw : ∀ i, CW (w i)) (hPI : PI J φ w0 w) (hWP : WP J φ w0 w)
    (y0 : ℝ) (hy0 : y0 ∈ interior J) :
    ∃ r > 0, ∃ κ ρ : ℝ, ∀ x ∈ Set.Ioo (y0 - r) (y0 + r), φ x = κ + ρ * x := by
  have hmono := sure_mono h0 hw hWP
  set t : ℕ → ℝ := fun j => (j:ℝ) / (n + 1) with ht
  have hg : Grid (n + 1) t := by
    refine ⟨by simp [ht], ?_, fun i j hij _ => ?_⟩
    · simp only [ht, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)
    · simp only [ht]
      exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)
  -- a nonzero direction invisible to every individual
  set M : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun i => ∑ k, (pw (w i) t k) • LinearMap.proj k) with hM
  have Mapp : ∀ v i, M v i = ∑ k, pw (w i) t k * v k := by
    intro v i; simp [hM]
  have kerne : LinearMap.ker M ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hvk, hv0⟩ := (Submodule.ne_bot_iff _).mp kerne
  have hv : ∀ i, ∑ k, pw (w i) t k * v k = 0 := fun i => by
    rw [← Mapp, LinearMap.mem_ker.mp hvk]; rfl
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hv0
  have hl' : v l ≠ 0 := hl
  -- a strictly decreasing interior point with `z_l = y0`
  obtain ⟨ε0, ε0pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y0 hy0
  have inJ : ∀ x, |x - y0| < ε0 → x ∈ J := fun x hx =>
    interior_subset (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
  set h := ε0 / (2 * (n + 1)) with hh
  have hpos : 0 < h := by positivity
  have hn1 : h * (n + 1) = ε0 / 2 := by rw [hh]; field_simp
  set zs : Fin (n+1) → ℝ := fun k => y0 + ((l.val:ℝ) - k.val) * h with hzs
  have zsl : zs l = y0 := by simp [hzs]
  have zsn : ∀ k, |zs k - y0| ≤ ε0 / 2 := by
    intro k
    have b : |((l.val:ℝ) - k.val)| ≤ (n + 1 : ℝ) := by
      have a1 : (l.val:ℝ) ≤ n + 1 := by exact_mod_cast l.isLt.le
      have a2 : (k.val:ℝ) ≤ n + 1 := by exact_mod_cast k.isLt.le
      rw [abs_le]
      constructor <;> linarith [(Nat.cast_nonneg l.val : (0:ℝ) ≤ l.val),
        (Nat.cast_nonneg k.val : (0:ℝ) ≤ k.val)]
    have e : zs k - y0 = ((l.val:ℝ) - k.val) * h := by simp [hzs]
    rw [e, abs_mul, abs_of_pos hpos, ← hn1, mul_comm h]
    exact mul_le_mul_of_nonneg_right b hpos.le
  have gap : ∀ a b : Fin (n+1), a < b → h ≤ zs a - zs b := by
    intro a b hab
    have : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hab
    have e : zs a - zs b = ((b.val:ℝ) - a.val) * h := by simp only [hzs]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (b.val:ℝ) - a.val by linarith) hpos.le
    linarith
  -- perturbations of size < h/4 keep order and membership
  have good : ∀ z : Fin (n+1) → ℝ, (∀ k, |z k - zs k| < h / 2) → Antitone z ∧ ∀ k, z k ∈ J := by
    intro z hz
    refine ⟨?_, fun k => ?_⟩
    · intro a b hab
      rcases eq_or_lt_of_le hab with e | e
      · rw [e]
      · have g := gap a b e
        have h1 := abs_lt.mp (hz a)
        have h2 := abs_lt.mp (hz b)
        linarith
    · apply inJ
      have hhle : h ≤ ε0 / 2 := by
        rw [← hn1]
        have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ n + 1 by
          have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith) hpos.le
        linarith
      have := abs_sub_le (z k) (zs k) y0
      have := hz k
      have := zsn k
      linarith
  set V1 := ∑ k, |v k| with hV1
  have V1nn : 0 ≤ V1 := sum_nonneg (fun _ _ => abs_nonneg _)
  set η := |v l| * (h / (4 * (V1 + 1))) with hη
  have ηpos : 0 < η := mul_pos (abs_pos.mpr hl') (by positivity)
  -- translation invariance of the increments
  have incr : ∀ y, |y - y0| < h / 4 → ∀ δ, |δ| < η → φ (y + δ) - φ y = φ (y0 + δ) - φ y0 := by
    intro y hy δ hδ
    set ε := δ / v l with hε
    have εb : |ε| < h / (4 * (V1 + 1)) := by
      rw [hε, abs_div, div_lt_iff₀ (abs_pos.mpr hl'), mul_comm]
      exact hδ
    have εv : ∀ k, |ε * v k| < h / 4 := by
      intro k
      have vk : |v k| ≤ V1 := single_le_sum (f := fun k => |v k|) (fun _ _ => abs_nonneg _)
        (mem_univ k)
      rw [abs_mul]
      have e : h / (4 * (V1 + 1)) * (V1 + 1) = h / 4 := by field_simp
      calc |ε| * |v k| ≤ h / (4 * (V1 + 1)) * V1 :=
            mul_le_mul εb.le vk (abs_nonneg _) (by positivity)
        _ < h / (4 * (V1 + 1)) * (V1 + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = h / 4 := e
    have εvl : ε * v l = δ := by rw [hε, div_mul_cancel₀ _ hl']
    have key : ∀ s, |s - y0| < h / 4 →
        ∑ k, pw w0 t k * (φ (Function.update zs l s k + ε * v k) - φ (Function.update zs l s k)) = 0 := by
      intro s hs
      set z := Function.update zs l s with hz
      have zc : ∀ k, |z k - zs k| < h / 4 := by
        intro k
        by_cases hk : k = l
        · rw [hk, hz, Function.update_self, zsl]; exact hs
        · rw [hz, Function.update_of_ne hk, sub_self, abs_zero]; positivity
      have g1 := good z (fun k => lt_trans (zc k) (by linarith))
      have g2 := good (fun k => z k + ε * v k) (fun k => by
        have := abs_add_le (z k - zs k) (ε * v k)
        have e : z k + ε * v k - zs k = (z k - zs k) + ε * v k := by ring
        rw [e]
        have := zc k
        have := εv k
        linarith)
      have := hPI (n+1) (n+1) (fun k => z k + ε * v k) (gp t) z (gp t) g2.2 g1.2 (grid_lot hg)
        (grid_lot hg) (fun i => by
          rw [grid_value hg _ _ g2.1, grid_value hg _ _ g1.1]
          have e : ∑ k, pw (w i) t k * (z k + ε * v k)
              = ∑ k, pw (w i) t k * z k + ε * ∑ k, pw (w i) t k * v k := by
            rw [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl (fun k _ => by ring)
          rw [e, hv i, mul_zero, add_zero])
      rw [soc_value hg hmono.monotoneOn _ g2.1 g2.2, soc_value hg hmono.monotoneOn _ g1.1 g1.2] at this
      simp only [mul_sub, sum_sub_distrib]
      rw [this, sub_self]
    have k1 := key y hy
    have k2 := key y0 (by rw [sub_self, abs_zero]; positivity)
    have diff : ∑ k, pw w0 t k * (φ (Function.update zs l y k + ε * v k) - φ (Function.update zs l y k))
        - ∑ k, pw w0 t k * (φ (Function.update zs l y0 k + ε * v k) - φ (Function.update zs l y0 k))
        = pw w0 t l * ((φ (y + ε * v l) - φ y) - (φ (y0 + ε * v l) - φ y0)) := by
      rw [← sum_sub_distrib, sum_eq_single l]
      · rw [Function.update_self, Function.update_self]; ring
      · intro k _ hk
        rw [Function.update_of_ne hk, Function.update_of_ne hk, sub_self]
      · simp
    rw [k1, k2, sub_self, εvl] at diff
    have π0 : 0 < pw w0 t l := by
      have a : t l.val < t (l.val + 1) := hg.mono _ _ (Nat.lt_succ_self _) l.isLt
      exact sub_pos.mpr (h0.mono (hg.mem l.isLt.le) (hg.mem l.isLt) a)
    rcases mul_eq_zero.mp diff.symm with e | e
    · exact absurd e π0.ne'
    · linarith
  -- midpoint affinity and Lemma A
  set r := min (h / 4) η with hr
  have rpos : 0 < r := lt_min (by positivity) ηpos
  have rh : r ≤ h / 4 := min_le_left _ _
  have rη : r ≤ η := min_le_right _ _
  have subJ : Set.Ioo (y0 - r) (y0 + r) ⊆ J := by
    intro x hx
    apply inJ
    have hhle : h ≤ ε0 / 2 := by
      rw [← hn1]
      have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ n + 1 by
        have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith) hpos.le
      linarith
    rw [abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have mid : ∀ a ∈ Set.Ioo (y0 - r) (y0 + r), ∀ b ∈ Set.Ioo (y0 - r) (y0 + r), a ≤ b →
      φ ((1 - 1/2) * a + (1/2) * b) = (1 - 1/2) * φ a + (1/2) * φ b := by
    intro a ha b hb hab
    set δ := (b - a) / 2 with hδ
    have δb : |δ| < η := by
      rw [abs_of_nonneg (by rw [hδ]; linarith)]
      exact lt_of_lt_of_le (by rw [hδ]; linarith [ha.1, hb.2]) rη
    set c := (1 - 1/2) * a + (1/2) * b with hc
    have e1 : a + δ = c := by rw [hc, hδ]; ring
    have e2 : c + δ = b := by rw [hc, hδ]; ring
    have na : |a - y0| < h / 4 := by
      rw [abs_lt]; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have nc : |c - y0| < h / 4 := by
      rw [abs_lt, hc]; exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
    have i1 := incr a na δ δb
    have i2 := incr c nc δ δb
    rw [e1] at i1
    rw [e2] at i2
    linarith
  have := (LPC.LemmaA.lemmaA isOpen_Ioo Set.ordConnected_Ioo (hmono.monotoneOn.mono subJ)
    (q := 1/2) (q0 := 1/2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ mid).1
  obtain ⟨κ, ρ, hk⟩ := this
  exact ⟨r, rpos, κ, ρ, hk⟩

/-- `φ` is affine on all of `J`, including the endpoints of `J` that belong to `J` -/
theorem affine_on_J (hJc : J.OrdConnected) (hJne : (interior J).Nonempty) (h0 : CW w0)
    (hw : ∀ i, CW (w i)) (hPI : PI J φ w0 w) (hWP : WP J φ w0 w) :
    ∃ α β : ℝ, 0 < α ∧ ∀ x ∈ J, φ x = α * x + β := by
  have hmono := sure_mono h0 hw hWP
  have loc := locally_affine h0 hw hPI hWP
  have Ic : IsPreconnected (interior J) := (hJc.convex.interior).isPreconnected
  have der : ∀ y ∈ interior J, ∃ ρ : ℝ, ∀ᶠ x in 𝓝 y, HasDerivAt φ ρ x := by
    intro y hy
    obtain ⟨r, rpos, κ, ρ, h⟩ := loc y hy
    refine ⟨ρ, ?_⟩
    have hy' : y ∈ Set.Ioo (y - r) (y + r) := ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hy'] with x hx
    have e : φ =ᶠ[𝓝 x] fun z => κ + ρ * z := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using h z hz
    have : HasDerivAt (fun z : ℝ => κ + ρ * z) ρ x := by
      simpa using ((hasDerivAt_id x).const_mul ρ).const_add κ
    exact this.congr_of_eventuallyEq e
  have dd : ∀ y ∈ interior J, HasDerivAt (deriv φ) 0 y := by
    intro y hy
    obtain ⟨ρ, h⟩ := der y hy
    have : deriv φ =ᶠ[𝓝 y] fun _ => ρ := by
      filter_upwards [h] with x hx using hx.deriv
    exact (hasDerivAt_const y ρ).congr_of_eventuallyEq this
  obtain ⟨y1, hy1⟩ := hJne
  set α := deriv φ y1 with hα
  have dc : ∀ y ∈ interior J, deriv φ y = α := fun y hy =>
    isOpen_interior.is_const_of_deriv_eq_zero Ic
      (fun t ht => (dd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (dd t ht).deriv) hy hy1
  have gd : ∀ y ∈ interior J, HasDerivAt (fun x => φ x - α * x) 0 y := by
    intro y hy
    obtain ⟨ρ, h⟩ := der y hy
    have h1 := h.self_of_nhds
    have e : ρ = α := by rw [← h1.deriv]; exact dc y hy
    have := h1.sub ((hasDerivAt_id y).const_mul α)
    exact this.congr_deriv (by rw [e]; ring)
  set β := φ y1 - α * y1 with hβ
  have inner : ∀ x ∈ interior J, φ x = α * x + β := by
    intro x hx
    have : (fun x => φ x - α * x) x = (fun x => φ x - α * x) y1 :=
      isOpen_interior.is_const_of_deriv_eq_zero Ic
        (fun t ht => (gd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (gd t ht).deriv) hx hy1
    simp only at this
    rw [hβ]; linarith
  -- two interior points
  obtain ⟨ε, εpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y1 hy1
  have y2m : y1 + ε / 2 ∈ interior J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have αpos : 0 < α := by
    have := hmono (interior_subset hy1) (interior_subset y2m) (by linarith)
    rw [inner _ hy1, inner _ y2m] at this
    have e : α * (y1 + ε / 2) + β - (α * y1 + β) = α * (ε / 2) := by ring
    have h2 : 0 < α * (ε / 2) := by linarith
    exact pos_of_mul_pos_left h2 (by linarith)
  have npos := pos_n h0 hw hWP y1 (interior_subset hy1)
  -- the values at `1/2`
  have half : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have wh : ∀ v : ℝ → ℝ, CW v → 0 < v (1/2) ∧ v (1/2) < 1 := by
    intro v hv
    constructor
    · rw [← hv.zero]
      exact hv.mono (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by norm_num) half (by norm_num)
    · have := hv.mono half (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by norm_num)
        (show (1/2:ℝ) < 1 by norm_num)
      rwa [hv.one] at this
  set q0 := w0 (1/2) with hq0
  have q0p := wh w0 h0
  have : Nonempty (Fin n) := ⟨⟨0, npos⟩⟩
  have grid2 : Grid 2 (fun j => (j:ℝ) / 2) := by
    refine ⟨by norm_num, by norm_num, fun i j hij _ => ?_⟩
    have : (i:ℝ) < j := by exact_mod_cast hij
    linarith
  have gp2 : ∀ (v : ℝ → ℝ), v 0 = 0 → v 1 = 1 → ∀ z : Fin 2 → ℝ, z 1 ≤ z 0 →
      V z v (gp (fun j => (j:ℝ) / 2)) = z 1 + (z 0 - z 1) * v (1/2) := by
    intro v v0 v1 z hz
    have a : Antitone z := by
      rw [Fin.antitone_iff_succ_le]; intro i; fin_cases i; simpa using hz
    rw [grid_value grid2 v z a, Fin.sum_univ_two]
    simp [pw, v0, v1]
    ring
  have endpoint : ∀ x ∈ J, x ∉ interior J → φ x = α * x + β := by
    intro b hb hbi
    have side : (∀ y ∈ interior J, y < b) ∨ (∀ y ∈ interior J, b < y) := by
      by_contra h
      push Not at h
      obtain ⟨⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩ := h
      have l1 : b < u1 := lt_of_le_of_ne h1 (fun e => hbi (e ▸ hu1))
      have l2 : u2 < b := lt_of_le_of_ne h2 (fun e => hbi (e ▸ hu2))
      apply hbi
      refine interior_maximal (show Set.Ioo u2 u1 ⊆ J from fun z hz => ?_) isOpen_Ioo ⟨l2, l1⟩
      exact hJc.out (interior_subset hu2) (interior_subset hu1) ⟨hz.1.le, hz.2.le⟩
    -- points of the open segment between an interior point and `b` are interior
    have segi : ∀ y ∈ interior J, ∀ z, (y < z ∧ z < b) ∨ (b < z ∧ z < y) → z ∈ interior J := by
      intro y hy z hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine interior_maximal (show Set.Ioo y b ⊆ J from fun a ha => ?_) isOpen_Ioo ⟨h1, h2⟩
        exact hJc.out (interior_subset hy) hb ⟨ha.1.le, ha.2.le⟩
      · refine interior_maximal (show Set.Ioo b y ⊆ J from fun a ha => ?_) isOpen_Ioo ⟨h1, h2⟩
        exact hJc.out hb (interior_subset hy) ⟨ha.1.le, ha.2.le⟩
    rcases side with up | low
    · -- upper endpoint
      set η := φ b - (α * b + β) with hη
      have ηnn : 0 ≤ η := by
        by_contra hc
        push Not at hc
        -- a point close to `b` would have a larger value than `b`
        set z := max ((y1 + b) / 2) (b + η / (2 * α)) with hz
        have y1b := up y1 hy1
        have zlt : z < b := max_lt (by linarith) (by
          have : η / (2 * α) < 0 := div_neg_of_neg_of_pos hc (by linarith)
          linarith)
        have zgt : y1 < z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have zi := segi y1 hy1 z (Or.inl ⟨zgt, zlt⟩)
        have h1 := hmono (interior_subset zi) hb zlt
        rw [inner z zi] at h1
        have h2 : b + η / (2 * α) ≤ z := le_max_right _ _
        have h3 := mul_le_mul_of_nonneg_left h2 αpos.le
        have e : α * (b + η / (2 * α)) = α * b + η / 2 := by field_simp
        linarith
      rcases eq_or_lt_of_le ηnn with e | ηpos
      · rw [hη] at e; linarith
      exfalso
      obtain ⟨im, -, hM⟩ := exists_max_image univ (fun i => w i (1/2)) univ_nonempty
      set M := w im (1/2) with hMdef
      have Mlt : M < 1 := (wh _ (hw im)).2
      have Mpos : 0 < M := (wh _ (hw im)).1
      set K := α * ((1 + M) / 2) with hK
      have Kpos : 0 < K := mul_pos αpos (by linarith)
      set d := min ((b - y1) / 2) (η * q0 / (2 * K)) with hd
      have y1b := up y1 hy1
      have dpos : 0 < d := lt_min (by linarith) (div_pos (mul_pos ηpos q0p.1) (by linarith))
      set y := b - d with hy
      have yi : y ∈ interior J := by
        have h1 : d ≤ (b - y1) / 2 := min_le_left _ _
        exact segi y1 hy1 y (Or.inl ⟨by linarith, by linarith⟩)
      set s := y + (b - y) * ((1 + M) / 2) with hs
      have sy : y < s := by
        have := mul_pos (show 0 < b - y by linarith) (show 0 < (1+M)/2 by linarith)
        linarith
      have sb : s < b := by
        have := mul_lt_mul_of_pos_left (show (1+M)/2 < 1 by linarith) (show 0 < b - y by linarith)
        linarith
      have si' : s ∈ interior J := segi y yi s (Or.inl ⟨sy, sb⟩)
      have zB : (![b, y] : Fin 2 → ℝ) 1 ≤ (![b, y] : Fin 2 → ℝ) 0 := by
        show y ≤ b
        linarith
      have wp := hWP 1 2 (fun _ => s) (fun _ => 1) ![b, y] (gp (fun j => (j:ℝ) / 2))
        (fun _ => interior_subset si') (fun k => by
          fin_cases k
          exacts [hb, interior_subset yi]) ⟨fun _ => zero_le_one, by simp⟩ (grid_lot grid2)
        (fun i => by
          rw [V_sure _ _ (hw i).zero (hw i).one, gp2 _ (hw i).zero (hw i).one _ zB]
          show y + (b - y) * w i (1/2) < s
          have h1 : w i (1/2) ≤ M := hM i (mem_univ _)
          have := mul_lt_mul_of_pos_left (show w i (1/2) < (1+M)/2 by linarith)
            (show 0 < b - y by linarith)
          linarith)
      have e1 : (φ ∘ fun _ : Fin 1 => s) = fun _ => φ s := rfl
      have e2 : (φ ∘ ![b, y]) = ![φ b, φ y] := by funext k; fin_cases k <;> rfl
      have zB' : (![φ b, φ y] : Fin 2 → ℝ) 1 ≤ (![φ b, φ y] : Fin 2 → ℝ) 0 :=
        (hmono (interior_subset yi) hb (by linarith)).le
      rw [e1, e2, V_sure _ _ h0.zero h0.one, gp2 _ h0.zero h0.one _ zB'] at wp
      change φ y + (φ b - φ y) * q0 < φ s at wp
      have fb : φ b = α * b + β + η := by rw [hη]; ring
      rw [inner y yi, inner s si', fb] at wp
      have h2 : d ≤ η * q0 / (2 * K) := min_le_right _ _
      have h3 := mul_le_mul_of_nonneg_left h2 Kpos.le
      have e3 : K * (η * q0 / (2 * K)) = η * q0 / 2 := by field_simp
      have h4 : (α * s + β) - (α * y + β + (α * b + β + η - (α * y + β)) * q0)
          = K * d - α * d * q0 - η * q0 := by rw [hs, hK, hy]; ring
      have h5 : 0 ≤ α * d * q0 := mul_nonneg (mul_nonneg αpos.le dpos.le) q0p.1.le
      have h6 : 0 < η * q0 := mul_pos ηpos q0p.1
      linarith
    · -- lower endpoint
      set η := (α * b + β) - φ b with hη
      have ηnn : 0 ≤ η := by
        by_contra hc
        push Not at hc
        set z := min ((y1 + b) / 2) (b - η / (2 * α)) with hz
        have y1b := low y1 hy1
        have zgt : b < z := lt_min (by linarith) (by
          have : η / (2 * α) < 0 := div_neg_of_neg_of_pos hc (by linarith)
          linarith)
        have zlt : z < y1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have zi := segi y1 hy1 z (Or.inr ⟨zgt, zlt⟩)
        have h1 := hmono hb (interior_subset zi) zgt
        rw [inner z zi] at h1
        have h2 : z ≤ b - η / (2 * α) := min_le_right _ _
        have h3 := mul_le_mul_of_nonneg_left h2 αpos.le
        have e : α * (b - η / (2 * α)) = α * b - η / 2 := by field_simp
        linarith
      rcases eq_or_lt_of_le ηnn with e | ηpos
      · rw [hη] at e; linarith
      exfalso
      obtain ⟨im, -, hM⟩ := exists_min_image univ (fun i => w i (1/2)) univ_nonempty
      set m := w im (1/2) with hmdef
      have mlt : m < 1 := (wh _ (hw im)).2
      have mpos : 0 < m := (wh _ (hw im)).1
      have q1 : 0 < 1 - q0 := by linarith [q0p.2]
      set d := min ((y1 - b) / 2) (η * (1 - q0) / (2 * α)) with hd
      have y1b := low y1 hy1
      have dpos : 0 < d := lt_min (by linarith) (div_pos (mul_pos ηpos q1) (by linarith))
      set y := b + d with hy
      have yi : y ∈ interior J := by
        have h1 : d ≤ (y1 - b) / 2 := min_le_left _ _
        exact segi y1 hy1 y (Or.inr ⟨by linarith, by linarith⟩)
      set s := b + (y - b) * (m / 2) with hs
      have sb : b < s := by
        have := mul_pos (show 0 < y - b by linarith) (show 0 < m/2 by linarith)
        linarith
      have sy : s < y := by
        have := mul_lt_mul_of_pos_left (show m/2 < 1 by linarith) (show 0 < y - b by linarith)
        linarith
      have si' : s ∈ interior J := segi y yi s (Or.inr ⟨sb, sy⟩)
      have zA : (![y, b] : Fin 2 → ℝ) 1 ≤ (![y, b] : Fin 2 → ℝ) 0 := by
        show b ≤ y
        linarith
      have wp := hWP 2 1 ![y, b] (gp (fun j => (j:ℝ) / 2)) (fun _ => s) (fun _ => 1)
        (fun k => by
          fin_cases k
          exacts [interior_subset yi, hb]) (fun _ => interior_subset si') (grid_lot grid2)
        ⟨fun _ => zero_le_one, by simp⟩
        (fun i => by
          rw [V_sure _ _ (hw i).zero (hw i).one, gp2 _ (hw i).zero (hw i).one _ zA]
          show s < b + (y - b) * w i (1/2)
          have h1 : m ≤ w i (1/2) := hM i (mem_univ _)
          have := mul_lt_mul_of_pos_left (show m/2 < w i (1/2) by linarith)
            (show 0 < y - b by linarith)
          linarith)
      have e1 : (φ ∘ fun _ : Fin 1 => s) = fun _ => φ s := rfl
      have e2 : (φ ∘ ![y, b]) = ![φ y, φ b] := by funext k; fin_cases k <;> rfl
      have zA' : (![φ y, φ b] : Fin 2 → ℝ) 1 ≤ (![φ y, φ b] : Fin 2 → ℝ) 0 :=
        (hmono hb (interior_subset yi) (by linarith)).le
      rw [e1, e2, V_sure _ _ h0.zero h0.one, gp2 _ h0.zero h0.one _ zA'] at wp
      change φ s < φ b + (φ y - φ b) * q0 at wp
      have fb : φ b = α * b + β - η := by rw [hη]; ring
      rw [inner y yi, inner s si', fb] at wp
      have h2 : d ≤ η * (1 - q0) / (2 * α) := min_le_right _ _
      have h3 := mul_le_mul_of_nonneg_left h2 αpos.le
      have e3 : α * (η * (1 - q0) / (2 * α)) = η * (1 - q0) / 2 := by field_simp
      have h4 : (α * b + β - η + (α * y + β - (α * b + β - η)) * q0) - (α * s + β)
          = α * d * q0 - α * d * (m / 2) - η * (1 - q0) := by rw [hs, hy]; ring
      have h5 : 0 ≤ α * d * (m / 2) := mul_nonneg (mul_nonneg αpos.le dpos.le) (by linarith)
      have h6 : α * d * q0 ≤ α * d := by
        have := mul_le_mul_of_nonneg_left q0p.2.le (mul_nonneg αpos.le dpos.le)
        linarith
      have h7 : 0 < η * (1 - q0) := mul_pos ηpos q1
      linarith
  refine ⟨α, β, αpos, fun x hx => ?_⟩
  by_cases h : x ∈ interior J
  · exact inner x h
  · exact endpoint x hx h

/-- society's grid values once `φ` is affine -/
lemma soc_affine {α β : ℝ} (haff : ∀ x ∈ J, φ x = α * x + β) (hα : 0 ≤ α) (h0 : CW w0) {r : ℕ}
    (z p : Fin r → ℝ) (hz : ∀ k, z k ∈ J) (hp : IsLottery p) :
    V (φ ∘ z) w0 p = α * V z w0 p + β := by
  have : φ ∘ z = fun x => α * z x + β := funext (fun k => haff _ (hz k))
  rw [this, V_affine z p hp w0 h0.zero h0.one α β hα]

/-- strictly decreasing grid points in the interior of `J` and their small perturbations -/
lemma interior_point (hJne : (interior J).Nonempty) (N : ℕ) (h : Fin N → ℝ) :
    ∃ z : Fin N → ℝ, ∃ τ > 0, Antitone z ∧ (∀ k, z k ∈ J) ∧
      Antitone (fun k => z k + τ * h k) ∧ ∀ k, z k + τ * h k ∈ J := by
  obtain ⟨y, hy⟩ := hJne
  obtain ⟨ε, εpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have inJ : ∀ x, |x - y| < ε → x ∈ J := fun x hx =>
    interior_subset (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
  set d := ε / (2 * (N + 1)) with hd
  have dpos : 0 < d := by positivity
  have hdN : d * (N + 1) = ε / 2 := by rw [hd]; field_simp
  set z : Fin N → ℝ := fun k => y - (k.val:ℝ) * d with hz
  set H := ∑ k, |h k| with hH
  have Hnn : 0 ≤ H := sum_nonneg (fun _ _ => abs_nonneg _)
  set τ := d / (2 * (H + 1)) with hτ
  have τpos : 0 < τ := by positivity
  have τh : ∀ k, |τ * h k| < d / 2 := by
    intro k
    have hk : |h k| ≤ H := single_le_sum (f := fun k => |h k|) (fun _ _ => abs_nonneg _) (mem_univ k)
    rw [abs_mul, abs_of_pos τpos]
    have e : τ * (H + 1) = d / 2 := by rw [hτ]; field_simp
    have := mul_le_mul_of_nonneg_left hk τpos.le
    have := mul_lt_mul_of_pos_left (show H < H + 1 by linarith) τpos
    linarith
  have zn : ∀ k, |z k - y| + d / 2 < ε := by
    intro k
    have e : z k - y = -((k.val:ℝ) * d) := by simp only [hz]; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) dpos.le)]
    have a : (k.val:ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
    have := mul_le_mul_of_nonneg_right a dpos.le
    have e2 : d * (N + 1) = (N:ℝ) * d + d := by ring
    linarith
  have gap : ∀ a b : Fin N, a < b → d ≤ z a - z b := by
    intro a b hab
    have : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hab
    have e : z a - z b = ((b.val:ℝ) - a.val) * d := by simp only [hz]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (b.val:ℝ) - a.val by linarith) dpos.le
    linarith
  refine ⟨z, τ, τpos, ?_, fun k => ?_, ?_, fun k => ?_⟩
  · intro a b hab
    rcases eq_or_lt_of_le hab with e | e
    · rw [e]
    · have := gap a b e; linarith
  · exact inJ _ (by have := zn k; linarith)
  · intro a b hab
    rcases eq_or_lt_of_le hab with e | e
    · rw [e]
    · have g := gap a b e
      have h1 := abs_lt.mp (τh a)
      have h2 := abs_lt.mp (τh b)
      simp only
      linarith
  · apply inJ
    have := abs_add_le (z k - y) (τ * h k)
    have e : z k + τ * h k - y = (z k - y) + τ * h k := by ring
    rw [e]
    have := τh k
    have := zn k
    linarith

/-- Step 3: on every grid the social increments are a mixture of the individual ones -/
lemma grid_mixture (hJne : (interior J).Nonempty) {α β : ℝ} (haff : ∀ x ∈ J, φ x = α * x + β)
    (hα : 0 < α) (h0 : CW w0) (hw : ∀ i, CW (w i)) (hWP : WP J φ w0 w) {N : ℕ} {t : ℕ → ℝ}
    (hg : Grid N t) :
    ∃ lam ∈ stdSimplex ℝ (Fin n), ∀ k : Fin N, pw w0 t k = ∑ i, lam i * pw (w i) t k := by
  set M : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    ∑ i, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (pw (w i) t) with hM
  have Mapp : ∀ lam k, M lam k = ∑ i, lam i * pw (w i) t k := by
    intro lam k
    simp [hM, Finset.sum_apply]
  have key : pw w0 t ∈ M '' stdSimplex ℝ (Fin n) := by
    by_contra hc
    have conv : Convex ℝ (M '' stdSimplex ℝ (Fin n)) := (convex_stdSimplex ℝ (Fin n)).linear_image M
    have closed : IsClosed (M '' stdSimplex ℝ (Fin n)) :=
      ((isCompact_stdSimplex ℝ (Fin n)).image M.continuous_of_finiteDimensional).isClosed
    obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_point_closed conv closed hc
    set h : Fin N → ℝ := fun k => f (Pi.single k 1) - c with hh
    have expand : ∀ y : Fin N → ℝ, f y = ∑ k, y k * f (Pi.single k 1) := by
      intro y
      conv_lhs => rw [pi_eq_sum_univ' y]
      rw [map_sum]
      exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
    have dot : ∀ v : ℝ → ℝ, v 0 = 0 → v 1 = 1 → ∑ k, pw v t k * h k = f (pw v t) - c := by
      intro v v0 v1
      rw [expand (pw v t)]
      simp only [hh, mul_sub, sum_sub_distrib]
      rw [← sum_mul, pw_sum hg v v0 v1, one_mul]
    obtain ⟨z, τ, τpos, a1, m1, a2, m2⟩ := interior_point hJne N h
    have lin : ∀ v : ℝ → ℝ, v 0 = 0 → v 1 = 1 →
        V (fun k => z k + τ * h k) v (gp t) = V z v (gp t) + τ * (f (pw v t) - c) := by
      intro v v0 v1
      rw [grid_value hg _ _ a2, grid_value hg _ _ a1, ← dot v v0 v1, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun k _ => by ring)
    have ind : ∀ i, c < f (pw (w i) t) := by
      intro i
      refine h2 _ ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
      funext k
      rw [Mapp, sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have := hWP N N (fun k => z k + τ * h k) (gp t) z (gp t) m2 m1 (grid_lot hg) (grid_lot hg)
      (fun i => by
        rw [lin _ (hw i).zero (hw i).one]
        have := mul_pos τpos (sub_pos.mpr (ind i))
        linarith)
    rw [soc_affine haff hα.le h0 _ _ m1 (grid_lot hg), soc_affine haff hα.le h0 _ _ m2 (grid_lot hg),
      lin _ h0.zero h0.one] at this
    have neg := mul_neg_of_pos_of_neg τpos (sub_neg.mpr h1)
    have := mul_neg_of_pos_of_neg hα neg
    linarith
  obtain ⟨lam, hl, e⟩ := key
  exact ⟨lam, hl, fun k => by rw [← e, Mapp]⟩

/-- Step 4: compactness -/
lemma global_mixture (hJne : (interior J).Nonempty) {α β : ℝ} (haff : ∀ x ∈ J, φ x = α * x + β)
    (hα : 0 < α) (h0 : CW w0) (hw : ∀ i, CW (w i)) (hWP : WP J φ w0 w) :
    ∃ lam ∈ stdSimplex ℝ (Fin n), ∀ s ∈ Set.Icc (0:ℝ) 1, w0 s = ∑ i, lam i * w i s := by
  set C : Set.Icc (0:ℝ) 1 → Set (Fin n → ℝ) :=
    fun s => {lam | w0 s.1 = ∑ i, lam i * w i s.1} with hC
  have closed : ∀ s, IsClosed (C s) := fun s =>
    isClosed_eq continuous_const (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul continuous_const))
  have fin : ∀ T : Finset (Set.Icc (0:ℝ) 1), (stdSimplex ℝ (Fin n) ∩ ⋂ s ∈ T, C s).Nonempty := by
    intro T
    obtain ⟨N, t, hg, hcov⟩ := exists_grid (T.image Subtype.val) (fun x hx => by
      obtain ⟨s, -, rfl⟩ := mem_image.mp hx; exact s.2)
    obtain ⟨lam, hl, h⟩ := grid_mixture hJne haff hα h0 hw hWP hg
    refine ⟨lam, hl, Set.mem_iInter₂.mpr (fun s hs => ?_)⟩
    obtain ⟨j, hj, e⟩ := hcov s.1 (mem_image_of_mem _ hs)
    have part : ∀ v : ℝ → ℝ, v 0 = 0 → ∑ k ∈ range j, (v (t (k+1)) - v (t k)) = v (t j) := by
      intro v v0
      rw [sum_range_sub (fun k => v (t k)), hg.zero, v0, sub_zero]
    show w0 s.1 = ∑ i, lam i * w i s.1
    rw [← e, ← part w0 h0.zero]
    have : ∑ i, lam i * w i (t j) = ∑ i, ∑ k ∈ range j, lam i * (w i (t (k+1)) - w i (t k)) := by
      refine sum_congr rfl (fun i _ => ?_)
      rw [← mul_sum, part (w i) (hw i).zero]
    rw [this, sum_comm]
    refine sum_congr rfl (fun k hk => ?_)
    have hkN : k < N := lt_of_lt_of_le (mem_range.mp hk) hj
    exact h ⟨k, hkN⟩
  obtain ⟨lam, hl, h⟩ := (isCompact_stdSimplex ℝ (Fin n)).inter_iInter_nonempty C closed fin
  exact ⟨lam, hl, fun s hs => Set.mem_iInter.mp h ⟨s, hs⟩⟩

/-- necessity under strong Pareto: positive weights -/
lemma positive_mixture (hJne : (interior J).Nonempty) {α β : ℝ} (haff : ∀ x ∈ J, φ x = α * x + β)
    (hα : 0 < α) (h0 : CW w0) (hw : ∀ i, CW (w i)) (hSP : SPs J φ w0 w)
    (ls : Fin n → ℝ) (hls : ls ∈ stdSimplex ℝ (Fin n))
    (hmix : ∀ s ∈ Set.Icc (0:ℝ) 1, w0 s = ∑ i, ls i * w i s) :
    ∃ a ∈ stdSimplex ℝ (Fin n), (∀ i, 0 < a i) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, w0 s = ∑ i, a i * w i s := by
  set Lset : Set (Fin n → ℝ) := {a | ∀ s ∈ Set.Icc (0:ℝ) 1, w0 s = ∑ i, a i * w i s} with hL
  by_cases hex : ∃ a ∈ Lset, ∀ i, 0 < a i
  · obtain ⟨a, ha, hp⟩ := hex
    refine ⟨a, ⟨fun i => (hp i).le, ?_⟩, hp, ha⟩
    have := ha 1 (by norm_num)
    rw [h0.one] at this
    simp only [fun i => (hw i).one, mul_one] at this
    exact this.symm
  exfalso
  set O : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Ioi 0) with hO
  have Oo : IsOpen O := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have Oc : Convex ℝ O := convex_pi (fun _ _ => convex_Ioi 0)
  have Lc : Convex ℝ Lset := by
    intro a ha b hb c d _ _ hcd s hs
    have e : ∑ i, (c • a + d • b) i * w i s = c * ∑ i, a i * w i s + d * ∑ i, b i * w i s := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by simp; ring)
    rw [e, ← ha s hs, ← hb s hs, ← add_mul, hcd, one_mul]
  have disj : Disjoint O Lset := by
    rw [Set.disjoint_left]
    intro a haO haL
    exact hex ⟨a, haL, fun i => haO i (Set.mem_univ _)⟩
  obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_open Oc Oo Lc disj
  have expand : ∀ y : Fin n → ℝ, f y = ∑ i, y i * f (Pi.single i 1) := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ' y]
    rw [map_sum]
    exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
  set y : Fin n → ℝ := fun i => -f (Pi.single i 1) with hy
  have fy : ∀ a, f a = -∑ i, y i * a i := by
    intro a
    rw [expand a, ← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => by simp only [hy]; ring)
  have one_mem : (fun _ => 1 : Fin n → ℝ) ∈ O := fun i _ => Set.mem_Ioi.mpr one_pos
  have c0 : 0 ≤ c := by
    by_contra hc
    push Not at hc
    set a := f (fun _ => 1) with ha
    have a_lt : a < c := h1 _ one_mem
    have aneg : a < 0 := lt_trans a_lt hc
    set s := c / (2 * a) with hs
    have spos : 0 < s := div_pos_of_neg_of_neg hc (by linarith)
    have := h1 (s • fun _ => 1) (fun i _ => Set.mem_Ioi.mpr (by simpa using spos))
    rw [map_smul, smul_eq_mul, ← ha] at this
    have e : s * a = c / 2 := by rw [hs]; field_simp [aneg.ne]
    linarith
  have ynn : ∀ i, 0 ≤ y i := by
    intro i
    by_contra hc
    push Not at hc
    have fi : 0 < f (Pi.single i 1) := by simp only [hy] at hc; linarith
    set a := f (fun _ => 1) with ha
    set s := (|c| + |a| + 1) / f (Pi.single i 1) with hs
    have spos : 0 < s := div_pos (by positivity) fi
    have mem : (fun _ => 1 : Fin n → ℝ) + s • Pi.single i 1 ∈ O := by
      intro j _
      refine Set.mem_Ioi.mpr ?_
      have : (0:ℝ) ≤ (Pi.single i 1 : Fin n → ℝ) j := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      have := mul_nonneg spos.le this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have := h1 _ mem
    rw [map_add, map_smul, smul_eq_mul, ← ha] at this
    have e : s * f (Pi.single i 1) = |c| + |a| + 1 := by rw [hs, div_mul_cancel₀ _ fi.ne']
    rw [e] at this
    linarith [le_abs_self c, neg_abs_le a]
  have lsL : ls ∈ Lset := hmix
  have onL : ∀ a ∈ Lset, ∑ i, y i * a i ≤ 0 := by
    intro a ha
    have := h2 a ha
    rw [fy] at this
    linarith
  have yls : ∑ i, y i * ls i = 0 :=
    le_antisymm (onL ls lsL) (sum_nonneg (fun i _ => mul_nonneg (ynn i) (hls.1 i)))
  have yne : y ≠ 0 := by
    intro hz
    have f0 : ∀ a, f a = 0 := fun a => by rw [fy, hz]; simp
    have := h1 _ one_mem
    have := h2 ls lsL
    rw [f0] at *
    linarith
  -- `y` is orthogonal to the kernel, hence a finite combination of the vectors `(w_i s)_i`
  set g : ℝ → Fin n → ℝ := fun s i => w i s with hg'
  have yspan : y ∈ Submodule.span ℝ (g '' Set.Icc 0 1) := by
    by_contra hc
    obtain ⟨φf, hφ1, hφ2⟩ := Submodule.exists_le_ker_of_notMem hc
    set ν : Fin n → ℝ := fun i => φf (Pi.single i 1) with hν
    have ex : ∀ a : Fin n → ℝ, φf a = ∑ i, a i * ν i := by
      intro a
      conv_lhs => rw [pi_eq_sum_univ' a]
      rw [map_sum]
      exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
    have kerν : ∀ s ∈ Set.Icc (0:ℝ) 1, ∑ i, ν i * w i s = 0 := by
      intro s hs
      have : φf (g s) = 0 := LinearMap.mem_ker.mp (hφ2 (Submodule.subset_span ⟨s, hs, rfl⟩))
      rw [ex] at this
      rw [← this]
      exact sum_congr rfl (fun i _ => by simp only [hg']; ring)
    have line : ∀ r : ℝ, (fun i => ls i + r * ν i) ∈ Lset := by
      intro r s hs
      have e : ∑ i, (ls i + r * ν i) * w i s = ∑ i, ls i * w i s + r * ∑ i, ν i * w i s := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl (fun i _ => by ring)
      rw [e, kerν s hs, mul_zero, add_zero, ← hmix s hs]
    apply hφ1
    rw [ex]
    have key : ∀ r : ℝ, r * ∑ i, y i * ν i ≤ 0 := by
      intro r
      have := onL _ (line r)
      have e : ∑ i, y i * (ls i + r * ν i) = ∑ i, y i * ls i + r * ∑ i, y i * ν i := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl (fun i _ => by ring)
      rw [e, yls, zero_add] at this
      exact this
    have k1 := key (∑ i, y i * ν i)
    exact mul_self_eq_zero.mp (le_antisymm k1 (mul_self_nonneg _))
  obtain ⟨cf, hcf, hcsum⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp yspan
  have supp : ∀ x ∈ cf.support, x ∈ Set.Icc (0:ℝ) 1 := fun x hx =>
    (Finsupp.mem_supported ℝ cf).mp hcf hx
  have yi : ∀ i, y i = ∑ x ∈ cf.support, cf x * w i x := by
    intro i
    rw [← hcsum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    rfl
  obtain ⟨N, t, hg, hcov⟩ := exists_grid cf.support supp
  have inj : ∀ a ∈ range (N+1), ∀ b ∈ range (N+1), t a = t b → a = b := by
    intro a ha b hb e
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd e (hg.mono a b h (by omega)).ne
    · exact h
    · exact absurd e.symm (hg.mono b a h (by omega)).ne
  have sub : cf.support ⊆ (range (N+1)).image t := by
    intro x hx
    obtain ⟨j, hj, e⟩ := hcov x hx
    exact mem_image.mpr ⟨j, mem_range.mpr (by omega), e⟩
  have gridsum : ∀ v : ℝ → ℝ, ∑ j ∈ range (N+1), cf (t j) * v (t j)
      = ∑ x ∈ cf.support, cf x * v x := by
    intro v
    rw [← sum_image (f := fun x => cf x * v x) (g := t) inj]
    symm
    exact sum_subset sub (fun x _ hx => by rw [Finsupp.notMem_support_iff.mp hx, zero_mul])
  set hh : Fin N → ℝ := fun k => ∑ j ∈ range (N+1), if k.val < j then cf (t j) else 0 with hhh
  have parts : ∀ v : ℝ → ℝ, v 0 = 0 → ∑ k, pw v t k * hh k = ∑ x ∈ cf.support, cf x * v x := by
    intro v v0
    rw [← gridsum v]
    have e1 : ∑ k : Fin N, pw v t k * hh k
        = ∑ j ∈ range (N+1), ∑ k : Fin N, if k.val < j then cf (t j) * pw v t k else 0 := by
      rw [sum_comm]
      refine sum_congr rfl (fun k _ => ?_)
      simp only [hhh]
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by split_ifs <;> ring)
    rw [e1]
    refine sum_congr rfl (fun j hj => ?_)
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [← sum_filter, ← mul_sum]
    congr 1
    have := sum_range_fin (N := N) (fun i => v (t (i+1)) - v (t i)) j hjN
    unfold pw
    rw [this, sum_range_sub (fun i => v (t i)), hg.zero, v0, sub_zero]
  have indv : ∀ i, ∑ k, pw (w i) t k * hh k = y i := fun i => by
    rw [parts _ (hw i).zero, yi]
  have soc0 : ∑ k, pw w0 t k * hh k = 0 := by
    rw [parts _ h0.zero]
    have : ∑ x ∈ cf.support, cf x * w0 x = ∑ i, ls i * y i := by
      have e : ∑ x ∈ cf.support, cf x * w0 x
          = ∑ x ∈ cf.support, ∑ i, ls i * (cf x * w i x) := by
        refine sum_congr rfl (fun x hx => ?_)
        rw [hmix x (supp x hx), mul_sum]
        exact sum_congr rfl (fun i _ => by ring)
      rw [e, sum_comm]
      exact sum_congr rfl (fun i _ => by rw [yi, mul_sum])
    rw [this, ← yls]
    exact sum_congr rfl (fun i _ => mul_comm _ _)
  obtain ⟨z, τ, τpos, a1, m1, a2, m2⟩ := interior_point hJne N hh
  have lin : ∀ v : ℝ → ℝ,
      V (fun k => z k + τ * hh k) v (gp t) = V z v (gp t) + τ * ∑ k, pw v t k * hh k := by
    intro v
    rw [grid_value hg _ _ a2, grid_value hg _ _ a1, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun k _ => by ring)
  obtain ⟨l, hl⟩ := Function.ne_iff.mp yne
  have lpos : 0 < y l := lt_of_le_of_ne (ynn l) (Ne.symm hl)
  have := hSP N N (fun k => z k + τ * hh k) (gp t) z (gp t) m2 m1 (grid_lot hg) (grid_lot hg)
    (fun i => by
      rw [lin, indv]
      have := mul_nonneg τpos.le (ynn i)
      linarith)
    ⟨l, by
      rw [lin, indv]
      have := mul_pos τpos lpos
      linarith⟩
  rw [soc_affine haff hα.le h0 _ _ m1 (grid_lot hg), soc_affine haff hα.le h0 _ _ m2 (grid_lot hg),
    lin, soc0, mul_zero, add_zero] at this
  exact lt_irrefl _ this

/-! ## Corollary T2c and Theorem T2 on an arbitrary outcome set `X` -/

variable {X : Type*}

/-- PI, WP, strict SP on all finitely supported lotteries of `X` -/
def PIX (u u0 : X → ℝ) (w0 : ℝ → ℝ) (w : Fin n → ℝ → ℝ) : Prop :=
  ∀ (r r' : ℕ) (x : Fin r → X) (p : Fin r → ℝ) (x' : Fin r' → X) (p' : Fin r' → ℝ),
    IsLottery p → IsLottery p' → (∀ i, V (u ∘ x) (w i) p = V (u ∘ x') (w i) p') →
    V (u0 ∘ x) w0 p = V (u0 ∘ x') w0 p'

def WPX (u u0 : X → ℝ) (w0 : ℝ → ℝ) (w : Fin n → ℝ → ℝ) : Prop :=
  ∀ (r r' : ℕ) (x : Fin r → X) (p : Fin r → ℝ) (x' : Fin r' → X) (p' : Fin r' → ℝ),
    IsLottery p → IsLottery p' → (∀ i, V (u ∘ x') (w i) p' < V (u ∘ x) (w i) p) →
    V (u0 ∘ x') w0 p' < V (u0 ∘ x) w0 p

def SPX (u u0 : X → ℝ) (w0 : ℝ → ℝ) (w : Fin n → ℝ → ℝ) : Prop :=
  PIX u u0 w0 w ∧
  ∀ (r r' : ℕ) (x : Fin r → X) (p : Fin r → ℝ) (x' : Fin r' → X) (p' : Fin r' → ℝ),
    IsLottery p → IsLottery p' → (∀ i, V (u ∘ x') (w i) p' ≤ V (u ∘ x) (w i) p) →
    (∃ i, V (u ∘ x') (w i) p' < V (u ∘ x) (w i) p) → V (u0 ∘ x') w0 p' < V (u0 ∘ x) w0 p

/-- `u0 = α u + β` with `α > 0` and `w0` a mixture of the `w_i` with weights `a` -/
def Rep (u u0 : X → ℝ) (w0 : ℝ → ℝ) (w : Fin n → ℝ → ℝ) (a : Fin n → ℝ) : Prop :=
  (∃ α β : ℝ, 0 < α ∧ ∀ x, u0 x = α * u x + β) ∧ a ∈ stdSimplex ℝ (Fin n) ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, w0 s = ∑ i, a i * w i s

lemma suff_identity {u u0 : X → ℝ} {w0 : ℝ → ℝ} {w : Fin n → ℝ → ℝ} {a : Fin n → ℝ}
    (hw : ∀ i, CW (w i)) (h0 : CW w0) (ha : a ∈ stdSimplex ℝ (Fin n))
    (hm : ∀ s ∈ Set.Icc (0:ℝ) 1, w0 s = ∑ i, a i * w i s)
    {α β : ℝ} (hα : 0 ≤ α) (hu : ∀ x, u0 x = α * u x + β) {r : ℕ} (x : Fin r → X) (p : Fin r → ℝ)
    (hp : IsLottery p) : V (u0 ∘ x) w0 p = α * (∑ i, a i * V (u ∘ x) (w i) p) + β := by
  have e : u0 ∘ x = fun k => α * (u ∘ x) k + β := funext (fun k => hu _)
  rw [e, V_affine _ _ hp w0 h0.zero h0.one α β hα, V_mixture _ _ hp w0 w a hm]

theorem necessity {u u0 : X → ℝ} {w0 : ℝ → ℝ} {w : Fin n → ℝ → ℝ} (h0 : CW w0)
    (hw : ∀ i, CW (w i)) (hJc : (Set.range u).OrdConnected) (hJne : (Set.range u).Nontrivial)
    (hPI : PIX u u0 w0 w) (hWP : WPX u u0 w0 w) :
    ∃ α β : ℝ, 0 < α ∧ (∀ x, u0 x = α * u x + β) ∧
      (∃ a, Rep u u0 w0 w a) ∧ (SPX u u0 w0 w → ∃ a, Rep u u0 w0 w a ∧ ∀ i, 0 < a i) := by
  classical
  set J := Set.range u with hJ
  obtain ⟨y1, hy1, y2, hy2, hne⟩ := hJne
  have inter : (interior J).Nonempty := by
    have key : ∀ a ∈ J, ∀ b ∈ J, a < b → (interior J).Nonempty := by
      intro a ha b hb hab
      refine ⟨(a + b) / 2, ?_⟩
      refine interior_maximal (show Set.Ioo a b ⊆ J from fun z hz => ?_) isOpen_Ioo
        ⟨by linarith, by linarith⟩
      exact hJc.out ha hb ⟨hz.1.le, hz.2.le⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact key y1 hy1 y2 hy2 h
    · exact key y2 hy2 y1 hy1 h
  obtain ⟨x0, -⟩ := hy1
  have : Nonempty X := ⟨x0⟩
  -- `u0` is a function of `u`
  have sureV : ∀ (v : X → ℝ) (x : X) (f : ℝ → ℝ), f 0 = 0 → f 1 = 1 →
      V (v ∘ fun _ : Fin 1 => x) f (fun _ => 1) = v x := fun v x f f0 f1 => V_sure (v x) f f0 f1
  have lot1 : IsLottery (fun _ : Fin 1 => (1:ℝ)) := ⟨fun _ => zero_le_one, by simp⟩
  have fac : ∀ x y, u x = u y → u0 x = u0 y := by
    intro x y h
    have := hPI 1 1 (fun _ => x) (fun _ => 1) (fun _ => y) (fun _ => 1) lot1 lot1 (fun i => by
      rw [sureV u x _ (hw i).zero (hw i).one, sureV u y _ (hw i).zero (hw i).one, h])
    rwa [sureV u0 x _ h0.zero h0.one, sureV u0 y _ h0.zero h0.one] at this
  set pre : ℝ → X := Function.invFun u with hpre
  have upre : ∀ y ∈ J, u (pre y) = y := fun y hy => Function.invFun_eq hy
  set φ : ℝ → ℝ := fun y => u0 (pre y) with hφ
  have comp : ∀ {r : ℕ} (z : Fin r → ℝ), (∀ k, z k ∈ J) → u ∘ (pre ∘ z) = z :=
    fun z hz => funext (fun k => upre _ (hz k))
  have PIJ : PI J φ w0 w := by
    intro r r' z p z' p' hz hz' hp hp' h
    exact hPI r r' (pre ∘ z) p (pre ∘ z') p' hp hp' (fun i => by rw [comp z hz, comp z' hz']; exact h i)
  have WPJ : WP J φ w0 w := by
    intro r r' z p z' p' hz hz' hp hp' h
    exact hWP r r' (pre ∘ z) p (pre ∘ z') p' hp hp' (fun i => by rw [comp z hz, comp z' hz']; exact h i)
  obtain ⟨α, β, αpos, haff⟩ := affine_on_J hJc inter h0 hw PIJ WPJ
  have hu : ∀ x, u0 x = α * u x + β := by
    intro x
    have m : u x ∈ J := ⟨x, rfl⟩
    rw [← haff _ m]
    exact fac _ _ (upre _ m).symm
  obtain ⟨ls, hls, hmix⟩ := global_mixture inter haff αpos h0 hw WPJ
  refine ⟨α, β, αpos, hu, ⟨ls, ⟨α, β, αpos, hu⟩, hls, hmix⟩, fun hSP => ?_⟩
  have SPJ : SPs J φ w0 w := by
    intro r r' z p z' p' hz hz' hp hp' h h'
    exact hSP.2 r r' (pre ∘ z) p (pre ∘ z') p' hp hp'
      (fun i => by rw [comp z hz, comp z' hz']; exact h i)
      (by obtain ⟨i, hi⟩ := h'; exact ⟨i, by rw [comp z hz, comp z' hz']; exact hi⟩)
  obtain ⟨a, ha, hp, hm⟩ := positive_mixture inter haff αpos h0 hw SPJ ls hls hmix
  exact ⟨a, ⟨⟨α, β, αpos, hu⟩, ha, hm⟩, hp⟩

/-- agg:cor:T2c, PI and WP -/
theorem T2c_a {u u0 : X → ℝ} {w0 : ℝ → ℝ} {w : Fin n → ℝ → ℝ} (h0 : CW w0)
    (hw : ∀ i, CW (w i)) (hJc : (Set.range u).OrdConnected) (hJne : (Set.range u).Nontrivial) :
    (PIX u u0 w0 w ∧ WPX u u0 w0 w) ↔ ∃ a, Rep u u0 w0 w a := by
  constructor
  · rintro ⟨hPI, hWP⟩
    obtain ⟨_, _, _, _, h, _⟩ := necessity h0 hw hJc hJne hPI hWP
    exact h
  · rintro ⟨a, ⟨α, β, αpos, hu⟩, ha, hm⟩
    have iden := fun {r : ℕ} (x : Fin r → X) (p : Fin r → ℝ) (hp : IsLottery p) =>
      suff_identity (u := u) (u0 := u0) hw h0 ha hm αpos.le hu x p hp
    refine ⟨fun r r' x p x' p' hp hp' h => ?_, fun r r' x p x' p' hp hp' h => ?_⟩
    · rw [iden x p hp, iden x' p' hp']; simp only [h]
    · rw [iden x p hp, iden x' p' hp']
      have : ∑ i, a i * V (u ∘ x') (w i) p' < ∑ i, a i * V (u ∘ x) (w i) p := by
        have : ∃ i, 0 < a i := by
          by_contra hc
          push Not at hc
          have : ∑ i, a i = 0 := sum_eq_zero (fun i _ => le_antisymm (hc i) (ha.1 i))
          rw [ha.2] at this
          exact one_ne_zero this
        obtain ⟨l, hl⟩ := this
        exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (ha.1 i))
          ⟨l, mem_univ _, mul_lt_mul_of_pos_left (h l) hl⟩
      have := mul_lt_mul_of_pos_left this αpos
      linarith

/-- agg:cor:T2c, SP -/
theorem T2c_b {u u0 : X → ℝ} {w0 : ℝ → ℝ} {w : Fin n → ℝ → ℝ} (h0 : CW w0)
    (hw : ∀ i, CW (w i)) (hJc : (Set.range u).OrdConnected) (hJne : (Set.range u).Nontrivial)
    (hn : 0 < n) :
    SPX u u0 w0 w ↔ ∃ a, Rep u u0 w0 w a ∧ ∀ i, 0 < a i := by
  constructor
  · intro hSP
    have hWP : WPX u u0 w0 w := fun r r' x p x' p' hp hp' h =>
      hSP.2 r r' x p x' p' hp hp' (fun i => (h i).le) ⟨⟨0, hn⟩, h _⟩
    obtain ⟨_, _, _, _, _, h⟩ := necessity h0 hw hJc hJne hSP.1 hWP
    exact h hSP
  · rintro ⟨a, ⟨⟨α, β, αpos, hu⟩, ha, hm⟩, apos⟩
    have iden := fun {r : ℕ} (x : Fin r → X) (p : Fin r → ℝ) (hp : IsLottery p) =>
      suff_identity (u := u) (u0 := u0) hw h0 ha hm αpos.le hu x p hp
    refine ⟨fun r r' x p x' p' hp hp' h => ?_, fun r r' x p x' p' hp hp' h ⟨l, hl⟩ => ?_⟩
    · rw [iden x p hp, iden x' p' hp']; simp only [h]
    · rw [iden x p hp, iden x' p' hp']
      have : ∑ i, a i * V (u ∘ x') (w i) p' < ∑ i, a i * V (u ∘ x) (w i) p :=
        sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (ha.1 i))
          ⟨l, mem_univ _, mul_lt_mul_of_pos_left hl (apos l)⟩
      have := mul_lt_mul_of_pos_left this αpos
      linarith

/-! ### Theorem T2: `X = [0,1]`, `u = id` -/

abbrev I01 := Set.Icc (0:ℝ) 1

lemma range_I01 : Set.range (Subtype.val : I01 → ℝ) = Set.Icc 0 1 := Subtype.range_coe

/-- agg:thm:T2 (a) -/
theorem T2_a (u0 : I01 → ℝ) (_hu0 : Continuous u0) {w0 : ℝ → ℝ} {w : Fin n → ℝ → ℝ} (h0 : CW w0)
    (hw : ∀ i, CW (w i)) :
    (PIX Subtype.val u0 w0 w ∧ WPX Subtype.val u0 w0 w) ↔
      ∃ a, Rep (Subtype.val : I01 → ℝ) u0 w0 w a := by
  refine T2c_a h0 hw ?_ ?_
  · rw [range_I01]; exact Set.ordConnected_Icc
  · rw [range_I01]; exact ⟨0, by norm_num, 1, by norm_num, zero_ne_one⟩

/-- agg:thm:T2 (b) -/
theorem T2_b (u0 : I01 → ℝ) (_hu0 : Continuous u0) {w0 : ℝ → ℝ} {w : Fin n → ℝ → ℝ} (h0 : CW w0)
    (hw : ∀ i, CW (w i)) (hn : 0 < n) :
    SPX Subtype.val u0 w0 w ↔
      ∃ a, Rep (Subtype.val : I01 → ℝ) u0 w0 w a ∧ ∀ i, 0 < a i := by
  refine T2c_b h0 hw ?_ ?_ hn
  · rw [range_I01]; exact Set.ordConnected_Icc
  · rw [range_I01]; exact ⟨0, by norm_num, 1, by norm_num, zero_ne_one⟩

end AggT2

#print axioms AggT2.T2c_a
#print axioms AggT2.T2c_b
#print axioms AggT2.T2_a
#print axioms AggT2.T2_b
