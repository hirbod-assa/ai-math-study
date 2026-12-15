/-
eq:seek:cex, reduction lemma eqP:seek:R and market-level nonexistence (worker haiku, seekR).

Standalone: contains verbatim copies of
* ../seek/eq_seek_cex.lean   (namespace EqSeekCex: reduced economy E, `no_eq`, `characterisation`)
* ../seek/eq_seek_market.lean (namespace EqSeekMkt: market model `Setup`, `IsCompEq`, `chord_bounds`,
  `lift`), unchanged,
followed by the new section `Reduce` (namespace EqSeekMkt) and the market-level theorems.

New:
* `EqSeekMkt.reduce` : IsCompEq P X n Y ψ → ∃ π1 π2 p, IsEqE n π1 π2 p   (Lemma eqP:seek:R, for the
  claim's economy: X ∈ {1,2} w.p. 2/3, 1/3, U(Y) = max(E[Y²], E[Y²/4 + 5Y/4]), endowments X/n);
* `EqSeekMkt.market_no_eq` : for n ≥ 3 with ¬ 7 ∣ n the market has no competitive equilibrium;
* `EqSeekMkt.market_none_three` : none for n = 3;
* `EqSeekMkt.market_characterisation` : for n ≥ 2, the market has a competitive equilibrium iff
  n = 2 or 7 ∣ n (reduce + characterisation + lift).
No hypothesis beyond the market model (Setup, IsCompEq) is assumed.
-/
import EqBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

open Finset

namespace EqSeekCex

/-! The reduced utilities. -/

/-- `E f(J(p))` for the jackpot with profile `p`, `X ∈ {1,2}` w.p. `2/3, 1/3`, `f 0 = 0` -/
noncomputable def EJ (f : ℝ → ℝ) (p1 p2 : ℝ) : ℝ := 2/3 * p1 * f 1 + 1/3 * p2 * f 2

theorem reduced_utility (p1 p2 : ℝ) :
    EJ (fun y => y^2) p1 p2 = 2/3 * p1 + 4/3 * p2 ∧
    EJ (fun y => 1/4 * y^2 + 5/4 * y) p1 p2 = p1 + 7/6 * p2 := by
  constructor <;> (unfold EJ; ring)

theorem ua_ub_shape :
    ((fun y : ℝ => y^2) 0 = 0 ∧ (fun y : ℝ => 1/4 * y^2 + 5/4 * y) 0 = 0) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → a^2 < b^2 ∧ 1/4 * a^2 + 5/4 * a < 1/4 * b^2 + 5/4 * b) ∧
    (∀ a b t : ℝ, a ≠ b → 0 < t → t < 1 →
      (t * a + (1 - t) * b)^2 < t * a^2 + (1 - t) * b^2 ∧
      1/4 * (t * a + (1 - t) * b)^2 + 5/4 * (t * a + (1 - t) * b) <
        t * (1/4 * a^2 + 5/4 * a) + (1 - t) * (1/4 * b^2 + 5/4 * b)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun a b ha hab => ⟨by nlinarith, by nlinarith⟩,
    fun a b t hab ht0 ht1 => ?_⟩
  have hd : 0 < (a - b)^2 := by positivity
  have key : t * a^2 + (1 - t) * b^2 - (t * a + (1 - t) * b)^2 = t * (1 - t) * (a - b)^2 := by ring
  have hp : 0 < t * (1 - t) * (a - b)^2 := by
    apply mul_pos (mul_pos ht0 (by linarith)) hd
  constructor <;> nlinarith

/-! The reduced economy `E`. -/

noncomputable def V (q : ℝ × ℝ) : ℝ := max (2/3 * q.1 + 4/3 * q.2) (q.1 + 7/6 * q.2)

def InBox (q : ℝ × ℝ) : Prop := 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1

/-- equilibrium of the reduced economy with `n` agents, endowments `(1/n,1/n)` -/
def IsEqE (n : ℕ) (π1 π2 : ℝ) (p : Fin n → ℝ × ℝ) : Prop :=
  0 ≤ π1 ∧ 0 ≤ π2 ∧ 0 < π1 + π2 ∧
  (∀ i, InBox (p i) ∧ π1 * (p i).1 + π2 * (p i).2 ≤ (π1 + π2) / n ∧
    ∀ q, InBox q → π1 * q.1 + π2 * q.2 ≤ (π1 + π2) / n → V q ≤ V (p i)) ∧
  ∑ i, (p i).1 = 1 ∧ ∑ i, (p i).2 = 1

lemma max_lt_max' {a b a' b' : ℝ} (h1 : a < a') (h2 : b < b') : max a b < max a' b' :=
  max_lt (lt_max_of_lt_left h1) (lt_max_of_lt_right h2)

/-- for `n ≥ 3`, every equilibrium of `E` forces `7 ∣ n` -/
theorem no_eq {n : ℕ} (hn : 3 ≤ n) {π1 π2 : ℝ} {p : Fin n → ℝ × ℝ} (h : IsEqE n π1 π2 p) :
    7 ∣ n := by
  obtain ⟨h1, h2, h12, hi, hs1, hs2⟩ := h
  have hN : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hNpos : (0:ℝ) < n := by linarith
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- Step 1: both prices positive
  have hπ1 : 0 < π1 := by
    rcases eq_or_lt_of_le h1 with e | e
    · exfalso
      have hall : ∀ i, (p i).1 = 1 := by
        intro i
        obtain ⟨hb, hc, ho⟩ := hi i
        by_contra hne1
        have hlt : (p i).1 < 1 := lt_of_le_of_ne hb.2.1 hne1
        have := ho (1, (p i).2) ⟨by norm_num, le_rfl, hb.2.2.1, hb.2.2.2⟩ (by rw [← e] at hc ⊢; simpa using hc)
        have : V (p i) < V (1, (p i).2) := by
          unfold V; exact max_lt_max' (by simp; linarith) (by simp; linarith)
        linarith
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hs1
      linarith
    · exact e
  have hπ2 : 0 < π2 := by
    rcases eq_or_lt_of_le h2 with e | e
    · exfalso
      have hall : ∀ i, (p i).2 = 1 := by
        intro i
        obtain ⟨hb, hc, ho⟩ := hi i
        by_contra hne1
        have hlt : (p i).2 < 1 := lt_of_le_of_ne hb.2.2.2 hne1
        have := ho ((p i).1, 1) ⟨hb.1, hb.2.1, by norm_num, le_rfl⟩ (by rw [← e] at hc ⊢; simpa using hc)
        have : V (p i) < V ((p i).1, 1) := by
          unfold V; exact max_lt_max' (by simp; linarith) (by simp; linarith)
        linarith
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hs2
      linarith
    · exact e
  -- Step 2: budgets bind
  set B := (π1 + π2) / n
  have hbind : ∀ i, π1 * (p i).1 + π2 * (p i).2 = B := by
    have hsum : ∑ i, (B - (π1 * (p i).1 + π2 * (p i).2)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1,
        hs2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [B]; field_simp; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hi i).2.1)).1 hsum
    intro i; linarith [this i (Finset.mem_univ i)]
  -- normalise: r = π2/π1, s = (1+r)/n; on the budget line x + r y = s
  set r := π2 / π1 with hr
  have hrpos : 0 < r := div_pos hπ2 hπ1
  set s := (1 + r) / n with hs
  have hspos : 0 < s := by positivity
  have hline : ∀ i, (p i).1 + r * (p i).2 = s := by
    intro i
    have := hbind i
    simp only [B] at this
    simp only [r, s]; field_simp; field_simp at this; linarith
  have hopt : ∀ i q, InBox q → q.1 + r * q.2 ≤ s → V q ≤ V (p i) := by
    intro i q hq hc
    apply (hi i).2.2 q hq
    have : π1 * (q.1 + r * q.2) ≤ π1 * s := mul_le_mul_of_nonneg_left hc hπ1.le
    have e1 : π1 * (q.1 + r * q.2) = π1 * q.1 + π2 * q.2 := by simp only [r]; field_simp
    have e2 : π1 * s = (π1 + π2) / n := by simp only [s, r]; field_simp
    linarith
  have hbox := fun i => (hi i).1
  -- the two corner bundles
  -- E2 = (0, s/r) is in the box when s ≤ r; E1 = (s, 0) when s ≤ 1
  have hns : (n:ℝ) * s = 1 + r := by simp only [s]; field_simp
  clear_value s r B
  have hsum_x := hs1
  -- Case analysis on r
  rcases lt_trichotomy r (7/6) with hA | hA | hA
  · -- r < 7/6: every agent sits at lo = max 0 (s - r)
    exfalso
    set lo := max 0 (s - r)
    have hlo0 : 0 ≤ lo := le_max_left _ _
    have hlo1 : s - r ≤ lo := le_max_right _ _
    have hlos : lo ≤ s := max_le hspos.le (by linarith)
    have hlo_le1 : lo ≤ 1 := max_le (by norm_num) (by nlinarith)
    have hE2 : InBox (lo, (s - lo) / r) := by
      refine ⟨hlo0, hlo_le1, div_nonneg (by linarith) hrpos.le, ?_⟩
      rw [div_le_one hrpos]; linarith
    have hE2c : (lo, (s - lo) / r).1 + r * (lo, (s - lo) / r).2 ≤ s := by
      simp only; rw [mul_div_cancel₀ _ hrpos.ne']; linarith
    have hall : ∀ i, (p i).1 = lo := by
      intro i
      obtain ⟨hx0, hx1, hy0, hy1⟩ := hbox i
      have hl := hline i
      have hge : lo ≤ (p i).1 := max_le hx0 (by nlinarith)
      by_contra hne1
      have hgt : lo < (p i).1 := lt_of_le_of_ne hge (Ne.symm hne1)
      have hv := hopt i _ hE2 hE2c
      have e := mul_div_cancel₀ (s - lo) hrpos.ne'
      have kA : r * ((2/3 * lo + 4/3 * ((s - lo) / r)) - (2/3 * (p i).1 + 4/3 * (p i).2)) =
          ((p i).1 - lo) * (4/3 - 2/3 * r) := by linear_combination (4/3) * e - (4/3) * hl
      have kB : r * ((lo + 7/6 * ((s - lo) / r)) - ((p i).1 + 7/6 * (p i).2)) =
          ((p i).1 - lo) * (7/6 - r) := by linear_combination (7/6) * e - (7/6) * hl
      have pA : 0 < ((p i).1 - lo) * (4/3 - 2/3 * r) := mul_pos (by linarith) (by linarith)
      have pB : 0 < ((p i).1 - lo) * (7/6 - r) := mul_pos (by linarith) (by linarith)
      have dA : 0 < (2/3 * lo + 4/3 * ((s - lo) / r)) - (2/3 * (p i).1 + 4/3 * (p i).2) :=
        pos_of_mul_pos_right (kA ▸ pA) hrpos.le
      have dB : 0 < (lo + 7/6 * ((s - lo) / r)) - ((p i).1 + 7/6 * (p i).2) :=
        pos_of_mul_pos_right (kB ▸ pB) hrpos.le
      have : V (p i) < V (lo, (s - lo) / r) := by
        unfold V; exact max_lt_max' (by simp only; linarith) (by simp only; linarith)
      linarith
    simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs1
    rcases le_total 0 (s - r) with hc | hc
    · have : lo = s - r := max_eq_right hc
      rw [this] at hs1
      have : (n:ℝ) * r = r := by nlinarith
      nlinarith
    · have : lo = 0 := max_eq_left hc
      rw [this] at hs1; simp at hs1
  · -- r = 7/6: every agent sits at 0
    exfalso
    have hs_le : s ≤ r := by
      rw [hs, hA, div_le_iff₀ hNpos]; nlinarith
    have hE2 : InBox (0, s / r) := ⟨le_rfl, by norm_num, div_nonneg hspos.le hrpos.le,
      (div_le_one hrpos).2 hs_le⟩
    have hE2c : (0, s / r).1 + r * (0, s / r).2 ≤ s := by
      simp only; rw [mul_div_cancel₀ _ hrpos.ne']; linarith
    have hall : ∀ i, (p i).1 = 0 := by
      intro i
      obtain ⟨hx0, hx1, hy0, hy1⟩ := hbox i
      have hl := hline i
      by_contra hne1
      have hgt : 0 < (p i).1 := lt_of_le_of_ne hx0 (Ne.symm hne1)
      have hv := hopt i _ hE2 hE2c
      have e := mul_div_cancel₀ s hrpos.ne'
      have kA : r * ((2/3 * 0 + 4/3 * (s / r)) - (2/3 * (p i).1 + 4/3 * (p i).2)) =
          (p i).1 * (4/3 - 2/3 * r) := by linear_combination (4/3) * e - (4/3) * hl
      have pA : 0 < (p i).1 * (4/3 - 2/3 * r) := mul_pos hgt (by linarith)
      have dA : 0 < (2/3 * 0 + 4/3 * (s / r)) - (2/3 * (p i).1 + 4/3 * (p i).2) :=
        pos_of_mul_pos_right (kA ▸ pA) hrpos.le
      have eB : (p i).1 + 7/6 * (p i).2 = s := by rw [← hA]; linarith
      have hsr : 0 < s / r := div_pos hspos hrpos
      have eB2 : 4/3 * (s / r) = 8/7 * s := by rw [hA]; ring
      have : V (p i) < V (0, s / r) := by
        unfold V
        apply max_lt
        · exact lt_max_of_lt_left (by simp only; linarith)
        · exact lt_max_of_lt_left (by simp only; linarith)
      linarith
    simp [hall] at hs1
  · rcases lt_trichotomy r 2 with hB | hB | hB
    · -- 7/6 < r < 2: each agent at 0 or at s; both used; then r = 4/3
      have hs_le1 : s ≤ 1 := by rw [hs, div_le_one hNpos]; linarith
      have hs_le : s ≤ r := by rw [hs, div_le_iff₀ hNpos]; nlinarith
      have hE2 : InBox (0, s / r) := ⟨le_rfl, by norm_num, div_nonneg hspos.le hrpos.le,
        (div_le_one hrpos).2 hs_le⟩
      have hE2c : (0, s / r).1 + r * (0, s / r).2 ≤ s := by
        simp only; rw [mul_div_cancel₀ _ hrpos.ne']; linarith
      have hE1 : InBox (s, 0) := ⟨hspos.le, hs_le1, le_rfl, by norm_num⟩
      have hE1c : (s, (0:ℝ)).1 + r * (s, (0:ℝ)).2 ≤ s := by simp
      have VE1 : V (s, 0) = s := by
        show max (2/3 * s + 4/3 * 0) (s + 7/6 * 0) = s
        rw [max_eq_right (by linarith)]; ring
      have hsr := div_pos hspos hrpos
      have VE2 : V (0, s / r) = 4/3 * (s / r) := by
        show max (2/3 * 0 + 4/3 * (s / r)) (0 + 7/6 * (s / r)) = 4/3 * (s / r)
        rw [max_eq_left (by linarith)]; ring
      have hcorner : ∀ i, (p i).1 = 0 ∨ (p i).1 = s := by
        intro i
        obtain ⟨hx0, hx1, hy0, hy1⟩ := hbox i
        have hl := hline i
        by_contra hc
        push_neg at hc
        have hgt : 0 < (p i).1 := lt_of_le_of_ne hx0 (Ne.symm hc.1)
        have hlt : (p i).1 < s := lt_of_le_of_ne (by nlinarith) hc.2
        have v1 := hopt i _ hE1 hE1c
        have v2 := hopt i _ hE2 hE2c
        have e := mul_div_cancel₀ s hrpos.ne'
        have kA : r * ((2/3 * 0 + 4/3 * (s / r)) - (2/3 * (p i).1 + 4/3 * (p i).2)) =
            (p i).1 * (4/3 - 2/3 * r) := by linear_combination (4/3) * e - (4/3) * hl
        have pA : 0 < (p i).1 * (4/3 - 2/3 * r) := mul_pos hgt (by linarith)
        have dA : 0 < (2/3 * 0 + 4/3 * (s / r)) - (2/3 * (p i).1 + 4/3 * (p i).2) :=
          pos_of_mul_pos_right (kA ▸ pA) hrpos.le
        have kB : r * ((s + 7/6 * 0) - ((p i).1 + 7/6 * (p i).2)) = (s - (p i).1) * (r - 7/6) := by
          linear_combination (-7/6) * hl
        have pB : 0 < (s - (p i).1) * (r - 7/6) := mul_pos (by linarith) (by linarith)
        have dB : 0 < (s + 7/6 * 0) - ((p i).1 + 7/6 * (p i).2) :=
          pos_of_mul_pos_right (kB ▸ pB) hrpos.le
        unfold V at v1 v2
        simp only at v1 v2
        rcases le_total (2/3 * (p i).1 + 4/3 * (p i).2) ((p i).1 + 7/6 * (p i).2) with hm | hm
        · rw [max_eq_right hm] at v1 v2
          have := le_max_left (s + 7/6 * 0) (2/3 * s + 4/3 * 0)
          have := le_max_right (2/3 * s + 4/3 * 0) (s + 7/6 * 0)
          linarith
        · rw [max_eq_left hm] at v1 v2
          have := le_max_left (2/3 * 0 + 4/3 * (s / r)) (0 + 7/6 * (s / r))
          linarith
      -- count the agents at s
      classical
      set k := (Finset.univ.filter (fun i => (p i).1 = s)).card
      have hsumk : ∑ i, (p i).1 = k * s := by
        have : ∀ i, (p i).1 = if (p i).1 = s then s else 0 := by
          intro i; rcases hcorner i with e | e
          · rw [e]; by_cases h0 : (0:ℝ) = s
            · simp [h0]
            · simp [h0]
          · simp [e]
        rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite, Finset.sum_const,
          Finset.sum_const_zero, nsmul_eq_mul, add_zero]
      rw [hsumk] at hs1
      -- some agent at s and some at 0
      have hk0 : k ≠ 0 := by intro e; rw [e] at hs1; simp at hs1
      have hkn : k ≠ n := by intro e; rw [e] at hs1; linarith
      obtain ⟨j, hj⟩ : ∃ j, (p j).1 = s := by
        by_contra hc; push_neg at hc
        apply hk0; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact hc i
      obtain ⟨i0, hi0⟩ : ∃ i, (p i).1 = 0 := by
        by_contra hc; push_neg at hc
        apply hkn
        have : Finset.univ.filter (fun i => (p i).1 = s) = Finset.univ := by
          rw [Finset.filter_eq_self]; intro i _
          rcases hcorner i with e | e
          · exact absurd e (hc i)
          · exact e
        simp only [k, this, Finset.card_univ, Fintype.card_fin]
      -- p i0 = E2, p j = E1, so V(E1) = V(E2): r = 4/3
      have pi0 : p i0 = (0, s / r) := by
        have hl := hline i0
        rw [hi0] at hl
        ext
        · exact hi0
        · simp only; rw [eq_div_iff hrpos.ne']; linarith
      have pj : p j = (s, 0) := by
        have hl := hline j
        rw [hj] at hl
        ext
        · exact hj
        · simp only
          have : r * (p j).2 = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · linarith
          · exact h
      have v1 := hopt i0 _ hE1 hE1c
      have v2 := hopt j _ hE2 hE2c
      rw [pi0, VE1, VE2] at v1
      rw [pj, VE1, VE2] at v2
      have heq : s = 4/3 * (s / r) := le_antisymm v1 v2
      have hr43 : r = 4/3 := by
        have e := mul_div_cancel₀ s hrpos.ne'
        have h' : (r - 4/3) * s = 0 := by linear_combination r * heq + (4/3) * e
        rcases mul_eq_zero.1 h' with h | h
        · linarith
        · linarith
      -- 7k = 3n
      rw [hs, hr43] at hs1
      have h7 : (7 * k : ℝ) = 3 * n := by field_simp at hs1; linarith
      have h7n : 7 * k = 3 * n := by exact_mod_cast h7
      exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 7 3) ⟨k, h7n.symm⟩)
    · -- r = 2: every agent sits at s
      exfalso
      have hs_le1 : s ≤ 1 := by rw [hs, div_le_one hNpos]; linarith
      have hE1 : InBox (s, 0) := ⟨hspos.le, hs_le1, le_rfl, by norm_num⟩
      have hE1c : (s, (0:ℝ)).1 + r * (s, (0:ℝ)).2 ≤ s := by simp
      have hall : ∀ i, (p i).1 = s := by
        intro i
        obtain ⟨hx0, hx1, hy0, hy1⟩ := hbox i
        have hl := hline i
        by_contra hne1
        have hlt : (p i).1 < s := lt_of_le_of_ne (by nlinarith) hne1
        have hv := hopt i _ hE1 hE1c
        have eA : 2/3 * (p i).1 + 4/3 * (p i).2 = 2/3 * s := by rw [hB] at hl; linarith
        have dB : (p i).1 + 7/6 * (p i).2 < s := by rw [hB] at hl; nlinarith
        have : V (p i) < V (s, 0) := by
          unfold V
          apply max_lt
          · exact lt_max_of_lt_right (by simp only; linarith)
          · exact lt_max_of_lt_right (by simp only; linarith)
        linarith
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs1
      linarith
    · -- r > 2: every agent sits at hi = min 1 s
      exfalso
      set hi := min 1 s
      have hhi0 : 0 ≤ hi := le_min (by norm_num) hspos.le
      have hhi1 : hi ≤ 1 := min_le_left _ _
      have hhis : hi ≤ s := min_le_right _ _
      have hE1 : InBox (hi, (s - hi) / r) := by
        refine ⟨hhi0, hhi1, div_nonneg (by linarith) hrpos.le, ?_⟩
        rw [div_le_one hrpos]
        rcases le_total 1 s with hc | hc
        · have : hi = 1 := min_eq_left hc
          rw [this]
          have : (1 + r) / n ≤ 1 + r := div_le_self (by linarith) (by linarith : (1:ℝ) ≤ n)
          rw [hs] at hc ⊢; linarith
        · have : hi = s := min_eq_right hc
          rw [this]; linarith
      have hE1c : (hi, (s - hi) / r).1 + r * (hi, (s - hi) / r).2 ≤ s := by
        simp only; rw [mul_div_cancel₀ _ hrpos.ne']; linarith
      have hall : ∀ i, (p i).1 = hi := by
        intro i
        obtain ⟨hx0, hx1, hy0, hy1⟩ := hbox i
        have hl := hline i
        have hle : (p i).1 ≤ hi := le_min hx1 (by nlinarith)
        by_contra hne1
        have hlt : (p i).1 < hi := lt_of_le_of_ne hle hne1
        have hv := hopt i _ hE1 hE1c
        have e := mul_div_cancel₀ (s - hi) hrpos.ne'
        have kA : r * ((2/3 * hi + 4/3 * ((s - hi) / r)) - (2/3 * (p i).1 + 4/3 * (p i).2)) =
            (hi - (p i).1) * (2/3 * r - 4/3) := by linear_combination (4/3) * e - (4/3) * hl
        have kB : r * ((hi + 7/6 * ((s - hi) / r)) - ((p i).1 + 7/6 * (p i).2)) =
            (hi - (p i).1) * (r - 7/6) := by linear_combination (7/6) * e - (7/6) * hl
        have pA : 0 < (hi - (p i).1) * (2/3 * r - 4/3) := mul_pos (by linarith) (by linarith)
        have pB : 0 < (hi - (p i).1) * (r - 7/6) := mul_pos (by linarith) (by linarith)
        have dA : 0 < (2/3 * hi + 4/3 * ((s - hi) / r)) - (2/3 * (p i).1 + 4/3 * (p i).2) :=
          pos_of_mul_pos_right (kA ▸ pA) hrpos.le
        have dB : 0 < (hi + 7/6 * ((s - hi) / r)) - ((p i).1 + 7/6 * (p i).2) :=
          pos_of_mul_pos_right (kB ▸ pB) hrpos.le
        have : V (p i) < V (hi, (s - hi) / r) := by
          unfold V; exact max_lt_max' (by simp only; linarith) (by simp only; linarith)
        linarith
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs1
      rcases le_total 1 s with hc | hc
      · have : hi = 1 := min_eq_left hc
        rw [this] at hs1; linarith
      · have : hi = s := min_eq_right hc
        rw [this] at hs1; linarith

/-- an equilibrium of `E` for `n = 2`: price `(1, 15/11)`, bundles `(1, 2/15)` and `(0, 13/15)` -/
theorem eq_two : IsEqE 2 1 (15/11) ![(1, 2/15), (0, 13/15)] := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun i => ?_, ?_, ?_⟩
  · have hV : ∀ q : ℝ × ℝ, InBox q → 1 * q.1 + 15/11 * q.2 ≤ (1 + 15/11) / (2:ℕ) → V q ≤ 52/45 := by
      intro q ⟨a0, a1, b0, b1⟩ hc
      norm_num at hc
      unfold V; apply max_le <;> linarith
    have e1 : V (1, 2/15) = 52/45 := by
      show max (2/3 * 1 + 4/3 * (2/15)) (1 + 7/6 * (2/15)) = 52/45
      norm_num
    have e2 : V (0, 13/15) = 52/45 := by
      show max (2/3 * 0 + 4/3 * (13/15)) (0 + 7/6 * (13/15)) = 52/45
      norm_num
    fin_cases i
    · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, fun q hq hc => ?_⟩
      show V q ≤ V (1, 2/15)
      rw [e1]; exact hV q hq hc
    · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, fun q hq hc => ?_⟩
      show V q ≤ V (0, 13/15)
      rw [e2]; exact hV q hq hc
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]; norm_num

/-- equilibria of `E` for `n = 7m`: price `(1, 4/3)`, `3m` agents at `(7/(3n),0)`, `4m` at
`(0,7/(4n))` -/
theorem eq_seven (m : ℕ) (hm : 0 < m) :
    ∃ p : Fin (7 * m) → ℝ × ℝ, IsEqE (7 * m) 1 (4/3) p := by
  set n := 7 * m
  have hn : (0:ℝ) < n := by simp only [n]; positivity
  have hnm : (n:ℝ) = 7 * m := by simp [n]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  let E1 : ℝ × ℝ := (7 / (3 * n), 0)
  let E2 : ℝ × ℝ := (0, 7 / (4 * n))
  refine ⟨fun i => if (i:ℕ) < 3 * m then E1 else E2, by norm_num, by norm_num, by norm_num,
    fun i => ?_, ?_, ?_⟩
  · have hV : ∀ q : ℝ × ℝ, InBox q → 1 * q.1 + 4/3 * q.2 ≤ (1 + 4/3) / (n:ℝ) → V q ≤ 7 / (3 * n) := by
      intro q ⟨a0, a1, b0, b1⟩ hc
      have e : (1 + 4/3) / (n:ℝ) = 7 / (3 * n) := by field_simp; ring
      rw [e] at hc
      unfold V; apply max_le <;> linarith
    have hp3 : 0 < 7 / (3 * (n:ℝ)) := by positivity
    have hp4 : 0 < 7 / (4 * (n:ℝ)) := by positivity
    have VE1 : V E1 = 7 / (3 * n) := by
      show max (2/3 * (7 / (3 * (n:ℝ))) + 4/3 * 0) (7 / (3 * (n:ℝ)) + 7/6 * 0) = 7 / (3 * n)
      rw [max_eq_right (by linarith)]; ring
    have VE2 : V E2 = 7 / (3 * n) := by
      show max (2/3 * 0 + 4/3 * (7 / (4 * (n:ℝ)))) (0 + 7/6 * (7 / (4 * (n:ℝ)))) = 7 / (3 * n)
      rw [max_eq_left (by linarith)]
      field_simp; ring
    have b1 : 7 / (3 * (n:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; rw [hnm]; nlinarith
    have b2 : 7 / (4 * (n:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; rw [hnm]; nlinarith
    have c1 : 1 * E1.1 + 4/3 * E1.2 ≤ (1 + 4/3) / (n:ℝ) := by
      simp only [E1]; field_simp; ring_nf; exact le_refl _
    have c2 : 1 * E2.1 + 4/3 * E2.2 ≤ (1 + 4/3) / (n:ℝ) := by
      simp only [E2]; field_simp; ring_nf; exact le_refl _
    by_cases h : (i:ℕ) < 3 * m
    · simp only [h, if_true]
      refine ⟨⟨by simp [E1]; positivity, by simpa [E1] using b1, by simp [E1], by simp [E1]⟩, c1,
        fun q hq hc => by rw [VE1]; exact hV q hq hc⟩
    · simp only [h, if_false]
      refine ⟨⟨by simp [E2], by simp [E2], by simp [E2]; positivity, by simpa [E2] using b2⟩, c2,
        fun q hq hc => by rw [VE2]; exact hV q hq hc⟩
  · -- first coordinates: 3m agents with 7/(3n)
    have : ∑ i : Fin n, (if (i:ℕ) < 3 * m then E1 else E2).1 =
        ∑ i ∈ Finset.range n, (if i < 3 * m then 7 / (3 * (n:ℝ)) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if i < 3 * m then 7 / (3 * (n:ℝ)) else 0)]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp [E1, E2]
    rw [this, show n = 3 * m + 4 * m by simp [n]; ring, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range (3 * m), (if x < 3 * m then 7 / (3 * ((3 * m + 4 * m : ℕ):ℝ)) else 0)
        = ∑ x ∈ Finset.range (3 * m), 7 / (3 * ((3 * m + 4 * m : ℕ):ℝ)) :=
      Finset.sum_congr rfl (fun x hx => by rw [if_pos (Finset.mem_range.1 hx)])
    have h2 : ∑ x ∈ Finset.range (4 * m),
        (if 3 * m + x < 3 * m then 7 / (3 * ((3 * m + 4 * m : ℕ):ℝ)) else 0) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [if_neg (by omega)])
    rw [h1, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp; ring
  · have : ∑ i : Fin n, (if (i:ℕ) < 3 * m then E1 else E2).2 =
        ∑ i ∈ Finset.range n, (if i < 3 * m then 0 else 7 / (4 * (n:ℝ))) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if i < 3 * m then 0 else 7 / (4 * (n:ℝ)))]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp [E1, E2]
    rw [this, show n = 3 * m + 4 * m by simp [n]; ring, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range (3 * m), (if x < 3 * m then (0:ℝ) else 7 / (4 * ((3 * m + 4 * m : ℕ):ℝ)))
        = 0 := Finset.sum_eq_zero (fun x hx => by rw [if_pos (Finset.mem_range.1 hx)])
    have h2 : ∑ x ∈ Finset.range (4 * m),
        (if 3 * m + x < 3 * m then (0:ℝ) else 7 / (4 * ((3 * m + 4 * m : ℕ):ℝ))) =
        ∑ x ∈ Finset.range (4 * m), 7 / (4 * ((3 * m + 4 * m : ℕ):ℝ)) :=
      Finset.sum_congr rfl (fun x _ => by rw [if_neg (by omega)])
    rw [h1, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp; ring

/-- for every `n ≥ 2`: the reduced economy has an equilibrium iff `n = 2` or `7 ∣ n` -/
theorem characterisation (n : ℕ) (hn : 2 ≤ n) :
    (∃ π1 π2 : ℝ, ∃ p : Fin n → ℝ × ℝ, IsEqE n π1 π2 p) ↔ (n = 2 ∨ 7 ∣ n) := by
  constructor
  · rintro ⟨π1, π2, p, h⟩
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · left; omega
    · right; exact no_eq h3 h
  · rintro (rfl | ⟨m, rfl⟩)
    · exact ⟨1, 15/11, _, eq_two⟩
    · have hm : 0 < m := by omega
      obtain ⟨p, hp⟩ := eq_seven m hm
      exact ⟨1, 4/3, p, hp⟩

theorem none_three : ¬ ∃ π1 π2 : ℝ, ∃ p : Fin 3 → ℝ × ℝ, IsEqE 3 π1 π2 p := by
  rw [characterisation 3 (by norm_num)]; omega

end EqSeekCex

open MeasureTheory Finset

namespace EqSeekMkt

/-! ## Reduced economy (copied from eq_seek_cex.lean) -/

def InBox (q : ℝ × ℝ) : Prop := 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1

noncomputable def V (q : ℝ × ℝ) : ℝ := max (2/3 * q.1 + 4/3 * q.2) (q.1 + 7/6 * q.2)

def IsEqE (n : ℕ) (π1 π2 : ℝ) (p : Fin n → ℝ × ℝ) : Prop :=
  0 ≤ π1 ∧ 0 ≤ π2 ∧ 0 < π1 + π2 ∧
  (∀ i, InBox (p i) ∧ π1 * (p i).1 + π2 * (p i).2 ≤ (π1 + π2) / n ∧
    ∀ q, InBox q → π1 * q.1 + π2 * q.2 ≤ (π1 + π2) / n → V q ≤ V (p i)) ∧
  ∑ i, (p i).1 = 1 ∧ ∑ i, (p i).2 = 1

/-! ## Market definitions -/

section Market

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The utility of the claim: `U(Y) = max(E[Y²], E[Y²/4 + 5Y/4])`. -/
noncomputable def Ut (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  max (∫ ω, Y ω ^ 2 ∂P) (∫ ω, (1/4 * Y ω ^ 2 + 5/4 * Y ω) ∂P)

/-- Choice set `{Z : 0 ≤ Z ≤ X}` (random variables, a.s. bounds). -/
def Choice (P : Measure Ω) (X Z : Ω → ℝ) : Prop :=
  Measurable Z ∧ ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω

/-- Two-valued total wealth with ER variable `U` (uniform on [0,1], independent of `X`). -/
structure Setup (P : Measure Ω) (X U : Ω → ℝ) : Prop where
  Xmeas : Measurable X
  Umeas : Measurable U
  Xval : ∀ ω, X ω = 1 ∨ X ω = 2
  Xlaw1 : P.real {ω | X ω = 1} = 2/3
  Xlaw2 : P.real {ω | X ω = 2} = 1/3
  Uunif : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0:ℝ) 1
  Uind : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ,
    P.real ({ω | U ω ≤ t} ∩ {ω | X ω = x}) = t * P.real {ω | X ω = x}

/-- Price `Q = ψ·P` with `Q` a probability measure (Radon–Nikodym form of `Q ≪ P`). -/
def IsDensity (P : Measure Ω) (ψ : Ω → ℝ) : Prop :=
  Measurable ψ ∧ (∀ᵐ ω ∂P, 0 ≤ ψ ω) ∧ ∫ ω, ψ ω ∂P = 1

/-- Allocation `(Y_i)` in `A_n(X)`: measurable, nonnegative, summing to `X` a.s. -/
def IsAllocM (P : Measure Ω) {n : ℕ} (X : Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  (∀ i, Measurable (Y i)) ∧ ∀ᵐ ω ∂P, (∀ i, 0 ≤ Y i ω) ∧ ∑ i, Y i ω = X ω

/-- Competitive equilibrium with identical agents, endowments `X/n`, price `ψ·P`:
each `Y i` maximises `U` over `{0 ≤ Z ≤ X}` subject to `E_Q[Z] ≤ E_Q[X/n]`
(`E_Q[Z] = ∫ ψ Z dP`), and `(Y i)` is an allocation. -/
def IsCompEq (P : Measure Ω) (X : Ω → ℝ) (n : ℕ) (Y : Fin n → Ω → ℝ) (ψ : Ω → ℝ) : Prop :=
  IsDensity P ψ ∧ IsAllocM P X Y ∧ ∀ i : Fin n,
    (∫ ω, ψ ω * Y i ω ∂P ≤ ∫ ω, ψ ω * (X ω / (n:ℝ)) ∂P) ∧
    ∀ Z : Ω → ℝ, Choice P X Z → ∫ ω, ψ ω * Z ω ∂P ≤ ∫ ω, ψ ω * (X ω / (n:ℝ)) ∂P →
      Ut P Z ≤ Ut P (Y i)

/-! ## Integral helpers -/

lemma int_comb (P : Measure Ω) [IsProbabilityMeasure P] {A1 A2 : Set Ω}
    (h1 : MeasurableSet A1) (h2 : MeasurableSet A2) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (k1 k2 : ℝ) :
    ∫ ω, (k1 * A1.indicator Z ω + k2 * A2.indicator Z ω) ∂P
      = k1 * ∫ ω, A1.indicator Z ω ∂P + k2 * ∫ ω, A2.indicator Z ω ∂P := by
  rw [integral_add ((hZ.indicator h1).const_mul k1) ((hZ.indicator h2).const_mul k2),
    integral_const_mul, integral_const_mul]

lemma int_two_const (P : Measure Ω) [IsProbabilityMeasure P] {A1 A2 : Set Ω}
    (h1 : MeasurableSet A1) (h2 : MeasurableSet A2) (c1 c2 : ℝ) :
    ∫ ω, A1.indicator (fun _ => c1) ω ∂P = c1 * P.real A1 := by
  rw [integral_indicator_const c1 h1, smul_eq_mul, mul_comm]

lemma ind_le_mass (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {Z : Ω → ℝ} (hZint : Integrable Z P) {c : ℝ} (hb : ∀ᵐ ω ∂P, ω ∈ A → Z ω ≤ c) :
    ∫ ω, A.indicator Z ω ∂P ≤ c * P.real A := by
  have h := integral_mono_ae (hZint.indicator hA) ((integrable_const c).indicator hA)
    (show (fun ω => A.indicator Z ω) ≤ᵐ[P] (fun ω => A.indicator (fun _ => c) ω) from by
      filter_upwards [hb] with ω hω
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA]; exact hω hωA
      · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA])
  rw [integral_indicator_const c hA, smul_eq_mul, mul_comm] at h
  exact h

lemma ind_nonneg (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} {Z : Ω → ℝ}
    (hb : ∀ᵐ ω ∂P, 0 ≤ Z ω) : 0 ≤ ∫ ω, A.indicator Z ω ∂P := by
  apply integral_nonneg_of_ae
  filter_upwards [hb] with ω hω
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA]; exact hω
  · rw [Set.indicator_of_notMem hωA]; simp

/-- Chord bound (the content of the chord lemma for this `U`): for a choice `Z`, with
`m_k = E[Z 1_{X=k}]` and the profile `q = (3/2 m_1, 3/2 m_2)` (so `q_k = m_k/(k P(X=k))`),
`U(Z) ≤ V(q)` and `q` lies in the box. -/
lemma chord_bounds (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hX : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP1 : P.real {ω | X ω = 1} = 2/3) (hP2 : P.real {ω | X ω = 2} = 1/3)
    (hZ : Choice P X Z) :
    Ut P Z ≤ V (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P,
                3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P) ∧
    InBox (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P,
           3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P) := by
  obtain ⟨hZm, hZb⟩ := hZ
  have hA1 : MeasurableSet {ω | X ω = 1} := hXm (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hXm (measurableSet_singleton 2)
  have hZint : Integrable Z P := Integrable.of_bound hZm.aestronglyMeasurable 2 (by
    filter_upwards [hZb] with ω hω
    have hx : X ω ≤ 2 := by rcases hX ω with h | h <;> linarith
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2])
  have hZ2 : Integrable (fun ω => Z ω ^ 2) P :=
    Integrable.of_bound (hZm.pow_const 2).aestronglyMeasurable 4 (by
    filter_upwards [hZb] with ω hω
    have hx : X ω ≤ 2 := by rcases hX ω with h | h <;> linarith
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hω.1, hω.2])
  have hG : Integrable (fun ω => 1/4 * Z ω ^ 2 + 5/4 * Z ω) P :=
    (hZ2.const_mul (1/4)).add (hZint.const_mul (5/4))
  have hb1 : (fun ω => Z ω ^ 2) ≤ᵐ[P]
      (fun ω => 1 * {ω | X ω = 1}.indicator Z ω + 2 * {ω | X ω = 2}.indicator Z ω) := by
    filter_upwards [hZb] with ω hω
    obtain ⟨h0, h1⟩ := hω
    rcases hX ω with h | h
    · have hz : Z ω ≤ 1 := by linarith
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h]
      norm_num
      nlinarith
    · have hz : Z ω ≤ 2 := by linarith
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h]
      norm_num
      nlinarith
  have hb2 : (fun ω => 1/4 * Z ω ^ 2 + 5/4 * Z ω) ≤ᵐ[P]
      (fun ω => 3/2 * {ω | X ω = 1}.indicator Z ω + 7/4 * {ω | X ω = 2}.indicator Z ω) := by
    filter_upwards [hZb] with ω hω
    obtain ⟨h0, h1⟩ := hω
    rcases hX ω with h | h
    · have hz : Z ω ≤ 1 := by linarith
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h]
      norm_num
      nlinarith
    · have hz : Z ω ≤ 2 := by linarith
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h]
      norm_num
      nlinarith
  have hI1 : ∫ ω, Z ω ^ 2 ∂P ≤ ∫ ω, (1 * {ω | X ω = 1}.indicator Z ω + 2 * {ω | X ω = 2}.indicator Z ω) ∂P :=
    integral_mono_ae hZ2
    (((hZint.indicator hA1).const_mul 1).add ((hZint.indicator hA2).const_mul 2)) hb1
  have hI2 : ∫ ω, (1/4 * Z ω ^ 2 + 5/4 * Z ω) ∂P ≤ ∫ ω, (3/2 * {ω | X ω = 1}.indicator Z ω + 7/4 * {ω | X ω = 2}.indicator Z ω) ∂P :=
    integral_mono_ae hG
    (((hZint.indicator hA1).const_mul (3/2)).add ((hZint.indicator hA2).const_mul (7/4))) hb2
  have hc1 := int_comb P hA1 hA2 hZint 1 2
  have hc2 := int_comb P hA1 hA2 hZint (3/2) (7/4)
  have hm1 : ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P ≤ 1 * P.real {ω | X ω = 1} :=
    ind_le_mass P hA1 hZint (by
      filter_upwards [hZb] with ω hω hωA
      have h' : X ω = 1 := hωA
      linarith [hω.2])
  have hm2 : ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P ≤ 2 * P.real {ω | X ω = 2} :=
    ind_le_mass P hA2 hZint (by
      filter_upwards [hZb] with ω hω hωA
      have h' : X ω = 2 := hωA
      linarith [hω.2])
  have hn1 : 0 ≤ ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P := ind_nonneg P (hZb.mono fun ω hω => hω.1)
  have hn2 : 0 ≤ ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P := ind_nonneg P (hZb.mono fun ω hω => hω.1)
  rw [hP1] at hm1
  rw [hP2] at hm2
  refine ⟨?_, ?_⟩
  · dsimp only [Ut, V]
    exact max_le_max (by linarith) (by linarith)
  · dsimp only [InBox]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Market

section Lift

variable {Ω : Type*} [MeasurableSpace Ω]

lemma int_atoms (P : Measure Ω) [IsProbabilityMeasure P] {S1 S2 : Set Ω}
    (h1 : MeasurableSet S1) (h2 : MeasurableSet S2) (f : Ω → ℝ) (c1 c2 : ℝ)
    (hf : ∀ ω, f ω = S1.indicator (fun _ => c1) ω + S2.indicator (fun _ => c2) ω) :
    ∫ ω, f ω ∂P = c1 * P.real S1 + c2 * P.real S2 := by
  have hfun : f = fun ω => S1.indicator (fun _ => c1) ω + S2.indicator (fun _ => c2) ω :=
    funext hf
  rw [hfun, integral_add ((integrable_const c1).indicator h1) ((integrable_const c2).indicator h2),
    integral_indicator_const c1 h1, integral_indicator_const c2 h2, smul_eq_mul, smul_eq_mul]
  ring

lemma ind_mul_eq (A : Set Ω) (k : ℝ) (Z : Ω → ℝ) (ω : Ω) :
    A.indicator (fun _ => k) ω * Z ω = k * A.indicator Z ω := by
  by_cases h : ω ∈ A
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

lemma int_of_bdd (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : Measurable Z)
    {C : ℝ} (hb : ∀ᵐ ω ∂P, |Z ω| ≤ C) : Integrable Z P :=
  Integrable.of_bound hZm.aestronglyMeasurable C (by
    filter_upwards [hb] with ω hω; rwa [Real.norm_eq_abs])

/-- profile of the reduced allocation at atom value `x`, index `j` (zero for `j ≥ n`). -/
noncomputable def pr {n : ℕ} (p : Fin n → ℝ × ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  if h : j < n then (if x = 1 then (p ⟨j, h⟩).1 else (p ⟨j, h⟩).2) else 0

/-- `ω` lies in the `j`-th cumulative interval for `X ω`: `lo < U ≤ hi`. -/
def Bset {n : ℕ} (p : Fin n → ℝ × ℝ) (X U : Ω → ℝ) (j : ℕ) : Set Ω :=
  {ω | ∑ k ∈ range j, pr p (X ω) k < U ω ∧ U ω ≤ ∑ k ∈ range (j+1), pr p (X ω) k}

lemma pr_fin1 {n : ℕ} (p : Fin n → ℝ × ℝ) (i : Fin n) : pr p 1 i = (p i).1 := by
  simp [pr, i.isLt]

lemma pr_fin2 {n : ℕ} (p : Fin n → ℝ × ℝ) (i : Fin n) : pr p 2 i = (p i).2 := by
  norm_num [pr, i.isLt]

lemma pr_nonneg {n : ℕ} {p : Fin n → ℝ × ℝ} (hb : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2) (x : ℝ)
    (j : ℕ) : 0 ≤ pr p x j := by
  unfold pr
  split_ifs <;> first | exact (hb _).1 | exact (hb _).2 | exact le_refl _

lemma pr_sum1 {n : ℕ} (p : Fin n → ℝ × ℝ) (hs : ∑ i, (p i).1 = 1) :
    ∑ k ∈ range n, pr p 1 k = 1 := by
  have h := Fin.sum_univ_eq_sum_range (fun k => pr p 1 k) n
  simp only [pr_fin1] at h
  rw [← h]; exact hs

lemma pr_sum2 {n : ℕ} (p : Fin n → ℝ × ℝ) (hs : ∑ i, (p i).2 = 1) :
    ∑ k ∈ range n, pr p 2 k = 1 := by
  have h := Fin.sum_univ_eq_sum_range (fun k => pr p 2 k) n
  simp only [pr_fin2] at h
  rw [← h]; exact hs

/-- tiling: exactly one interval `(lo_i, hi_i]` contains `u ∈ (0,1]`, for `i < n`. -/
lemma tile_unique (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (ha : ∀ j, 0 ≤ a j)
    (hsum : ∑ k ∈ range n, a k = 1) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃! i, i < n ∧ ∑ k ∈ range i, a k < u ∧ u ≤ ∑ k ∈ range (i+1), a k := by
  classical
  have hmono : ∀ i i', i ≤ i' → ∑ k ∈ range i, a k ≤ ∑ k ∈ range i', a k := fun i i' h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun k _ _ => ha k)
  have hHL : ∀ i i', i < i' → ∑ k ∈ range (i+1), a k ≤ ∑ k ∈ range i', a k := fun i i' h =>
    hmono _ _ h
  have hpn : u ≤ ∑ k ∈ range (n-1+1), a k := by
    have e : n - 1 + 1 = n := by omega
    rw [e, hsum]; exact hu1
  have hex : ∃ i, u ≤ ∑ k ∈ range (i+1), a k := ⟨n-1, hpn⟩
  have key : ∃ m, m < n ∧ u ≤ ∑ k ∈ range (m+1), a k ∧
      ∀ k < m, ¬ u ≤ ∑ k' ∈ range (k+1), a k' := by
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have := Nat.find_min' hex hpn
    omega
  obtain ⟨m, hmn, hm, hmin⟩ := key
  have hlow : ∑ k ∈ range m, a k < u := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; simpa using hu0
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hnot := hmin k (by omega)
      rw [hk]
      exact not_le.mp hnot
  refine ⟨m, ⟨hmn, hlow, hm⟩, ?_⟩
  rintro i ⟨hin, hi1, hi2⟩
  rcases lt_trichotomy i m with h | h | h
  · exfalso; have := hHL i m h; linarith
  · exact h
  · exfalso; have := hHL m i h; linarith

/-- mass of the `j`-th cumulative interval on the atom `{X = x}`. -/
lemma mass_B (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    (a : ℕ → ℝ) (n : ℕ) (ha : ∀ j, 0 ≤ a j) (hsum : ∑ k ∈ range n, a k = 1)
    (x : ℝ) (i : ℕ) (hi : i < n) :
    P.real ({ω | ∑ k ∈ range i, a k < U ω ∧ U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x})
      = a i * P.real {ω | X ω = x} := by
  have hA : MeasurableSet {ω | X ω = x} := hS.Xmeas (measurableSet_singleton x)
  have hHa : ∑ k ∈ range (i+1), a k = ∑ k ∈ range i, a k + a i := Finset.sum_range_succ _ _
  have hL0 : 0 ≤ ∑ k ∈ range i, a k := Finset.sum_nonneg (fun k _ => ha k)
  have hH1 : ∑ k ∈ range (i+1), a k ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show i + 1 ≤ n from hi))
      (fun k _ _ => ha k)
  have hLH : ∑ k ∈ range i, a k ≤ ∑ k ∈ range (i+1), a k := by
    rw [hHa]; linarith [ha i]
  have hsub : {ω | U ω ≤ ∑ k ∈ range i, a k} ∩ {ω | X ω = x} ⊆
      {ω | U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x} := fun ω hω =>
    ⟨le_trans hω.1 hLH, hω.2⟩
  have hMeasL : MeasurableSet ({ω | U ω ≤ ∑ k ∈ range i, a k} ∩ {ω | X ω = x}) :=
    (measurableSet_le hS.Umeas measurable_const).inter hA
  have hT : {ω | ∑ k ∈ range i, a k < U ω ∧ U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x}
      = ({ω | U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x}) \
        ({ω | U ω ≤ ∑ k ∈ range i, a k} ∩ {ω | X ω = x}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_diff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, fun h => absurd h.1 (not_le.mpr h1)⟩
    · rintro ⟨⟨h2, h3⟩, h⟩
      exact ⟨⟨not_le.mp (fun hh => h ⟨hh, h3⟩), h2⟩, h3⟩
  have e1 := hS.Uind _ ⟨le_trans hL0 hLH, hH1⟩ x
  have e0 := hS.Uind _ ⟨hL0, le_trans hLH hH1⟩ x
  rw [hT, measureReal_sdiff hsub hMeasL, e1, e0, hHa]
  ring

lemma Bset_inter {n : ℕ} (p : Fin n → ℝ × ℝ) (X U : Ω → ℝ) (j : ℕ) (x : ℝ) :
    Bset p X U j ∩ {ω | X ω = x}
      = {ω | ∑ k ∈ range j, pr p x k < U ω ∧ U ω ≤ ∑ k ∈ range (j+1), pr p x k}
        ∩ {ω | X ω = x} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Bset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [h3] at h1 h2
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, h3⟩
    · rw [h3]; exact h1
    · rw [h3]; exact h2

lemma meas_comp_X (P : Measure Ω) {X U : Ω → ℝ} (hS : Setup P X U) (g : ℝ → ℝ) :
    Measurable (fun ω => g (X ω)) := by
  have hA1 : MeasurableSet {ω | X ω = 1} := hS.Xmeas (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hS.Xmeas (measurableSet_singleton 2)
  have e : (fun ω => g (X ω)) = fun ω => {ω | X ω = 1}.indicator (fun _ => g 1) ω
      + {ω | X ω = 2}.indicator (fun _ => g 2) ω := by
    funext ω
    rcases hS.Xval ω with h | h <;> simp [Set.indicator_apply, h] <;> norm_num
  rw [e]
  exact (measurable_const.indicator hA1).add (measurable_const.indicator hA2)

lemma meas_Bset (P : Measure Ω) {X U : Ω → ℝ} (hS : Setup P X U) {n : ℕ}
    (p : Fin n → ℝ × ℝ) (j : ℕ) : MeasurableSet (Bset p X U j) :=
  (measurableSet_lt (meas_comp_X P hS (fun x => ∑ k ∈ range j, pr p x k)) hS.Umeas).inter
    (measurableSet_le hS.Umeas (meas_comp_X P hS (fun x => ∑ k ∈ range (j+1), pr p x k)))

lemma pw_atom (X : Ω → ℝ) (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (S : Set Ω) (f : ℝ → ℝ)
    (hf0 : f 0 = 0) (ω : Ω) :
    f (S.indicator X ω) = (S ∩ {ω | X ω = 1}).indicator (fun _ => f 1) ω
      + (S ∩ {ω | X ω = 2}).indicator (fun _ => f 2) ω := by
  by_cases hS : ω ∈ S <;> rcases hXv ω with h | h <;>
    simp [Set.indicator_apply, hS, h, hf0] <;> norm_num

lemma atom_gen (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (p : Fin n → ℝ × ℝ) (j : ℕ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∫ ω, f ((Bset p X U j).indicator X ω) ∂P
      = f 1 * P.real (Bset p X U j ∩ {ω | X ω = 1})
        + f 2 * P.real (Bset p X U j ∩ {ω | X ω = 2}) := by
  have hA1 : MeasurableSet {ω | X ω = 1} := hS.Xmeas (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hS.Xmeas (measurableSet_singleton 2)
  exact int_atoms P ((meas_Bset P hS p j).inter hA1) ((meas_Bset P hS p j).inter hA2)
    (fun ω => f ((Bset p X U j).indicator X ω)) (f 1) (f 2)
    (fun ω => pw_atom X hS.Xval (Bset p X U j) f hf0 ω)

lemma mass_Bset (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (p : Fin n → ℝ × ℝ) (hb : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2) (x : ℝ)
    (hsum : ∑ k ∈ range n, pr p x k = 1) (j : ℕ) (hj : j < n) :
    P.real (Bset p X U j ∩ {ω | X ω = x}) = pr p x j * P.real {ω | X ω = x} := by
  rw [Bset_inter]
  exact mass_B P hS (pr p x) n (pr_nonneg hb x) hsum x j hj

lemma U_pos_ae (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U) :
    ∀ᵐ ω ∂P, 0 < U ω := by
  have h0 : P.real {ω | U ω ≤ 0} = 0 := by
    have hsub : {ω | U ω ≤ 0} ⊆
        ({ω | U ω ≤ 0} ∩ {ω | X ω = 1}) ∪ ({ω | U ω ≤ 0} ∩ {ω | X ω = 2}) := by
      intro ω hω
      rcases hS.Xval ω with h | h
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr ⟨hω, h⟩
    have hle := le_trans (measureReal_mono hsub (measure_ne_top P _)) (measureReal_union_le _ _)
    rw [hS.Uind 0 ⟨le_refl _, zero_le_one⟩ 1, hS.Uind 0 ⟨le_refl _, zero_le_one⟩ 2] at hle
    have := measureReal_nonneg (μ := P) (s := {ω | U ω ≤ 0})
    linarith
  have hset : {a | ¬ 0 < U a} = {ω | U ω ≤ 0} := by
    ext ω; simp
  rw [ae_iff, hset]
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp h0

lemma choice_int (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : ∀ ω, X ω = 1 ∨ X ω = 2) (hZ : Measurable Z ∧ ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω) :
    Integrable Z P :=
  int_of_bdd P hZ.1 (C := 2) (by
    filter_upwards [hZ.2] with ω hω
    have hx : X ω ≤ 2 := by rcases hX ω with h | h <;> linarith
    rw [abs_le]; constructor <;> linarith [hω.1, hω.2])

end Lift

section Assemble

variable {Ω : Type*} [MeasurableSpace Ω]

/-- price density `ψ`: `k1` on `{X = 1}`, `k2` on `{X = 2}`. -/
noncomputable def psiK (X : Ω → ℝ) (k1 k2 : ℝ) : Ω → ℝ :=
  fun ω => {ω | X ω = 1}.indicator (fun _ => k1) ω + {ω | X ω = 2}.indicator (fun _ => k2) ω

/-- lifted allocation: agent `j` receives `X` on its cumulative interval `B_j`. -/
noncomputable def Yal {n : ℕ} (p : Fin n → ℝ × ℝ) (X U : Ω → ℝ) : Fin n → Ω → ℝ :=
  fun i => (Bset p X U i).indicator X

lemma psiK_mul_Z (X : Ω → ℝ) (k1 k2 : ℝ) (Z : Ω → ℝ) (ω : Ω) :
    psiK X k1 k2 ω * Z ω
      = k1 * {ω | X ω = 1}.indicator Z ω + k2 * {ω | X ω = 2}.indicator Z ω := by
  unfold psiK
  rw [add_mul, ind_mul_eq, ind_mul_eq]

lemma psiK_mul_div (X : Ω → ℝ) (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (k1 k2 m : ℝ) (ω : Ω) :
    psiK X k1 k2 ω * (X ω / m)
      = {ω | X ω = 1}.indicator (fun _ => k1 * (1/m)) ω
        + {ω | X ω = 2}.indicator (fun _ => k2 * (2/m)) ω := by
  unfold psiK
  rcases hXv ω with h | h <;> simp [Set.indicator_apply, h] <;> ring

lemma pw_psiY (X : Ω → ℝ) (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (S : Set Ω) (k1 k2 : ℝ) (ω : Ω) :
    psiK X k1 k2 ω * S.indicator X ω
      = (S ∩ {ω | X ω = 1}).indicator (fun _ => k1 * 1) ω
        + (S ∩ {ω | X ω = 2}).indicator (fun _ => k2 * 2) ω := by
  by_cases hS : ω ∈ S <;> rcases hXv ω with h | h <;>
    simp [psiK, Set.indicator_apply, hS, h] <;> norm_num

lemma alloc_sum (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ × ℝ} (hb : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2)
    (hs1 : ∑ i, (p i).1 = 1) (hs2 : ∑ i, (p i).2 = 1) :
    ∀ᵐ ω ∂P, ∑ i : Fin n, Yal p X U i ω = X ω := by
  filter_upwards [U_pos_ae P hS, hS.Uunif] with ω h0 hU
  have hu1 : U ω ≤ 1 := hU.2
  have hsum : ∑ k ∈ range n, pr p (X ω) k = 1 := by
    rcases hS.Xval ω with h | h
    · rw [h]; exact pr_sum1 p hs1
    · rw [h]; exact pr_sum2 p hs2
  obtain ⟨i0, ⟨hi0n, hi01, hi02⟩, huniq⟩ :=
    tile_unique (pr p (X ω)) n hn (pr_nonneg hb (X ω)) hsum (U ω) h0 hu1
  have hfin : ∑ i : Fin n, (Bset p X U (i:ℕ)).indicator X ω = ∑ j ∈ range n, (Bset p X U j).indicator X ω :=
    Fin.sum_univ_eq_sum_range (fun j => (Bset p X U j).indicator X ω) n
  rw [show (∑ i : Fin n, Yal p X U i ω) = ∑ i : Fin n, (Bset p X U (i:ℕ)).indicator X ω from rfl,
    hfin, Finset.sum_eq_single i0]
  · apply Set.indicator_of_mem
    simp only [Bset, Set.mem_setOf_eq]
    exact ⟨hi01, hi02⟩
  · intro j hj hne
    apply Set.indicator_of_notMem
    intro hmem
    simp only [Bset, Set.mem_setOf_eq] at hmem
    exact hne (huniq j ⟨Finset.mem_range.mp hj, hmem.1, hmem.2⟩)
  · intro hn'
    exact absurd (Finset.mem_range.mpr hi0n) hn'

lemma hX0_of (X : Ω → ℝ) (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (ω : Ω) : 0 ≤ X ω := by
  rcases hXv ω with h | h <;> rw [h] <;> norm_num

/-- Lifting lemma: a reduced equilibrium gives a competitive equilibrium of the market
with a jackpot allocation and a price `ψ·P`. -/
theorem lift (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (hn : 2 ≤ n) {π1 π2 : ℝ} {p : Fin n → ℝ × ℝ} (h : IsEqE n π1 π2 p) :
    ∃ (Y : Fin n → Ω → ℝ) (ψ : Ω → ℝ), IsCompEq P X n Y ψ := by
  obtain ⟨hπ1, hπ2, hπs, hi, hs1, hs2⟩ := h
  have hb : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2 := fun i => ⟨(hi i).1.1, (hi i).1.2.2.1⟩
  have hXv := hS.Xval
  have hA1 : MeasurableSet {ω | X ω = 1} := hS.Xmeas (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hS.Xmeas (measurableSet_singleton 2)
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 1 / (π1 + π2/2) := ⟨_, rfl⟩
  have hcpos : 0 < π1 + π2/2 := by linarith
  have hc : 0 < c := by rw [hc_def]; exact div_pos one_pos hcpos
  have hsumk : c * (π1 + π2/2) = 1 := by rw [hc_def, one_div, inv_mul_cancel₀ hcpos.ne']
  obtain ⟨k1, hk1⟩ : ∃ k : ℝ, k = 3/2 * c * π1 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : ℝ, k = 3/2 * c * π2 := ⟨_, rfl⟩
  have hk1n : 0 ≤ k1 := by rw [hk1]; exact mul_nonneg (mul_nonneg (by norm_num) hc.le) hπ1
  have hk2n : 0 ≤ k2 := by rw [hk2]; exact mul_nonneg (mul_nonneg (by norm_num) hc.le) hπ2
  -- density
  have hdens : IsDensity P (psiK X k1 k2) := by
    refine ⟨(measurable_const.indicator hA1).add (measurable_const.indicator hA2),
      ae_of_all _ (fun ω => ?_), ?_⟩
    · unfold psiK
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => hk1n) ω)
        (Set.indicator_nonneg (fun _ _ => hk2n) ω)
    · rw [int_atoms P hA1 hA2 (psiK X k1 k2) k1 k2 (fun ω => rfl), hS.Xlaw1, hS.Xlaw2, hk1, hk2]
      linear_combination hsumk
  -- measurability and allocation
  have hmeasY : ∀ j : Fin n, Measurable (Yal p X U j) := fun j =>
    hS.Xmeas.indicator (meas_Bset P hS p j)
  have halloc : ∀ᵐ ω ∂P, (∀ j : Fin n, 0 ≤ Yal p X U j ω) ∧ ∑ j : Fin n, Yal p X U j ω = X ω := by
    filter_upwards [alloc_sum P hS (by omega : 1 ≤ n) hb hs1 hs2] with ω hω
    refine ⟨fun j => Set.indicator_nonneg (fun a _ => hX0_of X hXv a) ω, hω⟩
  -- cost of the lifted allocation
  have hcostY : ∀ j : Fin n, ∫ ω, psiK X k1 k2 ω * Yal p X U j ω ∂P
      = c * (π1 * (p j).1 + π2 * (p j).2) := by
    intro j
    have m1 := mass_Bset P hS p hb 1 (pr_sum1 p hs1) j j.isLt
    have m2 := mass_Bset P hS p hb 2 (pr_sum2 p hs2) j j.isLt
    rw [pr_fin1, hS.Xlaw1] at m1
    rw [pr_fin2, hS.Xlaw2] at m2
    have e : ∀ ω, psiK X k1 k2 ω * Yal p X U j ω
        = (Bset p X U j ∩ {ω | X ω = 1}).indicator (fun _ => k1 * 1) ω
          + (Bset p X U j ∩ {ω | X ω = 2}).indicator (fun _ => k2 * 2) ω :=
      fun ω => pw_psiY X hXv (Bset p X U j) k1 k2 ω
    rw [integral_congr_ae (ae_of_all _ e),
      int_atoms P ((meas_Bset P hS p j).inter hA1) ((meas_Bset P hS p j).inter hA2) _
        (k1 * 1) (k2 * 2) (fun ω => rfl), m1, m2, hk1, hk2]
    ring
  have hcostX : ∫ ω, psiK X k1 k2 ω * (X ω / (n:ℝ)) ∂P = c * (π1 + π2) / n := by
    rw [integral_congr_ae (ae_of_all _ (fun ω => psiK_mul_div X hXv k1 k2 (n:ℝ) ω))]
    rw [int_atoms P hA1 hA2 _ (k1 * (1/(n:ℝ))) (k2 * (2/(n:ℝ))) (fun ω => rfl),
      hS.Xlaw1, hS.Xlaw2, hk1, hk2]
    ring
  refine ⟨Yal p X U, psiK X k1 k2, hdens, ⟨hmeasY, halloc⟩, fun j => ⟨?_, ?_⟩⟩
  · -- affordability
    rw [hcostY j, hcostX]
    have haff := (hi j).2.1
    have e2 : c * (π1 + π2) / (n:ℝ) = c * ((π1 + π2) / n) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left haff hc.le
  · -- optimality
    intro Z hZ hZle
    have hZi := choice_int P hXv hZ
    obtain ⟨hUZ, hbox⟩ := chord_bounds P hS.Xmeas hXv hS.Xlaw1 hS.Xlaw2 hZ
    have hcZ : ∫ ω, psiK X k1 k2 ω * Z ω ∂P
        = k1 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P
          + k2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P := by
      rw [integral_congr_ae (ae_of_all _ (fun ω => psiK_mul_Z X k1 k2 Z ω))]
      exact int_comb P hA1 hA2 hZi k1 k2
    rw [hcZ, hcostX] at hZle
    have key : c * (π1 * (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P)
        + π2 * (3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P))
        ≤ c * ((π1 + π2) / n) := by
      have e1 : c * (π1 * (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P)
          + π2 * (3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P))
          = k1 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P
            + k2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P := by
        rw [hk1, hk2]; ring
      have e2 : c * (π1 + π2) / (n:ℝ) = c * ((π1 + π2) / n) := by ring
      linarith
    have hq : π1 * (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P)
        + π2 * (3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P) ≤ (π1 + π2) / n :=
      le_of_mul_le_mul_left key hc
    have hVq := (hi j).2.2 _ hbox hq
    have hUY : Ut P (Yal p X U j) = V (p j) := by
      have e1 : ∫ ω, Yal p X U j ω ^ 2 ∂P = 2/3 * (p j).1 + 4/3 * (p j).2 := by
        have m1 := mass_Bset P hS p hb 1 (pr_sum1 p hs1) j j.isLt
        have m2 := mass_Bset P hS p hb 2 (pr_sum2 p hs2) j j.isLt
        rw [pr_fin1, hS.Xlaw1] at m1
        rw [pr_fin2, hS.Xlaw2] at m2
        have := atom_gen P hS p j (fun y => y ^ 2) (by norm_num)
        show ∫ ω, ((Bset p X U j).indicator X ω) ^ 2 ∂P = _
        rw [this, m1, m2]
        ring
      have e2 : ∫ ω, (1/4 * Yal p X U j ω ^ 2 + 5/4 * Yal p X U j ω) ∂P
          = (p j).1 + 7/6 * (p j).2 := by
        have m1 := mass_Bset P hS p hb 1 (pr_sum1 p hs1) j j.isLt
        have m2 := mass_Bset P hS p hb 2 (pr_sum2 p hs2) j j.isLt
        rw [pr_fin1, hS.Xlaw1] at m1
        rw [pr_fin2, hS.Xlaw2] at m2
        have := atom_gen P hS p j (fun y => 1/4 * y ^ 2 + 5/4 * y) (by norm_num)
        show ∫ ω, (1/4 * ((Bset p X U j).indicator X ω) ^ 2 + 5/4 * (Bset p X U j).indicator X ω) ∂P = _
        rw [this, m1, m2]
        ring
      unfold Ut V
      rw [e1, e2]
    rw [hUY]
    exact hUZ.trans hVq

end Assemble


/-! ## Reduction lemma eqP:seek:R for this economy (market equilibrium ⇒ reduced equilibrium)

Route (a variant of the document's proof of eqP:seek:R, parts (b)-(c)):
* `cheap_set` : on an atom `{X = x}` and for a rational `r = a/(M+1) ∈ [0,1]`, there is a set
  `B ⊆ {X = x}` with `P(B) = r P(X = x)` and `∫_B ψ ≤ r ∫_{X=x} ψ` (a cheapest-type set; built from
  `M+1` slices of `U`, choosing the cyclic window of `a` slices of least cost; it replaces the
  quantile construction of the document, which needs only the inequality `C_k(q) ≤ q π_k`);
* `atom_cost` : in a competitive equilibrium every agent pays at most `π_k p_{ik}` on every atom
  (otherwise the agent replaces its holding on the atom by a cheap set with slightly larger
  probability: weakly cheaper and strictly better by the chord inequality; `improve`);
* summing over agents (costs add up to `π_k`, profiles add up to `1`) gives equality for every agent:
  this is the content of (b)-(c) used below (price constant on shared atoms is not needed as such);
* `reduced_opt` : affordable profiles of `E` are dominated (cheap sets again, rational approximation);
* `reduce` : `IsCompEq` ⇒ `IsEqE` with `π = (E[ψ 1_{X=1}], 2 E[ψ 1_{X=2}])` and `p_i` = profile of `X_i`.
Part (a) of the document (`ψ > 0` on `{X > 0}`, all prices positive) is not needed, since `IsEqE`
(and `no_eq`) allow zero prices.
-/

section Reduce

variable {Ω : Type*} [MeasurableSpace Ω]

lemma max_lt_max2 {a b a' b' : ℝ} (h1 : a < a') (h2 : b < b') : max a b < max a' b' :=
  max_lt (lt_max_of_lt_left h1) (lt_max_of_lt_right h2)

/-- averaging: some cyclic window of `a` consecutive indices has at most the average sum. -/
lemma window_le (M a : ℕ) (ha : a ≤ M + 1) (c : Fin (M+1) → ℝ) :
    ∃ t : Fin (M+1), ∑ j : Fin a, c (t + Fin.castLE ha j) ≤ (a / ((M:ℝ)+1)) * ∑ i, c i := by
  have hsum : ∑ t : Fin (M+1), ∑ j : Fin a, c (t + Fin.castLE ha j) = (a:ℝ) * ∑ i, c i := by
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin a, ∑ t : Fin (M+1), c (t + Fin.castLE ha j) = ∑ i, c i := fun j =>
      Fintype.sum_equiv (Equiv.addRight (Fin.castLE ha j)) _ _ (fun t => rfl)
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hM : (0:ℝ) < (M:ℝ) + 1 := by positivity
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
    (f := fun t => ∑ j : Fin a, c (t + Fin.castLE ha j))
    (g := fun _ => (a / ((M:ℝ)+1)) * ∑ i, c i) (by
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply le_of_eq
      push_cast
      field_simp)
  exact ⟨t, ht⟩

/-- the `j`-th slice of the atom `{X = x}`: `j/(M+1) < U ≤ (j+1)/(M+1)`. -/
def slice (X U : Ω → ℝ) (x : ℝ) (M j : ℕ) : Set Ω :=
  {ω | ∑ k ∈ range j, (1/((M:ℝ)+1)) < U ω ∧ U ω ≤ ∑ k ∈ range (j+1), (1/((M:ℝ)+1))}
    ∩ {ω | X ω = x}

lemma slice_meas (P : Measure Ω) {X U : Ω → ℝ} (hS : Setup P X U) (x : ℝ) (M j : ℕ) :
    MeasurableSet (slice X U x M j) :=
  ((measurableSet_lt measurable_const hS.Umeas).inter
    (measurableSet_le hS.Umeas measurable_const)).inter (hS.Xmeas (measurableSet_singleton x))

lemma slice_disj {X U : Ω → ℝ} (x : ℝ) (M : ℕ) {j j' : ℕ} (h : j ≠ j') :
    Disjoint (slice X U x M j) (slice X U x M j') := by
  have hmono : ∀ i i', i ≤ i' →
      ∑ k ∈ range i, (1/((M:ℝ)+1)) ≤ ∑ k ∈ range i', (1/((M:ℝ)+1)) :=
    fun i i' hii => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hii)
      (fun _ _ _ => by positivity)
  rw [Set.disjoint_left]
  rintro ω ⟨⟨h1, h2⟩, -⟩ ⟨⟨h3, h4⟩, -⟩
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have := hmono (j+1) j' hlt; linarith
  · have := hmono (j'+1) j hlt; linarith

lemma slice_mass (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    (x : ℝ) (M j : ℕ) (hj : j < M + 1) :
    P.real (slice X U x M j) = (1/((M:ℝ)+1)) * P.real {ω | X ω = x} := by
  have hsum : ∑ k ∈ range (M+1), (1/((M:ℝ)+1)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
  exact mass_B P hS (fun _ => 1/((M:ℝ)+1)) (M+1) (fun _ => by positivity) hsum x j hj

/-- cheap set: on the atom `{X = x}`, for `r = a/(M+1) ≤ 1`, a set of probability `r P(X = x)`
whose `ψ`-cost is at most `r` times the cost of the whole atom. -/
lemma cheap_set (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {ψ : Ω → ℝ} (hψi : Integrable ψ P) (hψ0 : ∀ᵐ ω ∂P, 0 ≤ ψ ω) (x : ℝ) (M a : ℕ)
    (ha : a ≤ M + 1) :
    ∃ B : Set Ω, MeasurableSet B ∧ B ⊆ {ω | X ω = x} ∧
      P.real B = (a / ((M:ℝ)+1)) * P.real {ω | X ω = x} ∧
      ∫ ω in B, ψ ω ∂P ≤ (a / ((M:ℝ)+1)) * ∫ ω in {ω | X ω = x}, ψ ω ∂P := by
  have hSm : ∀ i : Fin (M+1), MeasurableSet (slice X U x M i) := fun i => slice_meas P hS x M i
  have hSd : Pairwise (Function.onFun Disjoint fun i : Fin (M+1) => slice X U x M i) :=
    fun i i' h => slice_disj x M (fun h' => h (Fin.ext h'))
  obtain ⟨t, ht⟩ := window_le M a ha (fun i => ∫ ω in slice X U x M i, ψ ω ∂P)
  have hinj : Function.Injective (fun j : Fin a => t + Fin.castLE ha j) :=
    fun j j' hjj => Fin.castLE_injective ha (add_left_cancel hjj)
  have hWd : Pairwise (Function.onFun Disjoint
      fun j : Fin a => slice X U x M ((t + Fin.castLE ha j : Fin (M+1)) : ℕ)) :=
    fun j j' hne => hSd (fun h => hne (hinj h))
  have hWm : ∀ j : Fin a,
      MeasurableSet (slice X U x M ((t + Fin.castLE ha j : Fin (M+1)) : ℕ)) :=
    fun j => hSm _
  have hmass : ∀ j : Fin a, P.real (slice X U x M ((t + Fin.castLE ha j : Fin (M+1)) : ℕ))
      = (1/((M:ℝ)+1)) * P.real {ω | X ω = x} := fun j => slice_mass P hS x M _ (Fin.isLt _)
  refine ⟨⋃ j : Fin a, slice X U x M ((t + Fin.castLE ha j : Fin (M+1)) : ℕ),
    MeasurableSet.iUnion hWm, ?_, ?_, ?_⟩
  · intro ω hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hω
    exact hj.2
  · rw [measureReal_iUnion_fintype hWd hWm, Finset.sum_congr rfl (fun j _ => hmass j),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [integral_iUnion_fintype hWm hWd (fun j => hψi.integrableOn)]
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans (le_of_eq (integral_iUnion_fintype hSm hSd
      (fun i => hψi.integrableOn)).symm) ?_
    exact setIntegral_mono_set hψi.integrableOn (ae_restrict_of_ae hψ0)
      (Filter.Eventually.of_forall (fun ω hω => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
        exact hi.2))

/-- rational points `a/(M+1)` in `(lo, hi]` for `0 ≤ hi ≤ 1`. -/
lemma exists_frac (lo hi : ℝ) (h0 : 0 ≤ hi) (h1 : hi ≤ 1) (hlt : lo < hi) :
    ∃ M a : ℕ, a ≤ M + 1 ∧ lo < a / ((M:ℝ)+1) ∧ a / ((M:ℝ)+1) ≤ hi := by
  rcases lt_or_ge lo 0 with hlo | hlo
  · exact ⟨0, 0, by omega, by simpa using hlo, by simpa using h0⟩
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have hr0 : (0:ℝ) < r := lt_of_le_of_lt hlo hr1
    have hrpos : (0:ℚ) < r := by exact_mod_cast hr0
    have hnum : 0 < r.num := Rat.num_pos.mpr hrpos
    have hden : (((r.den - 1 : ℕ) : ℝ) + 1) = (r.den : ℝ) := by
      have := r.den_pos
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hnumc : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      have e : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum.le
      exact_mod_cast e
    have hreq : ((r.num.toNat : ℕ) : ℝ) / (((r.den - 1 : ℕ) : ℝ) + 1) = (r : ℝ) := by
      rw [hden, hnumc, Rat.cast_def]
    have hdpos : (0:ℝ) < ((r.den - 1 : ℕ) : ℝ) + 1 := by positivity
    have hale : ((r.num.toNat : ℕ) : ℝ) ≤ ((r.den - 1 : ℕ) : ℝ) + 1 := by
      have : ((r.num.toNat : ℕ) : ℝ) / (((r.den - 1 : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [hreq]; linarith
      rwa [div_le_one hdpos] at this
    refine ⟨r.den - 1, r.num.toNat, ?_, ?_, ?_⟩
    · exact_mod_cast hale
    · rw [hreq]; exact hr1
    · rw [hreq]; exact hr2.le

lemma psi_int {P : Measure Ω} {ψ : Ω → ℝ} (h : IsDensity P ψ) : Integrable ψ P := by
  by_contra hc
  have h2 := h.2.2
  rw [integral_undef hc] at h2
  norm_num at h2

lemma alloc_le {P : Measure Ω} {X : Ω → ℝ} {n : ℕ} {Y : Fin n → Ω → ℝ}
    (h : IsAllocM P X Y) (i : Fin n) : ∀ᵐ ω ∂P, 0 ≤ Y i ω ∧ Y i ω ≤ X ω := by
  filter_upwards [h.2] with ω hω
  refine ⟨hω.1 i, ?_⟩
  rw [← hω.2]
  exact Finset.single_le_sum (fun j _ => hω.1 j) (Finset.mem_univ i)

lemma psiZ_int (P : Measure Ω) [IsProbabilityMeasure P] {X Z ψ : Ω → ℝ}
    (hX : ∀ ω, X ω = 1 ∨ X ω = 2) (hψ : Integrable ψ P) (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω) : Integrable (fun ω => ψ ω * Z ω) P :=
  hψ.mul_bdd hZm.aestronglyMeasurable (c := 2) (by
    filter_upwards [hZ] with ω hω
    have hx : X ω ≤ 2 := by rcases hX ω with h | h <;> linarith
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2])

lemma sq_int (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : ∀ ω, X ω = 1 ∨ X ω = 2) (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω) : Integrable (fun ω => Z ω ^ 2) P :=
  Integrable.of_bound (hZm.pow_const 2).aestronglyMeasurable 4 (by
    filter_upwards [hZ] with ω hω
    have hx : X ω ≤ 2 := by rcases hX ω with h | h <;> linarith
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hω.1, hω.2])

lemma g_int (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : ∀ ω, X ω = 1 ∨ X ω = 2) (hZm : Measurable Z)
    (hZ : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω) (α β : ℝ) :
    Integrable (fun ω => α * Z ω ^ 2 + β * Z ω) P :=
  ((sq_int P hX hZm hZ).const_mul α).add ((choice_int P hX ⟨hZm, hZ⟩).const_mul β)

/-- strict gain of an expected utility `E g(·)` (`g` below the chord `k y` on `[0,x]`, on it at `x`)
when the holding on the atom `A` is replaced by `x` on a set `B ⊆ A` of larger mean. -/
lemma gain_helper (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hYi : Integrable Y P) (hYb : ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ Y ω ≤ X ω)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A)
    (x : ℝ) (hXA : ∀ ω ∈ A, X ω = x)
    (g : ℝ → ℝ) (hg0 : g 0 = 0) (k : ℝ) (hk : 0 < k)
    (hgk : ∀ y, 0 ≤ y → y ≤ x → g y ≤ k * y) (hgx : g x = k * x)
    (hgi : Integrable (fun ω => g (Y ω)) P)
    (hgain : ∫ ω in A, Y ω ∂P < x * P.real B)
    {Z : Ω → ℝ} (hZ : ∀ ω, Z ω = Aᶜ.indicator Y ω + B.indicator X ω) :
    ∫ ω, g (Y ω) ∂P < ∫ ω, g (Z ω) ∂P := by
  have hpt : ∀ ω, g (Z ω)
      = Aᶜ.indicator (fun ω => g (Y ω)) ω + B.indicator (fun _ => g x) ω := by
    intro ω
    rw [hZ ω]
    by_cases hωA : ω ∈ A
    · have hnc : ω ∉ Aᶜ := fun h => h hωA
      by_cases hb : ω ∈ B
      · simp only [Set.indicator_of_notMem hnc, Set.indicator_of_mem hb, hXA ω hωA, zero_add]
      · simp only [Set.indicator_of_notMem hnc, Set.indicator_of_notMem hb, add_zero, hg0]
    · have hc : ω ∈ Aᶜ := hωA
      have hb : ω ∉ B := fun h => hωA (hBA h)
      simp only [Set.indicator_of_mem hc, Set.indicator_of_notMem hb, add_zero]
  have hint1 : Integrable (Aᶜ.indicator (fun ω => g (Y ω))) P := hgi.indicator hA.compl
  have hint2 : Integrable (B.indicator (fun _ : Ω => g x)) P := (integrable_const _).indicator hB
  have eZ : ∫ ω, g (Z ω) ∂P = ∫ ω in Aᶜ, g (Y ω) ∂P + P.real B * g x := by
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add hint1 hint2,
      integral_indicator hA.compl, integral_indicator_const _ hB, smul_eq_mul]
  have eY : ∫ ω in A, g (Y ω) ∂P + ∫ ω in Aᶜ, g (Y ω) ∂P = ∫ ω, g (Y ω) ∂P :=
    integral_add_compl hA hgi
  have hch : ∫ ω in A, g (Y ω) ∂P ≤ k * ∫ ω in A, Y ω ∂P := by
    rw [← integral_const_mul]
    apply setIntegral_mono_ae_restrict hgi.integrableOn (hYi.const_mul k).integrableOn
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hYb] with ω hωA hω
    have hx := hXA ω hωA
    rw [hx] at hω
    exact hgk (Y ω) hω.1 hω.2
  rw [eZ, ← eY, hgx]
  nlinarith [mul_lt_mul_of_pos_left hgain hk]

/-- the improvement step of (b): a holding that costs more on an atom `A` than a set `B ⊆ A` of
larger mean is not optimal. -/
lemma improve (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X)
    (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) {n : ℕ} {Y : Fin n → Ω → ℝ} {ψ : Ω → ℝ}
    (h : IsCompEq P X n Y ψ) (i : Fin n) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hBA : B ⊆ A) (x : ℝ) (hx : 0 < x) (hXA : ∀ ω ∈ A, X ω = x)
    (hcost : (∫ ω in B, ψ ω ∂P) * x ≤ ∫ ω in A, ψ ω * Y i ω ∂P)
    (hgain : ∫ ω in A, Y i ω ∂P < x * P.real B) : False := by
  obtain ⟨hdens, halloc, hopt⟩ := h
  have hψi := psi_int hdens
  have hYb := alloc_le halloc i
  have hYm := halloc.1 i
  have hYi : Integrable (Y i) P := choice_int P hXv ⟨hYm, hYb⟩
  have hψY := psiZ_int P hXv hψi hYm hYb
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, ∀ ω, Z ω = Aᶜ.indicator (Y i) ω + B.indicator X ω :=
    ⟨_, fun ω => rfl⟩
  have hZeq : Z = fun ω => Aᶜ.indicator (Y i) ω + B.indicator X ω := funext hZ
  have hZm : Measurable Z := by
    rw [hZeq]; exact (hYm.indicator hA.compl).add (hXm.indicator hB)
  have hZb : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω := by
    filter_upwards [hYb] with ω hω
    rw [hZ ω]
    by_cases hωA : ω ∈ A
    · have hnc : ω ∉ Aᶜ := fun h => h hωA
      rw [Set.indicator_of_notMem hnc, zero_add]
      by_cases hb : ω ∈ B
      · rw [Set.indicator_of_mem hb]; exact ⟨hX0_of X hXv ω, le_refl _⟩
      · rw [Set.indicator_of_notMem hb]; exact ⟨le_refl 0, hX0_of X hXv ω⟩
    · have hc : ω ∈ Aᶜ := hωA
      have hb : ω ∉ B := fun h => hωA (hBA h)
      rw [Set.indicator_of_mem hc, Set.indicator_of_notMem hb, add_zero]
      exact hω
  have hptc : ∀ ω, ψ ω * Z ω
      = Aᶜ.indicator (fun ω => ψ ω * Y i ω) ω + B.indicator (fun ω => ψ ω * x) ω := by
    intro ω
    rw [hZ ω]
    by_cases hωA : ω ∈ A
    · have hnc : ω ∉ Aᶜ := fun h => h hωA
      by_cases hb : ω ∈ B
      · simp only [Set.indicator_of_notMem hnc, Set.indicator_of_mem hb, hXA ω hωA, zero_add]
      · simp only [Set.indicator_of_notMem hnc, Set.indicator_of_notMem hb, add_zero, mul_zero]
    · have hc : ω ∈ Aᶜ := hωA
      have hb : ω ∉ B := fun h => hωA (hBA h)
      simp only [Set.indicator_of_mem hc, Set.indicator_of_notMem hb, add_zero]
  have hcZ : ∫ ω, ψ ω * Z ω ∂P = ∫ ω in Aᶜ, ψ ω * Y i ω ∂P + (∫ ω in B, ψ ω ∂P) * x := by
    rw [integral_congr_ae (ae_of_all _ hptc), integral_add (hψY.indicator hA.compl)
      ((hψi.mul_const x).indicator hB), integral_indicator hA.compl, integral_indicator hB,
      integral_mul_const]
  have hcY : ∫ ω in A, ψ ω * Y i ω ∂P + ∫ ω in Aᶜ, ψ ω * Y i ω ∂P = ∫ ω, ψ ω * Y i ω ∂P :=
    integral_add_compl hA hψY
  have hbud := (hopt i).1
  have hle : Ut P Z ≤ Ut P (Y i) := (hopt i).2 Z ⟨hZm, hZb⟩ (by rw [hcZ]; linarith)
  have h1 : ∫ ω, Y i ω ^ 2 ∂P < ∫ ω, Z ω ^ 2 ∂P :=
    gain_helper P hYi hYb hA hB hBA x hXA (fun y => y ^ 2) (by norm_num) x hx
      (fun y hy0 hyx => show y ^ 2 ≤ x * y by nlinarith) (show x ^ 2 = x * x by ring)
      (sq_int P hXv hYm hYb) hgain hZ
  have h2 : ∫ ω, (1/4 * Y i ω ^ 2 + 5/4 * Y i ω) ∂P < ∫ ω, (1/4 * Z ω ^ 2 + 5/4 * Z ω) ∂P :=
    gain_helper P hYi hYb hA hB hBA x hXA (fun y => 1/4 * y ^ 2 + 5/4 * y) (by norm_num)
      (x/4 + 5/4) (by linarith)
      (fun y hy0 hyx => show 1/4 * y ^ 2 + 5/4 * y ≤ (x/4 + 5/4) * y by nlinarith)
      (show 1/4 * x ^ 2 + 5/4 * x = (x/4 + 5/4) * x by ring)
      (g_int P hXv hYm hYb (1/4) (5/4)) hgain hZ
  exact absurd hle (not_le.mpr (max_lt_max2 h1 h2))

/-- (b)-(c), cost part: in a competitive equilibrium, on each atom every agent pays at most
`π_k p_{ik}`, i.e. `c_{ik} P_k ≤ m_{ik} s_k` with `c = ∫_A ψ X_i`, `m = ∫_A X_i`, `s = ∫_A ψ`. -/
lemma atom_cost (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} {Y : Fin n → Ω → ℝ} {ψ : Ω → ℝ} (h : IsCompEq P X n Y ψ) (i : Fin n)
    (x : ℝ) (hx : 0 < x) (hPA : 0 < P.real {ω | X ω = x}) :
    (∫ ω in {ω | X ω = x}, ψ ω * Y i ω ∂P) * P.real {ω | X ω = x}
      ≤ (∫ ω in {ω | X ω = x}, Y i ω ∂P) * ∫ ω in {ω | X ω = x}, ψ ω ∂P := by
  have hA : MeasurableSet {ω | X ω = x} := hS.Xmeas (measurableSet_singleton x)
  have hψi := psi_int h.1
  have hψ0 := h.1.2.1
  have hYb := alloc_le h.2.1 i
  have hYm := h.2.1.1 i
  have hψY := psiZ_int P hS.Xval hψi hYm hYb
  have hcle : ∫ ω in {ω | X ω = x}, ψ ω * Y i ω ∂P ≤ x * ∫ ω in {ω | X ω = x}, ψ ω ∂P := by
    rw [← integral_const_mul]
    apply setIntegral_mono_ae_restrict hψY.integrableOn (hψi.const_mul x).integrableOn
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hYb, ae_restrict_of_ae hψ0]
      with ω hωA hω hψω
    have hxω : X ω = x := hωA
    rw [hxω] at hω
    show ψ ω * Y i ω ≤ x * ψ ω
    nlinarith [mul_le_mul_of_nonneg_left hω.2 hψω]
  have hm0 : 0 ≤ ∫ ω in {ω | X ω = x}, Y i ω ∂P :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hYb.mono fun ω h => h.1))
  have hs0 : 0 ≤ ∫ ω in {ω | X ω = x}, ψ ω ∂P := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  by_contra hcon
  push Not at hcon
  set c := ∫ ω in {ω | X ω = x}, ψ ω * Y i ω ∂P with hc
  set m := ∫ ω in {ω | X ω = x}, Y i ω ∂P with hm
  set s := ∫ ω in {ω | X ω = x}, ψ ω ∂P with hs
  set PA := P.real {ω | X ω = x} with hPAdef
  have hms : 0 ≤ m * s := mul_nonneg hm0 hs0
  have hcpos : 0 < c := by nlinarith
  have hspos : 0 < s := by nlinarith
  have hlt : m / (x * PA) < min 1 (c / (x * s)) := by
    rw [lt_min_iff, div_lt_one (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hcle hPA.le]
    · nlinarith [mul_lt_mul_of_pos_left hcon hx]
  obtain ⟨M, a, ha, hlo, hhi⟩ :=
    exists_frac _ _ (le_min zero_le_one (by positivity)) (min_le_left _ _) hlt
  obtain ⟨B, hBm, hBA, hBmass, hBcost⟩ := cheap_set P hS hψi hψ0 x M a ha
  set r := (a:ℝ) / ((M:ℝ)+1) with hr
  have hr1 : r ≤ c / (x * s) := hhi.trans (min_le_right _ _)
  have hrc : r * (x * s) ≤ c := by rwa [le_div_iff₀ (by positivity)] at hr1
  have hrm : m < r * (x * PA) := by rwa [div_lt_iff₀ (by positivity)] at hlo
  refine improve P hS.Xmeas hS.Xval h i hA hBm hBA x hx (fun ω hω => hω) ?_ ?_
  · have : (∫ ω in B, ψ ω ∂P) * x ≤ (r * s) * x := mul_le_mul_of_nonneg_right hBcost hx.le
    nlinarith
  · rw [hBmass]; nlinarith

/-- generic averaging: termwise `≤` and equal sums give termwise equality. -/
lemma all_eq {n : ℕ} (a b : Fin n → ℝ) (hle : ∀ i, a i ≤ b i) (hs : ∑ i, a i = ∑ i, b i)
    (i : Fin n) : a i = b i := by
  have h0 : ∑ j, (b j - a j) = 0 := by rw [Finset.sum_sub_distrib]; linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hle j))).mp h0 i
    (Finset.mem_univ i)
  linarith

lemma sum_atom (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {n : ℕ}
    {Y : Fin n → Ω → ℝ} (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (h : IsAllocM P X Y) (φ : Ω → ℝ)
    (hφ : Integrable φ P) {A : Set Ω} (hA : MeasurableSet A) (x : ℝ)
    (hXA : ∀ ω ∈ A, X ω = x) :
    ∑ i, ∫ ω in A, φ ω * Y i ω ∂P = x * ∫ ω in A, φ ω ∂P := by
  rw [← integral_finsetSum _ (fun i _ =>
    (psiZ_int P hXv hφ (h.1 i) (alloc_le h i)).integrableOn), ← integral_const_mul]
  apply setIntegral_congr_ae hA
  filter_upwards [h.2] with ω hω hωA
  rw [← Finset.mul_sum, hω.2, hXA ω hωA, mul_comm]

lemma sum_mass (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} {n : ℕ}
    {Y : Fin n → Ω → ℝ} (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (h : IsAllocM P X Y)
    {A : Set Ω} (hA : MeasurableSet A) (x : ℝ) (hXA : ∀ ω ∈ A, X ω = x) :
    ∑ i, ∫ ω in A, Y i ω ∂P = x * P.real A := by
  rw [← integral_finsetSum _ (fun i _ => (choice_int P hXv ⟨h.1 i, alloc_le h i⟩).integrableOn),
    show x * P.real A = ∫ ω in A, x ∂P by rw [setIntegral_const, smul_eq_mul, mul_comm]]
  apply setIntegral_congr_ae hA
  filter_upwards [h.2] with ω hω hωA
  rw [hω.2, hXA ω hωA]

lemma atom_int (P : Measure Ω) {X φ : Ω → ℝ} {A : Set Ω} (hA : MeasurableSet A) (x : ℝ)
    (hXA : ∀ ω ∈ A, X ω = x) : ∫ ω in A, φ ω * X ω ∂P = (∫ ω in A, φ ω ∂P) * x := by
  rw [← integral_mul_const]
  exact setIntegral_congr_fun hA (fun ω hω => by simp only [hXA ω hω])

/-- optimality part of (c): every profile affordable in `E` is dominated by the market holding. -/
lemma reduced_opt (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} {Y : Fin n → Ω → ℝ} {ψ : Ω → ℝ} (h : IsCompEq P X n Y ψ) (i : Fin n)
    (q : ℝ × ℝ) (hq : InBox q)
    (hbud : (∫ ω in {ω | X ω = 1}, ψ ω ∂P) * q.1 + (∫ ω in {ω | X ω = 2}, ψ ω ∂P) * 2 * q.2
      ≤ ∫ ω, ψ ω * (X ω / (n:ℝ)) ∂P) :
    V q ≤ Ut P (Y i) := by
  obtain ⟨hq1, hq1', hq2, hq2'⟩ := hq
  have hψi := psi_int h.1
  have hψ0 := h.1.2.1
  have hXv := hS.Xval
  have hs1 : 0 ≤ ∫ ω in {ω | X ω = 1}, ψ ω ∂P := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hs2 : 0 ≤ ∫ ω in {ω | X ω = 2}, ψ ω ∂P := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  by_contra hlt
  push Not at hlt
  obtain ⟨M1, a1, ha1, hlo1, hhi1⟩ :=
    exists_frac (q.1 - (V q - Ut P (Y i))/3) q.1 hq1 hq1' (by linarith)
  obtain ⟨M2, a2, ha2, hlo2, hhi2⟩ :=
    exists_frac (q.2 - (V q - Ut P (Y i))/3) q.2 hq2 hq2' (by linarith)
  obtain ⟨B1, hB1m, hB1A, hB1mass, hB1cost⟩ := cheap_set P hS hψi hψ0 1 M1 a1 ha1
  obtain ⟨B2, hB2m, hB2A, hB2mass, hB2cost⟩ := cheap_set P hS hψi hψ0 2 M2 a2 ha2
  set r1 := (a1:ℝ) / ((M1:ℝ)+1) with hr1
  set r2 := (a2:ℝ) / ((M2:ℝ)+1) with hr2
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, ∀ ω, Z ω = B1.indicator X ω + B2.indicator X ω :=
    ⟨_, fun ω => rfl⟩
  have hZeq : Z = fun ω => B1.indicator X ω + B2.indicator X ω := funext hZ
  have hdisj : ∀ ω, ω ∈ B1 → ω ∉ B2 := fun ω h1 h2 => by
    have e1 : X ω = 1 := hB1A h1
    have e2 : X ω = 2 := hB2A h2
    rw [e1] at e2; norm_num at e2
  have hZm : Measurable Z := by
    rw [hZeq]; exact (hS.Xmeas.indicator hB1m).add (hS.Xmeas.indicator hB2m)
  have hZb : ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω := ae_of_all _ (fun ω => by
    rw [hZ ω]
    have hX0 := hX0_of X hXv ω
    by_cases h1 : ω ∈ B1
    · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (hdisj ω h1), add_zero]
      exact ⟨hX0, le_refl _⟩
    · rw [Set.indicator_of_notMem h1, zero_add]
      by_cases h2 : ω ∈ B2
      · rw [Set.indicator_of_mem h2]; exact ⟨hX0, le_refl _⟩
      · rw [Set.indicator_of_notMem h2]; exact ⟨le_refl _, hX0⟩)
  have hpw : ∀ (g : ℝ → ℝ) (c1 c2 : ℝ), g 0 = 0 → g 1 = c1 → g 2 = c2 → ∀ ω,
      g (Z ω) = B1.indicator (fun _ => c1) ω + B2.indicator (fun _ => c2) ω := by
    intro g c1 c2 hg0 hg1 hg2 ω
    rw [hZ ω]
    by_cases h1 : ω ∈ B1
    · have e1 : X ω = 1 := hB1A h1
      simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem (hdisj ω h1), add_zero, e1, hg1]
    · by_cases h2 : ω ∈ B2
      · have e2 : X ω = 2 := hB2A h2
        simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add, e2, hg2]
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, hg0]
  have e1 : ∫ ω, Z ω ^ 2 ∂P = 1 * P.real B1 + 4 * P.real B2 :=
    int_atoms P hB1m hB2m _ 1 4
      (hpw (fun y => y ^ 2) 1 4 (by norm_num) (by norm_num) (by norm_num))
  have e2 : ∫ ω, (1/4 * Z ω ^ 2 + 5/4 * Z ω) ∂P = 3/2 * P.real B1 + 7/2 * P.real B2 :=
    int_atoms P hB1m hB2m _ (3/2) (7/2)
      (hpw (fun y => 1/4 * y ^ 2 + 5/4 * y) (3/2) (7/2) (by norm_num) (by norm_num) (by norm_num))
  have hpc : ∀ ω, ψ ω * Z ω
      = B1.indicator (fun ω => ψ ω * 1) ω + B2.indicator (fun ω => ψ ω * 2) ω := by
    intro ω
    rw [hZ ω]
    by_cases h1 : ω ∈ B1
    · have e1 : X ω = 1 := hB1A h1
      simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem (hdisj ω h1), add_zero, e1]
    · by_cases h2 : ω ∈ B2
      · have e2 : X ω = 2 := hB2A h2
        simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add, e2]
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, mul_zero]
  have hcZ : ∫ ω, ψ ω * Z ω ∂P = (∫ ω in B1, ψ ω ∂P) * 1 + (∫ ω in B2, ψ ω ∂P) * 2 := by
    rw [integral_congr_ae (ae_of_all _ hpc), integral_add ((hψi.mul_const 1).indicator hB1m)
      ((hψi.mul_const 2).indicator hB2m), integral_indicator hB1m, integral_indicator hB2m,
      integral_mul_const, integral_mul_const]
  have hle := (h.2.2 i).2 Z ⟨hZm, hZb⟩ (by
    rw [hcZ]
    have h1' : r1 * (∫ ω in {ω | X ω = 1}, ψ ω ∂P) ≤ q.1 * (∫ ω in {ω | X ω = 1}, ψ ω ∂P) :=
      mul_le_mul_of_nonneg_right hhi1 hs1
    have h2' : r2 * (∫ ω in {ω | X ω = 2}, ψ ω ∂P) ≤ q.2 * (∫ ω in {ω | X ω = 2}, ψ ω ∂P) :=
      mul_le_mul_of_nonneg_right hhi2 hs2
    linarith)
  have hUZ : Ut P Z = V (r1, r2) := by
    show max (∫ ω, Z ω ^ 2 ∂P) (∫ ω, (1/4 * Z ω ^ 2 + 5/4 * Z ω) ∂P)
      = max (2/3 * r1 + 4/3 * r2) (r1 + 7/6 * r2)
    rw [e1, e2, hB1mass, hB2mass, hS.Xlaw1, hS.Xlaw2]
    congr 1 <;> ring
  have hVr : V q < V (r1, r2) + (V q - Ut P (Y i)) := by
    have hd : 0 < V q - Ut P (Y i) := by linarith
    show max (2/3 * q.1 + 4/3 * q.2) (q.1 + 7/6 * q.2)
      < max (2/3 * r1 + 4/3 * r2) (r1 + 7/6 * r2) + (V q - Ut P (Y i))
    apply max_lt
    · have := le_max_left (2/3 * r1 + 4/3 * r2) (r1 + 7/6 * r2); linarith
    · have := le_max_right (2/3 * r1 + 4/3 * r2) (r1 + 7/6 * r2); linarith
  rw [hUZ] at hle
  linarith

/-- **Reduction lemma** (eqP:seek:R for the claim's economy): every competitive equilibrium of the
market gives an equilibrium of the reduced economy `E`, with prices
`π = (E[ψ 1_{X=1}], 2 E[ψ 1_{X=2}])` and `p_i` the profile of `X_i`. -/
theorem reduce (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} {Y : Fin n → Ω → ℝ} {ψ : Ω → ℝ} (h : IsCompEq P X n Y ψ) :
    ∃ π1 π2 : ℝ, ∃ p : Fin n → ℝ × ℝ, IsEqE n π1 π2 p := by
  have hXv := hS.Xval
  have hA1 : MeasurableSet {ω | X ω = 1} := hS.Xmeas (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hS.Xmeas (measurableSet_singleton 2)
  have hcompl : {ω | X ω = 1}ᶜ = {ω | X ω = 2} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rcases hXv ω with h' | h' <;> rw [h'] <;> norm_num
  have hψi := psi_int h.1
  have hψ0 := h.1.2.1
  have hP1 := hS.Xlaw1
  have hP2 := hS.Xlaw2
  have hs1 : 0 ≤ ∫ ω in {ω | X ω = 1}, ψ ω ∂P := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hs2 : 0 ≤ ∫ ω in {ω | X ω = 2}, ψ ω ∂P := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hsum1 : ∫ ω in {ω | X ω = 1}, ψ ω ∂P + ∫ ω in {ω | X ω = 2}, ψ ω ∂P = 1 := by
    have := integral_add_compl hA1 hψi
    rw [hcompl, h.1.2.2] at this
    exact this
  have key1 := fun i => atom_cost P hS h i 1 one_pos (by rw [hP1]; norm_num)
  have key2 := fun i => atom_cost P hS h i 2 two_pos (by rw [hP2]; norm_num)
  have hc1 : ∀ i, (∫ ω in {ω | X ω = 1}, ψ ω * Y i ω ∂P) * (2/3)
      = (∫ ω in {ω | X ω = 1}, Y i ω ∂P) * ∫ ω in {ω | X ω = 1}, ψ ω ∂P := by
    intro i
    have e := all_eq (fun i => (∫ ω in {ω | X ω = 1}, ψ ω * Y i ω ∂P) * P.real {ω | X ω = 1})
      (fun i => (∫ ω in {ω | X ω = 1}, Y i ω ∂P) * ∫ ω in {ω | X ω = 1}, ψ ω ∂P) key1 (by
        simp only [← Finset.sum_mul]
        rw [sum_atom P hXv h.2.1 ψ hψi hA1 1 (fun ω hω => hω),
          sum_mass P hXv h.2.1 hA1 1 (fun ω hω => hω)]
        ring) i
    simp only [hP1] at e
    exact e
  have hc2 : ∀ i, (∫ ω in {ω | X ω = 2}, ψ ω * Y i ω ∂P) * (1/3)
      = (∫ ω in {ω | X ω = 2}, Y i ω ∂P) * ∫ ω in {ω | X ω = 2}, ψ ω ∂P := by
    intro i
    have e := all_eq (fun i => (∫ ω in {ω | X ω = 2}, ψ ω * Y i ω ∂P) * P.real {ω | X ω = 2})
      (fun i => (∫ ω in {ω | X ω = 2}, Y i ω ∂P) * ∫ ω in {ω | X ω = 2}, ψ ω ∂P) key2 (by
        simp only [← Finset.sum_mul]
        rw [sum_atom P hXv h.2.1 ψ hψi hA2 2 (fun ω hω => hω),
          sum_mass P hXv h.2.1 hA2 2 (fun ω hω => hω)]
        ring) i
    simp only [hP2] at e
    exact e
  have hcostY : ∀ i, ∫ ω, ψ ω * Y i ω ∂P = ∫ ω in {ω | X ω = 1}, ψ ω * Y i ω ∂P
      + ∫ ω in {ω | X ω = 2}, ψ ω * Y i ω ∂P := by
    intro i
    have := integral_add_compl hA1 (psiZ_int P hXv hψi (h.2.1.1 i) (alloc_le h.2.1 i))
    rw [hcompl] at this
    exact this.symm
  have hwealth : ∫ ω, ψ ω * (X ω / (n:ℝ)) ∂P
      = (∫ ω in {ω | X ω = 1}, ψ ω ∂P + 2 * ∫ ω in {ω | X ω = 2}, ψ ω ∂P) / n := by
    have hψX : Integrable (fun ω => ψ ω * X ω) P :=
      psiZ_int P hXv hψi hS.Xmeas (ae_of_all _ (fun ω => ⟨hX0_of X hXv ω, le_refl _⟩))
    rw [integral_congr_ae (ae_of_all _ (fun ω => (mul_div_assoc (ψ ω) (X ω) (n:ℝ)).symm)),
      integral_div]
    congr 1
    rw [← integral_add_compl hA1 hψX, hcompl, atom_int P hA1 1 (fun ω hω => hω),
      atom_int P hA2 2 (fun ω hω => hω)]
    ring
  refine ⟨∫ ω in {ω | X ω = 1}, ψ ω ∂P, 2 * ∫ ω in {ω | X ω = 2}, ψ ω ∂P,
    fun i => (3/2 * ∫ ω, {ω | X ω = 1}.indicator (Y i) ω ∂P,
      3/2 * ∫ ω, {ω | X ω = 2}.indicator (Y i) ω ∂P),
    hs1, by linarith, by linarith, fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (chord_bounds P hS.Xmeas hXv hP1 hP2 ⟨h.2.1.1 i, alloc_le h.2.1 i⟩).2
  · show (∫ ω in {ω | X ω = 1}, ψ ω ∂P) * (3/2 * ∫ ω, {ω | X ω = 1}.indicator (Y i) ω ∂P)
        + (2 * ∫ ω in {ω | X ω = 2}, ψ ω ∂P) * (3/2 * ∫ ω, {ω | X ω = 2}.indicator (Y i) ω ∂P)
        ≤ (∫ ω in {ω | X ω = 1}, ψ ω ∂P + 2 * ∫ ω in {ω | X ω = 2}, ψ ω ∂P) / n
    rw [integral_indicator hA1, integral_indicator hA2, ← hwealth]
    have hb := (h.2.2 i).1
    rw [hcostY i] at hb
    have := hc1 i
    have := hc2 i
    linarith
  · intro q hq hbq
    have hcb := chord_bounds P hS.Xmeas hXv hP1 hP2 ⟨h.2.1.1 i, alloc_le h.2.1 i⟩
    refine le_trans (reduced_opt P hS h i q hq ?_) hcb.1
    rw [hwealth]
    linarith
  · show ∑ i, 3/2 * ∫ ω, {ω | X ω = 1}.indicator (Y i) ω ∂P = 1
    simp only [integral_indicator hA1]
    rw [← Finset.mul_sum, sum_mass P hXv h.2.1 hA1 1 (fun ω hω => hω), hP1]
    norm_num
  · show ∑ i, 3/2 * ∫ ω, {ω | X ω = 2}.indicator (Y i) ω ∂P = 1
    simp only [integral_indicator hA2]
    rw [← Finset.mul_sum, sum_mass P hXv h.2.1 hA2 2 (fun ω hω => hω), hP2]
    norm_num

end Reduce

section MarketLevel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Market-level nonexistence** (Theorem eq:seek:cex, symmetric family): for `n ≥ 3` with
`7 ∤ n` the market has no competitive equilibrium. -/
theorem market_no_eq (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (hn : 3 ≤ n) (h7 : ¬ 7 ∣ n) :
    ¬ ∃ (Y : Fin n → Ω → ℝ) (ψ : Ω → ℝ), IsCompEq P X n Y ψ := by
  rintro ⟨Y, ψ, h⟩
  obtain ⟨π1, π2, p, hE⟩ := reduce P hS h
  exact h7 (EqSeekCex.no_eq hn hE)

theorem market_none_three (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ}
    (hS : Setup P X U) : ¬ ∃ (Y : Fin 3 → Ω → ℝ) (ψ : Ω → ℝ), IsCompEq P X 3 Y ψ :=
  market_no_eq P hS (le_refl 3) (by norm_num)

/-- for `n ≥ 2`: the market has a competitive equilibrium iff `n = 2` or `7 ∣ n`. -/
theorem market_characterisation (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ}
    (hS : Setup P X U) (n : ℕ) (hn : 2 ≤ n) :
    (∃ (Y : Fin n → Ω → ℝ) (ψ : Ω → ℝ), IsCompEq P X n Y ψ) ↔ (n = 2 ∨ 7 ∣ n) := by
  constructor
  · rintro ⟨Y, ψ, h⟩
    obtain ⟨π1, π2, p, hE⟩ := reduce P hS h
    exact (EqSeekCex.characterisation n hn).mp ⟨π1, π2, p, hE⟩
  · intro hc
    obtain ⟨π1, π2, p, hE⟩ := (EqSeekCex.characterisation n hn).mpr hc
    exact lift P hS hn hE

end MarketLevel

end EqSeekMkt

#print axioms EqSeekCex.no_eq
#print axioms EqSeekCex.characterisation
#print axioms EqSeekMkt.lift
#print axioms EqSeekMkt.cheap_set
#print axioms EqSeekMkt.atom_cost
#print axioms EqSeekMkt.reduced_opt
#print axioms EqSeekMkt.reduce
#print axioms EqSeekMkt.market_no_eq
#print axioms EqSeekMkt.market_none_three
#print axioms EqSeekMkt.market_characterisation
