/-
eq:seek:cex (Theorem "no equilibrium").

Claim: Let X = 1 or 2 with probabilities 2/3, 1/3, and let n identical agents have
U(Y) = max(E[Y²], E[Y²/4 + 5Y/4]) and endowments X/n. U satisfies all hypotheses above, and there is no
competitive equilibrium for n = 3; with n such agents there is none exactly when n ≥ 3 and 7 ∤ n
(checked exactly for n ≤ 60). There is also a two-agent example with three outcomes and no equilibrium.

Proof route of the document: by the reduction lemma (eqP:seek:R, every equilibrium reduces to the
reduced economy E with positive prices) and the lifting lemma (eqP:seek:lift), it suffices to study E:
two goods in unit supply, consumption set [0,1]², endowments e = (1/n,1/n),
V(p) = max(L_a(p), L_b(p)), L_a = 2/3 p1 + 4/3 p2, L_b = p1 + 7/6 p2; an equilibrium of E is a price
π ∈ R²_+ \ {0} and p_i ∈ argmax{V(q) : q ∈ [0,1]², π·q ≤ π·e} with Σ_i p_i = (1,1).

Lean:
* `reduced_utility` : for the jackpot J(p) (value x_k with probability P_k p_k, else 0) the two expected
  utilities are L_a(p) and L_b(p) (exact arithmetic from P = (2/3,1/3), x = (1,2));
* `ua_ub_shape` : u_a(y) = y², u_b(y) = y²/4 + 5y/4 vanish at 0 and are strictly increasing and strictly
  convex on [0,∞) (the elementary part of "U satisfies all hypotheses");
* `IsEqE n π p` : equilibrium of the reduced economy E, as defined above (pairs (p1,p2) : ℝ × ℝ);
* `no_eq` : for n ≥ 3, every equilibrium of E forces 7 ∣ n (FULL, all prices and all bundles);
* `eq_two`, `eq_seven` : equilibria of E for n = 2 (price (1,15/11)) and for every n = 7m (price (1,4/3),
  3m agents at (7/(3n),0) and 4m agents at (0,7/(4n))), all prices positive;
* `characterisation` : for every n ≥ 2, E has an equilibrium iff n = 2 or 7 ∣ n; so (via the reduction
  and lifting lemmas) none exactly when n ≥ 3 and 7 ∤ n, in particular none for n = 3 (`none_three`).
NOT formalised: the reduction and lifting lemmas between the market (random payoffs, prices Q ≪ P) and E
(measure-theoretic: cheapest sets, ER), the measure-theoretic hypotheses on U (law invariance, continuity
under bounded a.s. convergence, strict FSD monotonicity, convex-order monotonicity of a max of two EU
functionals), and the two-agent three-outcome example (95-box branch-and-bound certificate).
So the statement is proved for the reduced economy for ALL n (not only n ≤ 60); verdict PARTIAL.
-/
import EqBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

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

#print axioms EqSeekCex.reduced_utility
#print axioms EqSeekCex.ua_ub_shape
#print axioms EqSeekCex.no_eq
#print axioms EqSeekCex.eq_two
#print axioms EqSeekCex.eq_seven
#print axioms EqSeekCex.characterisation
#print axioms EqSeekCex.none_three
