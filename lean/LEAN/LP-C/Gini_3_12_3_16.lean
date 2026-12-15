/-
CREDIT result: Part C, Proposition 3.12 (pC:prop:T3b) and Proposition 3.16 (pC:prop:min)
  [Gini family w_c(t) = t + c t(1-t), finite outcome set X, heterogeneous rankings];
  by-products: the reductions behind Proposition 3.13 (pC:ex:D, instance D) and
  Proposition 3.14(i) (pC:ex:RS(i), example R).
Statement in words:
  3.12 V_0 = Σ a_i V_i + b on all lotteries iff u_0 = Σ a_i u_i + b and
       Σ a_i c_i |u_i(x) - u_i(y)| = c_0 |u_0(x) - u_0(y)| for all x, y in X.
  3.16 For finite X, affinely independent u_1..u_n, not all rankings equal, all c_i <> 0:
       (i) SP with some RDU or EU society is possible already at (n,|X|) = (2,3), the minimum
       conceivable; (ii) for an EU society the identity with all a_i <> 0 is impossible for n <= 3
       (any |X|, ties allowed) and needs |X| >= 5 for n = 4; the minimum (4,5) is attained by
       Proposition 3.13.
Lean statement: LPC.Gini.utilitarian_identity (3.12);
  LPC.Gini.minimality_i (3.16(i), RDU-society part), LPC.Gini.EU_identity_impossible and
  LPC.Gini.four_needs_five (3.16(ii)), LPC.Gini.instanceD (attainment at (4,5), = Prop 3.13
  reduction), LPC.Gini.exampleR (Prop 3.14(i)); helper LPC.Gini.line_metric (note Lemma linemetric).
Definitions and fidelity:
  * X = Fin N; a lottery is p : Fin N -> R with p >= 0, Σ p = 1 (`IsLottery`).
  * The RDU value of (u, w_c) is NOT defined from the rank-dependent formula here: the standard
    Gini formula (partC.tex l.139-140, listed under "Not credited to us", l.344; note
    Prop gini l.717-727) V(p) = Σ_x p(x)u(x) + (c/2) Σ_{x,y} p(x)p(y)|u(x)-u(y)| is taken as an
    explicit hypothesis `GiniRep V u c` on each agent's value functional V (BRIEF rule 5).
    |c| < 1 is not needed and not assumed.
  * "affinely independent utilities" = `AffIndepU`: Σ a_i u_i + b·1 = 0 on X forces a = 0, b = 0,
    i.e. [u_1;...;u_n;1] has full row rank n+1 -- the meaning used by the note (instance D,
    note l.765, and the proof of (iii), l.844-849).
  * "not all rankings equal" = `NotAllRankingsEqual`: some i, j, x, y with u_i(x) <= u_i(y) but
    not u_j(x) <= u_j(y).
  * SP = CREDIT definition (PI, and weak dominance for all i with one strict gives strict).
  * EU society = c_0 = 0.
Proof route: 3.12 follows note l.736-744 (quadratic form in p), implemented with Dirac and
  two-point lotteries (`diff_formula`); 3.16(ii) follows note l.840-857: by 3.12 the identity gives
  Σ (a_i c_i)|Δu_i| = 0; for n <= 3 either all coefficients have one sign (then u_1 is constant) or
  one index is alone in its sign class, and the line-metric lemma (note l.861-874, proved here with
  a different, minimum-point argument) gives an affine dependence; |X| >= n+1 from linear
  independence of [u;1] (`card_ge_of_affIndep`); n >= 2 from the rankings hypothesis.
  3.16(i): example R (note l.782-787) via 3.12, giving V_0 = V_1 + V_2 and hence SP.
Not covered:
  * The Gini formula itself is a hypothesis (standard, not credited to us), not derived from the
    rank-dependent definition of V_{u,w}.
  * 3.16(i), EU-society part (example S = Prop 3.14(ii), SP via Cramer's rule) is NOT formalised;
    only the RDU-society witness (example R) is.
-/
import Mathlib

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

#print axioms LPC.Gini.utilitarian_identity
#print axioms LPC.Gini.EU_identity_impossible
#print axioms LPC.Gini.four_needs_five
#print axioms LPC.Gini.instanceD
#print axioms LPC.Gini.minimality_i
#print axioms LPC.Gini.exampleR
#print axioms LPC.Gini.line_metric
