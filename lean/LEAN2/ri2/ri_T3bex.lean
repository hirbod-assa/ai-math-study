/-
ri:T3bex (Remark "an n = 4 failure", APPROACH/claims/ri.tex l.164-166; verification in
APPROACH/proofs/ri.tex l.405-412).

Statement in words. For n = 4 and H = Σ_w γ_w² + (1/10) γ_1 γ_2 γ_3 (strictly convex, not additively
separable), the two tangent problems with γ^b = (1/8,1/4,1/4,3/8) and γ^a = (1/4,1/8,3/8,1/4),
respectively γ^a = (1/4,1/8,1/8,1/2), have the same quadruple (γ^a(1),γ^a(2),γ^b(1),γ^b(2)) but the left
side of property (i) of Theorem ri:T3b for (w,v) = (1,2) equals 63/128 in the first and 317/640 in the
second; so no k_12 exists.

Lean (states are Fin 4 = {0,1,2,3}, so the document's states 1,2,3,4 are 0,1,2,3):
  * `H4 x = Σ_w x_w² + (1/10) x_0 x_1 x_2`.
  * `H4_strictConvex : StrictConvexOn ℝ (Δ 4) H4` (strict convexity on the closed simplex).
  * `H4_not_separable : ¬ Separable H4` (no φ_w with H4 = Σ_w φ_w(γ_w) on the open simplex).
  * `problem_A_facts`, `problem_B_facts`: in each of the two tangent problems (prior = midpoint of the two
    posteriors, actions a = 0, b = 1 with payoffs u_a = ∇Ĥ(γ^a), u_b = ∇Ĥ(γ^b), the tangent problems of the
    supplement's Lemma foc3(2) with η = 0) the canonical policy (weight 1/2 on (γ^a, a) and on (γ^b, b)) is
    optimal, its posteriors are interior, both actions are chosen, the revealed posteriors are γ^a and γ^b,
    and the left side [u(a,1)-u(b,1)] - [u(a,2)-u(b,2)] equals 63/128, respectively 317/640.
  * `T3bex : ¬ BehPairwise H4`, and more precisely `T3bex_no_k12`: no function k_12 of the quadruple
    (γ^a(1), γ^a(2), γ^b(1), γ^b(2)) represents the left side for (w,v) = (1,2) (Lean (0,1)).

Definitions against the document (framework copied verbatim from PROOF/LEAN/LP-B2/T214_one_pair.lean and
T225_pairwise_state.lean, the files of the Lean checks of ri:T1a and ri:T3b):
  * Δ n closed simplex, S n open simplex (relative interior).
  * Policy: finite family of (weight, posterior, action); Feasible = Bayes plausible (weights ≥ 0 summing to 1,
    posteriors in Δ, mean = prior); val = expected payoff minus the UPS cost Σ p H(γ) - H(μ); Optimal =
    feasible and val-maximal among all feasible policies (any number of atoms).
  * Pr μ π a w = P(a|w), Pa π a = P(a), rev μ π a w = μ_w P(a|w)/P(a) (revealed posterior).
  * BehPairwise H: property (i) of Theorem ri:T3b, exactly as in the T3b Lean check: for every pair w ≠ v one
    function k_wv with [u(a,w)-u(b,w)] - [u(a,v)-u(b,v)] = k_wv(γ^a_w, γ^a_v, γ^b_w, γ^b_v) for all chosen a, b
    in all problems (any Fin m action set, interior prior) and all optimal policies with interior posteriors.
  * The payoff vectors are given by the explicit formula
    grad x w = 2 x_w - Σ_v x_v² + (1/10)(∂_w(x_0x_1x_2) - 2 x_0x_1x_2), which is ∇Ĥ(x) at |x| = 1; optimality
    is proved directly from the tangent inequality H4 y ≥ grad(x)·y on Δ (lemma `gap`), not through the
    general first-order machinery.
Differences: none in substance; the remark's two problems are made explicit (prior = midpoint, η = 0).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation

open Finset

noncomputable section
namespace RiT3bex

variable {n : ℕ}

/-- closed simplex -/
def Δ (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ w, 0 ≤ x w) ∧ ∑ w, x w = 1}
/-- open (relative-interior) simplex -/
def S (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ w, 0 < x w) ∧ ∑ w, x w = 1}

structure Policy (n m : ℕ) where
  K : ℕ
  p : Fin K → ℝ
  γ : Fin K → (Fin n → ℝ)
  act : Fin K → Fin m

variable {m : ℕ}

def Feasible (μ : Fin n → ℝ) (π : Policy n m) : Prop :=
  (∀ k, 0 ≤ π.p k) ∧ ∑ k, π.p k = 1 ∧ (∀ k, π.γ k ∈ Δ n) ∧ ∑ k, π.p k • π.γ k = μ

def dot (a b : Fin n → ℝ) : ℝ := ∑ w, a w * b w

def val (H : (Fin n → ℝ) → ℝ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) : ℝ :=
  ∑ k, π.p k * dot (π.γ k) (u (π.act k)) - (∑ k, π.p k * H (π.γ k) - H μ)

def Optimal (H : (Fin n → ℝ) → ℝ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) : Prop :=
  Feasible μ π ∧ ∀ π' : Policy n m, Feasible μ π' → val H μ u π' ≤ val H μ u π

def Pr (μ : Fin n → ℝ) (π : Policy n m) (a : Fin m) (w : Fin n) : ℝ :=
  (∑ k, if π.act k = a then π.p k * π.γ k w else 0) / μ w

def Pa (π : Policy n m) (a : Fin m) : ℝ := ∑ k, if π.act k = a then π.p k else 0

def rev (μ : Fin n → ℝ) (π : Policy n m) (a : Fin m) (w : Fin n) : ℝ := μ w * Pr μ π a w / Pa π a

/-- property (i) of Theorem ri:T3b (verbatim from the T3b Lean check) -/
def BehPairwise (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ w v : Fin n, w ≠ v → ∃ k : ℝ → ℝ → ℝ → ℝ → ℝ, ∀ (m : ℕ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ)
    (π : Policy n m), μ ∈ S n → Optimal H μ u π → (∀ j, 0 < π.p j → π.γ j ∈ S n) →
    ∀ a b, 0 < Pa π a → 0 < Pa π b →
      (u a w - u b w) - (u a v - u b v) = k (rev μ π a w) (rev μ π a v) (rev μ π b w) (rev μ π b v)

/-- additive separability on the open simplex (form (ii) of Theorem ri:T3b) -/
def Separable (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ φ : Fin n → ℝ → ℝ, ∀ x ∈ S n, H x = ∑ w, φ w (x w)

/-! ### The generator -/

def H4 (x : Fin 4 → ℝ) : ℝ := ∑ w, x w ^ 2 + (1/10) * (x 0 * x 1 * x 2)

/-- gradient of the cubic `x_0 x_1 x_2` -/
def dP (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 1 * x 2, x 0 * x 2, x 0 * x 1, 0]

/-- `∇Ĥ(x)` at a point with `|x| = 1` -/
def grad (x : Fin 4 → ℝ) (w : Fin 4) : ℝ :=
  2 * x w - ∑ v, x v ^ 2 + (1/10) * (dP x w - 2 * (x 0 * x 1 * x 2))

lemma H4_eq (x : Fin 4 → ℝ) :
    H4 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + (1/10) * (x 0 * x 1 * x 2) := by
  simp [H4, Fin.sum_univ_four]

lemma dot_grad (x y : Fin 4 → ℝ) : dot y (grad x) =
    y 0 * (2 * x 0 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (1/10) * (x 1 * x 2 - 2 * (x 0 * x 1 * x 2)))
    + y 1 * (2 * x 1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (1/10) * (x 0 * x 2 - 2 * (x 0 * x 1 * x 2)))
    + y 2 * (2 * x 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (1/10) * (x 0 * x 1 - 2 * (x 0 * x 1 * x 2)))
    + y 3 * (2 * x 3 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (1/10) * (0 - 2 * (x 0 * x 1 * x 2))) := by
  simp [dot, grad, dP, Fin.sum_univ_four]

/-- the Taylor identity for the tangent gap, using `Σ y = 1` -/
lemma gap_identity (x y : Fin 4 → ℝ) (hy : y 0 + y 1 + y 2 + y 3 = 1) :
    H4 y - dot y (grad x) =
      (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 + (y 3 - x 3) ^ 2
      + (1/10) * (y 0 * ((y 1 - x 1) * (y 2 - x 2)) + x 1 * ((y 0 - x 0) * (y 2 - x 2))
          + x 2 * ((y 0 - x 0) * (y 1 - x 1))) := by
  rw [H4_eq, dot_grad]
  linear_combination ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (1/5) * (x 0 * x 1 * x 2)) * hy

lemma term_bound (c a b : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : -(a ^ 2 + b ^ 2) / 2 ≤ c * (a * b) := by
  have h1 : 0 ≤ c * (a + b) ^ 2 := mul_nonneg hc0 (sq_nonneg _)
  have h2 : 0 ≤ (1 - c) * (a ^ 2 + b ^ 2) := mul_nonneg (by linarith) (by positivity)
  nlinarith

lemma coord_le_one {x : Fin 4 → ℝ} (hx : x ∈ Δ 4) (w : Fin 4) : x w ≤ 1 := by
  have hs := hx.2
  simp only [Fin.sum_univ_four] at hs
  have := hx.1 0; have := hx.1 1; have := hx.1 2; have := hx.1 3
  fin_cases w <;> simp <;> linarith

/-- the tangent gap is at least `(9/10) |y - x|²` on the simplex -/
lemma gap {x y : Fin 4 → ℝ} (hx : x ∈ Δ 4) (hy : y ∈ Δ 4) :
    (9/10) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 + (y 3 - x 3) ^ 2)
      ≤ H4 y - dot y (grad x) := by
  have hs := hy.2
  simp only [Fin.sum_univ_four] at hs
  rw [gap_identity x y (by linarith)]
  have t1 := term_bound (y 0) (y 1 - x 1) (y 2 - x 2) (hy.1 0) (coord_le_one hy 0)
  have t2 := term_bound (x 1) (y 0 - x 0) (y 2 - x 2) (hx.1 1) (coord_le_one hx 1)
  have t3 := term_bound (x 2) (y 0 - x 0) (y 1 - x 1) (hx.1 2) (coord_le_one hx 2)
  have := sq_nonneg (y 3 - x 3)
  nlinarith

lemma tangent_le {x y : Fin 4 → ℝ} (hx : x ∈ Δ 4) (hy : y ∈ Δ 4) : dot y (grad x) ≤ H4 y := by
  have h := gap hx hy
  have : 0 ≤ (9/10) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 + (y 3 - x 3) ^ 2) := by
    positivity
  linarith

lemma tangent_eq {x : Fin 4 → ℝ} (hx : x ∈ Δ 4) : dot x (grad x) = H4 x := by
  have hs := hx.2
  simp only [Fin.sum_univ_four] at hs
  have h := gap_identity x x (by linarith)
  simp at h
  linarith

lemma convex_Δ (n : ℕ) : Convex ℝ (Δ n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 w; have := hy.1 w; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2]
    linarith

lemma dot_add_smul (x y g : Fin 4 → ℝ) (a b : ℝ) : dot (a • x + b • y) g = a * dot x g + b * dot y g := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun w _ => by ring)

/-- `H4` is strictly convex on the closed simplex -/
theorem H4_strictConvex : StrictConvexOn ℝ (Δ 4) H4 := by
  refine ⟨convex_Δ 4, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  set z := a • x + b • y with hz
  have hzΔ : z ∈ Δ 4 := convex_Δ 4 hx hy ha.le hb.le hab
  have g1 := gap hzΔ hx
  have g2 := gap hzΔ hy
  have hzz := tangent_eq hzΔ
  have hlin : a * dot x (grad z) + b * dot y (grad z) = dot z (grad z) := (dot_add_smul x y _ a b).symm
  -- `x ≠ z`
  have hxz : ∃ w, x w ≠ z w := by
    by_contra h
    push_neg at h
    apply hxy
    funext w
    have hw := h w
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw
    have hb' : b * (x w - y w) = 0 := by
      have : a = 1 - b := by linarith
      subst this; linarith
    rcases mul_eq_zero.mp hb' with h0 | h0
    · exact absurd h0 hb.ne'
    · linarith
  have hpos : 0 < (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 + (x 2 - z 2) ^ 2 + (x 3 - z 3) ^ 2 := by
    obtain ⟨w, hw⟩ := hxz
    have hw' : 0 < (x w - z w) ^ 2 := by positivity
    have := sq_nonneg (x 0 - z 0); have := sq_nonneg (x 1 - z 1)
    have := sq_nonneg (x 2 - z 2); have := sq_nonneg (x 3 - z 3)
    fin_cases w <;> simp at hw' <;> linarith
  have hy0 : 0 ≤ (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 + (y 2 - z 2) ^ 2 + (y 3 - z 3) ^ 2 := by positivity
  show H4 z < a * H4 x + b * H4 y
  have e1 : a * ((9/10) * ((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 + (x 2 - z 2) ^ 2 + (x 3 - z 3) ^ 2))
      ≤ a * (H4 x - dot x (grad z)) := mul_le_mul_of_nonneg_left g1 ha.le
  have e2 : b * ((9/10) * ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 + (y 2 - z 2) ^ 2 + (y 3 - z 3) ^ 2))
      ≤ b * (H4 y - dot y (grad z)) := mul_le_mul_of_nonneg_left g2 hb.le
  have e3 : 0 < a * ((9/10) * ((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 + (x 2 - z 2) ^ 2 + (x 3 - z 3) ^ 2)) := by
    positivity
  have e4 : 0 ≤ b * ((9/10) * ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 + (y 2 - z 2) ^ 2 + (y 3 - z 3) ^ 2)) := by
    positivity
  nlinarith

/-- `H4` is not additively separable: the mixed second difference in `(γ_0, γ_1)` of a separable
function, with `γ_2` held fixed, is a second difference of `φ_3`, so it depends only on `γ_0+γ_1+γ_2`;
for `H4` it changes with `γ_2`. -/
theorem H4_not_separable : ¬ Separable H4 := by
  rintro ⟨φ, hφ⟩
  have P : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a + b + c + d = 1 →
      H4 ![a, b, c, d] = φ 0 a + φ 1 b + φ 2 c + φ 3 d := by
    intro a b c d ha hb hc hd hs
    have hmem : (![a, b, c, d] : Fin 4 → ℝ) ∈ S 4 := by
      refine ⟨fun w => ?_, ?_⟩
      · fin_cases w <;> simp [ha, hb, hc, hd]
      · simp [Fin.sum_univ_four, hs]
    rw [hφ _ hmem]; simp [Fin.sum_univ_four]
  have e1 := P (1/5) (1/5) (1/5) (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e2 := P (1/5) (1/10) (1/5) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e3 := P (1/10) (1/5) (1/5) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 := P (1/10) (1/10) (1/5) (3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f1 := P (1/5) (3/10) (1/10) (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f2 := P (1/5) (1/5) (1/10) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f3 := P (1/10) (3/10) (1/10) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f4 := P (1/10) (1/5) (1/10) (3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [H4_eq] at e1 e2 e3 e4 f1 f2 f3 f4
  norm_num at e1 e2 e3 e4 f1 f2 f3 f4
  linarith

/-! ### The two tangent problems -/

/-- canonical two-atom policy: weight `1/2` on `(xa, action 0)` and on `(xb, action 1)` -/
def canon2 (xa xb : Fin 4 → ℝ) : Policy 4 2 := ⟨2, ![1/2, 1/2], ![xa, xb], id⟩

/-- the tangent problem: payoffs `u_0 = ∇Ĥ(xa)`, `u_1 = ∇Ĥ(xb)` -/
def uT (xa xb : Fin 4 → ℝ) : Fin 2 → Fin 4 → ℝ := ![grad xa, grad xb]

lemma canon2_feasible {xa xb : Fin 4 → ℝ} (ha : xa ∈ Δ 4) (hb : xb ∈ Δ 4) :
    Feasible ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) (canon2 xa xb) := by
  refine ⟨fun k => ?_, ?_, fun k => ?_, ?_⟩
  · fin_cases k <;> simp [canon2]
  · change ∑ k : Fin 2, (![1/2, 1/2] : Fin 2 → ℝ) k = 1
    simp [Fin.sum_univ_two]; norm_num
  · fin_cases k <;> simp [canon2, ha, hb]
  · change ∑ k : Fin 2, (![1/2, 1/2] : Fin 2 → ℝ) k • (![xa, xb] : Fin 2 → Fin 4 → ℝ) k = _
    simp [Fin.sum_univ_two]

/-- optimality in a tangent problem, from the tangent inequality -/
lemma canon2_optimal {xa xb : Fin 4 → ℝ} (ha : xa ∈ Δ 4) (hb : xb ∈ Δ 4) :
    Optimal H4 ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) (uT xa xb) (canon2 xa xb) := by
  refine ⟨canon2_feasible ha hb, fun π' hπ' => ?_⟩
  have hu : ∀ (a : Fin 2) (y : Fin 4 → ℝ), y ∈ Δ 4 → dot y (uT xa xb a) ≤ H4 y := by
    intro a y hy
    fin_cases a
    · simpa [uT] using tangent_le ha hy
    · simpa [uT] using tangent_le hb hy
  have h1 : val H4 ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) (uT xa xb) π' ≤
      H4 ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) := by
    unfold val
    have : ∑ k, π'.p k * dot (π'.γ k) (uT xa xb (π'.act k)) ≤ ∑ k, π'.p k * H4 (π'.γ k) :=
      Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hu _ _ (hπ'.2.2.1 k)) (hπ'.1 k))
    linarith
  have h2 : val H4 ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) (uT xa xb) (canon2 xa xb) =
      H4 ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) := by
    have ea := tangent_eq ha
    have eb := tangent_eq hb
    dsimp only [val, canon2]
    simp [uT, Fin.sum_univ_two, ea, eb]
  linarith

lemma canon2_Pa (xa xb : Fin 4 → ℝ) (a : Fin 2) : Pa (canon2 xa xb) a = 1/2 := by
  dsimp only [Pa, canon2]
  fin_cases a <;> simp [Fin.sum_univ_two]

lemma canon2_rev {xa xb : Fin 4 → ℝ} (hμ : ∀ w, ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) w ≠ 0)
    (a : Fin 2) (w : Fin 4) :
    rev ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) (canon2 xa xb) a w = ![xa, xb] a w := by
  have hw := hμ w
  have hw' : xa w + xb w ≠ 0 := by
    intro h; apply hw; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  simp only [rev, canon2_Pa]
  dsimp only [Pr, canon2]
  fin_cases a
  · simp
    field_simp
  · simp
    field_simp

/-- posteriors of the remark (0-indexed states) -/
def gb : Fin 4 → ℝ := ![1/8, 1/4, 1/4, 3/8]
def gaA : Fin 4 → ℝ := ![1/4, 1/8, 3/8, 1/4]
def gaB : Fin 4 → ℝ := ![1/4, 1/8, 1/8, 1/2]

lemma mem_S_of {x : Fin 4 → ℝ} (h0 : 0 < x 0) (h1 : 0 < x 1) (h2 : 0 < x 2) (h3 : 0 < x 3)
    (hs : x 0 + x 1 + x 2 + x 3 = 1) : x ∈ S 4 :=
  ⟨fun w => by fin_cases w <;> assumption, by simp [Fin.sum_univ_four, hs]⟩

lemma S_sub_Δ {x : Fin 4 → ℝ} (hx : x ∈ S 4) : x ∈ Δ 4 := ⟨fun w => (hx.1 w).le, hx.2⟩

lemma gb_S : gb ∈ S 4 := mem_S_of (by norm_num [gb]) (by norm_num [gb]) (by norm_num [gb])
  (by norm_num [gb]) (by norm_num [gb])
lemma gaA_S : gaA ∈ S 4 := mem_S_of (by norm_num [gaA]) (by norm_num [gaA]) (by norm_num [gaA])
  (by norm_num [gaA]) (by norm_num [gaA])
lemma gaB_S : gaB ∈ S 4 := mem_S_of (by norm_num [gaB]) (by norm_num [gaB]) (by norm_num [gaB])
  (by norm_num [gaB]) (by norm_num [gaB])

lemma mid_S {x y : Fin 4 → ℝ} (hx : x ∈ S 4) (hy : y ∈ S 4) : (1/2 : ℝ) • x + (1/2 : ℝ) • y ∈ S 4 := by
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 w; have := hy.1 w; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2]
    norm_num

/-- all facts about one tangent problem with posteriors `xa` (action 0) and `xb` (action 1) -/
lemma problem_facts {xa xb : Fin 4 → ℝ} (ha : xa ∈ S 4) (hb : xb ∈ S 4) :
    ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) ∈ S 4 ∧
    Optimal H4 ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) (uT xa xb) (canon2 xa xb) ∧
    (∀ j, 0 < (canon2 xa xb).p j → (canon2 xa xb).γ j ∈ S 4) ∧
    0 < Pa (canon2 xa xb) 0 ∧ 0 < Pa (canon2 xa xb) 1 ∧
    (∀ w, rev ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) (canon2 xa xb) 0 w = xa w) ∧
    (∀ w, rev ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) (canon2 xa xb) 1 w = xb w) := by
  have hμ := mid_S ha hb
  have hne : ∀ w, ((1/2 : ℝ) • xa + (1/2 : ℝ) • xb) w ≠ 0 := fun w => (hμ.1 w).ne'
  refine ⟨hμ, canon2_optimal (S_sub_Δ ha) (S_sub_Δ hb), fun j _ => ?_, ?_, ?_, fun w => ?_, fun w => ?_⟩
  · fin_cases j <;> simp [canon2, ha, hb]
  · rw [canon2_Pa]; norm_num
  · rw [canon2_Pa]; norm_num
  · rw [canon2_rev hne]; simp
  · rw [canon2_rev hne]; simp

/-- the left side of (i) for `(w,v) = (1,2)` (Lean `(0,1)`) in problem A -/
theorem lhs_A : (uT gaA gb 0 0 - uT gaA gb 1 0) - (uT gaA gb 0 1 - uT gaA gb 1 1) = 63/128 := by
  simp [uT, grad, dP, gaA, gb, Fin.sum_univ_four]
  norm_num

/-- the left side of (i) for `(w,v) = (1,2)` (Lean `(0,1)`) in problem B -/
theorem lhs_B : (uT gaB gb 0 0 - uT gaB gb 1 0) - (uT gaB gb 0 1 - uT gaB gb 1 1) = 317/640 := by
  simp [uT, grad, dP, gaB, gb, Fin.sum_univ_four]
  norm_num

/-- the two quadruples `(γ^a(1), γ^a(2), γ^b(1), γ^b(2))` coincide -/
theorem same_quadruple : gaA 0 = gaB 0 ∧ gaA 1 = gaB 1 := by
  simp [gaA, gaB]

/-- **Remark ri:T3bex.** No function `k_12` represents the left side of (i) for `(w,v) = (1,2)`. -/
theorem T3bex_no_k12 : ¬ ∃ k : ℝ → ℝ → ℝ → ℝ → ℝ, ∀ (m : ℕ) (μ : Fin 4 → ℝ) (u : Fin m → Fin 4 → ℝ)
    (π : Policy 4 m), μ ∈ S 4 → Optimal H4 μ u π → (∀ j, 0 < π.p j → π.γ j ∈ S 4) →
    ∀ a b, 0 < Pa π a → 0 < Pa π b →
      (u a 0 - u b 0) - (u a 1 - u b 1) = k (rev μ π a 0) (rev μ π a 1) (rev μ π b 0) (rev μ π b 1) := by
  rintro ⟨k, hk⟩
  obtain ⟨hμA, hoA, hiA, hpA0, hpA1, hrA0, hrA1⟩ := problem_facts gaA_S gb_S
  obtain ⟨hμB, hoB, hiB, hpB0, hpB1, hrB0, hrB1⟩ := problem_facts gaB_S gb_S
  have kA := hk 2 _ _ _ hμA hoA hiA 0 1 hpA0 hpA1
  have kB := hk 2 _ _ _ hμB hoB hiB 0 1 hpB0 hpB1
  rw [hrA0, hrA0, hrA1, hrA1, lhs_A] at kA
  rw [hrB0, hrB0, hrB1, hrB1, lhs_B] at kB
  have hq : gaA 0 = gaB 0 ∧ gaA 1 = gaB 1 := same_quadruple
  rw [hq.1, hq.2] at kA
  rw [← kA] at kB
  norm_num at kB

/-- **Remark ri:T3bex**, full form: `H4` is strictly convex on the closed simplex, not additively separable,
and fails property (i) of Theorem ri:T3b (for the pair (1,2)). -/
theorem T3bex : StrictConvexOn ℝ (Δ 4) H4 ∧ ¬ Separable H4 ∧ ¬ BehPairwise H4 := by
  refine ⟨H4_strictConvex, H4_not_separable, fun hB => T3bex_no_k12 ?_⟩
  obtain ⟨k, hk⟩ := hB 0 1 (by decide)
  exact ⟨k, hk⟩

end RiT3bex

#print axioms RiT3bex.T3bex
#print axioms RiT3bex.T3bex_no_k12
#print axioms RiT3bex.problem_facts
#print axioms RiT3bex.lhs_A
#print axioms RiT3bex.lhs_B
