/-
ri:two (Proposition "two-state classes are free", APPROACH/claims/ri.tex l.62-69; proof
APPROACH/proofs/ri.tex l.173-181).

Statement in words. For n ≥ 3, H = σ Φ(γ_1/σ) + G(σ, γ_3, ..., γ_n), σ = γ_1 + γ_2, with Φ, G strictly
convex, continuous, C^1 inside, satisfies (H) and {1,2} is invariant; if Φ is not binary entropy plus affine,
the invariance class of state 1 is exactly {1,2}. Exact instance: n = 3, Φ(t) = t², G = σ²; the prior
μ = (53/256, 95/256, 27/64) and two actions with u_a = (-1/4, 1/2, -1/4),
u_b = (-441/1024, 839/1024, -441/1024) have a unique optimal policy, with P(a|1) = 32/53 ≠ 16/27 = P(a|3),
although u(·,1) = u(·,3).

What is checked here (states are 0-indexed: the document's 1,2,3 are Lean 0,1,2).
  (A) `pair_invariant_general`: for every n, every pair i ≠ j, every Φ strictly convex on [0,1] and EVERY
      function G, the generator H = σΦ(γ_i/σ) + G(σ, (γ_w)_{w≠i,j}) makes {i,j} invariant (behavioural
      definition: every optimal policy of every problem with u(·,i) = u(·,j) has P(a|i) = P(a|j)). This
      is the sentence "{1,2} is invariant" of the proposition, in a stronger form (no continuity, no C^1,
      no convexity of G, any n). It is the step (iii) ⇒ (i) of Theorem ri:T1a, whose Lean proof
      (`invariant_of_pairForm`) is copied verbatim from PROOF/LEAN/LP-B2/T214_one_pair.lean.
  (B) The exact instance, in full: `Hx γ = γ_0²/(γ_0+γ_1) + (γ_0+γ_1)²` (= σ t² + σ², read as 0 at
      σ = 0, which is Lean's convention x/0 = 0):
      `Hx_strictConvex` (strictly convex on the closed simplex), `Hx_continuousOn` (continuous on the closed
      simplex), `Hx_contDiff` (C^1, indeed C^1 on an open set containing the open simplex), so Hx satisfies
      (H); `Hx_pairForm` (it has the form with Φ(t) = t², G = σ²) and `Hx_inv01` ({1,2} invariant);
      `instance_optimal` (the canonical policy, weight 1/2 on (γ^a, a) and (γ^b, b), is optimal),
      `instance_unique` (every optimal policy puts positive weight only on (γ^a, a) and (γ^b, b), with
      P(a) = P(b) = 1/2, and has P(a|1) = 32/53 and P(a|3) = 16/27), `instance_payoffs` (u_a, u_b are the
      printed vectors, so u(·,1) = u(·,3)), and `Hx_not_inv02` ({1,3} is not invariant): so for this
      instance the invariance class of state 1 is exactly {1,2} (`two_instance`).
  NOT checked: (H) for general Φ, G (Lemma riP:sc), and the general sentence "if Φ is not binary entropy
  plus affine, the class of 1 is exactly {1,2}", which rests on Theorem ri:T1b(1) (overlapping invariant
  pairs give the log form; Lean-checked elsewhere only under C^2).

Definitions (verbatim from the T1a Lean check, PROOF/LEAN/LP-B2/T214_one_pair.lean): Δ n closed simplex,
S n open simplex; Policy = finite family of (weight, posterior, action); Feasible = Bayes plausible; val =
expected payoff minus K_H(π) = Σ p H(γ) - H(μ); Optimal = feasible and val-maximal among all feasible
policies; Pr μ π a w = P(a|w); Pa π a = P(a); Invariant H i j as in the document (quantified over interior
priors and all finite action sets Fin m); PairForm H i j I X = the form (iii) on X with Φ strictly convex on I.
Uniqueness of the optimal policy is stated up to the representation of a policy as a family of atoms
(repeated atoms and zero weights do not change the policy): all positive-weight atoms are (γ^a,a) or
(γ^b,b), and the total weights are 1/2 and 1/2.
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

open Finset

noncomputable section
namespace RiTwo

variable {n : ℕ}

def Δ (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ w, 0 ≤ x w) ∧ ∑ w, x w = 1}
/-- open (relative-interior) simplex -/
def S (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ w, 0 < x w) ∧ ∑ w, x w = 1}

/-- the direction `e_w - e_v` -/
def e (w v : Fin n) : Fin n → ℝ := Pi.single w 1 - Pi.single v 1

/-- `D_{wv} H (x)`: derivative of `H` along `e_w - e_v` at `x` -/
def D (H : (Fin n → ℝ) → ℝ) (w v : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => H (x + t • e w v)) 0

lemma sum_e (w v : Fin n) : ∑ u, e w v u = 0 := by
  simp [e, Finset.sum_sub_distrib]

lemma e_apply (w v u : Fin n) : e w v u = (if u = w then 1 else 0) - (if u = v then 1 else 0) := by
  simp [e, Pi.single_apply]

lemma sum_mul_e (c : Fin n → ℝ) (w v : Fin n) : ∑ u, c u * e w v u = c w - c v := by
  simp [e_apply, mul_sub, Finset.sum_sub_distrib]

structure Policy (n m : ℕ) where
  K : ℕ
  p : Fin K → ℝ
  γ : Fin K → (Fin n → ℝ)
  act : Fin K → Fin m

variable {m : ℕ}

/-- Bayes plausibility: weights form a probability vector, posteriors are beliefs, mean is the prior -/
def Feasible (μ : Fin n → ℝ) (π : Policy n m) : Prop :=
  (∀ k, 0 ≤ π.p k) ∧ ∑ k, π.p k = 1 ∧ (∀ k, π.γ k ∈ Δ n) ∧ ∑ k, π.p k • π.γ k = μ

def dot (a b : Fin n → ℝ) : ℝ := ∑ w, a w * b w

/-- expected payoff minus the UPS cost `K_H(π) = ∑ π H − H(μ)` -/
def val (H : (Fin n → ℝ) → ℝ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) : ℝ :=
  ∑ k, π.p k * dot (π.γ k) (u (π.act k)) - (∑ k, π.p k * H (π.γ k) - H μ)

def Optimal (H : (Fin n → ℝ) → ℝ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) : Prop :=
  Feasible μ π ∧ ∀ π' : Policy n m, Feasible μ π' → val H μ u π' ≤ val H μ u π

/-- the state-dependent choice rule `P(a|w) = μ_w⁻¹ ∑ π(γ,a) γ_w` -/
def Pr (μ : Fin n → ℝ) (π : Policy n m) (a : Fin m) (w : Fin n) : ℝ :=
  (∑ k, if π.act k = a then π.p k * π.γ k w else 0) / μ w

/-- the unconditional choice probability `P(a)` -/
def Pa (π : Policy n m) (a : Fin m) : ℝ := ∑ k, if π.act k = a then π.p k else 0

/-- the revealed posterior `γ^a(w) = μ_w P(a|w) / P(a)` -/
def rev (μ : Fin n → ℝ) (π : Policy n m) (a : Fin m) (w : Fin n) : ℝ := μ w * Pr μ π a w / Pa π a

section t214
variable {H : (Fin n → ℝ) → ℝ}

/-- `(γ_w)_{w ≠ i,j}`, as a vector with zeros at `i, j` -/
def outside (i j : Fin n) (x : Fin n → ℝ) : Fin n → ℝ := fun w => if w = i ∨ w = j then 0 else x w

/-- invariance of the pair `{i,j}` (partB.tex line 127): in every problem (prior in the open simplex,
any action set `Fin m`) with `u(a,i) = u(a,j)` for all `a`, every optimal policy has `P(a|i) = P(a|j)`. -/
def Invariant (H : (Fin n → ℝ) → ℝ) (i j : Fin n) : Prop :=
  ∀ (m : ℕ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m), μ ∈ S n →
    (∀ a, u a i = u a j) → Optimal H μ u π → ∀ a, Pr μ π a i = Pr μ π a j

/-- weak invariance: in every such problem (nonempty action set `Fin m`, `m ≥ 1`) some optimal policy
has `P(a|i) = P(a|j)`. -/
def WeakInvariant (H : (Fin n → ℝ) → ℝ) (i j : Fin n) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ), μ ∈ S n → (∀ a, u a i = u a j) →
    ∃ π : Policy n m, Optimal H μ u π ∧ ∀ a, Pr μ π a i = Pr μ π a j

/-- the form (iii): `H(γ) = σ Φ(γ_i/σ) + G(σ, (γ_w)_{w≠i,j})`, `σ = γ_i + γ_j`, on the set `X`, with `Φ`
strictly convex on `I` (for `σ = 0` the first term is `0`, as `0 * Φ(0) = 0`). -/
def PairForm (H : (Fin n → ℝ) → ℝ) (i j : Fin n) (I : Set ℝ) (X : Set (Fin n → ℝ)) : Prop :=
  ∃ Φ : ℝ → ℝ, ∃ G : ℝ → (Fin n → ℝ) → ℝ, StrictConvexOn ℝ I Φ ∧
    ∀ x ∈ X, H x = (x i + x j) * Φ (x i / (x i + x j)) + G (x i + x j) (outside i j x)

/-- the form (ii): `D_{ij}H(γ) = φ(γ_i/γ_j)` on the open simplex -/
def RatioForm (H : (Fin n → ℝ) → ℝ) (i j : Fin n) : Prop :=
  ∃ φ : ℝ → ℝ, ∀ x ∈ S n, D H i j x = φ (x i / x j)

lemma e_i (i j : Fin n) (hij : i ≠ j) : e i j i = 1 := by simp [e_apply, hij]
lemma e_j (i j : Fin n) (hij : i ≠ j) : e i j j = -1 := by simp [e_apply, Ne.symm hij]
lemma e_o {i j w : Fin n} (hi : w ≠ i) (hj : w ≠ j) : e i j w = 0 := by simp [e_apply, hi, hj]

lemma outside_add_e (i j : Fin n) (x : Fin n → ℝ) (c : ℝ) :
    outside i j (x + c • e i j) = outside i j x := by
  funext w
  simp only [outside]
  split_ifs with h
  · rfl
  · push Not at h
    simp [e_o h.1 h.2]

/-- **(iii) ⇒ (i)** of Theorem 2.14, without any differentiability: the form (iii) on the closed
simplex, with `Φ` strictly convex on `[0,1]`, makes `{i,j}` invariant (compression and Jensen). -/
theorem invariant_of_pairForm {i j : Fin n} (hij : i ≠ j) (hF : PairForm H i j (Set.Icc 0 1) (Δ n)) :
    Invariant H i j := by
  obtain ⟨Φ, G, hΦ, hH⟩ := hF
  intro m μ u π hμ hu hopt a
  have hfeas := hopt.1
  have hμi := hμ.1 i; have hμj := hμ.1 j
  set s := μ i + μ j with hs_def
  have hs : 0 < s := by linarith
  set ρ := μ i / s with hρ_def
  have hρ0 : 0 ≤ ρ := div_nonneg hμi.le hs.le
  have hρ1 : ρ ≤ 1 := by rw [hρ_def, div_le_one hs]; linarith
  have hρs : ρ * s = μ i := by rw [hρ_def]; field_simp
  let σ : Fin π.K → ℝ := fun k => π.γ k i + π.γ k j
  have hγnn : ∀ k w, 0 ≤ π.γ k w := fun k w => (hfeas.2.2.1 k).1 w
  have hσnn : ∀ k, 0 ≤ σ k := fun k => add_nonneg (hγnn k i) (hγnn k j)
  let γ' : Fin π.K → (Fin n → ℝ) := fun k => π.γ k + (σ k * ρ - π.γ k i) • e i j
  have hγ'i : ∀ k, γ' k i = σ k * ρ := fun k => by simp [γ', e_i i j hij]
  have hγ'j : ∀ k, γ' k j = σ k * (1 - ρ) := fun k => by simp [γ', e_j i j hij, σ]; ring
  have hγ'o : ∀ k w, w ≠ i → w ≠ j → γ' k w = π.γ k w := fun k w hi hj => by simp [γ', e_o hi hj]
  have hmean : ∀ w, ∑ k, π.p k * π.γ k w = μ w := by
    intro w; have := congrFun hfeas.2.2.2 w; simpa [Finset.sum_apply] using this
  have hsumσ : ∑ k, π.p k * σ k = s := by
    simp only [σ, mul_add, Finset.sum_add_distrib, hmean]
    exact hs_def.symm
  let π' : Policy n m := ⟨π.K, π.p, γ', π.act⟩
  have hfeas' : Feasible μ π' := by
    refine ⟨hfeas.1, hfeas.2.1, fun k => ⟨fun w => ?_, ?_⟩, ?_⟩
    · show 0 ≤ γ' k w
      by_cases hi : w = i
      · subst hi; rw [hγ'i]; exact mul_nonneg (hσnn k) hρ0
      · by_cases hj : w = j
        · subst hj; rw [hγ'j]; exact mul_nonneg (hσnn k) (by linarith)
        · rw [hγ'o k w hi hj]; exact hγnn k w
    · show ∑ w, γ' k w = 1
      simp only [γ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_e, mul_zero, add_zero]
      exact (hfeas.2.2.1 k).2
    · show ∑ k, π.p k • γ' k = μ
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, γ', Pi.add_apply, mul_add,
        Finset.sum_add_distrib, hmean]
      have : ∑ k, π.p k * ((σ k * ρ - π.γ k i) * e i j w) = (ρ * s - μ i) * e i j w := by
        simp only [← hsumσ, ← hmean i, Finset.mul_sum,
          ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [this, hρs, sub_self, zero_mul, add_zero]
  -- the cost comparison
  let t : Fin π.K → ℝ := fun k => π.γ k i / σ k
  have hσt : ∀ k, σ k * t k = π.γ k i := by
    intro k
    by_cases h0 : σ k = 0
    · have : π.γ k i = 0 := by have := hγnn k i; have := hγnn k j; simp only [σ] at h0; linarith
      rw [h0, this, zero_mul]
    · simp only [t]; field_simp
  have ht01 : ∀ k, t k ∈ Set.Icc (0:ℝ) 1 := by
    intro k
    refine ⟨div_nonneg (hγnn k i) (hσnn k), div_le_one_of_le₀ ?_ (hσnn k)⟩
    simp only [σ]; linarith [hγnn k j]
  have hHγ : ∀ k, H (π.γ k) = σ k * Φ (t k) + G (σ k) (outside i j (π.γ k)) :=
    fun k => hH _ (hfeas.2.2.1 k)
  have hHγ' : ∀ k, H (γ' k) = σ k * Φ ρ + G (σ k) (outside i j (π.γ k)) := by
    intro k
    rw [hH _ (hfeas'.2.2.1 k)]
    have h1 : γ' k i + γ' k j = σ k := by rw [hγ'i, hγ'j]; ring
    have h2 : outside i j (γ' k) = outside i j (π.γ k) := outside_add_e i j _ _
    rw [h1, h2]
    show σ k * Φ (γ' k i / σ k) + _ = _
    rw [hγ'i]
    by_cases h0 : σ k = 0
    · rw [h0]; simp
    · congr 2; field_simp
  have hdot : ∀ k, dot (γ' k) (u (π.act k)) = dot (π.γ k) (u (π.act k)) := by
    intro k
    simp only [dot, γ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have : ∑ w, (σ k * ρ - π.γ k i) * e i j w * u (π.act k) w = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [show ∑ w, e i j w * u (π.act k) w = u (π.act k) i - u (π.act k) j by
        simp only [mul_comm (e i j _)]; exact sum_mul_e _ i j]
      rw [hu, sub_self, mul_zero]
    rw [this, add_zero]
  have hval : val H μ u π' - val H μ u π = ∑ k, π.p k * σ k * (Φ (t k) - Φ ρ) := by
    show (∑ k, π.p k * dot (γ' k) (u (π.act k)) - (∑ k, π.p k * H (γ' k) - H μ)) -
      (∑ k, π.p k * dot (π.γ k) (u (π.act k)) - (∑ k, π.p k * H (π.γ k) - H μ)) = _
    calc _ = ∑ k, π.p k * H (π.γ k) - ∑ k, π.p k * H (γ' k) := by simp only [hdot]; ring
      _ = ∑ k, (π.p k * H (π.γ k) - π.p k * H (γ' k)) := (Finset.sum_sub_distrib _ _).symm
      _ = _ := Finset.sum_congr rfl (fun k _ => by rw [hHγ k, hHγ' k]; ring)
  have hle := hopt.2 π' hfeas'
  -- Jensen
  let wt : Fin π.K → ℝ := fun k => π.p k * σ k / s
  have hwt0 : ∀ k ∈ Finset.univ, 0 ≤ wt k := fun k _ => div_nonneg (mul_nonneg (hfeas.1 k) (hσnn k)) hs.le
  have hwt1 : ∑ k ∈ Finset.univ, wt k = 1 := by
    simp only [wt, ← Finset.sum_div, hsumσ]; field_simp
  have hwtt : ∑ k ∈ Finset.univ, wt k • t k = ρ := by
    simp only [wt, smul_eq_mul]
    have : ∀ k, π.p k * σ k / s * t k = π.p k * π.γ k i / s := fun k => by
      rw [← hσt k]; ring
    simp only [this, ← Finset.sum_div, hmean i]
    exact hρ_def.symm
  have hJ : Φ (∑ k ∈ Finset.univ, wt k • t k) ≤ ∑ k ∈ Finset.univ, wt k • Φ (t k) :=
    hΦ.convexOn.map_sum_le hwt0 hwt1 (fun k _ => ht01 k)
  have hJeq : Φ (∑ k ∈ Finset.univ, wt k • t k) = ∑ k ∈ Finset.univ, wt k • Φ (t k) := by
    refine le_antisymm hJ ?_
    rw [hwtt]
    have h1 : ∑ k ∈ Finset.univ, wt k • Φ (t k) = (∑ k, π.p k * σ k * Φ (t k)) / s := by
      simp only [wt, smul_eq_mul, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have h2 : ∑ k, π.p k * σ k * (Φ (t k) - Φ ρ) = ∑ k, π.p k * σ k * Φ (t k) - s * Φ ρ := by
      rw [← hsumσ, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1, div_le_iff₀ hs]
    linarith
  have hall := (hΦ.map_sum_eq_iff_of_nonneg hwt0 hwt1 (fun k _ => ht01 k)).1 hJeq
  have htρ : ∀ k, wt k ≠ 0 → t k = ρ := by
    intro k hk
    rw [← hwtt]
    have : ∀ l ∈ Finset.univ, wt l • t l = wt l • t k := by
      intro l _
      by_cases hl : wt l = 0
      · simp [hl]
      · rw [hall (Finset.mem_univ l) hl (Finset.mem_univ k) hk]
    rw [Finset.sum_congr rfl this, ← Finset.sum_smul, hwt1, one_smul]
  -- conclusion, termwise
  simp only [Pr]
  rw [div_eq_div_iff hμi.ne' hμj.ne', Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs
  · by_cases hk : wt k = 0
    · have h0 : π.p k * σ k = 0 := by
        simp only [wt, div_eq_zero_iff, hs.ne', or_false] at hk; exact hk
      have hsum0 : π.p k * π.γ k i + π.p k * π.γ k j = 0 := by rw [← mul_add]; exact h0
      have n1 := mul_nonneg (hfeas.1 k) (hγnn k i)
      have n2 := mul_nonneg (hfeas.1 k) (hγnn k j)
      have hpi : π.p k * π.γ k i = 0 := by linarith
      have hpj : π.p k * π.γ k j = 0 := by linarith
      rw [hpi, hpj]; ring
    · have h1 := htρ k hk
      have hi : π.γ k i = σ k * ρ := by rw [← h1, hσt k]
      have hj : π.γ k j = σ k * (1 - ρ) := by simp only [σ] at hi ⊢; linarith
      rw [hi, hj, hρ_def]
      field_simp
      ring
  · ring

end t214

section t214b
variable {H : (Fin n → ℝ) → ℝ}

lemma sum_Pa (π : Policy n m) : ∑ a, Pa π a = ∑ k, π.p k := by
  simp only [Pa]; rw [Finset.sum_comm]; simp

lemma Pr_of_support {μ : Fin n → ℝ} {π : Policy n m} {xs : Fin m → (Fin n → ℝ)}
    (hp0 : ∀ k, 0 ≤ π.p k) (hchar : ∀ k, 0 < π.p k → π.γ k = xs (π.act k)) (a : Fin m) (w : Fin n) :
    Pr μ π a w = Pa π a * xs a w / μ w := by
  simp only [Pr, Pa, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs with h
  · rcases (hp0 k).lt_or_eq with hk | hk
    · rw [hchar k hk, h]
    · rw [← hk]; ring
  · ring

lemma mean_of_support {μ : Fin n → ℝ} {π : Policy n m} {xs : Fin m → (Fin n → ℝ)}
    (hπ : Feasible μ π) (hchar : ∀ k, 0 < π.p k → π.γ k = xs (π.act k)) :
    ∑ a, Pa π a • xs a = μ := by
  funext w
  have hm := congrFun hπ.2.2.2 w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
  rw [← hm]
  simp only [Pa, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rcases (hπ.1 k).lt_or_eq with hk | hk
  · rw [hchar k hk]; simp
  · rw [← hk]; simp

end t214b

/-! ### (A) The general invariance sentence -/

/-- For every pair `i ≠ j`, every `Φ` strictly convex on `[0,1]` and every `G`, the pair `{i,j}` is invariant
for `H = σ Φ(γ_i/σ) + G(σ, (γ_w)_{w≠i,j})`. -/
theorem pair_invariant_general {i j : Fin n} (hij : i ≠ j) (Φ : ℝ → ℝ)
    (hΦ : StrictConvexOn ℝ (Set.Icc 0 1) Φ) (G : ℝ → (Fin n → ℝ) → ℝ) :
    Invariant (fun x => (x i + x j) * Φ (x i / (x i + x j)) + G (x i + x j) (outside i j x)) i j :=
  invariant_of_pairForm hij ⟨Φ, G, hΦ, fun _ _ => rfl⟩

/-! ### (B) The exact instance -/

open Filter Topology

def Hx (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 / (x 0 + x 1) + (x 0 + x 1) ^ 2

lemma sq_strictConvex : StrictConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun t : ℝ => t ^ 2) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h1 : 0 < a * b * (x - y) ^ 2 := by positivity
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    rw [show b = 1 - a by linarith]; ring
  linarith

theorem Hx_pairForm : PairForm Hx 0 1 (Set.Icc 0 1) (Δ 3) := by
  refine ⟨fun t => t ^ 2, fun s _ => s ^ 2, sq_strictConvex, fun x _ => ?_⟩
  show x 0 ^ 2 / (x 0 + x 1) + (x 0 + x 1) ^ 2 = (x 0 + x 1) * (x 0 / (x 0 + x 1)) ^ 2 + (x 0 + x 1) ^ 2
  by_cases h : x 0 + x 1 = 0
  · rw [h]; simp
  · congr 1
    field_simp

theorem Hx_inv01 : Invariant Hx 0 1 := invariant_of_pairForm (by decide) Hx_pairForm

def tt (x : Fin 3 → ℝ) : ℝ := x 0 / (x 0 + x 1)

/-- `∇Ĥ(x)` at a point of the simplex -/
def gr (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * tt x - tt x ^ 2 + 2 * (x 0 + x 1) - (x 0 + x 1) ^ 2,
    - tt x ^ 2 + 2 * (x 0 + x 1) - (x 0 + x 1) ^ 2, - (x 0 + x 1) ^ 2]

lemma dot3 (y g : Fin 3 → ℝ) : dot y g = y 0 * g 0 + y 1 * g 1 + y 2 * g 2 := by
  simp [dot, Fin.sum_univ_three]

/-- the tangent gap `H(y) - ∇Ĥ(x)·y` -/
def gap (x y : Fin 3 → ℝ) : ℝ := Hx y - dot y (gr x)

lemma gap_eq (x : Fin 3 → ℝ) {y : Fin 3 → ℝ} (hy : y ∈ Δ 3) :
    gap x y = (y 0 - tt x * (y 0 + y 1)) ^ 2 / (y 0 + y 1) + ((y 0 + y 1) - (x 0 + x 1)) ^ 2 := by
  have hs := hy.2; simp only [Fin.sum_univ_three] at hs
  have h0 := hy.1 0; have h1 := hy.1 1
  have g0 : gr x 0 = 2 * tt x - tt x ^ 2 + 2 * (x 0 + x 1) - (x 0 + x 1) ^ 2 := by simp [gr]
  have g1 : gr x 1 = - tt x ^ 2 + 2 * (x 0 + x 1) - (x 0 + x 1) ^ 2 := by simp [gr]
  have g2 : gr x 2 = - (x 0 + x 1) ^ 2 := by simp [gr]
  simp only [gap, Hx, dot3, g0, g1, g2]
  have hy2 : y 2 = 1 - y 0 - y 1 := by linarith
  rw [hy2]
  by_cases hσ : y 0 + y 1 = 0
  · have e0 : y 0 = 0 := by linarith
    have e1 : y 1 = 0 := by linarith
    rw [e0, e1]; simp; ring
  · field_simp
    ring

lemma gap_nonneg (x : Fin 3 → ℝ) {y : Fin 3 → ℝ} (hy : y ∈ Δ 3) : 0 ≤ gap x y := by
  rw [gap_eq x hy]
  have := add_nonneg (hy.1 0) (hy.1 1)
  positivity

lemma gap_self {x : Fin 3 → ℝ} (hx : x ∈ Δ 3) : gap x x = 0 := by
  rw [gap_eq x hx, tt]
  by_cases hσ : x 0 + x 1 = 0
  · rw [hσ]; simp
  · have : x 0 - x 0 / (x 0 + x 1) * (x 0 + x 1) = 0 := by field_simp; ring
    rw [this]; simp

lemma gap_zero {x y : Fin 3 → ℝ} (hx : x ∈ Δ 3) (hy : y ∈ Δ 3) (h : gap x y = 0) : y = x := by
  rw [gap_eq x hy] at h
  have hyσ := add_nonneg (hy.1 0) (hy.1 1)
  have hA : 0 ≤ (y 0 - tt x * (y 0 + y 1)) ^ 2 / (y 0 + y 1) := by positivity
  have hB : 0 ≤ ((y 0 + y 1) - (x 0 + x 1)) ^ 2 := sq_nonneg _
  have hB0 : ((y 0 + y 1) - (x 0 + x 1)) ^ 2 = 0 := by linarith
  have hA0 : (y 0 - tt x * (y 0 + y 1)) ^ 2 / (y 0 + y 1) = 0 := by linarith
  have hσ : y 0 + y 1 = x 0 + x 1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hB0; linarith
  have hxs := hx.2; have hys := hy.2
  simp only [Fin.sum_univ_three] at hxs hys
  have hx0 := hx.1 0; have hx1 := hx.1 1; have hy0 := hy.1 0; have hy1 := hy.1 1
  by_cases hz : x 0 + x 1 = 0
  · funext w
    fin_cases w <;> simp <;> linarith
  · have e0 : y 0 = x 0 := by
      rcases div_eq_zero_iff.mp hA0 with h1 | h1
      · have h2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
        rw [hσ, tt] at h2
        field_simp at h2
        linarith
      · exact absurd (h1.symm.trans hσ).symm hz
    funext w
    fin_cases w <;> simp <;> linarith

lemma convex_Δ (n : ℕ) : Convex ℝ (Δ n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 w; have := hy.1 w; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2]
    linarith

lemma dot_add_smul (x y g : Fin 3 → ℝ) (a b : ℝ) : dot (a • x + b • y) g = a * dot x g + b * dot y g := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun w _ => by ring)

theorem Hx_strictConvex : StrictConvexOn ℝ (Δ 3) Hx := by
  refine ⟨convex_Δ 3, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  set z := a • x + b • y with hz
  have hzΔ : z ∈ Δ 3 := convex_Δ 3 hx hy ha.le hb.le hab
  have g1 := gap_nonneg z hx
  have g2 := gap_nonneg z hy
  have hzz := gap_self hzΔ
  have hlin := dot_add_smul x y (gr z) a b
  simp only [gap] at g1 g2 hzz
  show Hx z < a * Hx x + b * Hx y
  rcases (gap_nonneg z hx).lt_or_eq with h1 | h1
  · have : 0 < a * gap z x := mul_pos ha h1
    simp only [gap] at this
    nlinarith
  · have hxz : x = z := gap_zero hzΔ hx h1.symm
    rcases (gap_nonneg z hy).lt_or_eq with h2 | h2
    · have : 0 < b * gap z y := mul_pos hb h2
      simp only [gap] at this
      nlinarith
    · exact absurd (hxz.trans (gap_zero hzΔ hy h2.symm).symm) hxy

theorem Hx_continuousOn : ContinuousOn Hx (Δ 3) := by
  have h2 : Continuous (fun x : Fin 3 → ℝ => (x 0 + x 1) ^ 2) := by fun_prop
  suffices h : ContinuousOn (fun x : Fin 3 → ℝ => x 0 ^ 2 / (x 0 + x 1)) (Δ 3) from
    h.add h2.continuousOn
  intro p hp
  by_cases hσ : p 0 + p 1 = 0
  · have hp0 : p 0 = 0 := by linarith [hp.1 0, hp.1 1]
    have hval : p 0 ^ 2 / (p 0 + p 1) = 0 := by rw [hσ, div_zero]
    rw [ContinuousWithinAt, hval]
    have hlow : ∀ x ∈ Δ 3, 0 ≤ x 0 ^ 2 / (x 0 + x 1) :=
      fun x hx => div_nonneg (sq_nonneg _) (add_nonneg (hx.1 0) (hx.1 1))
    have hup : ∀ x ∈ Δ 3, x 0 ^ 2 / (x 0 + x 1) ≤ x 0 := by
      intro x hx
      rcases eq_or_lt_of_le (add_nonneg (hx.1 0) (hx.1 1)) with h | h
      · rw [← h, div_zero]; exact hx.1 0
      · rw [div_le_iff₀ h]; nlinarith [hx.1 0, hx.1 1]
    have ht : Tendsto (fun x : Fin 3 → ℝ => x 0) (𝓝[Δ 3] p) (𝓝 0) := by
      rw [← hp0]; exact ((continuous_apply 0).tendsto p).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (eventually_nhdsWithin_of_forall hlow) (eventually_nhdsWithin_of_forall hup)
  · have hc1 : Continuous (fun x : Fin 3 → ℝ => x 0 ^ 2) := by fun_prop
    have hc2 : Continuous (fun x : Fin 3 → ℝ => x 0 + x 1) := by fun_prop
    exact (hc1.continuousAt.div hc2.continuousAt hσ).continuousWithinAt

theorem Hx_contDiff : ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ S 3 ⊆ U ∧ ContDiffOn ℝ 1 Hx U := by
  refine ⟨{x | 0 < x 0 + x 1}, isOpen_lt continuous_const (by fun_prop), fun x hx => ?_, ?_⟩
  · show 0 < x 0 + x 1; linarith [hx.1 0, hx.1 1]
  · unfold Hx
    apply ContDiffOn.add
    · apply ContDiffOn.div (by fun_prop) (by fun_prop)
      intro x hx; exact ne_of_gt hx
    · fun_prop

/-- the data of the exact instance -/
def xa : Fin 3 → ℝ := ![1/4, 1/4, 1/2]
def xb : Fin 3 → ℝ := ![21/128, 63/128, 11/32]
def μ0 : Fin 3 → ℝ := ![53/256, 95/256, 27/64]
def θ0 : Fin 3 → ℝ := ![-7/4, 0, 0]
def xs : Fin 2 → Fin 3 → ℝ := ![xa, xb]
/-- payoffs of the instance (Lemma riP:real(b) with θ = -(7/4) e_1) -/
def uI : Fin 2 → Fin 3 → ℝ := fun a => gr (xs a) + θ0
/-- the canonical policy: weight 1/2 on (γ^a, a) and on (γ^b, b) -/
def canonI : Policy 3 2 := ⟨2, ![1/2, 1/2], xs, id⟩

theorem instance_payoffs : uI 0 = ![-1/4, 1/2, -1/4] ∧ uI 1 = ![-441/1024, 839/1024, -441/1024] ∧
    ∀ a, uI a 0 = uI a 2 := by
  refine ⟨?_, ?_, ?_⟩
  · funext w; fin_cases w <;> simp [uI, gr, tt, xs, xa, θ0] <;> norm_num
  · funext w; fin_cases w <;> simp [uI, gr, tt, xs, xb, θ0] <;> norm_num
  · intro a; fin_cases a <;> simp [uI, gr, tt, xs, xa, xb, θ0] <;> norm_num

lemma xa_Δ : xa ∈ Δ 3 := ⟨fun w => by fin_cases w <;> simp [xa] <;> norm_num,
  by simp [xa, Fin.sum_univ_three]; norm_num⟩
lemma xb_Δ : xb ∈ Δ 3 := ⟨fun w => by fin_cases w <;> simp [xb] <;> norm_num,
  by simp [xb, Fin.sum_univ_three]; norm_num⟩
lemma xs_Δ (a : Fin 2) : xs a ∈ Δ 3 := by fin_cases a; exact xa_Δ; exact xb_Δ
lemma μ0_S : μ0 ∈ S 3 := ⟨fun w => by fin_cases w <;> simp [μ0] <;> norm_num,
  by simp [μ0, Fin.sum_univ_three]; norm_num⟩

lemma canonI_feasible : Feasible μ0 canonI := by
  refine ⟨fun k => ?_, ?_, fun k => ?_, ?_⟩
  · fin_cases k <;> simp [canonI]
  · change ∑ k : Fin 2, (![1/2, 1/2] : Fin 2 → ℝ) k = 1
    simp [Fin.sum_univ_two]; norm_num
  · exact xs_Δ k
  · change ∑ k : Fin 2, (![1/2, 1/2] : Fin 2 → ℝ) k • xs k = μ0
    funext w
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases w <;> simp [xs, xa, xb, μ0] <;> norm_num

lemma dot_mean {μ : Fin n → ℝ} {m : ℕ} {π : Policy n m} (hπ : Feasible μ π) (θ : Fin n → ℝ) :
    ∑ k, π.p k * dot (π.γ k) θ = dot μ θ := by
  simp only [dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hm := congrFun hπ.2.2.2 w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm
  rw [← hm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => by ring)

lemma dot_add (y g h : Fin n → ℝ) : dot y (g + h) = dot y g + dot y h := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- value decomposition: `val = θ·μ + H(μ) - Σ p_k gap` -/
lemma val_eq {π : Policy 3 2} (hπ : Feasible μ0 π) :
    val Hx μ0 uI π = dot μ0 θ0 + Hx μ0 - ∑ k, π.p k * gap (xs (π.act k)) (π.γ k) := by
  have h1 : ∀ k, π.p k * dot (π.γ k) (uI (π.act k)) =
      π.p k * dot (π.γ k) θ0 + π.p k * dot (π.γ k) (gr (xs (π.act k))) := by
    intro k; simp only [uI, dot_add]; ring
  unfold val
  simp only [h1, Finset.sum_add_distrib, dot_mean hπ, gap, mul_sub, Finset.sum_sub_distrib]
  ring

lemma canonI_gap (k : Fin canonI.K) : gap (xs (canonI.act k)) (canonI.γ k) = 0 := by
  have : canonI.γ k = xs (canonI.act k) := rfl
  rw [this]; exact gap_self (xs_Δ _)

theorem instance_optimal : Optimal Hx μ0 uI canonI := by
  refine ⟨canonI_feasible, fun π' hπ' => ?_⟩
  rw [val_eq hπ', val_eq canonI_feasible]
  simp only [canonI_gap, mul_zero, Finset.sum_const_zero, sub_zero]
  have : 0 ≤ ∑ k, π'.p k * gap (xs (π'.act k)) (π'.γ k) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hπ'.1 k) (gap_nonneg _ (hπ'.2.2.1 k)))
  linarith

/-- uniqueness: every optimal policy is supported on `(γ^a,a)`, `(γ^b,b)` with weights `1/2, 1/2`, and has
`P(a|1) = 32/53`, `P(a|3) = 16/27` -/
theorem instance_unique (π' : Policy 3 2) (h : Optimal Hx μ0 uI π') :
    (∀ k, 0 < π'.p k → π'.γ k = xs (π'.act k)) ∧ Pa π' 0 = 1/2 ∧ Pa π' 1 = 1/2 ∧
    Pr μ0 π' 0 0 = 32/53 ∧ Pr μ0 π' 0 2 = 16/27 := by
  have hπ' := h.1
  have hle := h.2 canonI canonI_feasible
  rw [val_eq hπ', val_eq canonI_feasible] at hle
  simp only [canonI_gap, mul_zero, Finset.sum_const_zero, sub_zero] at hle
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ π'.p k * gap (xs (π'.act k)) (π'.γ k) :=
    fun k _ => mul_nonneg (hπ'.1 k) (gap_nonneg _ (hπ'.2.2.1 k))
  have hsum : ∑ k, π'.p k * gap (xs (π'.act k)) (π'.γ k) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hnn)
  have hchar : ∀ k, 0 < π'.p k → π'.γ k = xs (π'.act k) := by
    intro k hk
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum k (Finset.mem_univ _)
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 hk.ne'
    · exact gap_zero (xs_Δ _) (hπ'.2.2.1 k) h0
  have hmean := mean_of_support hπ' hchar
  have hm0 := congrFun hmean 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hm0
  have htot : Pa π' 0 + Pa π' 1 = 1 := by
    have := sum_Pa π'; rw [Fin.sum_univ_two] at this; rw [this]; exact hπ'.2.1
  simp [xs, xa, xb, μ0] at hm0
  have hP0 : Pa π' 0 = 1/2 := by linarith
  have hP1 : Pa π' 1 = 1/2 := by linarith
  refine ⟨hchar, hP0, hP1, ?_, ?_⟩
  · rw [Pr_of_support hπ'.1 hchar, hP0]; simp [xs, xa, μ0]; norm_num
  · rw [Pr_of_support hπ'.1 hchar, hP0]; simp [xs, xa, μ0]; norm_num

/-- `{1,3}` is not invariant (document indexing; Lean states 0 and 2). -/
theorem Hx_not_inv02 : ¬ Invariant Hx 0 2 := by
  intro hI
  have h := hI 2 μ0 uI canonI μ0_S instance_payoffs.2.2 instance_optimal 0
  obtain ⟨-, -, -, h1, h2⟩ := instance_unique canonI instance_optimal
  rw [h1, h2] at h
  norm_num at h

/-- **Proposition ri:two, exact instance.** `Hx` satisfies (H) (strictly convex and continuous on the
closed simplex, `C^1` on an open set containing the open simplex), has the form `σΦ(t) + G(σ)` with
`Φ(t) = t²`, `G = σ²`; `{1,2}` is invariant, `{1,3}` is not; the printed problem has `u(·,1) = u(·,3)`, a
unique optimal policy (up to representation) with `P(a|1) = 32/53 ≠ 16/27 = P(a|3)`. -/
theorem two_instance :
    StrictConvexOn ℝ (Δ 3) Hx ∧ ContinuousOn Hx (Δ 3) ∧
    (∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ S 3 ⊆ U ∧ ContDiffOn ℝ 1 Hx U) ∧
    PairForm Hx 0 1 (Set.Icc 0 1) (Δ 3) ∧ Invariant Hx 0 1 ∧ ¬ Invariant Hx 0 2 ∧
    uI 0 = ![-1/4, 1/2, -1/4] ∧ uI 1 = ![-441/1024, 839/1024, -441/1024] ∧ μ0 ∈ S 3 ∧
    Optimal Hx μ0 uI canonI ∧
    (∀ π' : Policy 3 2, Optimal Hx μ0 uI π' →
      (∀ k, 0 < π'.p k → π'.γ k = xs (π'.act k)) ∧ Pa π' 0 = 1/2 ∧ Pa π' 1 = 1/2 ∧
      Pr μ0 π' 0 0 = 32/53 ∧ Pr μ0 π' 0 2 = 16/27) ∧ (32/53 : ℝ) ≠ 16/27 :=
  ⟨Hx_strictConvex, Hx_continuousOn, Hx_contDiff, Hx_pairForm, Hx_inv01, Hx_not_inv02,
   instance_payoffs.1, instance_payoffs.2.1, μ0_S, instance_optimal, instance_unique, by norm_num⟩

end RiTwo

#print axioms RiTwo.two_instance
#print axioms RiTwo.pair_invariant_general
#print axioms RiTwo.Hx_not_inv02
