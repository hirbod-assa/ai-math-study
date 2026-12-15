/-
CREDIT result: Part B, Theorem 2.23 (pB:T3a, "state-by-state logit rule"); note: H9-note.tex Theorem T3(a) (thm:t3a,
lines 1301-1378), with Lemma lem:foc3 (lines 1277-1298).

Statement in words: Let H be strictly convex and C^2 on the open simplex, n >= 3. Equivalent: (i) for every w, any
two problems with the same prior and action set, interior optimal posteriors, all actions chosen, equal P(a) and
equal u(.,w) have equal P(.|w) (two-action problems suffice); (ii) for every w there is g_w with
u(a,w)-u(b,w) = g_w(gamma^a(w), gamma^b(w)) for all chosen a, b; (iii) H is Shannon up to affine. For n = 2, (i)
and (ii) hold for every strictly convex C^1 generator.

Lean statement (main theorems):
  LPB2.T223          (n >= 3, H strictly convex on the closed simplex, C^2 on the open simplex)
                     ((forall m, ChoiceInv H m) <-> ShannonUpToAffine H)        [(i) <-> (iii)]
                   /\ (ChoiceInv H 2 <-> ShannonUpToAffine H)                  [(i) for two actions <-> (iii)]
                   /\ (BehStateDiff H <-> ShannonUpToAffine H)                 [(ii) <-> (iii)]
  LPB2.T223_n2_beh   (n = 2) every strictly convex C^1 generator satisfies (i) for every action set, and (ii).
  Intermediate (all under C^1 only, every n >= 2): LPB2.FLocal_of_choiceInv2 ((i_2) => (ii')),
  LPB2.choiceInv_of_FLocal ((ii') => (i) for every m), LPB2.FLocal_of_behDiff / LPB2.behDiff_of_FLocal
  ((ii) <=> (ii')); LPB2.T223_core ((ii') <=> (iii), n >= 3, C^2), LPB2.FLocal_of_shannon,
  LPB2.F_eq_partial_Hhat (fidelity of F), framework results LPB2.foc, LPB2.foc_rev, LPB2.tangent_optimal.

Definitions and fidelity (CREDIT partB.tex lines 121-130, 186-190; note H9-note.tex lines 201-262, 1270-1378):
  * S n, Delta n, e, D, CkOnS as in T225_pairwise_state.lean (open simplex, closed simplex, e_w - e_v, the
    directional derivative D_{wv}H along e_w - e_v, "C^k on the open simplex" via an extension to an open
    neighbourhood; equivalent to the chart definition).
  * StrictConvexOn R (Delta n) H: strict convexity on the closed simplex (the UPS generator hypothesis, partB.tex
    line 125; continuity on Delta is not assumed).
  * ChoiceInv H m (property (i) for the action set Fin m): for every w, prior mu in S n, payoffs u, u', and optimal
    policies pi (for u) and pi' (for u') whose positive-weight posteriors are interior, with every action chosen
    (Pa pi a > 0), Pa pi a = Pa pi' a for all a, and u(a,w) = u'(a,w) for all a: Pr mu pi a w = Pr mu pi' a w for
    all a. (i) is "forall m, ChoiceInv H m"; (i_2) is ChoiceInv H 2.
  * BehStateDiff H (property (ii)): for every w ONE g_w : R^2 -> R with u(a,w) - u(b,w) = g_w(rev a w, rev b w)
    for every m, prior in S n, payoffs, optimal policy with interior posteriors, and chosen a, b.
  * FLocal H: F_w(x) depends on x in S n only through x_w (the note's (ii'), line 1311).
  * ShannonUpToAffine H: exists kappa > 0 and c with H x = kappa sum_w x_w log x_w + sum_w c_w x_w on S n (the
    note's (iii); constants are absorbed in c because sum_w x_w = 1).
  Behavioural framework (shared with the other LP-B2 files; CREDIT partB.tex lines 123-126; note H9-note.tex
  Section "First-order condition", lines 1270-1298):
  * Action sets are Fin m (any finite set, up to relabelling). Payoffs u : Fin m -> Fin n -> R.
  * Policy n m: a finite family (K atoms) of triples (weight p_k, posterior gamma_k, action act_k). A posterior may
    occur several times with different actions, so this represents exactly a finite-support distribution of
    posteriors together with a (mixed) action rule sigma(.|gamma); zero weights are allowed.
  * Feasible mu pi: p_k >= 0, sum p_k = 1, gamma_k in the closed simplex, sum p_k gamma_k = mu (pi in R(mu),
    Bayes plausibility). val H mu u pi = sum_k p_k (gamma_k . u_{act k}) - (sum_k p_k H(gamma_k) - H(mu)):
    expected payoff minus the UPS cost K_H. Optimal H mu u pi: feasible and val maximal among feasible policies.
  * Pr mu pi a w = mu_w^{-1} sum_{k: act k = a} p_k gamma_k(w) (the choice rule P(a|w)); Pa pi a = sum_{k: act k = a}
    p_k (= sum_w mu_w P(a|w) for feasible pi, lemma Pa_eq); rev mu pi a w = mu_w P(a|w)/P(a) (revealed posterior).
    "a chosen" is 0 < Pa pi a. "Optimal policy with interior posteriors" = optimal policy whose positive-weight
    posteriors lie in the open simplex S n (the note's "problem with interior optimal posteriors", line 1274).
  * F H w x := H x + sum_v x_v D_{wv}H(x); theorem F_eq_partial_Hhat (in T223_logit_shannon.lean) proves that this
    is the partial derivative d_w Hhat of the homogeneous extension, as in the paper.
  * Proved framework results: foc (note Lemma lem:foc3(1): at an optimum with interior posteriors there is theta
    with u_{act k} - F(gamma_k) = theta for every positive-weight atom), foc_rev (each chosen action has one
    posterior, equal to the revealed posterior, and u_a - F(gamma^a) = theta), tangent_optimal (lem:foc3(2):
    in the problem u_a = F(x^a) + eta with prior sum q_a x^a the canonical policy is optimal, and a feasible
    policy is optimal iff every positive-weight atom with action a has posterior x^a), two_point_problem
    (the two-action test problems used in the proofs). The FOC is proved directly by two perturbations of an
    optimal policy (moving two posteriors along e_w - e_v with the mean kept; moving weight between two atoms),
    not through the note's Lemma L:foc.

Proof route: (ii) <=> (ii') as in the note (lines 1319-1325), with the two-action problems of two_point_problem.
(ii') => (i): as in the note's n = 2 argument (lines 1333-1342), which works in every dimension: F_w(x) = a_w(x_w)
with a_w strictly increasing (lemma F_ray: F_w increases strictly along the ray from x towards the vertex e_w, by
the supporting inequality; this is the note's tangent argument), so gamma^a(w) = a_w^{-1}(u(a,w) - theta_w) and
sum_a P(a) gamma^a(w) = mu_w determines theta_w; hence P(a|w) = P(a) gamma^a(w)/mu_w is determined (the note
instead goes through (iii) for n >= 3). (i_2) => (ii'): Step 1 of the note (lines 1348-1353) with p = 1/2 and
y(z) = c - z; Step 2 is proved WITHOUT the countability argument: if D(z) = F_w(z) - F_w(c - z) took two values
on a slice {z_w = s}, the intermediate value theorem on the segment and on a slightly shifted segment (in the
slice z_w = s + delta) would give two points with the same D in different slices, contradicting Step 1. Step 3 of
the note (differentiation, which uses C^2) is replaced by the choice c = x + x': then D(x) = F_w(x) - F_w(x') and
D(x') = F_w(x') - F_w(x), so slice-constancy gives F_w(x) = F_w(x') directly. So (i_2) => (ii') needs only C^1.
(ii') => (iii) (C^2) follows the note (lines 1366-1377) in substance: F_w = a_w(x_w) gives D_{wv}H = a_w(x_w) -
a_v(x_v) (F_w - F_v = D_{wv}H), so H = sum_w phi_w(x_w) with phi_w' = a_w (separable_of_D_separable); Euler's
identity H = sum_w x_w F_w gives sum_w psi_w(x_w) = 0 with psi_w(s) = s a_w(s) - phi_w(s); differentiating along
e_w - e_v gives s a_w'(s) = t a_v'(t) for s, t > 0, s + t < 1 (replacing the Hessian-symmetry step); hence
s a_w'(s) = kappa, a_w = kappa log + c_w, H = kappa sum x log x + c.x, and kappa > 0 by strict convexity.
(iii) => (ii') is the computation of the note (line 1331). n = 2: one coordinate determines the point.

Not covered: Remark rem:Hr / Proposition 2.24 (claimed, unrefereed; not in the assigned list). Nothing of the
statement of Theorem 2.23 is left out. The file also carries shared infrastructure of the LP-B2 files (e.g. the
Theorem 2.15 and 2.25 lemmas), not used for Theorem 2.23.
-/
import Mathlib
open Finset

noncomputable section
namespace LPB2

variable {n : ℕ}

/-- closed simplex -/
def Δ (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ w, 0 ≤ x w) ∧ ∑ w, x w = 1}
/-- open (relative-interior) simplex -/
def S (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ w, 0 < x w) ∧ ∑ w, x w = 1}

/-- the direction `e_w - e_v` -/
def e (w v : Fin n) : Fin n → ℝ := Pi.single w 1 - Pi.single v 1

/-- `D_{wv} H (x)`: derivative of `H` along `e_w - e_v` at `x` -/
def D (H : (Fin n → ℝ) → ℝ) (w v : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => H (x + t • e w v)) 0

/-- `H` is `C^k` on the open simplex: it agrees on `S n` with a function that is `C^k`
on an open neighbourhood of `S n`. -/
def CkOnS (k : ℕ) (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ S n ⊆ U ∧
    ∃ G : (Fin n → ℝ) → ℝ, ContDiffOn ℝ k G U ∧ Set.EqOn H G (S n)

lemma sum_e (w v : Fin n) : ∑ u, e w v u = 0 := by
  simp [e, Finset.sum_sub_distrib]

lemma e_apply (w v u : Fin n) : e w v u = (if u = w then 1 else 0) - (if u = v then 1 else 0) := by
  simp [e, Pi.single_apply]

lemma e_self (w : Fin n) : e w w = 0 := by simp [e]

lemma e_sub (w v z : Fin n) : e w v = e w z - e v z := by
  simp [e]

/-- points of `S` near `x` along a zero-sum direction -/
lemma eventually_mem_S {x d : Fin n → ℝ} (hx : x ∈ S n) (hd : ∑ u, d u = 0) (s : ℝ)
    (hs : x + s • d ∈ S n) : ∀ᶠ t in nhds s, x + t • d ∈ S n := by
  have hpos : ∀ u, ∀ᶠ t in nhds s, 0 < x u + t * d u := by
    intro u
    have hc : Continuous (fun t : ℝ => x u + t * d u) := by fun_prop
    have h0 : 0 < x u + s * d u := by simpa using hs.1 u
    exact hc.continuousAt.eventually (lt_mem_nhds h0)
  filter_upwards [Filter.eventually_all.mpr hpos] with t ht
  refine ⟨fun u => by simpa using ht u, ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hd, hx.2]

lemma mem_S_line {x : Fin n → ℝ} (hx : x ∈ S n) (d : Fin n → ℝ) (hd : ∑ u, d u = 0) :
    ∀ᶠ t in nhds (0:ℝ), x + t • d ∈ S n :=
  eventually_mem_S hx hd 0 (by simpa using hx)

/-- On `S`, `D` is the Fréchet derivative of any `C^1` extension. -/
lemma D_eq_fderiv {H G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hG : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) (w v : Fin n) {x : Fin n → ℝ}
    (hx : x ∈ S n) : D H w v x = fderiv ℝ G x (e w v) := by
  have hGx : DifferentiableAt ℝ G x := hG.differentiableAt (hU.mem_nhds (hSU hx))
  have hline : HasDerivAt (fun t : ℝ => x + t • e w v) (e w v) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e w v)).const_add x
  have h1 : HasDerivAt (fun t : ℝ => G (x + t • e w v)) (fderiv ℝ G x (e w v)) 0 := by
    have hx0 : x + (0:ℝ) • e w v = x := by simp
    have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • e w v) := by rw [hx0]; exact hGx.hasFDerivAt
    exact hG0.comp_hasDerivAt (0:ℝ) hline
  have h2 : (fun t : ℝ => H (x + t • e w v)) =ᶠ[nhds 0] (fun t => G (x + t • e w v)) := by
    filter_upwards [mem_S_line hx (e w v) (sum_e w v)] with t ht
    exact hHG ht
  unfold D
  rw [h2.deriv_eq]; exact h1.deriv


/-! ### Points of the open simplex with prescribed coordinates -/

/-- prescribe the coordinates in `P` by `f`, spread the remaining mass equally on the rest -/
def fill (P : Finset (Fin n)) (f : Fin n → ℝ) : Fin n → ℝ :=
  fun u => if u ∈ P then f u else (1 - ∑ p ∈ P, f p) / ((n : ℝ) - P.card)

lemma fill_apply_of_mem {P : Finset (Fin n)} {f : Fin n → ℝ} {u : Fin n} (hu : u ∈ P) :
    fill P f u = f u := by simp [fill, hu]

lemma fill_mem {P : Finset (Fin n)} {f : Fin n → ℝ} (hcard : P.card < n)
    (hpos : ∀ p ∈ P, 0 < f p) (hsum : ∑ p ∈ P, f p < 1) : fill P f ∈ S n := by
  have hden : (0:ℝ) < (n:ℝ) - P.card := by
    have : (P.card : ℝ) < n := by exact_mod_cast hcard
    linarith
  refine ⟨fun u => ?_, ?_⟩
  · by_cases hu : u ∈ P
    · rw [fill_apply_of_mem hu]; exact hpos u hu
    · simp only [fill, hu, ite_false]
      exact div_pos (by linarith) hden
  · rw [← Finset.sum_add_sum_compl P]
    have h1 : ∑ i ∈ P, fill P f i = ∑ i ∈ P, f i :=
      Finset.sum_congr rfl (fun i hi => fill_apply_of_mem hi)
    have h2 : ∑ i ∈ Pᶜ, fill P f i = ∑ i ∈ Pᶜ, (1 - ∑ p ∈ P, f p) / ((n : ℝ) - P.card) :=
      Finset.sum_congr rfl (fun i hi => by
        have : i ∉ P := Finset.mem_compl.mp hi
        simp [fill, this])
    rw [h1, h2, Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hcard.le]
    field_simp
    ring

lemma sum_lt_one {x : Fin n → ℝ} (hx : x ∈ S n) (P : Finset (Fin n)) (hP : P.card < n) :
    ∑ p ∈ P, x p < 1 := by
  have hne : (Pᶜ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Finset.card_compl P
    rw [h, Fintype.card_fin] at this
    simp at this; omega
  have hpos : 0 < ∑ p ∈ Pᶜ, x p := Finset.sum_pos (fun i _ => hx.1 i) hne
  have := Finset.sum_add_sum_compl P x
  rw [hx.2] at this
  linarith

lemma exists_not_mem (P : Finset (Fin n)) (hP : P.card < n) : ∃ k, k ∉ P := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin n)) ⊆ P := fun k _ => h k
  have := Finset.card_le_card this
  simp at this; omega

/-- two prescribed coordinates -/
def p2 (w z : Fin n) (a d : ℝ) : Fin n → ℝ := fill {w, z} (fun u => if u = w then a else d)

lemma p2_w (w z : Fin n) (a d : ℝ) : p2 w z a d w = a := by
  simp [p2, fill_apply_of_mem (Finset.mem_insert_self w {z})]
lemma p2_z {w z : Fin n} (h : w ≠ z) (a d : ℝ) : p2 w z a d z = d := by
  rw [p2, fill_apply_of_mem (by simp)]; simp [Ne.symm h]
lemma p2_mem (hn : 3 ≤ n) {w z : Fin n} (h : w ≠ z) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (had : a + d < 1) : p2 w z a d ∈ S n := by
  apply fill_mem
  · rw [Finset.card_pair h]; omega
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp [ha, hd, Ne.symm h]
  · rw [Finset.sum_pair h]; simp [Ne.symm h]; linarith

/-- three prescribed coordinates -/
def p3 (w k z : Fin n) (a c d : ℝ) : Fin n → ℝ :=
  fill {w, k, z} (fun u => if u = w then a else if u = k then c else d)

lemma p3_w (w k z : Fin n) (a c d : ℝ) : p3 w k z a c d w = a := by
  rw [p3, fill_apply_of_mem (by simp)]; simp
lemma p3_k {w k z : Fin n} (hkw : k ≠ w) (a c d : ℝ) : p3 w k z a c d k = c := by
  rw [p3, fill_apply_of_mem (by simp)]; simp [hkw]
lemma p3_z {w k z : Fin n} (hzw : z ≠ w) (hzk : z ≠ k) (a c d : ℝ) : p3 w k z a c d z = d := by
  rw [p3, fill_apply_of_mem (by simp)]; simp [hzw, hzk]
lemma p3_mem (hn : 4 ≤ n) {w k z : Fin n} (hkw : k ≠ w) (hzw : z ≠ w) (hzk : z ≠ k) {a c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hs : a + c + d < 1) : p3 w k z a c d ∈ S n := by
  have hwk : w ∉ ({k, z} : Finset (Fin n)) := by simp [Ne.symm hkw, Ne.symm hzw]
  have hcard : ({w, k, z} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem hwk, Finset.card_pair (Ne.symm hzk)]
  apply fill_mem
  · omega
  · intro p hp; simp at hp
    rcases hp with rfl | rfl | rfl
    · simp [ha]
    · simp [hkw, hc]
    · simp [hzw, hzk, hd]
  · rw [Finset.sum_insert hwk, Finset.sum_pair (Ne.symm hzk)]
    simp [hkw, hzw, hzk]; linarith


/-! ### The Sincov-type functional equation on the open simplex (pure algebra) -/

lemma pair_sum_lt_one (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ S n) {w z : Fin n} (h : w ≠ z) :
    x w + x z < 1 := by
  have := sum_lt_one hx {w, z} (by rw [Finset.card_pair h]; omega)
  rwa [Finset.sum_pair h] at this

/-- **Algebraic core.** Let `n ≥ 4` and let `Df w v x` be defined for `x ∈ S n`, additive in the
sense `Df w v = Df w z - Df v z`, and such that `Df w v x` depends on `x` only through
`(x w, x v)`. Then `Df w v x = α w (x w) - α v (x v)` for some functions `α`. -/
theorem sincov (hn : 4 ≤ n) (Df : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hlin : ∀ x ∈ S n, ∀ w v z, Df w v x = Df w z x - Df v z x)
    (hI : ∀ w v, w ≠ v → ∀ x ∈ S n, ∀ y ∈ S n, x w = y w → x v = y v → Df w v x = Df w v y) :
    ∃ α : Fin n → ℝ → ℝ, ∀ x ∈ S n, ∀ w v, Df w v x = α w (x w) - α v (x v) := by
  have hn3 : 3 ≤ n := by omega
  set z : Fin n := ⟨0, by omega⟩ with hz
  set k0 : Fin n := ⟨1, by omega⟩ with hk0
  have hk0z : k0 ≠ z := by simp [hz, hk0, Fin.ext_iff]
  have hself : ∀ x ∈ S n, ∀ w, Df w w x = 0 := by
    intro x hx w; have := hlin x hx w w z; linarith
  -- ε
  let ε : Fin n → ℝ → ℝ → ℝ := fun w a d => Df w z (p2 w z a d)
  have F3 : ∀ x ∈ S n, ∀ w, w ≠ z → Df w z x = ε w (x w) (x z) := by
    intro x hx w hw
    apply hI w z hw x hx _ (p2_mem hn3 hw (hx.1 w) (hx.1 z) (pair_sum_lt_one hn3 hx hw))
    · rw [p2_w]
    · rw [p2_z hw]
  have F2 : ∀ w k, w ≠ z → k ≠ w → k ≠ z → ∀ a c d d' : ℝ, 0 < a → 0 < c → 0 < d → 0 < d' →
      a + c + d < 1 → a + c + d' < 1 → ε w a d - ε w a d' = ε k c d - ε k c d' := by
    intro w k hwz hkw hkz a c d d' ha hc hd hd' h1 h2
    have hx := p3_mem hn hkw (Ne.symm hwz) (Ne.symm hkz) ha hc hd h1
    have hx' := p3_mem hn hkw (Ne.symm hwz) (Ne.symm hkz) ha hc hd' h2
    have e1 := F3 _ hx w hwz
    have e2 := F3 _ hx k hkz
    have e3 := F3 _ hx' w hwz
    have e4 := F3 _ hx' k hkz
    rw [p3_w, p3_z (Ne.symm hwz) (Ne.symm hkz)] at e1 e3
    rw [p3_k hkw, p3_z (Ne.symm hwz) (Ne.symm hkz)] at e2 e4
    have l1 := hlin _ hx w k z
    have l2 := hlin _ hx' w k z
    have i1 := hI w k (Ne.symm hkw) _ hx _ hx' (by rw [p3_w, p3_w]) (by rw [p3_k hkw, p3_k hkw])
    linarith
  have L : ∀ w w', w ≠ z → w' ≠ z → ∀ a a' d d' : ℝ, 0 < a → 0 < a' → 0 < d → 0 < d' →
      a + d < 1 → a + d' < 1 → a' + d < 1 → a' + d' < 1 →
      ε w a d - ε w a d' = ε w' a' d - ε w' a' d' := by
    intro w w' hwz hw'z a a' d d' ha ha' hd hd' h1 h2 h3 h4
    obtain ⟨k, hk⟩ := exists_not_mem ({w, w', z} : Finset (Fin n))
      (lt_of_le_of_lt (Finset.card_le_three) (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨hkw, hkw', hkz⟩ := hk
    set c := min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) / 2 with hc
    have hc0 : 0 < c := by
      simp only [hc]; apply half_pos
      exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    have m1 : min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) ≤ 1 - a - d :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have m2 : min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) ≤ 1 - a - d' :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have m3 : min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) ≤ 1 - a' - d :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have m4 : min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) ≤ 1 - a' - d' :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have r1 := F2 w k hwz hkw hkz a c d d' ha hc0 hd hd' (by linarith) (by linarith)
    have r2 := F2 w' k hw'z hkw' hkz a' c d d' ha' hc0 hd hd' (by linarith) (by linarith)
    linarith
  -- β
  let c0 : ℝ → ℝ := fun d => min (1 - d) (1/2) / 2
  have c0_pos : ∀ d, d < 1 → 0 < c0 d := fun d hd => half_pos (lt_min (by linarith) (by norm_num))
  have c0_le1 : ∀ d, d < 1 → c0 d + d < 1 := by
    intro d h
    have : min (1 - d) (1/2) ≤ 1 - d := min_le_left _ _
    show min (1 - d) (1/2) / 2 + d < 1
    have : 0 < min (1 - d) (1/2) := lt_min (by linarith) (by norm_num)
    linarith
  have c0_le2 : ∀ d, c0 d + 1/2 < 1 := by
    intro d
    have h2 : min (1 - d) (1/2) ≤ 1/2 := min_le_right _ _
    show min (1 - d) (1/2) / 2 + 1/2 < 1
    linarith
  let β : ℝ → ℝ := fun d => ε k0 (c0 d) d - ε k0 (c0 d) (1/2)
  have Lβ2 : ∀ w, w ≠ z → ∀ a d d' : ℝ, 0 < a → 0 < d → 0 < d' → a + d < 1 → a + d' < 1 →
      ε w a d - ε w a d' = β d - β d' := by
    intro w hwz a d d' ha hd hd' h1 h2
    set c := min (c0 d) (c0 d') with hc
    have hd1 : d < 1 := by linarith
    have hd1' : d' < 1 := by linarith
    have hc0 : 0 < c := lt_min (c0_pos d hd1) (c0_pos d' hd1')
    have hcd : c + d < 1 := by have := c0_le1 d hd1; have : c ≤ c0 d := min_le_left _ _; linarith
    have hcd' : c + d' < 1 := by have := c0_le1 d' hd1'; have : c ≤ c0 d' := min_le_right _ _; linarith
    have hch : c + 1/2 < 1 := by have := c0_le2 d; have : c ≤ c0 d := min_le_left _ _; linarith
    have r1 := L w k0 hwz hk0z a c d d' ha hc0 hd hd' h1 h2 hcd hcd'
    have r2 := L k0 k0 hk0z hk0z (c0 d) c d (1/2) (c0_pos d hd1) hc0 hd (by norm_num)
      (c0_le1 d hd1) (c0_le2 d) hcd hch
    have r3 := L k0 k0 hk0z hk0z (c0 d') c d' (1/2) (c0_pos d' hd1') hc0 hd' (by norm_num)
      (c0_le1 d' hd1') (c0_le2 d') hcd' hch
    show _ = (ε k0 (c0 d) d - ε k0 (c0 d) (1/2)) - (ε k0 (c0 d') d' - ε k0 (c0 d') (1/2))
    linarith
  -- α
  let α : Fin n → ℝ → ℝ := fun w a => if w = z then -β a else ε w a ((1 - a)/2) - β ((1 - a)/2)
  have Lα : ∀ x ∈ S n, ∀ w, Df w z x = α w (x w) - α z (x z) := by
    intro x hx w
    by_cases hwz : w = z
    · subst hwz; rw [hself x hx]; ring
    · have h1 := F3 x hx w hwz
      have hxw := hx.1 w
      have hs := pair_sum_lt_one hn3 hx hwz
      have hxz := hx.1 z
      have h2 := Lβ2 w hwz (x w) (x z) ((1 - x w)/2) hxw (hx.1 z) (by linarith) hs (by linarith)
      simp only [α, hwz, ite_true, ite_false]
      linarith
  refine ⟨α, fun x hx w v => ?_⟩
  rw [hlin x hx w v z, Lα x hx w, Lα x hx v]; ring


/-! ### Calculus part -/

lemma clm_decomp (L : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) (hh : ∑ u, h u = 0) (z : Fin n) :
    L h = ∑ w, h w * L (e w z) := by
  have h1 : h = ∑ w, h w • (Pi.single w (1:ℝ) : Fin n → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single h]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← Pi.single_smul]; simp
  have h2 : ∑ w, h w * L (e w z) = ∑ w, h w * L (Pi.single w 1) - (∑ w, h w) * L (Pi.single z 1) := by
    simp only [e, map_sub, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [h2, hh, zero_mul, sub_zero]
  conv_lhs => rw [h1]
  simp [map_sum]

lemma coord_lt_one (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ S n) (w : Fin n) : x w < 1 := by
  have := sum_lt_one hx {w} (by simp; omega)
  simpa using this

lemma segment_mem {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    x + t • (y - x) ∈ S n := by
  refine ⟨fun u => ?_, ?_⟩
  · have h1 := hx.1 u; have h2 := hy.1 u
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have : x u + t * (y u - x u) = (1 - t) * x u + t * y u := by ring
    rw [this]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simpa using h1
    · have : 0 ≤ 1 - t := by linarith [ht.2]
      positivity
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx.2, hy.2]

/-- **Separability from a separable derivative.** If `H` is `C^1` on the open simplex and
`D_{wv} H (x) = α w (x w) - α v (x v)` on `S n`, then `H = ∑_w φ_w (x_w)` on `S n`, with
`φ_w' = α_w` on `(0,1)`. -/
theorem separable_of_D_separable (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hreg : CkOnS 1 H)
    (α : Fin n → ℝ → ℝ) (hα : ∀ x ∈ S n, ∀ w v, D H w v x = α w (x w) - α v (x v)) :
    ∃ φ : Fin n → ℝ → ℝ, (∀ w, ∀ a ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (φ w) (α w a) a) ∧
      ∀ x ∈ S n, H x = ∑ w, φ w (x w) := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  have hD : ∀ w v, ∀ x ∈ S n, D H w v x = fderiv ℝ G x (e w v) :=
    fun w v x hx => D_eq_fderiv hU hSU hGd hHG w v hx
  -- continuity of α
  have hcont : ∀ w, ContinuousOn (α w) (Set.Ioo 0 1) := by
    intro w
    apply continuousOn_of_forall_continuousAt
    intro a0 ha0
    obtain ⟨v, hv⟩ := exists_not_mem ({w} : Finset (Fin n)) (by simp; omega)
    obtain ⟨u, hu⟩ := exists_not_mem ({w, v} : Finset (Fin n))
      (lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_singleton] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have hvw : w ≠ v := Ne.symm hv
    set b := (1 - a0) / 2 with hb
    have hx0 : p2 w v a0 b ∈ S n := p2_mem hn hvw ha0.1 (by simp only [hb]; linarith [ha0.2])
      (by simp only [hb]; linarith [ha0.2])
    set x0 := p2 w v a0 b with hx0def
    let q : ℝ → (Fin n → ℝ) := fun a => x0 + (a - a0) • e w u
    have hq_cont : Continuous q := by fun_prop
    have hq0 : q a0 = x0 := by simp [q]
    have hqw : ∀ a, q a w = a := by
      intro a; simp [q, x0, p2_w, e_apply, Ne.symm hu.1]
    have hqv : ∀ a, q a v = b := by
      intro a; simp [q, x0, p2_z hvw, e_apply, hvw.symm, Ne.symm hu.2]
    have hqS : ∀ᶠ a in nhds a0, q a ∈ S n := by
      have ht : Filter.Tendsto (fun a : ℝ => a - a0) (nhds a0) (nhds 0) := by
        have : Filter.Tendsto (fun a : ℝ => a - a0) (nhds a0) (nhds (a0 - a0)) :=
          (continuous_id.sub continuous_const).continuousAt
        simpa using this
      exact ht.eventually (mem_S_line hx0 (e w u) (sum_e w u))
    have hF : ContinuousOn (fun x => fderiv ℝ G x (e w v)) U :=
      (hG.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    have hFa : ContinuousAt (fun a => fderiv ℝ G (q a) (e w v) + α v b) a0 := by
      apply ContinuousAt.add _ continuousAt_const
      have h1 : ContinuousAt (fun x => fderiv ℝ G x (e w v)) (q a0) := by
        rw [hq0]; exact hF.continuousAt (hU.mem_nhds (hSU hx0))
      exact h1.comp hq_cont.continuousAt
    apply hFa.congr
    filter_upwards [hqS] with a ha
    have := hα (q a) ha w v
    rw [hqw, hqv, hD w v _ ha] at this
    linarith
  -- antiderivatives
  let φ : Fin n → ℝ → ℝ := fun w a => ∫ s in (1/2:ℝ)..a, α w s
  have hφ : ∀ w, ∀ a ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (φ w) (α w a) a := by
    intro w a ha
    have hsub : Set.uIcc (1/2:ℝ) a ⊆ Set.Ioo 0 1 := by
      intro s hs
      rcases Set.mem_uIcc.mp hs with h | h
      · exact ⟨by linarith [h.1], by linarith [h.2, ha.2]⟩
      · exact ⟨by linarith [h.1, ha.1], by linarith [h.2]⟩
    exact intervalIntegral.integral_hasDerivAt_right ((hcont w).mono hsub).intervalIntegrable
      ((hcont w).stronglyMeasurableAtFilter isOpen_Ioo a ha)
      ((hcont w).continuousAt (isOpen_Ioo.mem_nhds ha))
  -- G - ∑ φ is constant on S
  let g : (Fin n → ℝ) → ℝ := fun x => G x - ∑ w, φ w (x w)
  have hgconst : ∀ x ∈ S n, ∀ y ∈ S n, g y = g x := by
    intro x hx y hy
    let c : ℝ → (Fin n → ℝ) := fun t => x + t • (y - x)
    have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun t => g (c t)) 0 t := by
      intro t ht
      have hp : c t ∈ S n := segment_mem hx hy ht
      have hline : HasDerivAt c (y - x) t := by
        have := ((hasDerivAt_id t).smul_const (y - x)).const_add x
        simpa only [id, one_smul] using this
      have h1 : HasDerivAt (fun t => G (c t)) (fderiv ℝ G (c t) (y - x)) t :=
        ((hGd.differentiableAt (hU.mem_nhds (hSU hp))).hasFDerivAt).comp_hasDerivAt t hline
      have h2 : ∀ w ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun t => φ w (c t w)) (α w (c t w) * (y w - x w)) t := by
        intro w _
        have hcw : HasDerivAt (fun t => c t w) (y w - x w) t := by
          have : HasDerivAt (fun t : ℝ => x w + t * (y w - x w)) (y w - x w) t := by
            simpa using ((hasDerivAt_id t).mul_const (y w - x w)).const_add (x w)
          simpa [c] using this
        have hmem : c t w ∈ Set.Ioo (0:ℝ) 1 := ⟨hp.1 w, coord_lt_one (by omega) hp w⟩
        exact (hφ w _ hmem).comp t hcw
      have h3 := h1.sub (HasDerivAt.fun_sum h2)
      have hval : fderiv ℝ G (c t) (y - x) - ∑ w, α w (c t w) * (y w - x w) = 0 := by
        have hz : ∑ u, (y - x) u = 0 := by
          simp [Finset.sum_sub_distrib, hx.2, hy.2]
        rw [clm_decomp _ (y - x) hz ⟨0, by omega⟩]
        have : ∀ w, (y - x) w * fderiv ℝ G (c t) (e w ⟨0, by omega⟩) =
            (y w - x w) * α w (c t w) - (y w - x w) * α ⟨0, by omega⟩ (c t ⟨0, by omega⟩) := by
          intro w
          rw [← hD w _ _ hp, hα _ hp]; simp [mul_sub]
        rw [Finset.sum_congr rfl (fun w _ => this w), Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hz' : ∑ w, (y w - x w) = 0 := by simpa using hz
        rw [hz', zero_mul, sub_zero, ← Finset.sum_sub_distrib]
        simp [mul_comm]
      rw [hval] at h3
      exact h3
    have hc := constant_of_has_deriv_right_zero (f := fun t => g (c t)) (a := 0) (b := 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 ⟨by norm_num, le_rfl⟩
    simpa [c] using hc
  -- conclusion
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 ∈ S n := ⟨p2 ⟨0, by omega⟩ ⟨1, by omega⟩ (1/3) (1/3),
    p2_mem hn (by simp [Fin.ext_iff]) (by norm_num) (by norm_num) (by norm_num)⟩
  set C := g x1
  let z0 : Fin n := ⟨0, by omega⟩
  refine ⟨fun w a => φ w a + if w = z0 then C else 0, fun w a ha => ?_, fun x hx => ?_⟩
  · exact (hφ w a ha).add_const _
  · rw [hHG hx]
    have := hgconst x1 hx1 x hx
    simp only [g] at this
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    simp only [C, g]
    linarith


/-! ### Theorem 2.23: analytic core -/

lemma hlin_of_C1 {H : (Fin n → ℝ) → ℝ} (hreg : CkOnS 1 H) :
    ∀ x ∈ S n, ∀ w v z, D H w v x = D H w z x - D H v z x := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  intro x hx w v z
  rw [D_eq_fderiv hU hSU hGd hHG w v hx, D_eq_fderiv hU hSU hGd hHG w z hx,
    D_eq_fderiv hU hSU hGd hHG v z hx, e_sub w v z, map_sub]

lemma D_self {H : (Fin n → ℝ) → ℝ} (w : Fin n) (x : Fin n → ℝ) : D H w w x = 0 := by
  simp [D, e_self]

lemma sum_mul_e (c : Fin n → ℝ) (w v : Fin n) : ∑ u, c u * e w v u = c w - c v := by
  simp [e_apply, mul_sub, Finset.sum_sub_distrib]


/-! ### Points with prescribed ratios, convexity of `S`, monotonicity of `D` -/

/-- normalisation of a vector with positive sum -/
def nrm (y : Fin n → ℝ) : Fin n → ℝ := (∑ u, y u)⁻¹ • y

lemma nrm_mem (hn : 1 ≤ n) {y : Fin n → ℝ} (hy : ∀ u, 0 < y u) : nrm y ∈ S n := by
  have hs : 0 < ∑ u, y u := Finset.sum_pos (fun u _ => hy u) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨fun u => ?_, ?_⟩
  · simp only [nrm, Pi.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr hs) (hy u)
  · simp only [nrm, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs.ne'

lemma nrm_ratio (y : Fin n → ℝ) (hy : ∑ u, y u ≠ 0) (i j : Fin n) : nrm y i / nrm y j = y i / y j := by
  simp only [nrm, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero hy)

/-- the vector with coordinate `i` equal to `r` and all others `1` -/
def yr (i : Fin n) (r : ℝ) : Fin n → ℝ := 1 + (r - 1) • Pi.single i 1

lemma yr_apply (i u : Fin n) (r : ℝ) : yr i r u = if u = i then r else 1 := by
  by_cases h : u = i
  · subst h; simp [yr]
  · simp [yr, Pi.single_apply, h]

lemma yr_pos (i : Fin n) {r : ℝ} (hr : 0 < r) (u : Fin n) : 0 < yr i r u := by
  rw [yr_apply]; split_ifs <;> linarith

lemma convex_S (n : ℕ) : Convex ℝ (S n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hx.1 w; have h2 := hy.1 w
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp at hab; subst hab; simpa using h2
    · have := mul_pos h h1; have := mul_nonneg hb h2.le; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2]
    linarith

/-- the derivative along a line through a point of `S`, for a `C^1` extension -/
lemma hasDerivAt_line {H G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hG : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) {x d : Fin n → ℝ} (hx : x ∈ S n)
    (hd : ∑ u, d u = 0) : HasDerivAt (fun t : ℝ => H (x + t • d)) (fderiv ℝ G x d) 0 := by
  have hGx : DifferentiableAt ℝ G x := hG.differentiableAt (hU.mem_nhds (hSU hx))
  have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
  have hx0 : x + (0:ℝ) • d = x := by simp
  have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • d) := by rw [hx0]; exact hGx.hasFDerivAt
  have h1 := hG0.comp_hasDerivAt (0:ℝ) hline
  apply h1.congr_of_eventuallyEq
  filter_upwards [mem_S_line hx d hd] with t ht
  exact hHG ht

lemma line_comb (x d : Fin n → ℝ) (a b s1 s2 : ℝ) (hab : a + b = 1) :
    a • (x + s1 • d) + b • (x + s2 • d) = x + (a • s1 + b • s2) • d := by
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this; ring

/-- **Lemma L:mono**: under strict convexity, `D_{ij}H` is strictly increasing along `e_i - e_j`. -/
lemma D_strictMono {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    {x : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) {s1 s2 : ℝ}
    (h1 : x + s1 • e i j ∈ S n) (h2 : x + s2 • e i j ∈ S n) (hs : s1 < s2) :
    D H i j (x + s1 • e i j) < D H i j (x + s2 • e i j) := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  set I : Set ℝ := {s | x + s • e i j ∈ S n} with hI
  let f : ℝ → ℝ := fun s => H (x + s • e i j)
  have hconvI : Convex ℝ I := by
    intro s1 hs1 s2 hs2 a b ha hb hab
    have := convex_S n hs1 hs2 ha hb hab
    show x + (a • s1 + b • s2) • e i j ∈ S n
    rwa [line_comb x (e i j) a b s1 s2 hab] at this
  have hfconv : StrictConvexOn ℝ I f := by
    refine ⟨hconvI, ?_⟩
    intro s1 hs1 s2 hs2 hne a b ha hb hab
    have hSΔ : ∀ p ∈ S n, p ∈ Δ n := fun p hp => ⟨fun w => (hp.1 w).le, hp.2⟩
    have hp : x + s1 • e i j ≠ x + s2 • e i j := by
      intro h
      have := congrFun h i
      simp [e_apply, hij] at this
      exact hne this
    have := hconv.2 (hSΔ _ hs1) (hSΔ _ hs2) hp ha hb hab
    rw [line_comb x (e i j) a b s1 s2 hab] at this
    exact this
  have hderiv : ∀ s ∈ I, HasDerivAt f (D H i j (x + s • e i j)) s := by
    intro s hs
    have h := hasDerivAt_line hU hSU hGd hHG hs (sum_e i j)
    rw [← D_eq_fderiv hU hSU hGd hHG i j hs] at h
    rw [show (0:ℝ) = s - s from (sub_self s).symm] at h
    have h' := h.comp_sub_const s s
    convert h' using 1
    funext u
    simp only [f, Function.comp]
    congr 1
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hmono := hfconv.strictMonoOn_deriv (fun s hs => (hderiv s hs).differentiableAt)
  have := hmono h1 h2 hs
  rwa [(hderiv s1 h1).deriv, (hderiv s2 h2).deriv] at this


/-! ### Lemma L:int under `C^2` -/

lemma sum_yr (i : Fin n) (r : ℝ) : ∑ u, yr i r u = r + (n - 1) := by
  simp only [yr, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp; ring

lemma yr_ratio {i j : Fin n} (hij : i ≠ j) (r : ℝ) : yr i r i / yr i r j = r := by
  rw [yr_apply, yr_apply]; simp [Ne.symm hij]

/-- **Lemma L:int, specialised to `C^2`.** If `D_{ij}H = φ(γ_i/γ_j)` and `D_{jk}H = ψ(γ_j/γ_k)` on the open
simplex, then `φ` and `ψ` are `κ log + const` with one `κ`. -/
theorem logform_of_two_pairs (hn : 3 ≤ n) {H : (Fin n → ℝ) → ℝ} (hreg : CkOnS 2 H) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {φ ψ : ℝ → ℝ}
    (hφ : ∀ x ∈ S n, D H i j x = φ (x i / x j)) (hψ : ∀ x ∈ S n, D H j k x = ψ (x j / x k)) :
    ∃ κ c1 c2 : ℝ, (∀ r, 0 < r → φ r = κ * Real.log r + c1) ∧ (∀ r, 0 < r → ψ r = κ * Real.log r + c2) := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hG1 : ContDiffOn ℝ 1 G U := hG.of_le (by norm_num)
  have hGd : DifferentiableOn ℝ G U := hG1.differentiableOn (by norm_num)
  have hD : ∀ w v, ∀ x ∈ S n, D H w v x = fderiv ℝ G x (e w v) :=
    fun w v x hx => D_eq_fderiv hU hSU hGd hHG w v hx
  have hfd : DifferentiableOn ℝ (fderiv ℝ G) U :=
    (hG.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hn1 : 1 ≤ n := by omega
  -- differentiability of a function of a ratio
  have hdiff : ∀ (a b : Fin n), a ≠ b → ∀ χ : ℝ → ℝ, (∀ x ∈ S n, D H a b x = χ (x a / x b)) →
      ∀ r, 0 < r → DifferentiableAt ℝ χ r := by
    intro a b hab χ hχ r0 hr0
    let q : ℝ → (Fin n → ℝ) := fun r => nrm (yr a r)
    have hsum_ne : ∀ r, 0 < r → ∑ u, yr a r u ≠ 0 := by
      intro r hr; rw [sum_yr]
      have : (1:ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hq_mem : ∀ r, 0 < r → q r ∈ S n := fun r hr => nrm_mem hn1 (yr_pos a hr)
    have hq_ratio : ∀ r, 0 < r → q r a / q r b = r := by
      intro r hr; simp only [q]; rw [nrm_ratio _ (hsum_ne r hr), yr_ratio hab]
    have hq_d : DifferentiableAt ℝ q r0 := by
      have h1 : DifferentiableAt ℝ (fun r => ∑ u, yr a r u) r0 := by
        have : (fun r => ∑ u, yr a r u) = fun r => r + ((n:ℝ) - 1) := by funext r; exact sum_yr a r
        rw [this]; fun_prop
      have h2 : DifferentiableAt ℝ (fun r => yr a r) r0 := by unfold yr; fun_prop
      exact (h1.inv (hsum_ne r0 hr0)).smul h2
    have hcomp : DifferentiableAt ℝ (fun r => fderiv ℝ G (q r) (e a b)) r0 := by
      have : DifferentiableAt ℝ (fun x => fderiv ℝ G x (e a b)) (q r0) :=
        (hfd.differentiableAt (hU.mem_nhds (hSU (hq_mem r0 hr0)))).clm_apply (differentiableAt_const _)
      exact this.comp r0 hq_d
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr0] with r hr
    rw [← hD a b _ (hq_mem r hr), hχ _ (hq_mem r hr), hq_ratio r hr]
  -- mixed second derivatives
  have hmixed : ∀ x ∈ S n, (x i / x j) * deriv φ (x i / x j) = (x j / x k) * deriv ψ (x j / x k) := by
    intro x hx
    have hxi := hx.1 i; have hxj := hx.1 j; have hxk := hx.1 k
    have hxU : x ∈ U := hSU hx
    have hsym : IsSymmSndFDerivAt ℝ G x :=
      (hG.contDiffAt (hU.mem_nhds hxU)).isSymmSndFDerivAt (by simp)
    have hfdx : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) x :=
      (hfd.differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
    -- A: along e_jk, of D_ij
    have hA1 : HasDerivAt (fun t : ℝ => fderiv ℝ G (x + t • e j k) (e i j))
        (fderiv ℝ (fderiv ℝ G) x (e j k) (e i j)) 0 := by
      have hline : HasDerivAt (fun t : ℝ => x + t • e j k) (e j k) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e j k)).const_add x
      have hx0 : x + (0:ℝ) • e j k = x := by simp
      have hf0 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) (x + (0:ℝ) • e j k) := by
        rw [hx0]; exact hfdx
      have := (hf0.comp_hasDerivAt (0:ℝ) hline)
      exact this.clm_apply (hasDerivAt_const (0:ℝ) (e i j)) |>.congr_deriv (by simp)
    have hA2 : HasDerivAt (fun t : ℝ => φ (x i / (x j + t)))
        (deriv φ (x i / x j) * (-(x i) / (x j)^2)) 0 := by
      have hin : HasDerivAt (fun t : ℝ => x i / (x j + t)) (-(x i) / (x j)^2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x j + t) 1 0 := by
          simpa using (hasDerivAt_id (0:ℝ)).const_add (x j)
        have := (hasDerivAt_const (0:ℝ) (x i)).div h1 (by simp; exact hxj.ne')
        convert this using 1; simp
      have hφd := (hdiff i j hij φ hφ (x i / x j) (div_pos hxi hxj)).hasDerivAt
      have hφd' : HasDerivAt φ (deriv φ (x i / x j)) (x i / (x j + 0)) := by simpa using hφd
      exact hφd'.comp (0:ℝ) hin
    have hAeq : (fun t : ℝ => fderiv ℝ G (x + t • e j k) (e i j)) =ᶠ[nhds 0]
        (fun t : ℝ => φ (x i / (x j + t))) := by
      filter_upwards [mem_S_line hx (e j k) (sum_e j k)] with t ht
      rw [← hD i j _ ht, hφ _ ht]
      simp [e_apply, hij, hik, hjk, Ne.symm hij, Ne.symm hjk]
    have hA := (hA1.congr_of_eventuallyEq hAeq.symm).unique hA2
    -- careful: hA1 is about the G-function; we transport hA2 to it
    -- B: along e_ij, of D_jk
    have hB1 : HasDerivAt (fun t : ℝ => fderiv ℝ G (x + t • e i j) (e j k))
        (fderiv ℝ (fderiv ℝ G) x (e i j) (e j k)) 0 := by
      have hline : HasDerivAt (fun t : ℝ => x + t • e i j) (e i j) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e i j)).const_add x
      have hx0 : x + (0:ℝ) • e i j = x := by simp
      have hf0 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) (x + (0:ℝ) • e i j) := by
        rw [hx0]; exact hfdx
      have := (hf0.comp_hasDerivAt (0:ℝ) hline)
      exact this.clm_apply (hasDerivAt_const (0:ℝ) (e j k)) |>.congr_deriv (by simp)
    have hB2 : HasDerivAt (fun t : ℝ => ψ ((x j - t) / x k))
        (deriv ψ (x j / x k) * (-1 / x k)) 0 := by
      have hin : HasDerivAt (fun t : ℝ => (x j - t) / x k) (-1 / x k) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x j - t) (-1) 0 := by
          simpa using (hasDerivAt_id (0:ℝ)).const_sub (x j)
        exact h1.div_const (x k)
      have hψd := (hdiff j k hjk ψ hψ (x j / x k) (div_pos hxj hxk)).hasDerivAt
      have hψd' : HasDerivAt ψ (deriv ψ (x j / x k)) ((x j - 0) / x k) := by simpa using hψd
      exact hψd'.comp (0:ℝ) hin
    have hBeq : (fun t : ℝ => fderiv ℝ G (x + t • e i j) (e j k)) =ᶠ[nhds 0]
        (fun t : ℝ => ψ ((x j - t) / x k)) := by
      filter_upwards [mem_S_line hx (e i j) (sum_e i j)] with t ht
      rw [← hD j k _ ht, hψ _ ht]
      simp [e_apply, hij, hik, hjk, Ne.symm hij, Ne.symm hjk, Ne.symm hik, sub_eq_add_neg]
    have hB := (hB1.congr_of_eventuallyEq hBeq.symm).unique hB2
    have hS := hsym (e j k) (e i j)
    -- combine
    have key : deriv φ (x i / x j) * (-(x i) / (x j)^2) = deriv ψ (x j / x k) * (-1 / x k) := by
      rw [← hA, ← hB, hS]
    have hxj0 : x j ≠ 0 := hxj.ne'
    have hxk0 : x k ≠ 0 := hxk.ne'
    field_simp at key
    field_simp
    linarith
  -- separate variables
  have hsep : ∀ r ρ : ℝ, 0 < r → 0 < ρ → r * deriv φ r = ρ * deriv ψ ρ := by
    intro r ρ hr hρ
    let y : Fin n → ℝ := 1 + (r * ρ - 1) • Pi.single i 1 + (ρ - 1) • Pi.single j 1
    have hyi : y i = r * ρ := by simp [y, Pi.single_apply, hij]
    have hyj : y j = ρ := by simp [y, Pi.single_apply, Ne.symm hij]
    have hyk : y k = 1 := by simp [y, Pi.single_apply, Ne.symm hik, Ne.symm hjk]
    have hypos : ∀ u, 0 < y u := by
      intro u
      by_cases hu : u = i
      · subst hu; rw [hyi]; positivity
      · by_cases hu' : u = j
        · subst hu'; rw [hyj]; exact hρ
        · simp [y, Pi.single_apply, hu, hu']
    have hs : ∑ u, y u ≠ 0 :=
      (Finset.sum_pos (fun u _ => hypos u) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).ne'
    have hx := nrm_mem hn1 hypos
    have h := hmixed _ hx
    rw [nrm_ratio y hs, nrm_ratio y hs, hyi, hyj, hyk] at h
    have e1 : r * ρ / ρ = r := by field_simp
    rw [e1, div_one] at h
    exact h
  set κ := deriv φ 1 with hκ
  have hφ' : ∀ r, 0 < r → r * deriv φ r = κ := by
    intro r hr
    rw [hsep r 1 hr one_pos, ← hsep 1 1 one_pos one_pos]; ring
  have hψ' : ∀ ρ, 0 < ρ → ρ * deriv ψ ρ = κ := by
    intro ρ hρ
    rw [← hsep 1 ρ one_pos hρ]; ring
  have hint : ∀ χ : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ χ r) →
      (∀ r, 0 < r → r * deriv χ r = κ) → ∀ r, 0 < r → χ r = κ * Real.log r + χ 1 := by
    intro χ hχd hχ r hr
    let g : ℝ → ℝ := fun s => χ s - κ * Real.log s
    have hgd : ∀ s ∈ Set.Ioi (0:ℝ), HasDerivAt g 0 s := by
      intro s hs
      have h1 := (hχd s hs).hasDerivAt.sub ((Real.hasDerivAt_log (ne_of_gt hs)).const_mul κ)
      have h2 : deriv χ s - κ * s⁻¹ = 0 := by
        have := hχ s hs
        have hs0 : s ≠ 0 := ne_of_gt hs
        rw [← this]; field_simp; ring
      rw [h2] at h1; exact h1
    have := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (fun y hy => (hgd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hgd y hy).deriv) (show r ∈ Set.Ioi (0:ℝ) from hr) (Set.mem_Ioi.mpr one_pos)
    simp only [g, Real.log_one, mul_zero, sub_zero] at this
    linarith
  refine ⟨κ, φ 1, ψ 1, hint φ (hdiff i j hij φ hφ) hφ', hint ψ (hdiff j k hjk ψ hψ) hψ'⟩


/-! ### Theorem 2.15 -/

lemma D_anti {H : (Fin n → ℝ) → ℝ} (hlin : ∀ x ∈ S n, ∀ w v z, D H w v x = D H w z x - D H v z x)
    {x : Fin n → ℝ} (hx : x ∈ S n) (w v : Fin n) : D H v w x = - D H w v x := by
  have := hlin x hx v w v; rw [D_self] at this; linarith

/-- uniqueness of a log-affine representation -/
lemma logaffine_unique (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) {κ1 c1 κ2 c2 : ℝ}
    (h : ∀ x ∈ S n, κ1 * Real.log (x a / x b) + c1 = κ2 * Real.log (x a / x b) + c2) :
    κ1 = κ2 ∧ c1 = c2 := by
  have hn1 : 1 ≤ n := by omega
  have hs : ∀ r, 0 < r → ∑ u, yr a r u ≠ 0 := by
    intro r hr; rw [sum_yr]
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := h _ (nrm_mem hn1 (yr_pos a one_pos))
  have h2 := h _ (nrm_mem hn1 (yr_pos a two_pos))
  rw [nrm_ratio _ (hs 1 one_pos), yr_ratio hab] at h1
  rw [nrm_ratio _ (hs 2 two_pos), yr_ratio hab] at h2
  simp only [Real.log_one, mul_zero, zero_add] at h1
  have hl : Real.log 2 ≠ 0 := by positivity
  refine ⟨?_, h1⟩
  have : (κ1 - κ2) * Real.log 2 = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hl

/-- **Theorem 2.15 (1), analytic form, `C^2`.** Two overlapping pairs whose `D`'s are functions of the
ratio force `κ log + const` with one `κ > 0`, and then `D_{ik}H` is a function of `γ_i/γ_k`. -/
theorem T215_part1 (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {φ ψ : ℝ → ℝ}
    (hφ : ∀ x ∈ S n, D H i j x = φ (x i / x j)) (hψ : ∀ x ∈ S n, D H j k x = ψ (x j / x k)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c1 c2 : ℝ, (∀ r, 0 < r → φ r = κ * Real.log r + c1) ∧
      (∀ r, 0 < r → ψ r = κ * Real.log r + c2) ∧
      ∀ x ∈ S n, D H i k x = κ * Real.log (x i / x k) + (c1 + c2) := by
  obtain ⟨κ, c1, c2, h1, h2⟩ := logform_of_two_pairs hn hreg hij hjk hik hφ hψ
  have hreg1 : CkOnS 1 H := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    exact ⟨U, hU, hSU, G, hG.of_le (by norm_num), hHG⟩
  have hlin := hlin_of_C1 hreg1
  refine ⟨κ, ?_, c1, c2, h1, h2, ?_⟩
  · -- κ > 0 from strict monotonicity of D_ij along e_ij
    by_contra hκ
    push Not at hκ
    have hn1 : 1 ≤ n := by omega
    have hx : nrm (1 : Fin n → ℝ) ∈ S n := nrm_mem hn1 (fun _ => one_pos)
    set x := nrm (1 : Fin n → ℝ)
    have hxij : x i = x j := by simp [x, nrm]
    have hxj := hx.1 j
    set s := x j / 3
    have hx2 : x + s • e i j ∈ S n := by
      refine ⟨fun u => ?_, ?_⟩
      · by_cases hu : u = i
        · subst hu; simp [e_apply, hij, s]; have := hx.1 u; positivity
        · by_cases hu' : u = j
          · subst hu'; simp [e_apply, Ne.symm hij, s]; linarith
          · simp [e_apply, hu, hu']; exact hx.1 u
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_e, hx.2]
    have hx1 : x + (0:ℝ) • e i j ∈ S n := by simpa using hx
    have hlt := D_strictMono hconv hreg1 hij hx1 hx2 (by positivity)
    rw [hφ _ hx1, hφ _ hx2] at hlt
    have r1 : (x + (0:ℝ) • e i j) i / (x + (0:ℝ) • e i j) j = 1 := by
      simp [hxij, hxj.ne']
    have r2 : (x + s • e i j) i / (x + s • e i j) j = 2 := by
      simp [e_apply, hij, Ne.symm hij, s, hxij]
      field_simp; ring
    rw [r1, r2, h1 1 one_pos, h1 2 two_pos, Real.log_one] at hlt
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  · intro x hx
    have hxi := hx.1 i; have hxj := hx.1 j; have hxk := hx.1 k
    rw [hlin x hx i k j, D_anti hlin hx j k, hφ x hx, hψ x hx, h1 _ (div_pos hxi hxj),
      h2 _ (div_pos hxj hxk)]
    rw [Real.log_div hxi.ne' hxj.ne', Real.log_div hxj.ne' hxk.ne', Real.log_div hxi.ne' hxk.ne']
    ring


/-- entropy-type term of Theorem 2.15 (2): `s · Ent(γ(·|C)) = ∑_{w∈C} γ_w log γ_w − s log s`, `s = γ(C)` -/
def entC (C : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ w ∈ C, x w * Real.log (x w) - (∑ w ∈ C, x w) * Real.log (∑ w ∈ C, x w)

lemma sum_C_eq_univ {C : Finset (Fin n)} {h : Fin n → ℝ} (hh : ∀ w, w ∉ C → h w = 0) (f : Fin n → ℝ) :
    ∑ w, h w * f w = ∑ w ∈ C, h w * f w := by
  rw [← Finset.sum_subset (Finset.subset_univ C)]
  intro w _ hw; rw [hh w hw, zero_mul]

/-- **Theorem 2.15 (2), analytic form, `C^2`, on the open simplex.** -/
theorem T215_part2 (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) (C : Finset (Fin n)) (hC : 3 ≤ C.card)
    (hpair : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∃ φ : ℝ → ℝ, ∀ x ∈ S n, D H i j x = φ (x i / x j)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ b : Fin n → ℝ, ∃ GC : (Fin n → ℝ) → ℝ,
      (∀ x y : Fin n → ℝ, (∀ w, w ∉ C → x w = y w) → GC x = GC y) ∧
      ∀ x ∈ S n, H x = κ * entC C x + ∑ w ∈ C, b w * x w + GC x := by
  have hreg1 : CkOnS 1 H := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    exact ⟨U, hU, hSU, G, hG.of_le (by norm_num), hHG⟩
  have hlin := hlin_of_C1 hreg1
  have hn2 : 2 ≤ n := by omega
  obtain ⟨i0, hi0⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  have hother : ∀ w ∈ C, ∃ w' ∈ C, w' ≠ i0 ∧ w' ≠ w := by
    intro w _
    by_contra h
    push Not at h
    have : C ⊆ {i0, w} := by
      intro u hu; by_cases h1 : u = i0
      · simp [h1]
      · simp [h u hu h1]
    have := Finset.card_le_card this
    have := Finset.card_le_two (a := i0) (b := w)
    omega
  -- log form of D_{w i0} with a common κ
  have hform : ∀ w ∈ C, w ≠ i0 → ∃ κw, 0 < κw ∧ ∃ cw, ∀ x ∈ S n,
      D H w i0 x = κw * Real.log (x w / x i0) + cw := by
    intro w hw hwi0
    obtain ⟨w', hw', hw'i0, hw'w⟩ := hother w hw
    obtain ⟨φ, hφ⟩ := hpair w hw i0 hi0 hwi0
    obtain ⟨ψ, hψ⟩ := hpair i0 hi0 w' hw' (Ne.symm hw'i0)
    obtain ⟨κ, hκ, c1, c2, h1, -, -⟩ := T215_part1 hn H hconv hreg hwi0 (Ne.symm hw'i0) (Ne.symm hw'w) hφ hψ
    exact ⟨κ, hκ, c1, fun x hx => by rw [hφ x hx, h1 _ (div_pos (hx.1 w) (hx.1 i0))]⟩
  have hcons : ∀ w1 ∈ C, ∀ w2 ∈ C, w1 ≠ i0 → w2 ≠ i0 → w1 ≠ w2 → ∀ κ1 c1 κ2 c2 : ℝ,
      (∀ x ∈ S n, D H w1 i0 x = κ1 * Real.log (x w1 / x i0) + c1) →
      (∀ x ∈ S n, D H w2 i0 x = κ2 * Real.log (x w2 / x i0) + c2) → κ1 = κ2 := by
    intro w1 hw1 w2 hw2 h1i0 h2i0 h12 κ1 c1 κ2 c2 hk1 hk2
    obtain ⟨φ, hφ⟩ := hpair w1 hw1 i0 hi0 h1i0
    obtain ⟨ψ, hψ⟩ := hpair i0 hi0 w2 hw2 (Ne.symm h2i0)
    obtain ⟨κ, -, d1, d2, e1, e2, -⟩ := T215_part1 hn H hconv hreg h1i0 (Ne.symm h2i0) h12 hφ hψ
    have u1 : κ1 = κ ∧ c1 = d1 := by
      apply logaffine_unique hn2 h1i0
      intro x hx; rw [← hk1 x hx, hφ x hx, e1 _ (div_pos (hx.1 w1) (hx.1 i0))]
    have u2 : κ2 = κ ∧ c2 = -d2 := by
      apply logaffine_unique hn2 h2i0
      intro x hx
      rw [← hk2 x hx, D_anti hlin hx i0 w2, hψ x hx, e2 _ (div_pos (hx.1 i0) (hx.1 w2)),
        Real.log_div (hx.1 i0).ne' (hx.1 w2).ne', Real.log_div (hx.1 w2).ne' (hx.1 i0).ne']
      ring
    rw [u1.1, u2.1]
  obtain ⟨w1, hw1, hw1i0, -⟩ := hother i0 hi0
  obtain ⟨κ, hκ, c1, hc1⟩ := hform w1 hw1 hw1i0
  have hall : ∀ w, w ∈ C ∧ w ≠ i0 → ∃ c, ∀ x ∈ S n, D H w i0 x = κ * Real.log (x w / x i0) + c := by
    rintro w ⟨hw, hwi0⟩
    by_cases hww1 : w = w1
    · subst hww1; exact ⟨c1, hc1⟩
    · obtain ⟨κw, -, cw, hcw⟩ := hform w hw hwi0
      have := hcons w hw w1 hw1 hwi0 hw1i0 hww1 κw cw κ c1 hcw hc1
      exact ⟨cw, fun x hx => by rw [hcw x hx, this]⟩
  choose! cf hcf using hall
  let b : Fin n → ℝ := fun w => if w = i0 then 0 else cf w
  have hDform : ∀ w ∈ C, ∀ x ∈ S n, D H w i0 x = κ * (Real.log (x w) - Real.log (x i0)) + b w := by
    intro w hw x hx
    by_cases hwi0 : w = i0
    · subst hwi0; simp [D_self, b]
    · rw [hcf w ⟨hw, hwi0⟩ x hx, Real.log_div (hx.1 w).ne' (hx.1 i0).ne']
      simp [b, hwi0]
  -- the remainder is constant on fibres
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := (hG.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).differentiableOn (by norm_num)
  have hD : ∀ w v, ∀ x ∈ S n, D H w v x = fderiv ℝ G x (e w v) :=
    fun w v x hx => D_eq_fderiv hU hSU hGd hHG w v hx
  let R : (Fin n → ℝ) → ℝ := fun z => H z - κ * entC C z - ∑ w ∈ C, b w * z w
  have hRconst : ∀ x ∈ S n, ∀ y ∈ S n, (∀ w, w ∉ C → x w = y w) → R x = R y := by
    intro x hx y hy hxy
    have hout : ∀ w, w ∉ C → (y - x) w = 0 := by
      intro w hw; simp [hxy w hw]
    have hzero : ∑ u, (y - x) u = 0 := by simp [Finset.sum_sub_distrib, hx.2, hy.2]
    have hzeroC : ∑ u ∈ C, (y - x) u = 0 := by
      have := sum_C_eq_univ hout (fun _ => (1:ℝ))
      simp only [mul_one] at this
      rw [← this, hzero]
    let c : ℝ → (Fin n → ℝ) := fun t => x + t • (y - x)
    have hsC : ∀ t, ∑ u ∈ C, c t u = ∑ u ∈ C, x u := by
      intro t
      simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hzeroC, mul_zero, add_zero]
    let f : ℝ → ℝ := fun t => G (c t) - κ * ∑ w ∈ C, c t w * Real.log (c t w) - ∑ w ∈ C, b w * c t w
    have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f 0 t := by
      intro t ht
      have hp : c t ∈ S n := segment_mem hx hy ht
      have hline : HasDerivAt c (y - x) t := by
        have := ((hasDerivAt_id t).smul_const (y - x)).const_add x
        simpa only [id, one_smul] using this
      have hcw : ∀ w, HasDerivAt (fun t => c t w) ((y - x) w) t := by
        intro w
        have : HasDerivAt (fun t : ℝ => x w + t * (y w - x w)) (y w - x w) t := by
          simpa using ((hasDerivAt_id t).mul_const (y w - x w)).const_add (x w)
        simpa [c] using this
      have h1 : HasDerivAt (fun t => G (c t)) (fderiv ℝ G (c t) (y - x)) t :=
        ((hGd.differentiableAt (hU.mem_nhds (hSU hp))).hasFDerivAt).comp_hasDerivAt t hline
      have h2 : HasDerivAt (fun t => ∑ w ∈ C, c t w * Real.log (c t w))
          (∑ w ∈ C, (Real.log (c t w) + 1) * (y - x) w) t := by
        apply HasDerivAt.fun_sum
        intro w _
        exact (Real.hasDerivAt_mul_log (hp.1 w).ne').comp t (hcw w)
      have h3 : HasDerivAt (fun t => ∑ w ∈ C, b w * c t w) (∑ w ∈ C, b w * (y - x) w) t := by
        apply HasDerivAt.fun_sum
        intro w _
        exact (hcw w).const_mul (b w)
      have h4 := (h1.sub (h2.const_mul κ)).sub h3
      convert h4 using 1
      rw [clm_decomp _ (y - x) hzero i0, sum_C_eq_univ hout]
      have hterm : ∀ w ∈ C, (y - x) w * fderiv ℝ G (c t) (e w i0) =
          κ * ((Real.log (c t w) + 1) * (y - x) w) + b w * (y - x) w
            - (κ * (Real.log (c t i0) + 1)) * (y - x) w := by
        intro w hw
        rw [← hD w i0 _ hp, hDform w hw _ hp]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hzeroC, mul_zero, sub_zero]
      ring
    have hc := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 ⟨by norm_num, le_rfl⟩
    have hc1 : c 1 = y := by simp [c]
    have hc0 : c 0 = x := by simp [c]
    simp only [f, hc1, hc0] at hc
    simp only [R, entC]
    rw [hHG hx, hHG hy]
    have hs := hsC 1
    rw [hc1] at hs
    rw [hs]
    linarith
  -- the function of the outside coordinates
  let tl : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z w => if w ∈ C then (1 - ∑ u ∈ Cᶜ, z u) / C.card else z w
  have htl_out : ∀ z w, w ∉ C → tl z w = z w := by intro z w hw; simp [tl, hw]
  have htl_mem : ∀ z ∈ S n, tl z ∈ S n := by
    intro z hz
    have hcardC : (0:ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
    have hlt : ∑ u ∈ Cᶜ, z u < 1 := by
      apply sum_lt_one hz
      rw [Finset.card_compl, Fintype.card_fin]; omega
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hw : w ∈ C
      · simp only [tl, hw, if_true]; exact div_pos (by linarith) hcardC
      · rw [htl_out z w hw]; exact hz.1 w
    · rw [← Finset.sum_add_sum_compl C]
      have e1 : ∑ i ∈ C, tl z i = ∑ i ∈ C, (1 - ∑ u ∈ Cᶜ, z u) / C.card :=
        Finset.sum_congr rfl (fun i hi => by simp [tl, hi])
      have e2 : ∑ i ∈ Cᶜ, tl z i = ∑ i ∈ Cᶜ, z i :=
        Finset.sum_congr rfl (fun i hi => htl_out z i (Finset.mem_compl.mp hi))
      rw [e1, e2, Finset.sum_const, nsmul_eq_mul]
      field_simp
      ring
  have htl_dep : ∀ x y : Fin n → ℝ, (∀ w, w ∉ C → x w = y w) → tl x = tl y := by
    intro x y hxy
    have hs : ∑ u ∈ Cᶜ, x u = ∑ u ∈ Cᶜ, y u :=
      Finset.sum_congr rfl (fun u hu => hxy u (Finset.mem_compl.mp hu))
    funext w
    by_cases hw : w ∈ C
    · simp [tl, hw, hs]
    · rw [htl_out x w hw, htl_out y w hw, hxy w hw]
  refine ⟨κ, hκ, b, fun z => R (tl z), fun x y hxy => by simp only []; rw [htl_dep x y hxy], fun x hx => ?_⟩
  have := hRconst x hx (tl x) (htl_mem x hx) (fun w hw => (htl_out x w hw).symm)
  simp only [R] at this ⊢
  linarith


/-! ### Behavioural framework: supporting inequality -/

/-- `F_w(x) = H(x) + ∑_v x_v D_{wv}H(x)`: the value at the vertex `e_w` of the tangent affine
function of `H` at `x`; equal to `∂_w Ĥ(x)` for the homogeneous extension `Ĥ` (see `F_eq_partial_Hhat`). -/
def F (H : (Fin n → ℝ) → ℝ) (w : Fin n) (x : Fin n → ℝ) : ℝ := H x + ∑ v, x v * D H w v x

lemma F_sub {H : (Fin n → ℝ) → ℝ} (hlin : ∀ x ∈ S n, ∀ w v z, D H w v x = D H w z x - D H v z x)
    {x : Fin n → ℝ} (hx : x ∈ S n) (w v : Fin n) : F H w x - F H v x = D H w v x := by
  simp only [F]
  have : ∀ u, x u * D H w u x - x u * D H v u x = x u * D H w v x := by
    intro u; rw [hlin x hx w v u]; ring
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun u _ => this u),
    ← Finset.sum_mul, hx.2, one_mul]

lemma euler {H : (Fin n → ℝ) → ℝ} (hlin : ∀ x ∈ S n, ∀ w v z, D H w v x = D H w z x - D H v z x)
    {x : Fin n → ℝ} (hx : x ∈ S n) : H x = ∑ w, x w * F H w x := by
  have hanti : ∀ w v, D H v w x = - D H w v x := by
    intro w v; have := hlin x hx v w v; rw [D_self] at this; linarith
  have hdouble : ∑ w, ∑ v, x w * x v * D H w v x = 0 := by
    have h1 : ∑ w, ∑ v, x w * x v * D H w v x = ∑ v, ∑ w, x w * x v * D H w v x :=
      Finset.sum_comm
    have h2 : ∑ v, ∑ w, x w * x v * D H w v x = - ∑ v, ∑ w, x v * x w * D H v w x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [hanti w v]; ring
    linarith
  simp only [F, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx.2, one_mul, Finset.mul_sum]
  simp only [← mul_assoc]
  linarith


/-- the tangent affine function of `H` at `x`, evaluated at `γ`: `T_x(γ) = ∑_w γ_w F_w(x)` -/
def Tg (H : (Fin n → ℝ) → ℝ) (x γ : Fin n → ℝ) : ℝ := ∑ w, γ w * F H w x

lemma Tg_eq {H G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hG : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) {x : Fin n → ℝ} (hx : x ∈ S n)
    {γ : Fin n → ℝ} (hγ : ∑ w, γ w = 1) : Tg H x γ = H x + fderiv ℝ G x (γ - x) := by
  have hd : ∑ u, (γ - x) u = 0 := by simp [Finset.sum_sub_distrib, hγ, hx.2]
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hγ
    · exact h
  let z : Fin n := ⟨0, hn⟩
  rw [clm_decomp _ _ hd z]
  simp only [Tg, F, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hγ, one_mul]
  congr 1
  have hD : ∀ w v, D H w v x = fderiv ℝ G x (e w z) - fderiv ℝ G x (e v z) := by
    intro w v
    rw [D_eq_fderiv hU hSU hG hHG w v hx, e_sub w v z, map_sub]
  simp only [hD, Finset.mul_sum]
  have : ∀ w v, γ w * (x v * (fderiv ℝ G x (e w z) - fderiv ℝ G x (e v z))) =
      x v * (γ w * fderiv ℝ G x (e w z)) - γ w * (x v * fderiv ℝ G x (e v z)) := by intro w v; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hx.2, hγ, one_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp; ring

lemma S_sub_Δ {x : Fin n → ℝ} (hx : x ∈ S n) : x ∈ Δ n := ⟨fun w => (hx.1 w).le, hx.2⟩

lemma seg_mem_S {x γ : Fin n → ℝ} (hx : x ∈ S n) (hγ : γ ∈ Δ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    x + t • (γ - x) ∈ S n := by
  refine ⟨fun u => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h1 := hx.1 u; have h2 := hγ.1 u
    have : x u + t * (γ u - x u) = (1 - t) * x u + t * γ u := by ring
    rw [this]
    have : 0 < (1 - t) * x u := mul_pos (by linarith) h1
    have : 0 ≤ t * γ u := mul_nonneg ht0 h2
    linarith
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx.2, hγ.2]

/-- **Supporting inequality**: for `x` in the open simplex and `γ` in the closed simplex,
`T_x(γ) ≤ H(γ)` (convexity on `Δ` and differentiability at `x`). -/
lemma support_le {H : (Fin n → ℝ) → ℝ} (hconv : ConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    {x : Fin n → ℝ} (hx : x ∈ S n) {γ : Fin n → ℝ} (hγ : γ ∈ Δ n) : Tg H x γ ≤ H γ := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  rw [Tg_eq hU hSU hGd hHG hx hγ.2]
  set d := γ - x
  have hder : HasDerivAt (fun t : ℝ => G (x + t • d)) (fderiv ℝ G x d) 0 := by
    have hGx : DifferentiableAt ℝ G x := hGd.differentiableAt (hU.mem_nhds (hSU hx))
    have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
    have hx0 : x + (0:ℝ) • d = x := by simp
    have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • d) := by rw [hx0]; exact hGx.hasFDerivAt
    exact hG0.comp_hasDerivAt (0:ℝ) hline
  have ht := hder.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
      t⁻¹ • (G (x + (0 + t) • d) - G (x + (0:ℝ) • d)) ≤ H γ - H x := by
    have : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with t ht
    have hmem := seg_mem_S hx hγ ht.1.le ht.2
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [← hHG hmem, ← hHG hx]
    have hc := hconv.2 (S_sub_Δ hx) hγ (by linarith [ht.2] : (0:ℝ) ≤ 1 - t) ht.1.le (by ring)
    have heq : (1 - t) • x + t • γ = x + t • d := by
      funext u; simp [d]; ring
    rw [heq] at hc
    simp only [smul_eq_mul] at hc
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  have := le_of_tendsto ht hev
  linarith

/-- equality in the supporting inequality only at `x` (strict convexity) -/
lemma support_eq {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    {x : Fin n → ℝ} (hx : x ∈ S n) {γ : Fin n → ℝ} (hγ : γ ∈ Δ n) (heq : Tg H x γ = H γ) : γ = x := by
  by_contra hne
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  set m := (1/2:ℝ) • x + (1/2:ℝ) • γ
  have hm : m ∈ S n := by
    have := seg_mem_S hx hγ (t := 1/2) (by norm_num) (by norm_num)
    convert this using 1; funext u; simp [m]; ring
  have hlt := hconv.2 (S_sub_Δ hx) hγ (Ne.symm hne) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hsup := support_le hconv.convexOn ⟨U, hU, hSU, G, hG, hHG⟩ hx (S_sub_Δ hm)
  rw [Tg_eq hU hSU hGd hHG hx hγ.2] at heq
  rw [Tg_eq hU hSU hGd hHG hx hm.2] at hsup
  have hmx : m - x = (1/2:ℝ) • (γ - x) := by funext u; simp [m]; ring
  rw [hmx, map_smul] at hsup
  simp only [smul_eq_mul] at hlt hsup
  linarith


/-! ### Decision problems, policies, choice rules -/

/-- a policy for a problem with action set `Fin m`, as a finite family of
(weight, posterior, action) triples -/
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

lemma Pa_eq (μ : Fin n → ℝ) {π : Policy n m} (hπ : Feasible μ π) (a : Fin m) (hμ : μ ∈ S n) :
    Pa π a = ∑ w, μ w * Pr μ π a w := by
  simp only [Pr, Pa]
  have : ∀ w, μ w * ((∑ k, if π.act k = a then π.p k * π.γ k w else 0) / μ w) =
      ∑ k, if π.act k = a then π.p k * π.γ k w else 0 := by
    intro w; field_simp [(hμ.1 w).ne']
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs
  · rw [← Finset.mul_sum, (hπ.2.2.1 k).2, mul_one]
  · simp

/-! ### Tangent (test) problems -/

section tangent
variable {H : (Fin n → ℝ) → ℝ}

/-- value decomposition in a tangent problem `u_a = F(x^a) + η` -/
lemma val_tangent (xs : Fin m → (Fin n → ℝ)) (η : Fin n → ℝ) {μ : Fin n → ℝ} {π : Policy n m}
    (hπ : Feasible μ π) :
    val H μ (fun a w => F H w (xs a) + η w) π =
      ∑ k, π.p k * (Tg H (xs (π.act k)) (π.γ k) - H (π.γ k)) + dot μ η + H μ := by
  have h1 : ∀ k, dot (π.γ k) (fun w => F H w (xs (π.act k)) + η w) =
      Tg H (xs (π.act k)) (π.γ k) + dot (π.γ k) η := by
    intro k; simp only [dot, Tg, mul_add, Finset.sum_add_distrib]
  have h2 : ∑ k, π.p k * dot (π.γ k) η = dot μ η := by
    rw [← hπ.2.2.2]
    simp only [dot, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun k _ => by ring))
  simp only [val, h1, mul_add, Finset.sum_add_distrib, h2, mul_sub, Finset.sum_sub_distrib]
  ring

lemma Tg_self (hreg : CkOnS 1 H) {x : Fin n → ℝ} (hx : x ∈ S n) : Tg H x x = H x := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  rw [Tg_eq hU hSU (hG.differentiableOn (by norm_num)) hHG hx hx.2, sub_self, map_zero, add_zero]

/-- the canonical policy of a tangent problem -/
def canon (q : Fin m → ℝ) (xs : Fin m → (Fin n → ℝ)) : Policy n m := ⟨m, q, xs, id⟩

lemma canon_feasible {q : Fin m → ℝ} {xs : Fin m → (Fin n → ℝ)} (hq : ∀ a, 0 < q a)
    (hq1 : ∑ a, q a = 1) (hxs : ∀ a, xs a ∈ S n) :
    Feasible (∑ a, q a • xs a) (canon q xs) :=
  ⟨fun a => (hq a).le, hq1, fun a => S_sub_Δ (hxs a), rfl⟩

/-- **Lemma L:real / lem:foc3 (2)**: in the tangent problem the canonical policy is optimal, and a feasible
policy is optimal iff every posterior with positive weight is the tangency point of its action. -/
theorem tangent_optimal (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    {q : Fin m → ℝ} {xs : Fin m → (Fin n → ℝ)} (hq : ∀ a, 0 < q a) (hq1 : ∑ a, q a = 1)
    (hxs : ∀ a, xs a ∈ S n) (η : Fin n → ℝ) :
    Optimal H (∑ a, q a • xs a) (fun a w => F H w (xs a) + η w) (canon q xs) ∧
    ∀ π : Policy n m, Optimal H (∑ a, q a • xs a) (fun a w => F H w (xs a) + η w) π ↔
      (Feasible (∑ a, q a • xs a) π ∧ ∀ k, 0 < π.p k → π.γ k = xs (π.act k)) := by
  set μ := ∑ a, q a • xs a
  have hle : ∀ π : Policy n m, Feasible μ π →
      ∑ k, π.p k * (Tg H (xs (π.act k)) (π.γ k) - H (π.γ k)) ≤ 0 := by
    intro π hπ
    apply Finset.sum_nonpos
    intro k _
    have := support_le hconv.convexOn hreg (hxs (π.act k)) (hπ.2.2.1 k)
    exact mul_nonpos_of_nonneg_of_nonpos (hπ.1 k) (by linarith)
  have hcanon : ∑ k, (canon q xs).p k * (Tg H (xs ((canon q xs).act k)) ((canon q xs).γ k)
      - H ((canon q xs).γ k)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp only [canon, id]
    rw [Tg_self hreg (hxs a), sub_self, mul_zero]
  have hopt : Optimal H μ (fun a w => F H w (xs a) + η w) (canon q xs) := by
    refine ⟨canon_feasible hq hq1 hxs, fun π' hπ' => ?_⟩
    rw [val_tangent xs η hπ', val_tangent xs η (canon_feasible hq hq1 hxs), hcanon]
    linarith [hle π' hπ']
  refine ⟨hopt, fun π => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun π' hπ' => ?_⟩⟩⟩
  · have h1 := h.2 _ hopt.1
    rw [val_tangent xs η hopt.1, val_tangent xs η h.1, hcanon] at h1
    have hsum0 : ∑ k, π.p k * (Tg H (xs (π.act k)) (π.γ k) - H (π.γ k)) = 0 :=
      le_antisymm (hle π h.1) (by linarith)
    have hterm := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos (h.1.1 k)
      (by linarith [support_le hconv.convexOn hreg (hxs (π.act k)) (h.1.2.2.1 k)]))).mp hsum0
    intro k hk
    have := hterm k (Finset.mem_univ k)
    have h0 : Tg H (xs (π.act k)) (π.γ k) - H (π.γ k) = 0 := by
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hk.ne'
      · exact h'
    exact support_eq hconv hreg (hxs _) (h.1.2.2.1 k) (by linarith)
  · rw [val_tangent xs η hπ', val_tangent xs η h.1]
    have : ∑ k, π.p k * (Tg H (xs (π.act k)) (π.γ k) - H (π.γ k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rcases (h.1.1 k).lt_or_eq with hk | hk
      · rw [h.2 k hk, Tg_self hreg (hxs _), sub_self, mul_zero]
      · rw [← hk, zero_mul]
    rw [this]; linarith [hle π' hπ']

end tangent


/-! ### First-order condition (note Lemma lem:foc3 (1)) -/

section foc
variable {H : (Fin n → ℝ) → ℝ}

/-- net utility `N_a(γ) = γ·u_a − H(γ)` -/
def Nf (H : (Fin n → ℝ) → ℝ) (u : Fin m → Fin n → ℝ) (a : Fin m) (γ : Fin n → ℝ) : ℝ := dot γ (u a) - H γ

lemma val_eq_N (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) :
    val H μ u π = ∑ j, π.p j * Nf H u (π.act j) (π.γ j) + H μ := by
  simp only [val, Nf, mul_sub, Finset.sum_sub_distrib]; ring

/-- changing a policy at two indices -/
def upd2 (π : Policy n m) (k l : Fin π.K) (pk pl : ℝ) (gk gl : Fin n → ℝ) : Policy n m :=
  ⟨π.K, fun j => if j = k then pk else if j = l then pl else π.p j,
    fun j => if j = k then gk else if j = l then gl else π.γ j, π.act⟩

lemma val_upd2 (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) {k l : Fin π.K} (hkl : k ≠ l)
    (pk pl : ℝ) (gk gl : Fin n → ℝ) :
    val H μ u (upd2 π k l pk pl gk gl) - val H μ u π =
      (pk * Nf H u (π.act k) gk - π.p k * Nf H u (π.act k) (π.γ k)) +
      (pl * Nf H u (π.act l) gl - π.p l * Nf H u (π.act l) (π.γ l)) := by
  rw [val_eq_N, val_eq_N]
  show (∑ j : Fin π.K, (if j = k then pk else if j = l then pl else π.p j) *
      Nf H u (π.act j) (if j = k then gk else if j = l then gl else π.γ j)) + H μ
      - (∑ j, π.p j * Nf H u (π.act j) (π.γ j) + H μ) = _
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_add k l hkl]
  · simp [Ne.symm hkl]
  · intro c _ hc; simp [hc.1, hc.2]
  · simp
  · simp

lemma upd2_feasible_mean (π : Policy n m) {k l : Fin π.K} (hkl : k ≠ l) (pk pl : ℝ) (gk gl : Fin n → ℝ)
    (hmean : pk • gk + pl • gl = π.p k • π.γ k + π.p l • π.γ l) :
    ∑ j, (upd2 π k l pk pl gk gl).p j • (upd2 π k l pk pl gk gl).γ j = ∑ j, π.p j • π.γ j := by
  show ∑ j : Fin π.K, (if j = k then pk else if j = l then pl else π.p j) •
      (if j = k then gk else if j = l then gl else π.γ j) = _
  have h : ∑ j : Fin π.K, ((if j = k then pk else if j = l then pl else π.p j) •
      (if j = k then gk else if j = l then gl else π.γ j) - π.p j • π.γ j) = 0 := by
    rw [Finset.sum_eq_add k l hkl]
    · simp only [if_true, Ne.symm hkl, if_false]
      rw [show ∀ a b c d : Fin n → ℝ, a - c + (b - d) = (a + b) - (c + d) by intros; abel, hmean, sub_self]
    · intro c _ hc; simp [hc.1, hc.2]
    · simp
    · simp
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h
  exact h

lemma dirF {G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hG : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) {x : Fin n → ℝ} (hx : x ∈ S n)
    {d : Fin n → ℝ} (hd : ∑ u, d u = 0) : ∑ w, d w * F H w x = fderiv ℝ G x d := by
  have h1 := Tg_eq hU hSU hG hHG hx (γ := x + d) (by simp [Finset.sum_add_distrib, hx.2, hd])
  have h2 := Tg_eq hU hSU hG hHG hx hx.2
  simp only [Tg, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_sub_cancel_left] at h1 h2
  rw [sub_self, map_zero, add_zero] at h2
  linarith

/-- **First-order condition** (note Lemma lem:foc3 (1)): at an optimal policy whose positive-weight
posteriors are interior, `u_a − ∇Ĥ(γ) = θ` with one vector `θ` for all used (posterior, action) pairs. -/
theorem foc (hreg : CkOnS 1 H) {μ : Fin n → ℝ} (hμ : μ ∈ S n) {u : Fin m → Fin n → ℝ} {π : Policy n m}
    (hopt : Optimal H μ u π) (hint : ∀ k, 0 < π.p k → π.γ k ∈ S n) :
    ∃ θ : Fin n → ℝ, ∀ k, 0 < π.p k → ∀ w, u (π.act k) w - F H w (π.γ k) = θ w := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  have hfeas := hopt.1
  let θk : Fin π.K → Fin n → ℝ := fun k w => u (π.act k) w - F H w (π.γ k)
  -- local maximum principle
  have locmax : ∀ (f : ℝ → ℝ) (f' : ℝ), HasDerivAt f f' 0 → f 0 = 0 →
      (∀ᶠ ε in nhds (0:ℝ), f ε ≤ 0) → f' = 0 := by
    intro f f' hf h0 hle
    apply IsLocalMax.hasDerivAt_eq_zero _ hf
    filter_upwards [hle] with ε hε
    rw [h0]; exact hε
  -- derivative of N along a line at an interior point
  have hN : ∀ (a : Fin m) (x d : Fin n → ℝ), x ∈ S n → ∑ w, d w = 0 →
      HasDerivAt (fun t : ℝ => Nf H u a (x + t • d)) (∑ w, d w * (u a w - F H w x)) 0 := by
    intro a x d hx hd
    have h1 : HasDerivAt (fun t : ℝ => dot (x + t • d) (u a)) (dot d (u a)) 0 := by
      have : (fun t : ℝ => dot (x + t • d) (u a)) = fun t => dot x (u a) + t * dot d (u a) := by
        funext t; simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [this]
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (dot d (u a))).const_add (dot x (u a))
    have h2 := hasDerivAt_line hU hSU hGd hHG hx hd
    have h3 := h1.sub h2
    rw [← dirF hU hSU hGd hHG hx hd] at h3
    convert h3 using 1
    · funext t; simp [Nf]
    · simp only [dot, mul_sub, Finset.sum_sub_distrib]
  -- Step 1: posterior perturbation
  have step1 : ∀ k l, k ≠ l → 0 < π.p k → 0 < π.p l → ∀ d : Fin n → ℝ, ∑ w, d w = 0 →
      ∑ w, d w * (θk k w - θk l w) = 0 := by
    intro k l hkl hk hl d hd
    have hk' := hint k hk; have hl' := hint l hl
    set dk := (π.p k)⁻¹ • d
    set dl := -((π.p l)⁻¹ • d)
    have hdk : ∑ w, dk w = 0 := by simp [dk, ← Finset.mul_sum, hd]
    have hdl : ∑ w, dl w = 0 := by simp [dl, ← Finset.mul_sum, hd]
    let f : ℝ → ℝ := fun ε => val H μ u (upd2 π k l (π.p k) (π.p l) (π.γ k + ε • dk) (π.γ l + ε • dl))
      - val H μ u π
    have hf : ∀ ε, f ε = π.p k * (Nf H u (π.act k) (π.γ k + ε • dk) - Nf H u (π.act k) (π.γ k))
        + π.p l * (Nf H u (π.act l) (π.γ l + ε • dl) - Nf H u (π.act l) (π.γ l)) := by
      intro ε; simp only [f]; rw [val_upd2 μ u π hkl]; ring
    have hfd : HasDerivAt f (π.p k * ∑ w, dk w * θk k w + π.p l * ∑ w, dl w * θk l w) 0 := by
      have e1 := (hN (π.act k) (π.γ k) dk hk' hdk).sub_const (Nf H u (π.act k) (π.γ k))
      have e2 := (hN (π.act l) (π.γ l) dl hl' hdl).sub_const (Nf H u (π.act l) (π.γ l))
      have := (e1.const_mul (π.p k)).add (e2.const_mul (π.p l))
      convert this using 1
      funext ε; exact hf ε
    have hf0 : f 0 = 0 := by rw [hf]; simp
    have hle : ∀ᶠ ε in nhds (0:ℝ), f ε ≤ 0 := by
      filter_upwards [mem_S_line hk' dk hdk, mem_S_line hl' dl hdl] with ε h1 h2
      simp only [f, sub_nonpos]
      apply hopt.2
      refine ⟨fun j => ?_, ?_, fun j => ?_, ?_⟩
      · simp only [upd2]; split_ifs <;> first | exact hk.le | exact hl.le | exact hfeas.1 j
      · rw [← hfeas.2.1]
        show ∑ j : Fin π.K, (if j = k then π.p k else if j = l then π.p l else π.p j) = _
        apply Finset.sum_congr rfl; intro j _
        by_cases h1 : j = k
        · subst h1; simp
        · by_cases h2 : j = l
          · subst h2; simp [h1]
          · simp [h1, h2]
      · simp only [upd2]; split_ifs
        · exact S_sub_Δ h1
        · exact S_sub_Δ h2
        · exact hfeas.2.2.1 j
      · rw [upd2_feasible_mean π hkl]
        · exact hfeas.2.2.2
        simp only [dk, dl, smul_add, smul_smul, smul_neg]
        have e1 : π.p k * (ε * (π.p k)⁻¹) = ε := by field_simp
        have e2 : π.p l * (ε * (π.p l)⁻¹) = ε := by field_simp
        rw [e1, e2]
        abel
    have := locmax f _ hfd hf0 hle
    simp only [dk, dl, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Finset.mul_sum] at this
    have e : ∀ w, π.p k * ((π.p k)⁻¹ * d w * θk k w) + π.p l * (-((π.p l)⁻¹ * d w) * θk l w)
        = d w * (θk k w - θk l w) := by
      intro w; field_simp; ring
    rw [← Finset.sum_add_distrib] at this
    rw [← this]
    exact Finset.sum_congr rfl (fun w _ => (e w).symm)
  -- Step 2: weight perturbation
  have step2 : ∀ k l, k ≠ l → 0 < π.p k → 0 < π.p l → ∑ w, π.γ k w * (θk k w - θk l w) = 0 := by
    intro k l hkl hk hl
    have hk' := hint k hk; have hl' := hint l hl
    set dd := π.γ l - π.γ k
    have hdd : ∑ w, dd w = 0 := by simp [dd, Finset.sum_sub_distrib, hk'.2, hl'.2]
    let σ : ℝ → ℝ := fun ε => ε / (π.p l - ε)
    have hσ : HasDerivAt σ (π.p l)⁻¹ 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => π.p l - ε) (-1) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_sub (π.p l)
      have := (hasDerivAt_id (0:ℝ)).div h1 (by simp; exact hl.ne')
      convert this using 1
      · funext ε; simp [σ]
      · simp only [id, sub_zero, one_mul, mul_neg, mul_one, sub_neg_eq_add, add_zero]; field_simp
    have hσ0 : σ 0 = 0 := by simp [σ]
    let f : ℝ → ℝ := fun ε => val H μ u (upd2 π k l (π.p k + ε) (π.p l - ε) (π.γ k) (π.γ l + σ ε • dd))
      - val H μ u π
    have hf : ∀ ε, f ε = (ε * Nf H u (π.act k) (π.γ k))
        + ((π.p l - ε) * Nf H u (π.act l) (π.γ l + σ ε • dd) - π.p l * Nf H u (π.act l) (π.γ l)) := by
      intro ε; simp only [f]; rw [val_upd2 μ u π hkl]; ring
    have hNl := hN (π.act l) (π.γ l) dd hl' hdd
    have hNl' : HasDerivAt (fun t : ℝ => Nf H u (π.act l) (π.γ l + t • dd))
        (∑ w, dd w * θk l w) (σ 0) := by rw [hσ0]; exact hNl
    have hcomp := hNl'.comp (0:ℝ) hσ
    have hfd : HasDerivAt f (Nf H u (π.act k) (π.γ k) + ((-1) * Nf H u (π.act l) (π.γ l + σ 0 • dd)
        + (π.p l - 0) * ((∑ w, dd w * θk l w) * (π.p l)⁻¹))) 0 := by
      have e1 : HasDerivAt (fun ε : ℝ => ε * Nf H u (π.act k) (π.γ k)) (Nf H u (π.act k) (π.γ k)) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).mul_const (Nf H u (π.act k) (π.γ k))
      have e2 : HasDerivAt (fun ε : ℝ => π.p l - ε) (-1) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_sub (π.p l)
      have e3 := (e2.mul hcomp).sub_const (π.p l * Nf H u (π.act l) (π.γ l))
      have := e1.add e3
      convert this using 1
      · funext ε; rw [hf ε]; rfl
      · rfl
    have hf0 : f 0 = 0 := by rw [hf]; simp [hσ0]
    have hle : ∀ᶠ ε in nhds (0:ℝ), f ε ≤ 0 := by
      have hσt : Filter.Tendsto σ (nhds 0) (nhds 0) := by
        have := hσ.continuousAt.tendsto; rwa [hσ0] at this
      have hS : ∀ᶠ ε in nhds (0:ℝ), π.γ l + σ ε • dd ∈ S n := hσt.eventually (mem_S_line hl' dd hdd)
      have hpk : ∀ᶠ ε in nhds (0:ℝ), 0 < π.p k + ε := by
        have : Filter.Tendsto (fun ε : ℝ => π.p k + ε) (nhds 0) (nhds (π.p k + 0)) :=
          (continuous_const.add continuous_id).continuousAt
        exact this.eventually (lt_mem_nhds (by simpa using hk))
      have hpl : ∀ᶠ ε in nhds (0:ℝ), 0 < π.p l - ε := by
        have : Filter.Tendsto (fun ε : ℝ => π.p l - ε) (nhds 0) (nhds (π.p l - 0)) :=
          (continuous_const.sub continuous_id).continuousAt
        exact this.eventually (lt_mem_nhds (by simpa using hl))
      filter_upwards [hS, hpk, hpl] with ε h1 h2 h3
      simp only [f, sub_nonpos]
      apply hopt.2
      refine ⟨fun j => ?_, ?_, fun j => ?_, ?_⟩
      · simp only [upd2]; split_ifs
        · exact h2.le
        · exact h3.le
        · exact hfeas.1 j
      · show ∑ j : Fin π.K, (if j = k then π.p k + ε else if j = l then π.p l - ε else π.p j) = 1
        have := Finset.sum_eq_add (s := Finset.univ)
          (f := fun j : Fin π.K => (if j = k then π.p k + ε else if j = l then π.p l - ε else π.p j) - π.p j)
          k l hkl (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)
        simp only [if_true, Ne.symm hkl, if_false] at this
        rw [Finset.sum_sub_distrib] at this
        linarith [hfeas.2.1]
      · simp only [upd2]; split_ifs
        · exact hfeas.2.2.1 k
        · exact S_sub_Δ h1
        · exact hfeas.2.2.1 j
      · rw [upd2_feasible_mean π hkl]
        · exact hfeas.2.2.2
        have hne : π.p l - ε ≠ 0 := h3.ne'
        funext w
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, σ, dd, Pi.sub_apply]
        field_simp
        ring
    have := locmax f _ hfd hf0 hle
    rw [hσ0, zero_smul, add_zero, sub_zero] at this
    have hl0 : π.p l ≠ 0 := hl.ne'
    have hNk : Nf H u (π.act k) (π.γ k) = ∑ w, π.γ k w * θk k w := by
      simp only [Nf, dot, θk, mul_sub, Finset.sum_sub_distrib]
      rw [← Tg_self ⟨U, hU, hSU, G, hG, hHG⟩ hk']; rfl
    have hNl2 : Nf H u (π.act l) (π.γ l) = ∑ w, π.γ l w * θk l w := by
      simp only [Nf, dot, θk, mul_sub, Finset.sum_sub_distrib]
      rw [← Tg_self ⟨U, hU, hSU, G, hG, hHG⟩ hl']; rfl
    rw [hNk, hNl2] at this
    have e : π.p l * ((∑ w, dd w * θk l w) * (π.p l)⁻¹) = ∑ w, dd w * θk l w := by field_simp
    rw [e] at this
    simp only [dd, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub] at this ⊢
    linarith
  -- conclusion
  obtain ⟨k0, hk0⟩ : ∃ k0, 0 < π.p k0 := by
    by_contra h
    push Not at h
    have : ∑ k, π.p k ≤ 0 := Finset.sum_nonpos (fun k _ => h k)
    linarith [hfeas.2.1]
  refine ⟨θk k0, fun k hk w => ?_⟩
  by_cases hkk : k = k0
  · rw [hkk]
  have hconst : ∀ v, θk k v - θk k0 v = θk k w - θk k0 w := by
    intro v
    have := step1 k k0 hkk hk hk0 (e v w) (sum_e v w)
    rw [show ∑ u, e v w u * (θk k u - θk k0 u) = ∑ u, (θk k u - θk k0 u) * e v w u from
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _), sum_mul_e] at this
    linarith
  have h2 := step2 k k0 hkk hk hk0
  have : ∑ v, π.γ k v * (θk k v - θk k0 v) = θk k w - θk k0 w := by
    simp only [hconst, ← Finset.sum_mul, (hint k hk).2, one_mul]
  have h0 : θk k w - θk k0 w = 0 := by linarith
  show θk k w = θk k0 w
  linarith

end foc


/-! ### Revealed posteriors at an interior optimum; canonical policies -/

section revealed
variable {H : (Fin n → ℝ) → ℝ}

/-- same supporting function at two points of `S` forces equality (strict convexity) -/
lemma F_inj (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {x y : Fin n → ℝ} (hx : x ∈ S n)
    (hy : y ∈ S n) (h : ∀ w, F H w x = F H w y) : x = y := by
  have : Tg H x y = H y := by
    rw [← Tg_self hreg hy]; simp only [Tg, h]
  exact (support_eq hconv hreg hx (S_sub_Δ hy) this).symm

/-- at an optimum with interior posteriors, each chosen action has one posterior, which is the revealed
posterior, and `u_a − ∇Ĥ(γ^a) = θ` -/
theorem foc_rev (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {μ : Fin n → ℝ} (hμ : μ ∈ S n)
    {u : Fin m → Fin n → ℝ} {π : Policy n m} (hopt : Optimal H μ u π)
    (hint : ∀ k, 0 < π.p k → π.γ k ∈ S n) :
    ∃ θ : Fin n → ℝ, ∀ a, 0 < Pa π a → rev μ π a ∈ S n ∧ ∀ w, u a w - F H w (rev μ π a) = θ w := by
  obtain ⟨θ, hθ⟩ := foc hreg hμ hopt hint
  refine ⟨θ, fun a ha => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, π.act j = a ∧ 0 < π.p j := by
    by_contra h
    push Not at h
    have : Pa π a ≤ 0 := by
      apply Finset.sum_nonpos; intro k _
      split_ifs with hk
      · exact h k hk
      · exact le_refl 0
    linarith
  have hsame : ∀ k, π.act k = a → 0 < π.p k → π.γ k = π.γ j := by
    intro k hk hkp
    apply F_inj hconv hreg (hint k hkp) (hint j hj.2)
    intro w
    have h1 := hθ k hkp w; have h2 := hθ j hj.2 w
    rw [hk] at h1; rw [hj.1] at h2
    linarith
  have hnum : ∀ w, (∑ k, if π.act k = a then π.p k * π.γ k w else 0) = Pa π a * π.γ j w := by
    intro w
    simp only [Pa, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs with hk
    · rcases (hopt.1.1 k).lt_or_eq with hkp | hkp
      · rw [hsame k hk hkp]
      · rw [← hkp]; ring
    · ring
  have hrev : rev μ π a = π.γ j := by
    funext w
    simp only [rev, Pr, hnum w]
    field_simp [(hμ.1 w).ne', ha.ne']
  refine ⟨hrev ▸ hint j hj.2, fun w => ?_⟩
  rw [hrev, ← hj.1]; exact hθ j hj.2 w

lemma sum_ite_single (f : Fin m → ℝ) (a : Fin m) : (∑ k : Fin m, if k = a then f k else 0) = f a := by
  simp

lemma canon_Pa (q : Fin m → ℝ) (xs : Fin m → (Fin n → ℝ)) (a : Fin m) : Pa (canon q xs) a = q a :=
  sum_ite_single q a

lemma canon_Pr (q : Fin m → ℝ) (xs : Fin m → (Fin n → ℝ)) (μ : Fin n → ℝ) (a : Fin m) (w : Fin n) :
    Pr μ (canon q xs) a w = q a * xs a w / μ w := by
  show (∑ k : Fin m, if k = a then q k * xs k w else 0) / μ w = _
  rw [sum_ite_single (fun k => q k * xs k w) a]

lemma canon_rev {q : Fin m → ℝ} {xs : Fin m → (Fin n → ℝ)} (hq : ∀ a, 0 < q a) {μ : Fin n → ℝ}
    (hμ : μ ∈ S n) (a : Fin m) : rev μ (canon q xs) a = xs a := by
  funext w
  simp only [rev, canon_Pr, canon_Pa]
  field_simp [(hμ.1 w).ne', (hq a).ne']

/-- two-point test problems: for `x ≠ y` in `S`, prior `(x+y)/2`, actions `F(x) + η`, `F(y) + η` -/
lemma two_point (x y : Fin n → ℝ) :
    (∑ a, (![1/2, 1/2] : Fin 2 → ℝ) a • (![x, y] : Fin 2 → (Fin n → ℝ)) a) = (1/2:ℝ) • x + (1/2:ℝ) • y := by
  simp [Fin.sum_univ_two]

lemma mid_mem {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n) : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ S n :=
  convex_S n hx hy (by norm_num) (by norm_num) (by norm_num)

end revealed


/-! ### Behavioural form of Theorem 2.25 -/

section beh225
variable {H : (Fin n → ℝ) → ℝ}

/-- analytic pairwise property (i′): `D_{wv}H(x)` depends only on `(x_w, x_v)` -/
def Pairwise' (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ w v, w ≠ v → ∀ x ∈ S n, ∀ y ∈ S n, x w = y w → x v = y v → D H w v x = D H w v y

/-- behavioural pairwise-state property (i) of Theorem 2.25: for each pair `w ≠ v` one function
`k_{wv}` such that in every decision problem (any finite action set `Fin m`, prior in the open simplex)
and every optimal policy whose positive-weight posteriors are interior, for all chosen `a, b`,
`[u(a,w)−u(b,w)] − [u(a,v)−u(b,v)] = k_{wv}(γ^a_w, γ^a_v, γ^b_w, γ^b_v)` with revealed posteriors `γ^a`. -/
def BehPairwise (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ w v : Fin n, w ≠ v → ∃ k : ℝ → ℝ → ℝ → ℝ → ℝ, ∀ (m : ℕ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ)
    (π : Policy n m), μ ∈ S n → Optimal H μ u π → (∀ j, 0 < π.p j → π.γ j ∈ S n) →
    ∀ a b, 0 < Pa π a → 0 < Pa π b →
      (u a w - u b w) - (u a v - u b v) = k (rev μ π a w) (rev μ π a v) (rev μ π b w) (rev μ π b v)

/-- the two-point tangent problem for posteriors `x, z`: prior `(x+z)/2`, actions `F(x)`, `F(z)`;
the canonical policy is optimal, interior, both actions chosen, revealed posteriors `x, z`. -/
lemma two_point_problem (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {x z : Fin n → ℝ}
    (hx : x ∈ S n) (hz : z ∈ S n) :
    let q : Fin 2 → ℝ := ![1/2, 1/2]
    let xs : Fin 2 → (Fin n → ℝ) := ![x, z]
    (∑ a, q a • xs a) ∈ S n ∧
    Optimal H (∑ a, q a • xs a) (fun a w => F H w (xs a) + (0 : Fin n → ℝ) w) (canon q xs) ∧
    (∀ j, 0 < (canon q xs).p j → (canon q xs).γ j ∈ S n) ∧
    (∀ a, 0 < Pa (canon q xs) a) ∧ (∀ a, rev (∑ a, q a • xs a) (canon q xs) a = xs a) := by
  intro q xs
  have hq : ∀ a, 0 < q a := by intro a; fin_cases a <;> simp [q]
  have hq1 : ∑ a, q a = 1 := by simp [q, Fin.sum_univ_two]; norm_num
  have hxs : ∀ a, xs a ∈ S n := by intro a; fin_cases a <;> simp [xs, hx, hz]
  have hμ : (∑ a, q a • xs a) ∈ S n := by
    have : (∑ a, q a • xs a) = (1/2:ℝ) • x + (1/2:ℝ) • z := by simp [q, xs, Fin.sum_univ_two]
    rw [this]; exact mid_mem hx hz
  refine ⟨hμ, (tangent_optimal hconv hreg hq hq1 hxs 0).1, fun j _ => hxs j,
    fun a => by rw [canon_Pa]; exact hq a, fun a => canon_rev hq hμ a⟩

theorem pairwise_of_beh (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) :
    BehPairwise H → Pairwise' H := by
  intro hB w v hwv x hx y hy hw hv
  obtain ⟨k, hk⟩ := hB w v hwv
  have hlin := hlin_of_C1 hreg
  have key : ∀ x ∈ S n, ∀ z ∈ S n, D H w v x - D H w v z = k (x w) (x v) (z w) (z v) := by
    intro x hx z hz
    obtain ⟨hμ, hopt, hint, hPa, hrev⟩ := two_point_problem hconv hreg hx hz
    have := hk 2 _ _ _ hμ hopt hint 0 1 (hPa 0) (hPa 1)
    simp only [hrev, Pi.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [← this, ← F_sub hlin hx, ← F_sub hlin hz]; ring
  have h1 := key x hx y hy
  have h2 := key y hy y hy
  rw [hw, hv] at h1
  linarith

theorem beh_of_pairwise (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) :
    Pairwise' H → BehPairwise H := by
  intro hP w v hwv
  have hlin := hlin_of_C1 hreg
  classical
  let g : ℝ → ℝ → ℝ := fun s t =>
    if h : ∃ x ∈ S n, x w = s ∧ x v = t then D H w v (Classical.choose h) else 0
  have hg : ∀ x ∈ S n, g (x w) (x v) = D H w v x := by
    intro x hx
    have h : ∃ y ∈ S n, y w = x w ∧ y v = x v := ⟨x, hx, rfl, rfl⟩
    simp only [g, dif_pos h]
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
    exact hP w v hwv _ h1 x hx h2 h3
  refine ⟨fun a1 a2 b1 b2 => g a1 a2 - g b1 b2, ?_⟩
  intro m μ u π hμ hopt hint a b ha hb
  obtain ⟨θ, hθ⟩ := foc_rev hconv hreg hμ hopt hint
  obtain ⟨hSa, hθa⟩ := hθ a ha
  obtain ⟨hSb, hθb⟩ := hθ b hb
  simp only
  rw [hg _ hSa, hg _ hSb, ← F_sub hlin hSa, ← F_sub hlin hSb]
  have := hθa w; have := hθa v; have := hθb w; have := hθb v
  linarith

end beh225


/-! ### Theorem 2.23: analytic core (from T223_logit_shannon.lean) -/

/-- one prescribed coordinate -/
def p1 (w : Fin n) (s : ℝ) : Fin n → ℝ := fill {w} (fun _ => s)
lemma p1_w (w : Fin n) (s : ℝ) : p1 w s w = s := by simp [p1, fill_apply_of_mem]
lemma p1_mem (hn : 2 ≤ n) (w : Fin n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : p1 w s ∈ S n :=
  fill_mem (by simp; omega) (by simp [hs0]) (by simp [hs1])

/-- the local property (ii′) of Theorem 2.23: `F_w(x)` depends on `x ∈ S` only through `x_w` -/
def FLocal (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ w, ∀ x ∈ S n, ∀ y ∈ S n, x w = y w → F H w x = F H w y

/-- (iii) of Theorem 2.23: Shannon up to affine on the open simplex -/
def ShannonUpToAffine (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ c : Fin n → ℝ, ∀ x ∈ S n, H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w

/-- (iii) ⇒ (ii′), for every `n` (the formula for `F_w`). -/
theorem F_of_shannon {H : (Fin n → ℝ) → ℝ} {κ : ℝ} {c : Fin n → ℝ}
    (hH : ∀ x ∈ S n, H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w) :
    ∀ w, ∀ x ∈ S n, F H w x = κ * Real.log (x w) + c w := by
  intro w x hx
  have hDv : ∀ v, D H w v x = κ * (Real.log (x w) - Real.log (x v)) + (c w - c v) := by
    intro v
    have hev : (fun t : ℝ => H (x + t • e w v)) =ᶠ[nhds 0]
        (fun t => κ * ∑ u, (x u + t * e w v u) * Real.log (x u + t * e w v u)
          + ∑ u, c u * (x u + t * e w v u)) := by
      filter_upwards [mem_S_line hx (e w v) (sum_e w v)] with t ht
      rw [hH _ ht]; simp
    have hder : HasDerivAt (fun t => κ * ∑ u, (x u + t * e w v u) * Real.log (x u + t * e w v u)
          + ∑ u, c u * (x u + t * e w v u))
        (κ * ∑ u, (Real.log (x u) + 1) * e w v u + ∑ u, c u * e w v u) 0 := by
      apply HasDerivAt.add
      · apply HasDerivAt.const_mul
        apply HasDerivAt.fun_sum
        intro u _
        have hl : HasDerivAt (fun t : ℝ => x u + t * e w v u) (e w v u) 0 := by
          simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e w v u)).const_add (x u)
        have hm := Real.hasDerivAt_mul_log (hx.1 u).ne'
        have hm' : HasDerivAt (fun y => y * Real.log y) (Real.log (x u) + 1) (x u + 0 * e w v u) := by
          simpa using hm
        exact hm'.comp (0:ℝ) hl
      · apply HasDerivAt.fun_sum
        intro u _
        have hl : HasDerivAt (fun t : ℝ => x u + t * e w v u) (e w v u) 0 := by
          simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e w v u)).const_add (x u)
        exact hl.const_mul (c u)
    unfold D
    rw [hev.deriv_eq, hder.deriv, sum_mul_e, sum_mul_e]; ring
  simp only [F, hDv, hH x hx]
  have h1 : ∑ v, x v * (κ * (Real.log (x w) - Real.log (x v)) + (c w - c v)) =
      (κ * Real.log (x w) + c w) * ∑ v, x v - κ * ∑ v, x v * Real.log (x v) - ∑ v, c v * x v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_); ring
  rw [h1, hx.2]; ring

theorem FLocal_of_shannon {H : (Fin n → ℝ) → ℝ} (h : ShannonUpToAffine H) : FLocal H := by
  obtain ⟨κ, -, c, hH⟩ := h
  intro w x hx y hy hxy
  rw [F_of_shannon hH w x hx, F_of_shannon hH w y hy, hxy]

/-- (ii′) ⇒ (iii) for `n ≥ 3`, under strict convexity and `C^2` (the paper's hypotheses). -/
theorem shannon_of_FLocal (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) (hF : FLocal H) : ShannonUpToAffine H := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hG1 : ContDiffOn ℝ 1 G U := hG.of_le (by norm_num)
  have hreg1 : CkOnS 1 H := ⟨U, hU, hSU, G, hG1, hHG⟩
  have hGd : DifferentiableOn ℝ G U := hG1.differentiableOn (by norm_num)
  have hD : ∀ w v, ∀ x ∈ S n, D H w v x = fderiv ℝ G x (e w v) :=
    fun w v x hx => D_eq_fderiv hU hSU hGd hHG w v hx
  have hlin := hlin_of_C1 hreg1
  let a : Fin n → ℝ → ℝ := fun w s => F H w (p1 w s)
  have haF : ∀ x ∈ S n, ∀ w, F H w x = a w (x w) := by
    intro x hx w
    exact hF w x hx _ (p1_mem (by omega) w (hx.1 w) (coord_lt_one (by omega) hx w)) (p1_w w _).symm
  have hα : ∀ x ∈ S n, ∀ w v, D H w v x = a w (x w) - a v (x v) := by
    intro x hx w v; rw [← haF x hx, ← haF x hx, F_sub hlin hx]
  obtain ⟨φ, hφd, hφ⟩ := separable_of_D_separable hn H hreg1 a hα
  have heul : ∀ x ∈ S n, H x = ∑ w, x w * a w (x w) := by
    intro x hx; rw [euler hlin hx]
    exact Finset.sum_congr rfl (fun w _ => by rw [haF x hx])
  -- differentiability of a
  have hfd : DifferentiableOn ℝ (fderiv ℝ G) U :=
    (hG.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num)
  let Fext : Fin n → (Fin n → ℝ) → ℝ := fun w x => G x + ∑ v, x v * fderiv ℝ G x (e w v)
  have hFext : ∀ w, ∀ x ∈ S n, F H w x = Fext w x := by
    intro w x hx
    simp only [F, Fext, hHG hx]
    exact congrArg _ (Finset.sum_congr rfl (fun v _ => by rw [hD w v x hx]))
  have hFext_d : ∀ w, ∀ x ∈ U, DifferentiableAt ℝ (Fext w) x := by
    intro w x hx
    have h1 : DifferentiableAt ℝ G x := hGd.differentiableAt (hU.mem_nhds hx)
    have h2 : DifferentiableAt ℝ (fderiv ℝ G) x := hfd.differentiableAt (hU.mem_nhds hx)
    apply h1.add
    apply DifferentiableAt.fun_sum
    intro v _
    apply DifferentiableAt.mul
    · exact (differentiableAt_apply v x)
    · exact h2.clm_apply (differentiableAt_const _)
  have had : ∀ w, ∀ s ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (a w) s := by
    intro w s0 hs0
    obtain ⟨u, hu⟩ := exists_not_mem ({w} : Finset (Fin n)) (by simp; omega)
    simp only [Finset.mem_singleton] at hu
    have hx0 : p1 w s0 ∈ S n := p1_mem (by omega) w hs0.1 hs0.2
    let q : ℝ → (Fin n → ℝ) := fun s => p1 w s0 + (s - s0) • e w u
    have hq_d : Differentiable ℝ q := by fun_prop
    have hq0 : q s0 = p1 w s0 := by simp [q]
    have hqw : ∀ s, q s w = s := by intro s; simp [q, p1_w, e_apply, Ne.symm hu]
    have hqS : ∀ᶠ s in nhds s0, q s ∈ S n := by
      have ht : Filter.Tendsto (fun s : ℝ => s - s0) (nhds s0) (nhds 0) := by
        have : Filter.Tendsto (fun s : ℝ => s - s0) (nhds s0) (nhds (s0 - s0)) :=
          (continuous_id.sub continuous_const).continuousAt
        simpa using this
      exact ht.eventually (mem_S_line hx0 (e w u) (sum_e w u))
    have hcomp : DifferentiableAt ℝ (fun s => Fext w (q s)) s0 := by
      have : DifferentiableAt ℝ (Fext w) (q s0) := by rw [hq0]; exact hFext_d w _ (hSU hx0)
      exact this.comp s0 (hq_d s0)
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hqS] with s hs
    show a w s = Fext w (q s)
    rw [← hFext w _ hs, haF _ hs, hqw]
  let a' : Fin n → ℝ → ℝ := fun w s => deriv (a w) s
  let ψ : Fin n → ℝ → ℝ := fun w s => s * a w s - φ w s
  have hψd : ∀ w, ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (ψ w) (s * a' w s) s := by
    intro w s hs
    have h1 : HasDerivAt (fun s => s * a w s) (1 * a w s + s * a' w s) s :=
      (hasDerivAt_id s).mul (had w s hs).hasDerivAt
    convert h1.sub (hφd w s hs) using 1
    ring
  have hψsum : ∀ x ∈ S n, ∑ w, ψ w (x w) = 0 := by
    intro x hx
    simp only [ψ, Finset.sum_sub_distrib]
    rw [← heul x hx, ← hφ x hx, sub_self]
  have hrel : ∀ w v, w ≠ v → ∀ s t : ℝ, 0 < s → 0 < t → s + t < 1 → s * a' w s = t * a' v t := by
    intro w v hwv s t hs ht hst
    have hx : p2 w v s t ∈ S n := p2_mem hn hwv hs ht hst
    set x := p2 w v s t
    let f : ℝ → ℝ := fun τ => ∑ u, ψ u (x u + τ * e w v u)
    have hf0 : f =ᶠ[nhds 0] (fun _ => 0) := by
      filter_upwards [mem_S_line hx (e w v) (sum_e w v)] with τ hτ
      have := hψsum _ hτ
      simpa using this
    have hfd : HasDerivAt f (∑ u, (x u * a' u (x u)) * e w v u) 0 := by
      apply HasDerivAt.fun_sum
      intro u _
      have hl : HasDerivAt (fun τ : ℝ => x u + τ * e w v u) (e w v u) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e w v u)).const_add (x u)
      have hmem : x u ∈ Set.Ioo (0:ℝ) 1 := ⟨hx.1 u, coord_lt_one (by omega) hx u⟩
      have h1 : HasDerivAt (ψ u) (x u * a' u (x u)) (x u + 0 * e w v u) := by
        simpa using hψd u (x u) hmem
      exact h1.comp (0:ℝ) hl
    have hf0d : HasDerivAt f 0 0 := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hf0
    have := hfd.unique hf0d
    rw [sum_mul_e] at this
    have hxw : x w = s := p2_w w v s t
    have hxv : x v = t := p2_z hwv s t
    rw [hxw, hxv] at this
    linarith
  -- the constant κ
  let z1 : Fin n := ⟨1, by omega⟩
  set κ := (1/4) * a' z1 (1/4) with hκdef
  have hκ : ∀ w, ∀ s ∈ Set.Ioo (0:ℝ) 1, s * a' w s = κ := by
    intro w s hs
    obtain ⟨v, hv⟩ := exists_not_mem ({w, z1} : Finset (Fin n))
      (lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    set t := min (1 - s) (3/4) / 2 with ht
    have ht0 : 0 < t := half_pos (lt_min (by linarith [hs.2]) (by norm_num))
    have ht1 : s + t < 1 := by
      have : min (1 - s) (3/4) ≤ 1 - s := min_le_left _ _
      have : 0 < 1 - s := by linarith [hs.2]
      linarith
    have ht2 : t + 1/4 < 1 := by
      have : min (1 - s) (3/4) ≤ 3/4 := min_le_right _ _
      linarith
    rw [hrel w v (Ne.symm hv.1) s t hs.1 ht0 ht1, hrel v z1 hv.2 t (1/4) ht0 (by norm_num) ht2]
  -- integrate: a w s = κ log s + c w
  have hlog : ∀ w, ∀ s ∈ Set.Ioo (0:ℝ) 1, a w s = κ * Real.log s + (a w (1/2) - κ * Real.log (1/2)) := by
    intro w
    let g : ℝ → ℝ := fun s => a w s - κ * Real.log s
    have hgd : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt g 0 s := by
      intro s hs
      have h1 := (had w s hs).hasDerivAt.sub ((Real.hasDerivAt_log hs.1.ne').const_mul κ)
      have hs0 : s ≠ 0 := hs.1.ne'
      have h2 : deriv (a w) s - κ * s⁻¹ = 0 := by
        rw [show κ = s * a' w s from (hκ w s hs).symm]
        show deriv (a w) s - s * deriv (a w) s * s⁻¹ = 0
        rw [mul_comm s, mul_assoc, mul_inv_cancel₀ hs0, mul_one, sub_self]
      convert h1 using 1
      exact h2.symm
    have hconst : ∀ s ∈ Set.Ioo (0:ℝ) 1, g s = g (1/2) := by
      intro s hs
      exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (fun y hy => (hgd y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hgd y hy).deriv) hs ⟨by norm_num, by norm_num⟩
    intro s hs
    have := hconst s hs
    simp only [g] at this
    linarith
  set c : Fin n → ℝ := fun w => a w (1/2) - κ * Real.log (1/2) with hc
  have hHform : ∀ x ∈ S n, H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w := by
    intro x hx
    rw [heul x hx, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [hlog w (x w) ⟨hx.1 w, coord_lt_one (by omega) hx w⟩]
    simp only [c]; ring
  -- κ > 0 from strict convexity
  refine ⟨κ, ?_, c, hHform⟩
  by_contra hκpos
  push Not at hκpos
  let z0 : Fin n := ⟨0, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  have hx : p2 z0 z1 (1/2) (1/4) ∈ S n := p2_mem hn h01 (by norm_num) (by norm_num) (by norm_num)
  have hy : p2 z0 z1 (1/4) (1/2) ∈ S n := p2_mem hn h01 (by norm_num) (by norm_num) (by norm_num)
  set x := p2 z0 z1 (1/2) (1/4)
  set y := p2 z0 z1 (1/4) (1/2)
  have hxy : x ≠ y := by
    intro h; have := congrFun h z0; simp [x, y, p2_w] at this
  have hSΔ : ∀ p ∈ S n, p ∈ Δ n := fun p hp => ⟨fun w => (hp.1 w).le, hp.2⟩
  have hm : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ S n := by
    have := segment_mem hx hy (t := 1/2) ⟨by norm_num, by norm_num⟩
    convert this using 1; funext u; simp; ring
  have hsc := hconv.2 (hSΔ x hx) (hSΔ y hy) hxy (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [hHform _ hm, hHform _ hx, hHform _ hy] at hsc
  have hcvx : ∀ w, ((1/2:ℝ) • x + (1/2:ℝ) • y) w * Real.log (((1/2:ℝ) • x + (1/2:ℝ) • y) w)
      ≤ (1/2) * (x w * Real.log (x w)) + (1/2) * (y w * Real.log (y w)) := by
    intro w
    have := (Real.strictConvexOn_mul_log.convexOn).2 (Set.mem_Ici.mpr (hx.1 w).le)
      (Set.mem_Ici.mpr (hy.1 w).le) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    simpa using this
  have hN : ∑ w, ((1/2:ℝ) • x + (1/2:ℝ) • y) w * Real.log (((1/2:ℝ) • x + (1/2:ℝ) • y) w)
      - ((1/2) * ∑ w, x w * Real.log (x w) + (1/2) * ∑ w, y w * Real.log (y w)) ≤ 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonpos (fun w _ => by linarith [hcvx w])
  have hlinc : ∑ w, c w * ((1/2:ℝ) • x + (1/2:ℝ) • y) w =
      (1/2) * ∑ w, c w * x w + (1/2) * ∑ w, c w * y w := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_); simp; ring
  rw [hlinc] at hsc
  simp only [smul_eq_mul] at hsc
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hκpos hN]

/-- **Theorem 2.23, analytic core, `n ≥ 3`**, with the paper's hypotheses: (ii′) ⇔ (iii). -/
theorem T223_core (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) : FLocal H ↔ ShannonUpToAffine H :=
  ⟨shannon_of_FLocal hn H hconv hreg, FLocal_of_shannon⟩

/-- For `n = 2`, (ii′) holds for every `H`: one coordinate determines a point of `S 2`. -/
theorem T223_n2 (H : (Fin 2 → ℝ) → ℝ) : FLocal H := by
  intro w x hx y hy hxy
  have : x = y := by
    have hx2 := hx.2; have hy2 := hy.2
    simp only [Fin.sum_univ_two] at hx2 hy2
    funext u
    fin_cases w <;> fin_cases u <;> simp_all <;> linarith
  rw [this]


/-! ### Fidelity: `F_w = ∂_w Ĥ` on the open simplex -/

/-- the homogeneous extension `Ĥ(y) = |y| H(y/|y|)` -/
def Hhat (H : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ := (∑ u, y u) * H ((∑ u, y u)⁻¹ • y)

/-- For `H` `C^1` on the open simplex and `x ∈ S`, the partial derivative of the homogeneous
extension `Ĥ` in coordinate `w` at `x` exists and equals `F H w x`. -/
theorem F_eq_partial_Hhat {H : (Fin n → ℝ) → ℝ} (hreg : CkOnS 1 H) {x : Fin n → ℝ} (hx : x ∈ S n)
    (w : Fin n) : HasDerivAt (fun t : ℝ => Hhat H (x + t • Pi.single w 1)) (F H w x) 0 := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  set d : Fin n → ℝ := Pi.single w 1 - x with hd
  have hdsum : ∑ u, d u = 0 := by simp [hd, Finset.sum_sub_distrib, hx.2]
  let σ : ℝ → ℝ := fun t => t / (1 + t)
  have hσ : HasDerivAt σ 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add 1
    have := (hasDerivAt_id (0:ℝ)).div h1 (by norm_num)
    convert this using 1
    · funext t; simp [σ]
    · norm_num
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσt : Filter.Tendsto σ (nhds 0) (nhds 0) := by
    have := hσ.continuousAt.tendsto; rwa [hσ0] at this
  have hev1 : ∀ᶠ t in nhds (0:ℝ), x + σ t • d ∈ S n := hσt.eventually (mem_S_line hx d hdsum)
  have hev2 : ∀ᶠ t in nhds (0:ℝ), 0 < 1 + t := by
    have : Filter.Tendsto (fun t : ℝ => 1 + t) (nhds 0) (nhds (1 + 0)) :=
      (continuous_const.add continuous_id).continuousAt
    exact this.eventually (lt_mem_nhds (by norm_num))
  have hev : (fun t : ℝ => Hhat H (x + t • Pi.single w 1)) =ᶠ[nhds 0]
      (fun t => (1 + t) * G (x + σ t • d)) := by
    filter_upwards [hev1, hev2] with t h1 h2
    have hsum : ∑ u, (x + t • (Pi.single w 1 : Fin n → ℝ)) u = 1 + t := by
      simp [Finset.sum_add_distrib, hx.2, ← Finset.mul_sum]
    have hpt : (1 + t)⁻¹ • (x + t • (Pi.single w 1 : Fin n → ℝ)) = x + σ t • d := by
      funext u
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hd, Pi.sub_apply, σ]
      field_simp
      ring
    simp only [Hhat, hsum, hpt]
    rw [hHG h1]
  -- derivative of the right side
  have hGx : HasFDerivAt G (fderiv ℝ G x) (x + σ 0 • d) := by
    rw [hσ0, zero_smul, add_zero]; exact (hGd.differentiableAt (hU.mem_nhds (hSU hx))).hasFDerivAt
  have hline : HasDerivAt (fun t => x + σ t • d) ((1:ℝ) • d) 0 := (hσ.smul_const d).const_add x
  have hcomp : HasDerivAt (fun t => G (x + σ t • d)) (fderiv ℝ G x ((1:ℝ) • d)) 0 :=
    hGx.comp_hasDerivAt (0:ℝ) hline
  have h1t : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add 1
  have hprod := h1t.mul hcomp
  have hval : 1 * G (x + σ 0 • d) + (1 + 0) * fderiv ℝ G x ((1:ℝ) • d) = F H w x := by
    rw [hσ0, zero_smul, add_zero, one_smul, add_zero, one_mul, one_mul, ← hHG hx]
    simp only [F]
    congr 1
    rw [clm_decomp _ d hdsum w]
    have : ∀ v, d v * fderiv ℝ G x (e v w) = x v * D H w v x - (if v = w then D H w w x else 0) := by
      intro v
      have hD := D_eq_fderiv hU hSU hGd hHG w v hx
      have hev' : e v w = - e w v := by simp [e]
      rw [hev', map_neg, ← hD]
      by_cases hvw : v = w
      · subst hvw; simp [D_self]
      · simp [hd, Pi.single_apply, hvw]
    rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [D_self]
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq hev




/-! ### Theorem 2.23: behavioural statements -/

section beh223
variable {H : (Fin n → ℝ) → ℝ}

lemma Tg_lin (x y z : Fin n → ℝ) (a b : ℝ) :
    Tg H x (a • y + b • z) = a * Tg H x y + b * Tg H x z := by
  simp only [Tg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun _ _ => by ring)

lemma Tg_single (x : Fin n → ℝ) (w : Fin n) : Tg H x (Pi.single w 1) = F H w x := by
  simp [Tg, Pi.single_apply]

/-- `F_w` increases strictly along the ray from `x` towards the vertex `e_w` (the note's tangent
argument, H9-note.tex lines 1336-1339, in any dimension) -/
lemma F_ray (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {x : Fin n → ℝ} (hx : x ∈ S n)
    (w : Fin n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hy : (1 - t) • x + t • Pi.single w (1:ℝ) ∈ S n) (hxw : x w < 1) :
    F H w x < F H w ((1 - t) • x + t • Pi.single w (1:ℝ)) := by
  set y := (1 - t) • x + t • Pi.single w (1:ℝ) with hydef
  have hne : y ≠ x := by
    intro h
    have h' : y w = x w := by rw [h]
    simp only [hydef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h'
    nlinarith
  have h1 : Tg H x y < H y := lt_of_le_of_ne (support_le hconv.convexOn hreg hx (S_sub_Δ hy))
    (fun h => hne (support_eq hconv hreg hx (S_sub_Δ hy) h))
  have h2 : Tg H y x ≤ H x := support_le hconv.convexOn hreg hy (S_sub_Δ hx)
  have e1 : Tg H x y = (1 - t) * H x + t * F H w x := by
    rw [hydef, Tg_lin, Tg_self hreg hx, Tg_single]
  have e2 : Tg H y y = (1 - t) * Tg H y x + t * F H w y := by
    have := Tg_lin (H := H) y x (Pi.single w 1) (1 - t) t
    rw [Tg_single] at this
    exact this
  rw [Tg_self hreg hy] at e2
  have h3 : (1 - t) * Tg H y x ≤ (1 - t) * H x := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : t * F H w x < t * F H w y := by linarith
  exact lt_of_mul_lt_mul_left h4 ht0.le

/-- under (ii′), `F_w(x)` is a strictly increasing function of `x_w` -/
lemma FLocal_strictMono (hn : 2 ≤ n) (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    (hF : FLocal H) (w : Fin n) {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n) (hlt : x w < y w) :
    F H w x < F H w y := by
  have hxw1 : x w < 1 := coord_lt_one hn hx w
  have hyw1 : y w < 1 := coord_lt_one hn hy w
  set t := (y w - x w) / (1 - x w) with htdef
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := by rw [htdef, div_lt_one (by linarith)]; linarith
  have hz : (1 - t) • x + t • Pi.single w (1:ℝ) ∈ S n := by
    refine ⟨fun v => ?_, ?_⟩
    · by_cases hv : v = w
      · subst hv; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
        nlinarith [hx.1 v]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hv, ite_false,
          mul_zero, add_zero]
        exact mul_pos (by linarith) (hx.1 v)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, Finset.sum_pi_single', Finset.mem_univ, ite_true]
      ring
  have hzw : ((1 - t) • x + t • Pi.single w (1:ℝ) : Fin n → ℝ) w = y w := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, htdef]
    field_simp
    ring
  rw [← hF w _ hz y hy hzw]
  exact F_ray hconv hreg hx w ht0 ht1 hz hxw1

lemma FLocal_mono_iff (hn : 2 ≤ n) (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    (hF : FLocal H) (w : Fin n) {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n) :
    F H w x < F H w y ↔ x w < y w := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    rcases h'.lt_or_eq with h'' | h''
    · exact absurd (FLocal_strictMono hn hconv hreg hF w hy hx h'') (by linarith)
    · rw [hF w y hy x hx h''] at h; exact lt_irrefl _ h
  · exact FLocal_strictMono hn hconv hreg hF w hx hy

lemma Pr_eq_rev {μ : Fin n → ℝ} (hμ : μ ∈ S n) {π : Policy n m} {a : Fin m} (ha : 0 < Pa π a)
    (w : Fin n) : Pr μ π a w = Pa π a * rev μ π a w / μ w := by
  simp only [rev]
  field_simp [(hμ.1 w).ne', ha.ne']

lemma sum_Pa_rev {μ : Fin n → ℝ} (hμ : μ ∈ S n) {π : Policy n m} (hπ : Feasible μ π)
    (hPa : ∀ a, 0 < Pa π a) (w : Fin n) : ∑ a, Pa π a * rev μ π a w = μ w := by
  have h1 : ∀ a, Pa π a * rev μ π a w = ∑ k, if π.act k = a then π.p k * π.γ k w else 0 := by
    intro a; simp only [rev, Pr]; field_simp [(hμ.1 w).ne', (hPa a).ne']
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ k : Fin π.K, (∑ a, if π.act k = a then π.p k * π.γ k w else 0) = π.p k * π.γ k w := by
    intro k; simp
  simp only [h2]
  have := congrFun hπ.2.2.2 w
  simpa [Finset.sum_apply] using this

/-- (i) of Theorem 2.23 for action sets `Fin m`: for every state `w`, two problems with the same
prior (in the open simplex) and the same action set, with optimal policies having interior posteriors,
all actions chosen, equal `P(a)` and equal `u(·,w)`, have equal `P(·|w)`. -/
def ChoiceInv (H : (Fin n → ℝ) → ℝ) (m : ℕ) : Prop :=
  ∀ (w : Fin n) (μ : Fin n → ℝ) (u u' : Fin m → Fin n → ℝ) (π π' : Policy n m), μ ∈ S n →
    Optimal H μ u π → Optimal H μ u' π' →
    (∀ j, 0 < π.p j → π.γ j ∈ S n) → (∀ j, 0 < π'.p j → π'.γ j ∈ S n) →
    (∀ a, 0 < Pa π a) → (∀ a, Pa π a = Pa π' a) → (∀ a, u a w = u' a w) →
    ∀ a, Pr μ π a w = Pr μ π' a w

/-- (ii) of Theorem 2.23: for every `w` one `g_w` with `u(a,w) − u(b,w) = g_w(γ^a(w), γ^b(w))` for all
chosen `a, b` of every optimal policy with interior posteriors, in every problem. -/
def BehStateDiff (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ w : Fin n, ∃ g : ℝ → ℝ → ℝ, ∀ (m : ℕ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m),
    μ ∈ S n → Optimal H μ u π → (∀ j, 0 < π.p j → π.γ j ∈ S n) →
    ∀ a b, 0 < Pa π a → 0 < Pa π b → u a w - u b w = g (rev μ π a w) (rev μ π b w)

theorem FLocal_of_behDiff (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) :
    BehStateDiff H → FLocal H := by
  intro hB w x hx y hy hxy
  obtain ⟨g, hg⟩ := hB w
  have key : ∀ x ∈ S n, ∀ z ∈ S n, F H w x - F H w z = g (x w) (z w) := by
    intro x hx z hz
    obtain ⟨hμ, hopt, hint, hPa, hrev⟩ := two_point_problem hconv hreg hx hz
    have := hg 2 _ _ _ hμ hopt hint 0 1 (hPa 0) (hPa 1)
    simp only [hrev, Pi.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact this
  have h1 := key x hx y hy
  have h2 := key y hy y hy
  rw [hxy] at h1
  linarith

theorem behDiff_of_FLocal (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) :
    FLocal H → BehStateDiff H := by
  intro hF w
  classical
  let a : ℝ → ℝ := fun s => if h : ∃ x ∈ S n, x w = s then F H w (Classical.choose h) else 0
  have ha : ∀ x ∈ S n, a (x w) = F H w x := by
    intro x hx
    have h : ∃ y ∈ S n, y w = x w := ⟨x, hx, rfl⟩
    simp only [a, dif_pos h]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    exact hF w _ h1 x hx h2
  refine ⟨fun s t => a s - a t, ?_⟩
  intro m μ u π hμ hopt hint b b' hb hb'
  obtain ⟨θ, hθ⟩ := foc_rev hconv hreg hμ hopt hint
  obtain ⟨hS1, hθ1⟩ := hθ b hb
  obtain ⟨hS2, hθ2⟩ := hθ b' hb'
  simp only
  rw [ha _ hS1, ha _ hS2]
  have := hθ1 w; have := hθ2 w
  linarith

/-- (ii′) ⇒ (i), for every `n ≥ 2` and every action set (the note's `n = 2` argument, which works in
any dimension once (ii′) holds). -/
theorem choiceInv_of_FLocal (hn : 2 ≤ n) (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    (hF : FLocal H) (m : ℕ) : ChoiceInv H m := by
  intro w μ u u' π π' hμ hopt hopt' hint hint' hPa hPaeq hu a
  obtain ⟨θ, hθ⟩ := foc_rev hconv hreg hμ hopt hint
  obtain ⟨θ', hθ'⟩ := foc_rev hconv hreg hμ hopt' hint'
  have hPa' : ∀ b, 0 < Pa π' b := fun b => hPaeq b ▸ hPa b
  have hS : ∀ b, rev μ π b ∈ S n := fun b => (hθ b (hPa b)).1
  have hS' : ∀ b, rev μ π' b ∈ S n := fun b => (hθ' b (hPa' b)).1
  have hFb : ∀ b, F H w (rev μ π b) = u b w - θ w := fun b => by
    have := (hθ b (hPa b)).2 w; linarith
  have hFb' : ∀ b, F H w (rev μ π' b) = u b w - θ' w := fun b => by
    have := (hθ' b (hPa' b)).2 w; rw [← hu b] at this; linarith
  have hsum := sum_Pa_rev hμ hopt.1 hPa w
  have hsum' := sum_Pa_rev hμ hopt'.1 hPa' w
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨a, Finset.mem_univ a⟩
  have hθeq : θ w = θ' w := by
    rcases lt_trichotomy (θ w) (θ' w) with h | h | h
    · exfalso
      have hlt : ∀ b, rev μ π' b w < rev μ π b w := fun b =>
        (FLocal_mono_iff hn hconv hreg hF w (hS' b) (hS b)).1 (by rw [hFb, hFb']; linarith)
      have : ∑ b, Pa π' b * rev μ π' b w < ∑ b, Pa π b * rev μ π b w :=
        Finset.sum_lt_sum_of_nonempty hne (fun b _ => by
          rw [← hPaeq b]; exact mul_lt_mul_of_pos_left (hlt b) (hPa b))
      linarith
    · exact h
    · exfalso
      have hlt : ∀ b, rev μ π b w < rev μ π' b w := fun b =>
        (FLocal_mono_iff hn hconv hreg hF w (hS b) (hS' b)).1 (by rw [hFb, hFb']; linarith)
      have : ∑ b, Pa π b * rev μ π b w < ∑ b, Pa π' b * rev μ π' b w :=
        Finset.sum_lt_sum_of_nonempty hne (fun b _ => by
          rw [← hPaeq b]; exact mul_lt_mul_of_pos_left (hlt b) (hPa b))
      linarith
  have hreq : rev μ π a w = rev μ π' a w := by
    rcases lt_trichotomy (rev μ π a w) (rev μ π' a w) with h | h | h
    · have := (FLocal_mono_iff hn hconv hreg hF w (hS a) (hS' a)).2 h
      rw [hFb, hFb', hθeq] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := (FLocal_mono_iff hn hconv hreg hF w (hS' a) (hS a)).2 h
      rw [hFb, hFb', hθeq] at this; exact absurd this (lt_irrefl _)
  rw [Pr_eq_rev hμ (hPa a), Pr_eq_rev hμ (hPa' a), hreq, hPaeq a]

/-- Step 1 of (i₂) ⇒ (ii′) (note, H9-note.tex lines 1348-1353), with `p = 1/2` and `y(z) = c − z` -/
lemma step1 (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) (hI : ChoiceInv H 2) (w : Fin n)
    {c z z' : Fin n → ℝ} (hz : z ∈ S n) (hcz : c - z ∈ S n) (hz' : z' ∈ S n) (hcz' : c - z' ∈ S n)
    (hD : F H w z - F H w (c - z) = F H w z' - F H w (c - z')) : z w = z' w := by
  let q : Fin 2 → ℝ := ![1/2, 1/2]
  let xs : Fin 2 → (Fin n → ℝ) := ![z, c - z]
  let xs' : Fin 2 → (Fin n → ℝ) := ![z', c - z']
  let η : Fin n → ℝ := Pi.single w (F H w z - F H w z')
  have hq : ∀ a, 0 < q a := by intro a; fin_cases a <;> simp [q]
  have hq1 : ∑ a, q a = 1 := by simp [q, Fin.sum_univ_two]; norm_num
  have hxs : ∀ a, xs a ∈ S n := by intro a; fin_cases a <;> simp [xs, hz, hcz]
  have hxs' : ∀ a, xs' a ∈ S n := by intro a; fin_cases a <;> simp [xs', hz', hcz']
  have hs : ∑ a, q a • xs a = (1/2:ℝ) • c := by
    funext u; simp [q, xs, Fin.sum_univ_two]; ring
  have hs' : ∑ a, q a • xs' a = (1/2:ℝ) • c := by
    funext u; simp [q, xs', Fin.sum_univ_two]; ring
  have hμ : (1/2:ℝ) • c ∈ S n := by
    have : (1/2:ℝ) • c = (1/2:ℝ) • z + (1/2:ℝ) • (c - z) := by funext u; simp; ring
    rw [this]; exact mid_mem hz hcz
  have hA := (tangent_optimal hconv hreg hq hq1 hxs 0).1
  have hB := (tangent_optimal hconv hreg hq hq1 hxs' η).1
  rw [hs] at hA; rw [hs'] at hB
  have hu : ∀ a, (fun a w => F H w (xs a) + (0 : Fin n → ℝ) w) a w =
      (fun a w => F H w (xs' a) + η w) a w := by
    intro a; fin_cases a
    · simp [xs, xs', η]
    · simp [xs, xs', η]; linarith
  have := hI w _ _ _ _ _ hμ hA hB (fun j _ => hxs j) (fun j _ => hxs' j)
    (fun a => by rw [canon_Pa]; exact hq a) (fun a => by rw [canon_Pa, canon_Pa]) hu 0
  rw [canon_Pr, canon_Pr] at this
  have h2 : (1/2:ℝ) * z w / ((1/2:ℝ) • c) w = (1/2) * z' w / ((1/2:ℝ) • c) w := this
  rw [div_left_inj' (hμ.1 w).ne'] at h2
  linarith

/-- Step 2 of (i₂) ⇒ (ii′) (note, lines 1355-1362), proved without the countability argument:
the difference `D(z) = F_w(z) − F_w(c − z)` is constant on each slice `{z_w = s}` -/
lemma step2 (hn : 2 ≤ n) (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) (hI : ChoiceInv H 2)
    (w : Fin n) {c z z' : Fin n → ℝ} (hz : z ∈ S n) (hcz : c - z ∈ S n) (hz' : z' ∈ S n)
    (hcz' : c - z' ∈ S n) (hw : z w = z' w) :
    F H w z - F H w (c - z) = F H w z' - F H w (c - z') := by
  have hreg' := hreg
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg'
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  let Fg : (Fin n → ℝ) → ℝ := fun y => G y + ∑ v, y v * fderiv ℝ G y (e w v)
  have hFg : ∀ y ∈ S n, F H w y = Fg y := by
    intro y hy
    have := fun v => D_eq_fderiv hU hSU hGd hHG w v hy
    simp only [F, Fg, hHG hy, this]
  have hFc : ContinuousOn Fg U := by
    have h1 : ContinuousOn (fderiv ℝ G) U := hG.continuousOn_fderiv_of_isOpen hU (by norm_num)
    apply hG.continuousOn.add
    apply continuousOn_finsetSum; intro v _
    exact (continuous_apply v).continuousOn.mul (h1.clm_apply continuousOn_const)
  let Dg : (Fin n → ℝ) → ℝ := fun y => Fg y - Fg (c - y)
  have hDg : ∀ y, y ∈ S n → c - y ∈ S n → F H w y - F H w (c - y) = Dg y := by
    intro y hy hcy; simp only [Dg, hFg y hy, hFg _ hcy]
  have hseg : ∀ a b, a ∈ S n → c - a ∈ S n → b ∈ S n → c - b ∈ S n → ∀ t ∈ Set.Icc (0:ℝ) 1,
      (1 - t) • a + t • b ∈ S n ∧ c - ((1 - t) • a + t • b) ∈ S n := by
    intro a b ha hca hb hcb t ht
    refine ⟨convex_S n ha hb (by linarith [ht.2]) ht.1 (by ring), ?_⟩
    have : c - ((1 - t) • a + t • b) = (1 - t) • (c - a) + t • (c - b) := by funext u; simp; ring
    rw [this]; exact convex_S n hca hcb (by linarith [ht.2]) ht.1 (by ring)
  have hivt : ∀ a b, a ∈ S n → c - a ∈ S n → b ∈ S n → c - b ∈ S n → ∀ r, Dg a ≤ r → r ≤ Dg b →
      ∃ t ∈ Set.Icc (0:ℝ) 1, Dg ((1 - t) • a + t • b) = r := by
    intro a b ha hca hb hcb r h1 h2
    have hcont : ContinuousOn (fun t : ℝ => Dg ((1 - t) • a + t • b)) (Set.Icc 0 1) := by
      apply ContinuousOn.sub
      · exact hFc.comp (by fun_prop) (fun t ht => hSU (hseg a b ha hca hb hcb t ht).1)
      · exact hFc.comp (by fun_prop) (fun t ht => hSU (hseg a b ha hca hb hcb t ht).2)
    have hr : r ∈ Set.Icc ((fun t : ℝ => Dg ((1 - t) • a + t • b)) 0)
        ((fun t : ℝ => Dg ((1 - t) • a + t • b)) 1) := by
      simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]; exact ⟨h1, h2⟩
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc zero_le_one hcont hr
    exact ⟨t, ht, hteq⟩
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨v, hv⟩ := exists_ne w
  have hew : e w v w = 1 := by simp [e_apply, Ne.symm hv]
  have hcontA : ∀ a, a ∈ S n → c - a ∈ S n →
      ContinuousAt (fun δ : ℝ => Dg (a + δ • e w v)) 0 := by
    intro a ha hca
    apply ContinuousAt.sub
    · exact (hFc.continuousAt (hU.mem_nhds (hSU ha))).comp_of_eq (by fun_prop) (by simp)
    · exact (hFc.continuousAt (hU.mem_nhds (hSU hca))).comp_of_eq (by fun_prop) (by simp)
  have hline : ∀ a, a ∈ S n → c - a ∈ S n →
      ∀ᶠ δ in nhds (0:ℝ), a + δ • e w v ∈ S n ∧ c - (a + δ • e w v) ∈ S n := by
    intro a ha hca
    have h1 := mem_S_line ha (e w v) (sum_e w v)
    have h2 := mem_S_line hca (-e w v) (by simp [sum_e])
    filter_upwards [h1, h2] with δ hδ1 hδ2
    refine ⟨hδ1, ?_⟩
    have : c - (a + δ • e w v) = (c - a) + δ • (-e w v) := by funext u; simp; ring
    rw [this]; exact hδ2
  have key : ∀ a b, a ∈ S n → c - a ∈ S n → b ∈ S n → c - b ∈ S n → a w = b w → Dg a < Dg b →
      False := by
    intro a b ha hca hb hcb hab hlt
    obtain ⟨t, ht, hta⟩ := hivt a b ha hca hb hcb ((Dg a + Dg b) / 2) (by linarith) (by linarith)
    have hevA : ∀ᶠ δ in nhds (0:ℝ), Dg (a + δ • e w v) < (Dg a + Dg b) / 2 :=
      (hcontA a ha hca).eventually_lt continuousAt_const (by simp; linarith)
    have hevB : ∀ᶠ δ in nhds (0:ℝ), (Dg a + Dg b) / 2 < Dg (b + δ • e w v) :=
      continuousAt_const.eventually_lt (hcontA b hb hcb) (by simp; linarith)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (((hline a ha hca).and hevA).and ((hline b hb hcb).and hevB))
    have hδ : dist (ε / 2) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    obtain ⟨⟨⟨hA1, hA2⟩, hA3⟩, ⟨⟨hB1, hB2⟩, hB3⟩⟩ := hball hδ
    obtain ⟨t', ht', ht'eq⟩ := hivt _ _ hA1 hA2 hB1 hB2 _ hA3.le hB3.le
    have hP1 := hseg a b ha hca hb hcb t ht
    have hP2 := hseg _ _ hA1 hA2 hB1 hB2 t' ht'
    have h := step1 hconv hreg hI w hP1.1 hP1.2 hP2.1 hP2.2
      (by rw [hDg _ hP1.1 hP1.2, hDg _ hP2.1 hP2.2, hta, ht'eq])
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hew] at h
    rw [hab] at h
    have : ε / 2 = 0 := by linear_combination -h
    linarith
  rw [hDg z hz hcz, hDg z' hz' hcz']
  rcases lt_trichotomy (Dg z) (Dg z') with h | h | h
  · exact (key z z' hz hcz hz' hcz' hw h).elim
  · exact h
  · exact (key z' z hz' hcz' hz hcz hw.symm h).elim

/-- (i₂) ⇒ (ii′), for every `n ≥ 2`, under `C^1` only (the note uses `C^2`). -/
theorem FLocal_of_choiceInv2 (hn : 2 ≤ n) (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    (hI : ChoiceInv H 2) : FLocal H := by
  intro w x hx y hy hxy
  have hcx : (x + y) - x = y := by funext u; simp
  have hcy : (x + y) - y = x := by funext u; simp
  have := step2 hn hconv hreg hI w (c := x + y) hx (by rw [hcx]; exact hy) hy (by rw [hcy]; exact hx) hxy
  rw [hcx, hcy] at this
  linarith

end beh223


/-! ### Theorem 2.23: the full statement -/

lemma CkOnS_mono {k l : ℕ} (hkl : l ≤ k) {H : (Fin n → ℝ) → ℝ} (h : CkOnS k H) : CkOnS l H := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := h
  exact ⟨U, hU, hSU, G, hG.of_le (by exact_mod_cast hkl), hHG⟩

/-- **Theorem 2.23, `n ≥ 3`** (paper's hypotheses: strictly convex, `C^2` on the open simplex):
(i) ⇔ (iii), (i) for two-action problems ⇔ (iii), and (ii) ⇔ (iii). -/
theorem T223 (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) :
    ((∀ m, ChoiceInv H m) ↔ ShannonUpToAffine H) ∧ (ChoiceInv H 2 ↔ ShannonUpToAffine H) ∧
    (BehStateDiff H ↔ ShannonUpToAffine H) := by
  have h1 : CkOnS 1 H := CkOnS_mono (by norm_num) hreg
  have hn2 : 2 ≤ n := by omega
  have hA : ChoiceInv H 2 → ShannonUpToAffine H := fun hI =>
    shannon_of_FLocal hn H hconv hreg (FLocal_of_choiceInv2 hn2 hconv h1 hI)
  have hB : ShannonUpToAffine H → ∀ m, ChoiceInv H m := fun hS =>
    choiceInv_of_FLocal hn2 hconv h1 (FLocal_of_shannon hS)
  refine ⟨⟨fun h => hA (h 2), hB⟩, ⟨hA, fun hS => hB hS 2⟩, ⟨fun h => ?_, fun hS => ?_⟩⟩
  · exact shannon_of_FLocal hn H hconv hreg (FLocal_of_behDiff hconv h1 h)
  · exact behDiff_of_FLocal hconv h1 (FLocal_of_shannon hS)

/-- **Theorem 2.23, `n = 2`**: (i) (for every action set) and (ii) hold for every strictly convex
`C^1` generator. -/
theorem T223_n2_beh (H : (Fin 2 → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ 2) H) (hreg : CkOnS 1 H) :
    (∀ m, ChoiceInv H m) ∧ BehStateDiff H :=
  ⟨choiceInv_of_FLocal le_rfl hconv hreg (T223_n2 H), behDiff_of_FLocal hconv hreg (T223_n2 H)⟩

end LPB2

#print axioms LPB2.T223
#print axioms LPB2.T223_n2_beh
#print axioms LPB2.FLocal_of_choiceInv2
#print axioms LPB2.choiceInv_of_FLocal
#print axioms LPB2.FLocal_of_behDiff
#print axioms LPB2.behDiff_of_FLocal
#print axioms LPB2.T223_core
#print axioms LPB2.F_eq_partial_Hhat
#print axioms LPB2.foc
#print axioms LPB2.tangent_optimal
