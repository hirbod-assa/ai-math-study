/-
CREDIT result: Part B, Theorem 2.15 (pB:T1b, "transitivity; entropy on classes"); note: H9-note.tex Lemma L:int and
Theorem T1(b) (T:b), with Theorem T:a / Lemma L:conn for the link invariance <-> ratio form.

Statement in words: Assume (H) [H continuous, strictly convex on the simplex, differentiable inside], n >= 3. If
{i,j} and {j,k} are invariant, then D_ij H = kappa log(g_i/g_j) + c_ij and D_jk H = kappa log(g_j/g_k) + c_jk with one
kappa > 0, and {i,k} is invariant. On a set C of >= 3 pairwise invariant states,
H = kappa_C s Ent(g(.|C)) + sum_{w in C} b_w g_w + G_C((g_w)_{w not in C}), s = g(C).

Lean statement (main theorems):
  LPB2.T215_beh_part1 (n >= 3, strictly convex, C^2; {i,j}, {j,k} Invariant)
        exists kappa > 0, c1, c2: D_ij H = kappa log(x_i/x_j) + c1, D_jk H = kappa log(x_j/x_k) + c2,
        D_ik H = kappa log(x_i/x_k) + (c1 + c2) on S n, RatioForm H i k, and PairForm H i k (Ioo 0 1) (S n).
  LPB2.T215_beh_part2 (n >= 3, strictly convex, C^2, |C| >= 3, all pairs of C Invariant)
        exists kappa > 0, b, GC with GC depending only on the coordinates outside C and
        H x = kappa * entC C x + sum_{w in C} b_w x_w + GC x for x in S n.
  Analytic versions: LPB2.T215_part1, LPB2.T215_part2 (ratio-form hypotheses), LPB2.logform_of_two_pairs (Lemma
  L:int, C^2), LPB2.D_strictMono (Lemma L:mono). Link: LPB2.ratioForm_of_inv, LPB2.ratioForm_of_winv (Theorem 2.14
  (i) => (ii), (i') => (ii), C^1).

SPECIALISED (Lean-checked, specialised: C^2, interior, and "{i,k} invariant" replaced by its ratio form):
  (1) The conclusion "{i,k} is invariant" is proved in the form "D_ik H = kappa log(x_i/x_k) + const" (Theorem 2.14
      (ii) for {i,k}) plus the interior form (iii) for {i,k}. Going from there to invariance needs Theorem 2.14
      (ii) => (i), which passes through the boundary extension of (iii) (claimed, unrefereed) and is not covered.
  (2) H is assumed C^2 on the open simplex instead of only differentiable (the note's Lemma L:int is proved for C^1
      with a distributional/mollifier argument; the Lean proof uses the C^2 route the note mentions after Lemma
      L:int, H9-note.tex lines 571-573).
  (3) Part 2 is proved on the open simplex only; the boundary extension ("[new step]", claimed, unrefereed) is not
      covered. Continuity of G_C is not asserted.
  The hypotheses "invariant" are the behavioural ones (as in CREDIT); weak invariance works the same way
  (ratioForm_of_winv).

Definitions and fidelity (CREDIT partB.tex lines 121-130, 138-142; note H9-note.tex lines 299-420, 539-618):
  * S n, Delta n, e, D, CkOnS as in T225_pairwise_state.lean. StrictConvexOn R (Delta n) H: strict convexity on the
    closed simplex (part of (H)).
  * Invariant H i j: for every m, prior mu in S n, payoffs u with u(a,i) = u(a,j) for all a, and every optimal
    policy pi: Pr mu pi a i = Pr mu pi a j for all a (partB.tex line 127). RatioForm H i j: exists phi with
    D_{ij}H(x) = phi(x_i/x_j) on S n. PairForm: the form (iii) of Theorem 2.14 (see T214_one_pair.lean).
  * entC C x = sum_{w in C} x_w log x_w - s log s with s = sum_{w in C} x_w, which equals s * sum_{w in C} q_w log q_w,
    q = x(.|C) (the CREDIT term kappa_C s Ent(gamma(.|C)) divided by kappa_C).
  * "GC depends only on the coordinates outside C" is: x_w = y_w for all w not in C implies GC x = GC y.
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

Proof route: invariance => ratio form by Theorem 2.14 (i) => (ii) (see T214_one_pair.lean: two-action problems of
Lemma L:real(b), then an intermediate-value argument replacing Lemma L:conn). Then note Lemma L:int (C^2 variant),
Theorem T:b (lines 574-618); kappa > 0 from Lemma L:mono applied between ratios 1 and 2; part 2: common kappa through
overlapping pairs (pivot state), then H - kappa entC - b.x has zero derivative along every segment inside a fibre
{x_w fixed for w not in C}.

Not covered: "{i,k} invariant" in behavioural form (needs the unrefereed boundary step); the C^1 (only
differentiable) case of Lemma L:int; the boundary extension of part 2. The file also carries shared infrastructure
(Theorems 2.14, 2.19, 2.25 lemmas).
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


/-! ### Theorem 2.14: definitions and (iii) ⇒ (i) -/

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

/-! ### Theorem 2.14: (i), (i′) ⇒ (ii) ⇒ (iii) on the open simplex -/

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

lemma ratio_alg {xi xj yi yj mi mj c : ℝ} (hc : c ≠ 0) (hmi : 0 < mi) (hmj : 0 < mj) (hxj : 0 < xj)
    (hyj : 0 < yj) (h0 : c * xi / mi = c * xj / mj) (h1 : c * yi / mi = c * yj / mj) :
    xi / xj = yi / yj := by
  rw [div_eq_div_iff hmi.ne' hmj.ne'] at h0 h1
  rw [div_eq_div_iff hxj.ne' hyj.ne']
  have : c * mj * (xi * yj - yi * xj) = 0 := by linear_combination yj * h0 - xj * h1
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hc hmj.ne')
  · linarith

/-- the two-point problem with `u(a,i) = u(a,j)` (the note's Lemma L:real(b), "if" part) -/
lemma two_point_inv (hreg : CkOnS 1 H) {i j : Fin n} (hij : i ≠ j) {x y : Fin n → ℝ}
    (hx : x ∈ S n) (hy : y ∈ S n) (hD : D H i j x = D H i j y) :
    ∀ a : Fin 2, (fun a w => F H w ((![x, y] : Fin 2 → (Fin n → ℝ)) a) +
      (Pi.single i (- D H i j x) : Fin n → ℝ) w) a i =
      (fun a w => F H w ((![x, y] : Fin 2 → (Fin n → ℝ)) a) +
      (Pi.single i (- D H i j x) : Fin n → ℝ) w) a j := by
  have hlin := hlin_of_C1 hreg
  intro a
  have hxs : (![x, y] : Fin 2 → (Fin n → ℝ)) a ∈ S n := by fin_cases a <;> simp [hx, hy]
  have h1 := F_sub hlin hxs i j
  have h2 : D H i j ((![x, y] : Fin 2 → (Fin n → ℝ)) a) = D H i j x := by
    fin_cases a
    · rfl
    · exact hD.symm
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)]
  linarith

/-- (i) ⇒ property (P) of the note (Lemma L:conn): equal `D_{ij}H` forces equal ratio `γ_i/γ_j` -/
lemma P_of_inv (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {i j : Fin n} (hij : i ≠ j)
    (hI : Invariant H i j) {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n)
    (hD : D H i j x = D H i j y) : x i / x j = y i / y j := by
  let q : Fin 2 → ℝ := ![1/2, 1/2]
  let xs : Fin 2 → (Fin n → ℝ) := ![x, y]
  have hq : ∀ a, 0 < q a := by intro a; fin_cases a <;> simp [q]
  have hq1 : ∑ a, q a = 1 := by simp [q, Fin.sum_univ_two]; norm_num
  have hxs : ∀ a, xs a ∈ S n := by intro a; fin_cases a <;> simp [xs, hx, hy]
  have hμ : ∑ a, q a • xs a ∈ S n := by
    have : ∑ a, q a • xs a = (1/2:ℝ) • x + (1/2:ℝ) • y := by simp [q, xs, Fin.sum_univ_two]
    rw [this]; exact mid_mem hx hy
  have hopt := (tangent_optimal hconv hreg hq hq1 hxs (Pi.single i (- D H i j x))).1
  have hu := two_point_inv hreg hij hx hy hD
  have h0 := hI 2 _ _ _ hμ hu hopt 0
  have h1 := hI 2 _ _ _ hμ hu hopt 1
  rw [canon_Pr, canon_Pr] at h0 h1
  exact ratio_alg (c := 1/2) (by norm_num) (hμ.1 i) (hμ.1 j) (hx.1 j) (hy.1 j) h0 h1

/-- (i′) ⇒ property (P) -/
lemma P_of_winv (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {i j : Fin n} (hij : i ≠ j)
    (hW : WeakInvariant H i j) {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n)
    (hD : D H i j x = D H i j y) : x i / x j = y i / y j := by
  by_cases hxy : x = y
  · rw [hxy]
  let q : Fin 2 → ℝ := ![1/2, 1/2]
  let xs : Fin 2 → (Fin n → ℝ) := ![x, y]
  have hq : ∀ a, 0 < q a := by intro a; fin_cases a <;> simp [q]
  have hq1 : ∑ a, q a = 1 := by simp [q, Fin.sum_univ_two]; norm_num
  have hxs : ∀ a, xs a ∈ S n := by intro a; fin_cases a <;> simp [xs, hx, hy]
  have hs : ∑ a, q a • xs a = (1/2:ℝ) • x + (1/2:ℝ) • y := by simp [q, xs, Fin.sum_univ_two]
  have hμ : ∑ a, q a • xs a ∈ S n := by rw [hs]; exact mid_mem hx hy
  have hu := two_point_inv hreg hij hx hy hD
  obtain ⟨π, hopt, hPr⟩ := hW 2 (by norm_num) _ (fun a w => F H w ((![x, y] : Fin 2 → (Fin n → ℝ)) a) +
    (Pi.single i (- D H i j x) : Fin n → ℝ) w) hμ hu
  have hchar := (((tangent_optimal hconv hreg hq hq1 hxs (Pi.single i (- D H i j x))).2 π).1 hopt).2
  have hmean := mean_of_support hopt.1 hchar
  have hsum : Pa π 0 + Pa π 1 = 1 := by
    have := sum_Pa π; rw [Fin.sum_univ_two, hopt.1.2.1] at this; exact this
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hxy
  have hPa0 : Pa π 0 = 1/2 := by
    have := congrFun hmean w
    rw [hs] at this
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have h' : (Pa π 0 - 1/2) * (x w - y w) = 0 := by
      have h1 : Pa π 1 = 1 - Pa π 0 := by linarith
      have hm' : Pa π 0 * x w + Pa π 1 * y w = 1 / 2 * x w + 1 / 2 * y w := this
      rw [h1] at hm'; linear_combination hm'
    rcases mul_eq_zero.1 h' with h | h
    · linarith
    · exact absurd (sub_eq_zero.1 h) hw
  have h0 := hPr 0
  rw [Pr_of_support hopt.1.1 hchar, Pr_of_support hopt.1.1 hchar, hPa0] at h0
  have h1 := hPr 1
  rw [Pr_of_support hopt.1.1 hchar, Pr_of_support hopt.1.1 hchar,
    show Pa π 1 = 1/2 by linarith] at h1
  exact ratio_alg (c := 1/2) (by norm_num) (hμ.1 i) (hμ.1 j) (hx.1 j) (hy.1 j) h0 h1

/-- the note's Lemma L:conn, in the form: property (P) gives the ratio form (ii). Proved by the
intermediate value theorem on a segment of a ratio level set and on its image under a small
ratio-changing map (no use of Lemma L:mono). -/
theorem ratioForm_of_P (hreg : CkOnS 1 H) {i j : Fin n} (hij : i ≠ j)
    (hP : ∀ x ∈ S n, ∀ y ∈ S n, D H i j x = D H i j y → x i / x j = y i / y j) :
    RatioForm H i j := by
  have key : ∀ a ∈ S n, ∀ b ∈ S n, a i / a j = b i / b j → D H i j a = D H i j b := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
    let Dg : (Fin n → ℝ) → ℝ := fun z => fderiv ℝ G z (e i j)
    have hDg : ∀ z ∈ S n, D H i j z = Dg z := fun z hz => D_eq_fderiv hU hSU hGd hHG i j hz
    have hDc : ContinuousOn Dg U :=
      (hG.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
    have hseg : ∀ a ∈ S n, ∀ b ∈ S n, a i / a j = b i / b j → ∀ t ∈ Set.Icc (0:ℝ) 1,
        (1 - t) • a + t • b ∈ S n ∧ ((1 - t) • a + t • b) i / ((1 - t) • a + t • b) j = a i / a j := by
      intro a ha b hb hab t ht
      have hm : (1 - t) • a + t • b ∈ S n := convex_S n ha hb (by linarith [ht.2]) ht.1 (by ring)
      refine ⟨hm, ?_⟩
      rw [div_eq_div_iff (hm.1 j).ne' (ha.1 j).ne']
      rw [div_eq_div_iff (ha.1 j).ne' (hb.1 j).ne'] at hab
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-t) * hab
    have hivt : ∀ a ∈ S n, ∀ b ∈ S n, a i / a j = b i / b j → ∀ r, Dg a ≤ r → r ≤ Dg b →
        ∃ t ∈ Set.Icc (0:ℝ) 1, Dg ((1 - t) • a + t • b) = r := by
      intro a ha b hb hab r h1 h2
      have hcont : ContinuousOn (fun t : ℝ => Dg ((1 - t) • a + t • b)) (Set.Icc 0 1) :=
        hDc.comp (by fun_prop) (fun t ht => hSU (hseg a ha b hb hab t ht).1)
      have hr : r ∈ Set.Icc ((fun t : ℝ => Dg ((1 - t) • a + t • b)) 0)
          ((fun t : ℝ => Dg ((1 - t) • a + t • b)) 1) := by
        simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]; exact ⟨h1, h2⟩
      obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc zero_le_one hcont hr
      exact ⟨t, ht, hteq⟩
    -- the ratio-changing perturbation `z ↦ z + δ z_j (e_i − e_j)`
    let P : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun δ z => z + δ • (z j • e i j)
    have hPi : ∀ δ z, P δ z i = z i + δ * z j := fun δ z => by simp [P, e_i i j hij]
    have hPj : ∀ δ z, P δ z j = z j - δ * z j := fun δ z => by simp [P, e_j i j hij]; ring
    have hPS : ∀ z ∈ S n, ∀ᶠ δ in nhds (0:ℝ), P δ z ∈ S n := fun z hz =>
      mem_S_line hz (z j • e i j)
        (by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_e, mul_zero])
    have hPc : ∀ z ∈ S n, ContinuousAt (fun δ : ℝ => Dg (P δ z)) 0 := fun z hz =>
      (hDc.continuousAt (hU.mem_nhds (hSU hz))).comp_of_eq (by fun_prop) (by simp [P])
    have hPrat : ∀ δ, ∀ z ∈ S n, ∀ z' ∈ S n, P δ z ∈ S n → P δ z' ∈ S n → z i / z j = z' i / z' j →
        P δ z i / P δ z j = P δ z' i / P δ z' j := by
      intro δ z hz z' hz' hPz hPz' hzz
      rw [div_eq_div_iff (hPz.1 j).ne' (hPz'.1 j).ne', hPi, hPj, hPi, hPj]
      rw [div_eq_div_iff (hz.1 j).ne' (hz'.1 j).ne'] at hzz
      linear_combination (1 - δ) * hzz
    have hPne : ∀ δ, δ ≠ 0 → ∀ z ∈ S n, P δ z ∈ S n → P δ z i / P δ z j ≠ z i / z j := by
      intro δ hδ z hz hPz h
      rw [div_eq_div_iff (hPz.1 j).ne' (hz.1 j).ne', hPi, hPj] at h
      have : δ * (z j * (z j + z i)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h1 | h1
      · exact hδ h1
      · have := mul_pos (hz.1 j) (add_pos (hz.1 j) (hz.1 i)); linarith
    have hcontra : ∀ a ∈ S n, ∀ b ∈ S n, a i / a j = b i / b j → Dg a < Dg b → False := by
      intro a ha b hb hab hlt
      obtain ⟨t, ht, hta⟩ := hivt a ha b hb hab ((Dg a + Dg b) / 2) (by linarith) (by linarith)
      have hevA : ∀ᶠ δ in nhds (0:ℝ), Dg (P δ a) < (Dg a + Dg b) / 2 :=
        (hPc a ha).eventually_lt continuousAt_const (by simp [P]; linarith)
      have hevB : ∀ᶠ δ in nhds (0:ℝ), (Dg a + Dg b) / 2 < Dg (P δ b) :=
        continuousAt_const.eventually_lt (hPc b hb) (by simp [P]; linarith)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
        (((hPS a ha).and hevA).and ((hPS b hb).and hevB))
      have hδ : dist (ε / 2) 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
      obtain ⟨⟨hA1, hA3⟩, ⟨hB1, hB3⟩⟩ := hball hδ
      have hPab := hPrat (ε / 2) a ha b hb hA1 hB1 hab
      obtain ⟨t', ht', ht'eq⟩ := hivt _ hA1 _ hB1 hPab _ hA3.le hB3.le
      have hP1 := hseg a ha b hb hab t ht
      have hP2 := hseg _ hA1 _ hB1 hPab t' ht'
      have h := hP (_) hP1.1 (_) hP2.1 (by rw [hDg _ hP1.1, hDg _ hP2.1, hta, ht'eq])
      rw [hP1.2, hP2.2] at h
      exact hPne (ε / 2) (by linarith) a ha hA1 h.symm
    intro a ha b hb hab
    rw [hDg a ha, hDg b hb]
    rcases lt_trichotomy (Dg a) (Dg b) with h | h | h
    · exact (hcontra a ha b hb hab h).elim
    · exact h
    · exact (hcontra b hb a ha hab.symm h).elim
  classical
  refine ⟨fun r => if h : ∃ x ∈ S n, x i / x j = r then D H i j (Classical.choose h) else 0,
    fun x hx => ?_⟩
  have h : ∃ y ∈ S n, y i / y j = x i / x j := ⟨x, hx, rfl⟩
  simp only [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact key x hx _ h1 h2.symm

/-- derivative of `H` along an affinely parametrised line -/
lemma line_hasDeriv {G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hGd : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) {z d : Fin n → ℝ} (hd : ∑ u, d u = 0)
    (α β τ0 : ℝ) (hp : z + (α * τ0 + β) • d ∈ S n) :
    HasDerivAt (fun τ => H (z + (α * τ + β) • d)) (fderiv ℝ G (z + (α * τ0 + β) • d) d * α) τ0 := by
  have h1 := hasDerivAt_line hU hSU hGd hHG hp hd
  have h2 : HasDerivAt (fun τ : ℝ => α * (τ - τ0)) α τ0 := by
    simpa using ((hasDerivAt_id τ0).sub_const τ0).const_mul α
  have h3 := h1.comp_of_eq τ0 h2 (by ring)
  have heq : (fun τ => H (z + (α * τ + β) • d)) =
      (fun t => H ((z + (α * τ0 + β) • d) + t • d)) ∘ (fun τ => α * (τ - τ0)) := by
    funext τ; simp only [Function.comp]; congr 1; funext u; simp; ring
  rw [heq]; exact h3

/-- **(ii) ⇒ (iii) on the open simplex** (Theorem 2.14), under `C^1`: the ratio form gives
`H = σ Φ(γ_i/σ) + G(σ, (γ_w)_{w≠i,j})` on `S`, with `Φ` strictly convex on `(0,1)`. -/
theorem pairForm_of_ratioForm (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {i j : Fin n}
    (hij : i ≠ j) (hR : RatioForm H i j) : PairForm H i j (Set.Ioo 0 1) (S n) := by
  obtain ⟨φ, hφ⟩ := hR
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  have hDφ : ∀ z ∈ S n, fderiv ℝ G z (e i j) = φ (z i / z j) := fun z hz => by
    rw [← D_eq_fderiv hU hSU hGd hHG i j hz, hφ z hz]
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  let x0 : Fin n → ℝ := fun _ => 1 / n
  have hx0 : x0 ∈ S n := ⟨fun _ => by positivity, by simp [x0]; field_simp⟩
  set σ0 := x0 i + x0 j with hσ0_def
  have hσ0 : 0 < σ0 := add_pos (hx0.1 i) (hx0.1 j)
  let A : ℝ → (Fin n → ℝ) := fun s => x0 + (σ0 * s + -x0 i) • e i j
  have hAi : ∀ s, A s i = σ0 * s := fun s => by simp [A, e_i i j hij]
  have hAj : ∀ s, A s j = σ0 * (1 - s) := fun s => by simp [A, e_j i j hij, hσ0_def]; ring
  have hA : ∀ s ∈ Set.Ioo (0:ℝ) 1, A s ∈ S n := by
    intro s hs
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hi : w = i
      · subst hi; rw [hAi]; exact mul_pos hσ0 hs.1
      · by_cases hj : w = j
        · subst hj; rw [hAj]; exact mul_pos hσ0 (by linarith [hs.2])
        · simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_o hi hj, mul_zero, add_zero]
          exact hx0.1 w
    · simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_e, mul_zero, add_zero]
      exact hx0.2
  let Φ : ℝ → ℝ := fun s => H (A s) / σ0
  have hΦd : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt Φ (φ (s / (1 - s))) s := by
    intro s hs
    have h := (line_hasDeriv hU hSU hGd hHG (sum_e i j) σ0 (-x0 i) s (hA s hs)).div_const σ0
    rw [hDφ _ (hA s hs), hAi, hAj] at h
    convert h using 1
    have h1 : (1 - s) ≠ 0 := by linarith [hs.2]
    rw [mul_div_assoc, div_self hσ0.ne', mul_one]
    congr 1; field_simp
  let Gf : ℝ → (Fin n → ℝ) → ℝ := fun σ o =>
    H (o + (σ / 2) • (Pi.single i 1 + Pi.single j 1)) - σ * Φ (1 / 2)
  refine ⟨Φ, Gf, ⟨convex_Ioo 0 1, ?_⟩, ?_⟩
  · intro s1 hs1 s2 hs2 hne a b ha hb hab
    have hAne : A s1 ≠ A s2 := by
      intro h; have := congrFun h i; rw [hAi, hAi] at this
      exact hne (mul_left_cancel₀ hσ0.ne' this)
    have hAc : A (a • s1 + b • s2) = a • A s1 + b • A s2 := by
      funext u; simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : b = 1 - a := by linarith
      subst this; ring
    have hlt := hconv.2 (S_sub_Δ (hA s1 hs1)) (S_sub_Δ (hA s2 hs2)) hAne ha hb hab
    show H (A (a • s1 + b • s2)) / σ0 < a • (H (A s1) / σ0) + b • (H (A s2) / σ0)
    rw [hAc, smul_eq_mul, smul_eq_mul, mul_div_assoc', mul_div_assoc', ← add_div,
      div_lt_div_iff_of_pos_right hσ0]
    simpa only [smul_eq_mul] using hlt
  · intro x hx
    set σ := x i + x j with hσ_def
    have hσ : 0 < σ := add_pos (hx.1 i) (hx.1 j)
    let g : ℝ → ℝ := fun τ => H (x + (1 * τ + 0) • e i j) - σ * Φ ((x i + τ) / σ)
    have hgd : ∀ τ ∈ Set.Ioo (-x i) (x j), HasDerivAt g 0 τ := by
      intro τ hτ
      have hp : x + (1 * τ + 0) • e i j ∈ S n := by
        refine ⟨fun w => ?_, ?_⟩
        · by_cases hi : w = i
          · subst hi; simp [e_i w j hij]; linarith [hτ.1]
          · by_cases hj : w = j
            · subst hj; simp [e_j i w hij]; linarith [hτ.2]
            · simp [e_o hi hj]; exact hx.1 w
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, sum_e, mul_zero, add_zero]
          exact hx.2
      have hs : (x i + τ) / σ ∈ Set.Ioo (0:ℝ) 1 := by
        constructor
        · exact div_pos (by linarith [hτ.1]) hσ
        · rw [div_lt_one hσ]; linarith [hτ.2]
      have h1 := line_hasDeriv hU hSU hGd hHG (sum_e i j) 1 0 τ hp
      have h2 : HasDerivAt (fun τ : ℝ => (x i + τ) / σ) (1 / σ) τ := by
        simpa using ((hasDerivAt_id τ).const_add (x i)).div_const σ
      have h3 := ((hΦd _ hs).comp τ h2).const_mul σ
      have h4 := h1.sub h3
      rw [hDφ _ hp] at h4
      have h5 : HasDerivAt g _ τ := h4
      convert h5 using 1
      have hpi : (x + (1 * τ + 0) • e i j) i = x i + τ := by simp [e_i i j hij]
      have hpj : (x + (1 * τ + 0) • e i j) j = x j - τ := by simp [e_j i j hij]; ring
      rw [hpi, hpj]
      have hxj : x j - τ ≠ 0 := by linarith [hτ.2]
      have hrat : (x i + τ) / σ / (1 - (x i + τ) / σ) = (x i + τ) / (x j - τ) := by
        have h1 : 1 - (x i + τ) / σ = (x j - τ) / σ := by
          field_simp; rw [hσ_def]; ring
        rw [h1, div_div_div_cancel_right₀ hσ.ne']
      rw [hrat]; field_simp; ring
    have hconst : ∀ τ1 ∈ Set.Ioo (-x i) (x j), ∀ τ2 ∈ Set.Ioo (-x i) (x j), g τ1 = g τ2 := by
      intro τ1 h1 τ2 h2
      exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (fun τ hτ => (hgd τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => (hgd τ hτ).deriv) h1 h2
    have h0 : (0:ℝ) ∈ Set.Ioo (-x i) (x j) := ⟨by linarith [hx.1 i], hx.1 j⟩
    have hm : σ / 2 - x i ∈ Set.Ioo (-x i) (x j) := ⟨by linarith, by linarith⟩
    have := hconst 0 h0 _ hm
    simp only [g, mul_zero, add_zero, zero_smul, one_mul] at this
    have hy : outside i j x + (σ / 2) • (Pi.single i 1 + Pi.single j 1) = x + (σ / 2 - x i) • e i j := by
      funext w
      simp only [outside, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_apply, Pi.single_apply]
      by_cases hi : w = i
      · subst hi; simp [hij]
      · by_cases hj : w = j
        · subst hj; simp [hi, Ne.symm hij]; rw [hσ_def]; ring
        · simp [hi, hj]
    show H x = σ * Φ (x i / σ) + Gf σ (outside i j x)
    simp only [Gf, hy]
    have hhalf : (x i + (σ / 2 - x i)) / σ = 1 / 2 := by field_simp; ring
    rw [hhalf] at this
    linarith

end t214b


/-! ### Corollary 2.19 -/

/-- (iii) of Theorem 2.23 / Corollary 2.19: Shannon up to affine on the open simplex -/
def ShannonUpToAffine (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ c : Fin n → ℝ, ∀ x ∈ S n, H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w

/-- `D_{wv}` of a Shannon generator (no regularity hypothesis on `H` beyond the formula on `S`). -/
lemma D_of_shannon {H : (Fin n → ℝ) → ℝ} {κ : ℝ} {c : Fin n → ℝ}
    (hH : ∀ x ∈ S n, H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w) {x : Fin n → ℝ}
    (hx : x ∈ S n) (w v : Fin n) : D H w v x = κ * (Real.log (x w) - Real.log (x v)) + (c w - c v) := by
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


/-- converse of Corollary 2.19 (analytic form): Shannon gives the ratio form for every pair. -/
theorem ratioForm_of_shannon {H : (Fin n → ℝ) → ℝ} (h : ShannonUpToAffine H) (i j : Fin n) :
    RatioForm H i j := by
  obtain ⟨κ, -, c, hH⟩ := h
  refine ⟨fun r => κ * Real.log r + (c i - c j), fun x hx => ?_⟩
  rw [D_of_shannon hH hx]
  show _ = κ * Real.log (x i / x j) + (c i - c j)
  rw [Real.log_div (hx.1 i).ne' (hx.1 j).ne']

/-- **Corollary 2.19, analytic form, `C^2`.** If the pairs with the ratio form contain a connected graph,
`H` is Shannon up to affine on the open simplex. -/
theorem T219_core (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) (Adj : Fin n → Fin n → Prop) (hconn : ∀ i j, Relation.ReflTransGen Adj i j)
    (hform : ∀ i j, Adj i j → i ≠ j → RatioForm H i j) : ShannonUpToAffine H := by
  have hreg1 : CkOnS 1 H := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    exact ⟨U, hU, hSU, G, hG.of_le (by norm_num), hHG⟩
  have hlin := hlin_of_C1 hreg1
  let Inv : Fin n → Fin n → Prop := fun i j => i = j ∨ RatioForm H i j
  have hsymm : ∀ i j, RatioForm H i j → RatioForm H j i := by
    rintro i j ⟨φ, hφ⟩
    refine ⟨fun r => - φ (1 / r), fun x hx => ?_⟩
    rw [D_anti hlin hx i j, hφ x hx]
    show _ = - φ (1 / (x j / x i))
    rw [one_div_div]
  have htrans : ∀ i j k, Inv i j → Inv j k → Inv i k := by
    intro i j k hij hjk
    by_cases h1 : i = j
    · subst h1; exact hjk
    by_cases h2 : j = k
    · subst h2; exact hij
    by_cases h3 : i = k
    · exact Or.inl h3
    obtain ⟨φ, hφ⟩ := hij.resolve_left h1
    obtain ⟨ψ, hψ⟩ := hjk.resolve_left h2
    obtain ⟨κ, -, c1, c2, -, -, hik⟩ := T215_part1 hn H hconv hreg h1 h2 h3 hφ hψ
    exact Or.inr ⟨fun r => κ * Real.log r + (c1 + c2), hik⟩
  have hinv : ∀ i j, Inv i j := by
    intro i j
    induction hconn i j with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rename_i b c _
      apply htrans _ _ _ ih
      by_cases hb : b = c
      · exact Or.inl hb
      · exact Or.inr (hform b c hbc hb)
  have hC : 3 ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨κ, hκ, b, GC, hGC, hH⟩ := T215_part2 hn H hconv hreg Finset.univ hC
    (fun i _ j _ hij => (hinv i j).resolve_left hij)
  have hGCc : ∀ x, GC x = GC 0 := fun x => hGC x 0 (fun w hw => absurd (Finset.mem_univ w) hw)
  refine ⟨κ, hκ, fun w => b w + GC 0, fun x hx => ?_⟩
  rw [hH x hx, hGCc x]
  simp only [entC, hx.2, Real.log_one, mul_zero, sub_zero, add_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rw [← Finset.mul_sum, hx.2]; ring

/-- the path graph `{w, w+1}` -/
def PathAdj (i j : Fin n) : Prop := j.val = i.val + 1 ∨ i.val = j.val + 1

theorem path_connected : ∀ i j : Fin n, Relation.ReflTransGen PathAdj i j := by
  have hadj : ∀ a b : Fin n, PathAdj a b → PathAdj b a := by
    intro a b h; rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hsymm : ∀ a b : Fin n, Relation.ReflTransGen PathAdj a b → Relation.ReflTransGen PathAdj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hadj _ _ hbc) ih
  have h0 : ∀ (m : ℕ) (hm : m < n), Relation.ReflTransGen PathAdj (⟨0, by omega⟩ : Fin n) ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hm
      exact (ih (by omega)).tail (Or.inl rfl)
  intro i j
  have hn : 0 < n := Fin.pos i
  exact (hsymm _ _ (h0 i.val i.isLt)).trans (h0 j.val j.isLt)

/-- **Corollary 2.19 for the path graph `{w, w+1}`** (the example in the statement). -/
theorem T219_path (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) (hform : ∀ i j : Fin n, j.val = i.val + 1 → RatioForm H i j) :
    ShannonUpToAffine H := by
  have hreg1 : CkOnS 1 H := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    exact ⟨U, hU, hSU, G, hG.of_le (by norm_num), hHG⟩
  have hlin := hlin_of_C1 hreg1
  apply T219_core hn H hconv hreg PathAdj path_connected
  intro i j hij _
  rcases hij with h | h
  · exact hform i j h
  · obtain ⟨φ, hφ⟩ := hform j i h
    refine ⟨fun r => - φ (1 / r), fun x hx => ?_⟩
    rw [D_anti hlin hx j i, hφ x hx]
    show _ = - φ (1 / (x i / x j))
    rw [one_div_div]



/-! ### Theorems 2.15 and Corollary 2.19 with invariance hypotheses -/

section beh215
variable {H : (Fin n → ℝ) → ℝ}

/-- invariance gives the ratio form (Theorem 2.14 (i) ⇒ (ii)), under `C^1` -/
theorem ratioForm_of_inv (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {i j : Fin n}
    (hij : i ≠ j) (hI : Invariant H i j) : RatioForm H i j :=
  ratioForm_of_P hreg hij (fun _ hx _ hy hD => P_of_inv hconv hreg hij hI hx hy hD)

/-- weak invariance gives the ratio form (Theorem 2.14 (i′) ⇒ (ii)), under `C^1` -/
theorem ratioForm_of_winv (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {i j : Fin n}
    (hij : i ≠ j) (hW : WeakInvariant H i j) : RatioForm H i j :=
  ratioForm_of_P hreg hij (fun _ hx _ hy hD => P_of_winv hconv hreg hij hW hx hy hD)

lemma CkOnS_mono {k l : ℕ} (hkl : l ≤ k) (h : CkOnS k H) : CkOnS l H := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := h
  exact ⟨U, hU, hSU, G, hG.of_le (by exact_mod_cast hkl), hHG⟩

/-- **Theorem 2.15, first part, behavioural hypotheses**: if `{i,j}` and `{j,k}` are invariant then
`D_{ij}H = κ log(γ_i/γ_j) + c_{ij}`, `D_{jk}H = κ log(γ_j/γ_k) + c_{jk}` with one `κ > 0`, and
`D_{ik}H = κ log(γ_i/γ_k) + c_{ij} + c_{jk}` (so `{i,k}` has the ratio form (ii) of Theorem 2.14 and the form
(iii) on the open simplex). -/
theorem T215_beh_part1 (hn : 3 ≤ n) (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 2 H)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hIij : Invariant H i j) (hIjk : Invariant H j k) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c1 c2 : ℝ,
      (∀ x ∈ S n, D H i j x = κ * Real.log (x i / x j) + c1) ∧
      (∀ x ∈ S n, D H j k x = κ * Real.log (x j / x k) + c2) ∧
      (∀ x ∈ S n, D H i k x = κ * Real.log (x i / x k) + (c1 + c2)) ∧
      RatioForm H i k ∧ PairForm H i k (Set.Ioo 0 1) (S n) := by
  have h1 : CkOnS 1 H := CkOnS_mono (by norm_num) hreg
  obtain ⟨φ, hφ⟩ := ratioForm_of_inv hconv h1 hij hIij
  obtain ⟨ψ, hψ⟩ := ratioForm_of_inv hconv h1 hjk hIjk
  obtain ⟨κ, hκ, c1, c2, hφκ, hψκ, hik'⟩ := T215_part1 hn H hconv hreg hij hjk hik hφ hψ
  have hR : RatioForm H i k := ⟨fun r => κ * Real.log r + (c1 + c2), hik'⟩
  refine ⟨κ, hκ, c1, c2, fun x hx => ?_, fun x hx => ?_, hik', hR,
    pairForm_of_ratioForm hconv h1 hik hR⟩
  · rw [hφ x hx, hφκ _ (div_pos (hx.1 i) (hx.1 j))]
  · rw [hψ x hx, hψκ _ (div_pos (hx.1 j) (hx.1 k))]

/-- **Theorem 2.15, second part, behavioural hypotheses**: on a set `C` of at least 3 pairwise invariant
states, `H = κ_C s Ent(γ(·|C)) + ∑_{w∈C} b_w γ_w + G_C((γ_w)_{w∉C})` on the open simplex
(`κ entC C x = κ s Ent(γ(·|C))`). -/
theorem T215_beh_part2 (hn : 3 ≤ n) (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 2 H)
    (C : Finset (Fin n)) (hC : 3 ≤ C.card) (hinv : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Invariant H i j) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ b : Fin n → ℝ, ∃ GC : (Fin n → ℝ) → ℝ,
      (∀ x y : Fin n → ℝ, (∀ w, w ∉ C → x w = y w) → GC x = GC y) ∧
      ∀ x ∈ S n, H x = κ * entC C x + ∑ w ∈ C, b w * x w + GC x :=
  T215_part2 hn H hconv hreg C hC (fun i hi j hj hij =>
    ratioForm_of_inv hconv (CkOnS_mono (by norm_num) hreg) hij (hinv i hi j hj hij))

/-- **Corollary 2.19, behavioural hypotheses**: a connected graph of invariant pairs forces Shannon
up to affine on the open simplex. -/
theorem T219_beh (hn : 3 ≤ n) (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 2 H)
    (Adj : Fin n → Fin n → Prop) (hconn : ∀ i j, Relation.ReflTransGen Adj i j)
    (hinv : ∀ i j, Adj i j → i ≠ j → Invariant H i j) : ShannonUpToAffine H :=
  T219_core hn H hconv hreg Adj hconn (fun i j hadj hij =>
    ratioForm_of_inv hconv (CkOnS_mono (by norm_num) hreg) hij (hinv i j hadj hij))

/-- the example of Corollary 2.19: the pairs `{w, w+1}` -/
theorem T219_path_beh (hn : 3 ≤ n) (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 2 H)
    (hinv : ∀ i j : Fin n, j.val = i.val + 1 → Invariant H i j) : ShannonUpToAffine H :=
  T219_path hn H hconv hreg (fun i j h =>
    ratioForm_of_inv hconv (CkOnS_mono (by norm_num) hreg) (by intro e; subst e; omega) (hinv i j h))

lemma mul_log_div {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    a * Real.log (a / σ) = a * Real.log a - a * Real.log σ := by
  rcases ha.lt_or_eq with ha | ha
  · rw [Real.log_div ha.ne' hσ.ne']; ring
  · rw [← ha]; simp

/-- the binary-entropy part used for the converse of Corollary 2.19 -/
lemma binent_strictConvex (κ : ℝ) (hκ : 0 < κ) (ci cj : ℝ) :
    StrictConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ =>
      κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) + (ci * t + cj * (1 - t))) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hne a b ha hb hab => ?_⟩
  have h1 := Real.strictConvexOn_mul_log.2 (show x ∈ Set.Ici (0:ℝ) from hx.1)
    (show y ∈ Set.Ici (0:ℝ) from hy.1) hne ha hb hab
  have h2 := Real.convexOn_mul_log.2 (show 1 - x ∈ Set.Ici (0:ℝ) by simp; exact hx.2)
    (show 1 - y ∈ Set.Ici (0:ℝ) by simp; exact hy.2) ha.le hb.le hab
  have e : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    have : b = 1 - a := by linarith
    subst this; ring
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [e]
  have hb' : b = 1 - a := by linarith
  have := mul_lt_mul_of_pos_left h1 hκ
  have := mul_le_mul_of_nonneg_left h2 hκ.le
  subst hb'
  nlinarith

/-- **converse of Corollary 2.19, behavioural and without differentiability**: a Shannon generator
(up to affine, on the closed simplex) makes every pair invariant. -/
theorem invariant_of_shannon {κ : ℝ} (hκ : 0 < κ) {c : Fin n → ℝ}
    (hH : ∀ x ∈ Δ n, H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w) :
    ∀ i j : Fin n, i ≠ j → Invariant H i j := by
  intro i j hij
  apply invariant_of_pairForm hij
  refine ⟨fun t => κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) + (c i * t + c j * (1 - t)),
    fun σ o => κ * (σ * Real.log σ) + ∑ w, (κ * (o w * Real.log (o w)) + c w * o w),
    binent_strictConvex κ hκ (c i) (c j), fun x hx => ?_⟩
  rw [hH x hx]
  beta_reduce
  have hxi := hx.1 i; have hxj := hx.1 j
  -- split off the coordinates i, j
  have hsplit : ∑ w, (κ * (x w * Real.log (x w)) + c w * x w) -
      ∑ w, (κ * (outside i j x w * Real.log (outside i j x w)) + c w * outside i j x w) =
      (κ * (x i * Real.log (x i)) + c i * x i) + (κ * (x j * Real.log (x j)) + c j * x j) := by
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add i j hij (fun w hw => by simp [outside, hw.1, hw.2])]
    simp [outside]
  have hsum : κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w =
      ∑ w, (κ * (x w * Real.log (x w)) + c w * x w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum]
  set σ := x i + x j with hσ_def
  rcases (add_nonneg hxi hxj).lt_or_eq with hσ | hσ
  · have hσne : σ ≠ 0 := hσ.ne'
    have e2 : 1 - x i / σ = x j / σ := by
      rw [eq_div_iff hσne, sub_mul, div_mul_cancel₀ _ hσne, one_mul, hσ_def]; ring
    rw [e2]
    have l1 := mul_log_div hxi hσ
    have l2 := mul_log_div hxj hσ
    have : σ * (κ * (x i / σ * Real.log (x i / σ) + x j / σ * Real.log (x j / σ)) +
        (c i * (x i / σ) + c j * (x j / σ))) =
        κ * (x i * Real.log (x i / σ) + x j * Real.log (x j / σ)) + (c i * x i + c j * x j) := by
      field_simp
    rw [this, l1, l2]
    have hσs : σ * Real.log σ = x i * Real.log σ + x j * Real.log σ := by rw [hσ_def]; ring
    rw [hσs]
    linarith
  · have h0i : x i = 0 := by linarith
    have h0j : x j = 0 := by linarith
    have hσ0 : σ = 0 := hσ.symm
    rw [hσ0]
    simp only [zero_mul, Real.log_zero, mul_zero, zero_add]
    have : (κ * (x i * Real.log (x i)) + c i * x i) + (κ * (x j * Real.log (x j)) + c j * x j) = 0 := by
      rw [h0i, h0j]; simp
    linarith

end beh215

end LPB2

#print axioms LPB2.T215_beh_part1
#print axioms LPB2.T215_beh_part2
#print axioms LPB2.T215_part1
#print axioms LPB2.T215_part2
#print axioms LPB2.logform_of_two_pairs
#print axioms LPB2.D_strictMono
#print axioms LPB2.ratioForm_of_inv
