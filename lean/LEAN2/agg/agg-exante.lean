/-
Subject agg, Lean wave 2: ex ante versus ex post.
 * agg:prop:selfconj  Fix E with w0(P(E)) in (0,1). Ex ante = ex post on all {E,E^c}-measurable
     allocations forces w0(P E)+w0(P E^c)=1; conversely the conclusions of Theorem 5a and this
     equation give ex ante = ex post on all of them; the equation at every event does not imply
     additivity (instances with P uniform on 3 states and P=(1/7,2/7,4/7)).
     Lean: AggExAnte.selfconj_nec, selfconj_suff, instance_uniform, instance_seven.
 * agg:thm:5c  (i) LPC.ExAnte.degenerate_iff; (ii) LPC.ExAnte.nondecreasing_counterexample (F
     depending on v1 only) and AggExAnte.min_counterexample (F=min, minimum weighting; (ND) fails).
Definitions: as in PROOF/LEAN/LP-C/ExAnte_3_29_3_30_3_32.lean, which is copied unchanged below
(see its docstring). `Meas2 E Y`: every Y_i is constant on E and on E^c. In the instances, w is a
step function (nondecreasing, w(0)=0, w(1)=1) with the values of the supplement at the points of
range(P); F=H=v1+v2, all individuals use w.
Differences: selfconj_nec assumes n>=2 (standing assumption of the document). The minimum example
is one instance (two equiprobable states, two individuals), which suffices for the failure claim.
-/
import Mathlib


/-
CREDIT result: Part C, Theorem 3.29 (pC:thm:5a), Theorem 3.30 (pC:thm:5b), Proposition 3.32
  (pC:thm:5c)  [ex ante versus ex post on random allocations]
Statement in words:
  3.29 Under (ND), ex ante = ex post on all comonotonic allocations iff w_i = w_0 on ran(P) for
       all i, and F(v) = c0 + Σ c_i v_i, H(y) = c0 + Σ c_i y_i on B with all c_i > 0.  Two-valued
       comonotonic allocations with at most two non-constant agents suffice for necessity;
       allocations with one non-constant agent do not (exact counterexample F = v1 v2).
  3.30 Under (ND), ex ante = ex post on all allocations with at most two non-constant agents
       forming an anticomonotonic pair iff the conclusions of 3.29 hold and Q = w_0 ∘ P is
       additive; then all agents are EU with the common belief Q and equality holds on all
       allocations.
  3.32 (i) If w_0(ran P) ⊆ {0,1}, ex ante = ex post on comonotonic allocations iff w_i = w_0 on
       ran(P) and H = F, with F any strictly increasing function.  (ii) With F only
       nondecreasing the conclusions fail even under (ND) (F depending on v_1 only).
Lean statement:
  3.29: LPC.ExAnte.comonotonic_iff (iff), LPC.ExAnte.nec_two (necessity from two-valued
        comonotonic allocations with <= 2 non-constant agents, `TwoVal2`),
        LPC.ExAnte.twoVal2_sub (those allocations are comonotonic allocations),
        LPC.ExAnte.one_agent_not_enough (the exact one-agent counterexample).
  3.30: LPC.ExAnte.anticomonotonic_iff (iff + "then": equality on all allocations, every V_{w_i}
        is the expectation under q_ω = w_0(P{ω}), q >= 0, Σ q = 1); parts LPC.ExAnte.anti_nec,
        LPC.ExAnte.anti_suff_all.
  3.32: LPC.ExAnte.degenerate_iff ((i)), LPC.ExAnte.nondecreasing_counterexample ((ii)).
  Tools: LPC.ExAnte.lemmaB (note Lemma B, affine part), LPC.ExAnte.LA.lemmaA (copy of Lemma A,
  Lemma 3.28, also checked separately in LemmaA_3_28.lean).
Definitions and fidelity (partC.tex l.287-297, 306-336; note H10-note.tex l.1223-1243):
  * Ω = Fin K; P : Fin K → ℝ with `IsProb P` (P ≥ 0, Σ P = 1; zero-probability states allowed);
    `Pr P E` = P(E); ran(P) is handled by quantifying over all events E (w_i = w_0 on ran(P) is
    `∀ i E, w i (Pr P E) = w0 (Pr P E)`).
  * weighting function `IsWeighting w`: nondecreasing on [0,1], w 0 = 0, w 1 = 1.
  * `Vw P w Y` = Choquet integral of Y w.r.t. the capacity E ↦ w(P(E)), computed by the same
    Choquet formula as in ChoquetCEU_3_19_to_3_23.lean (`chq`, `choquet`, order-independence
    `chq_indep`; marginal form `chq_eq_marginal` is the note's formula at l.1227).
  * Utility coordinates: as in CREDIT/note, the theorems are stated for Y_i = u_i(X_i) with values
    in J_i; J_i is any open, order-connected (= interval), nonempty subset of ℝ (bounded or not);
    `Alloc J Y` : Y i ω ∈ J i; `Box J` = B; H = u_0 ∘ G as a function on B, so the conclusion
    "u_0(G(x)) = c0 + Σ c_i u_i(x_i)" is `∀ y ∈ Box J, H y = c0 + Σ c_i y_i` (u_i are bijections
    I_i → J_i, so this is equivalent).
  * `StrictMonoEach F J`: F strictly increasing in each argument on B.  F, H are arbitrary
    functions (F defined on all of ℝ^n but only its values on B matter).
  * W_ante = F(V_{w_1}(Y_1),…,V_{w_n}(Y_n)) (`Wante`), W_post = V_{w_0}(H(Y)) (`Wpost`); `ND`
    verbatim; `Comonotonic` verbatim (all i, j, ω, ω').
  * 3.30 domain `AntiPair2 Y`: there are i ≠ j with every other agent constant and
    (Y_i ω - Y_i ω')(Y_j ω - Y_j ω') <= 0 for all ω, ω' (this includes allocations with fewer
    non-constant agents).  `Additive P w0`: w0(P(A ∪ C)) = w0(P A) + w0(P C) for disjoint A, C.
    3.30 assumes n >= 2 (the note's standing assumption, l.1231: "There are n >= 2 individuals");
    3.29 and 3.32 hold for every n.
  * 3.32(i): hypothesis `∀ E, w0 (Pr P E) = 0 ∨ w0 (Pr P E) = 1`; no (ND).
  * 3.32(ii): an explicit instance: K = 2, P = (1/2,1/2), n = 2, w_0 = w_1 = id, w_2 = t^2,
    J_i = ℝ, F(v) = v_1, H(y) = y_1 (the note's family with c0 = 0, c1 = 1): (ND) holds, F is
    nondecreasing, equality holds on ALL allocations, yet w_2 ≠ w_0 on ran(P) and F has no
    representation c0 + Σ c_i v_i with all c_i > 0.
Proof route:
  * 3.29: note l.1309-1329.  `nec_core` = equation (2v) with constant allocations (H = F), step (1)
    (w_i = w_0 via strict monotonicity and Lemma A) and the coordinate step; `nec_two` adds the
    diagonal directions e_i + e_j (two non-constant agents) and applies `lemmaB` (note Lemma B,
    l.1287-1299, proved by a slope function, a 2D quadratic-coefficient argument and Finset
    induction instead of the multilinear-interpolation induction); `suff` = sufficiency via a
    common ordering (`common_cone`) and linearity of the Choquet formula on one cone.
    One-agent counterexample: note l.1331-1337, exact values 1089/625 vs 9/5 (`one_agent_not_enough`).
  * 3.30: note l.1348-1371.  Necessity: `nec_core` on one-agent two-valued allocations (which are
    anticomonotonic pairs, `twoVal1_anti`); for y ∈ B, i ≠ j the restriction of F is bi-affine,
    F(y+σe_i+τe_j) = α0 + βσ + γ0τ + δστ with β, γ0 > 0; the allocation Y_i = y_i + s 1_E,
    Y_j = y_j + t 1_{E^c} with two values s = ε/4, ε/2 and small t gives δ q q' = 0 and
    q + q' = 1, hence δ = 0, so F is affine along e_i + e_j and `lemmaB` applies; additivity
    from Y_i = y_i + (r/c_i) 1_A, Y_j = y_j + (r/c_j) 1_C.  Sufficiency: with Q additive the
    Choquet integral is Σ_ω Q{ω} Y(ω) (`Vw_additive`, via `chq_eq_marginal` and
    A^σ_{k+1} = A^σ_k ⊔ {σ k}), Σ_ω Q{ω} = 1 (`sum_singletons`), then linearity.
  * 3.32(i): note l.1404-1408.  Necessity from `nec_core` (no (ND) used); sufficiency: for a
    {0,1}-valued monotone normalised set function the Choquet formula along σ is evaluation at
    one state σ k*, k* = least k with v(A^σ_{k+1}) = 1 (`chq_01`), and F ∘ Y lies in the common
    cone by monotonicity of F (`mono_box`).  3.32(ii): note l.1408-1409 (direct computation).
Not covered:
  * Proposition 3.31 (self-conjugacy, Examples B1/B3) is not formalised.
  * 3.32: the Dirac addendum of note Thm 5c(1), the families (quantile/maximum weightings) and
    the second example of (ii) (F = min with minimum weighting) are not formalised; (ii) is
    formalised by one explicit instance of the first example (F depending on v_1 only).
  * The multi-affine half of note Lemma B is not formalised (only the affine conclusion is used).
  * The original variables X_i, u_i, G, u_0 are not modelled; everything is in utility
    coordinates, as in CREDIT ("H = u_0 ∘ G in utility coordinates").
-/

namespace LPC.ExAnte

namespace LA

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

end LA

open Finset

section Choq

variable {m : ℕ}

/-! ## Chains, cones and the Choquet integral on `S = Fin m` -/

/-- `A^σ_k = {σ(1),…,σ(k)}` (0-indexed: the images of the first `k` positions). -/
def A (σ : Equiv.Perm (Fin m)) (k : ℕ) : Finset (Fin m) :=
  univ.filter (fun s => (σ.symm s).val < k)

/-- the values of `x` read along `σ`: `ys σ x j = x (σ j)` for `j < m`. -/
def ys (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) (j : ℕ) : ℝ :=
  if h : j < m then x (σ ⟨j, h⟩) else 0

/-- comonotonic cone `C_σ = {x : x_{σ(1)} ≥ … ≥ x_{σ(m)}}`. -/
def Cone (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) := {x | Antitone (x ∘ σ)}

/-- Choquet formula along `σ` (first form of the CREDIT/note formula):
`x_{σ(m)} + ∑_{k=1}^{m-1} (x_{σ(k)} - x_{σ(k+1)}) v(A^σ_k)`. -/
def chq (v : Finset (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) : ℝ :=
  ys σ x (m - 1) + ∑ k ∈ range (m - 1), (ys σ x k - ys σ x (k + 1)) * v (A σ (k + 1))

/-- a decreasing ordering of `x` -/
noncomputable def dec (x : Fin m → ℝ) : Equiv.Perm (Fin m) := Fin.revPerm.trans (Tuple.sort x)

/-- The Choquet integral `I_v(x)`, computed along a decreasing ordering of `x`
(by `chq_indep` it equals `chq v σ x` for every `σ` with `x ∈ C_σ`). -/
noncomputable def choquet (v : Finset (Fin m) → ℝ) (x : Fin m → ℝ) : ℝ := chq v (dec x) x


/-- the proper members `𝒞(σ) = {A^σ_1, …, A^σ_{m-1}}` of the maximal chain of `σ` -/
def chain (σ : Equiv.Perm (Fin m)) : Finset (Finset (Fin m)) := (Icc 1 (m - 1)).image (A σ)

lemma dec_mem (x : Fin m → ℝ) : x ∈ Cone (dec x) := by
  intro i j hij
  have := Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)
  simpa [dec, Function.comp] using this

lemma ys_fin (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) (j : Fin m) : ys σ x j.val = x (σ j) := by
  simp [ys, j.isLt]

lemma ys_anti {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ) {i j : ℕ}
    (hij : i ≤ j) (hj : j < m) : ys σ x j ≤ ys σ x i := by
  have hi : i < m := lt_of_le_of_lt hij hj
  simp only [ys, hi, hj, dite_true]
  exact hx (show (⟨i, hi⟩ : Fin m) ≤ ⟨j, hj⟩ from hij)

lemma A_eq_level {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ) {k : ℕ}
    (hk : k + 1 < m) (c : ℝ) (hc1 : c ≤ ys σ x k) (hc2 : ys σ x (k + 1) < c) :
    A σ (k + 1) = univ.filter (fun s => c ≤ x s) := by
  ext s
  simp only [A, mem_filter, mem_univ, true_and]
  obtain ⟨j, rfl⟩ := σ.surjective s
  rw [Equiv.symm_apply_apply, ← ys_fin σ x j]
  constructor
  · intro hj
    exact le_trans hc1 (ys_anti hx (i := j.val) (j := k) (by omega) (by omega))
  · intro h
    by_contra hj
    have := ys_anti hx (i := k + 1) (j := j.val) (by omega) j.isLt
    linarith

lemma comp_eq_of_cone {σ τ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hσ : x ∈ Cone σ)
    (hτ : x ∈ Cone τ) : x ∘ σ = x ∘ τ := by
  have h1 : Monotone ((OrderDual.toDual ∘ x) ∘ σ) := Antitone.dual_right hσ
  have h2 : Monotone ((OrderDual.toDual ∘ x) ∘ τ) := Antitone.dual_right hτ
  have := Tuple.unique_monotone h1 h2
  funext i
  have := congrFun this i
  simpa using this

lemma ys_eq_of_cone {σ τ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hσ : x ∈ Cone σ)
    (hτ : x ∈ Cone τ) (j : ℕ) : ys σ x j = ys τ x j := by
  unfold ys
  split_ifs with h
  · exact congrFun (comp_eq_of_cone hσ hτ) _
  · rfl

/-- CREDIT/note Lemma choq(i): the formula does not depend on the choice of `σ`. -/
theorem chq_indep {σ τ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hσ : x ∈ Cone σ)
    (hτ : x ∈ Cone τ) (v : Finset (Fin m) → ℝ) : chq v σ x = chq v τ x := by
  unfold chq
  rw [ys_eq_of_cone hσ hτ (m - 1)]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [ys_eq_of_cone hσ hτ k, ys_eq_of_cone hσ hτ (k + 1)]
  by_cases heq : ys τ x k = ys τ x (k + 1)
  · rw [heq]; ring
  · have hle : ys τ x (k + 1) ≤ ys τ x k := ys_anti hτ (i := k) (j := k + 1) (by omega) (by omega)
    have hlt : ys τ x (k + 1) < ys τ x k := lt_of_le_of_ne hle (Ne.symm heq)
    have e1 := A_eq_level hσ (k := k) (by omega) (ys τ x k)
      (by rw [ys_eq_of_cone hσ hτ k]) (by rw [ys_eq_of_cone hσ hτ (k + 1)]; exact hlt)
    have e2 := A_eq_level hτ (k := k) (by omega) (ys τ x k) le_rfl hlt
    rw [e1, e2]

lemma choquet_eq {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ)
    (v : Finset (Fin m) → ℝ) : choquet v x = chq v σ x :=
  chq_indep (dec_mem x) hx v

lemma cone_affine {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) : (fun s => a * x s + b) ∈ Cone σ := by
  intro i j hij
  have := hx hij
  simp only [Function.comp] at this ⊢
  nlinarith

lemma chq_affine (hm : 0 < m) (v : Finset (Fin m) → ℝ) (σ : Equiv.Perm (Fin m))
    (x : Fin m → ℝ) (a b : ℝ) : chq v σ (fun s => a * x s + b) = a * chq v σ x + b := by
  have hy : ∀ j, j < m → ys σ (fun s => a * x s + b) j = a * ys σ x j + b := by
    intro j hj; simp [ys, hj]
  unfold chq
  rw [hy (m - 1) (by omega), mul_add, mul_sum]
  have : ∑ k ∈ range (m - 1),
      (ys σ (fun s => a * x s + b) k - ys σ (fun s => a * x s + b) (k + 1)) * v (A σ (k + 1)) =
      ∑ k ∈ range (m - 1), a * ((ys σ x k - ys σ x (k + 1)) * v (A σ (k + 1))) := by
    apply sum_congr rfl
    intro k hk; rw [mem_range] at hk
    rw [hy k (by omega), hy (k + 1) (by omega)]; ring
  rw [this]; ring

/-- CREDIT/note Lemma choq(iii): `I_v(a x + b 1) = a I_v(x) + b` for `a ≥ 0`. -/
lemma choquet_affine (hm : 0 < m) (v : Finset (Fin m) → ℝ) (x : Fin m → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (b : ℝ) : choquet v (fun s => a * x s + b) = a * choquet v x + b := by
  rw [choquet_eq (cone_affine (dec_mem x) ha b), chq_affine hm, choquet]

/-! ## Acts with prescribed gaps -/

/-- `c 1 + ∑_k α_k 1_{A^σ_{k+1}}` -/
def gx (σ : Equiv.Perm (Fin m)) (c : ℝ) (α : ℕ → ℝ) : Fin m → ℝ :=
  fun s => c + ∑ k ∈ range (m - 1), if s ∈ A σ (k + 1) then α k else 0

lemma gx_sigma (σ : Equiv.Perm (Fin m)) (c : ℝ) (α : ℕ → ℝ) (j : Fin m) :
    gx σ c α (σ j) = c + ∑ k ∈ range (m - 1), if j.val ≤ k then α k else 0 := by
  simp only [gx, A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
  congr 1
  apply sum_congr rfl; intro k _
  simp only [Nat.lt_succ_iff]

lemma gx_cone (σ : Equiv.Perm (Fin m)) (c : ℝ) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) :
    gx σ c α ∈ Cone σ := by
  intro i j hij
  simp only [Function.comp, gx_sigma]
  apply add_le_add_right
  apply sum_le_sum
  intro k _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (le_trans (show i.val ≤ j.val from hij) h1) h2
  · exact hα k
  · exact le_rfl

lemma ys_gx (σ : Equiv.Perm (Fin m)) (c : ℝ) (α : ℕ → ℝ) {j : ℕ} (hj : j < m) :
    ys σ (gx σ c α) j = c + ∑ k ∈ range (m - 1), if j ≤ k then α k else 0 := by
  rw [show j = (⟨j, hj⟩ : Fin m).val from rfl, ys_fin, gx_sigma]

lemma chq_gx (hm : 0 < m) (v : Finset (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) (c : ℝ)
    (α : ℕ → ℝ) : chq v σ (gx σ c α) = c + ∑ k ∈ range (m - 1), α k * v (A σ (k + 1)) := by
  unfold chq
  rw [ys_gx σ c α (by omega : m - 1 < m)]
  have h0 : ∑ k ∈ range (m - 1), (if m - 1 ≤ k then α k else 0) = 0 := by
    apply sum_eq_zero; intro k hk; rw [mem_range] at hk; simp; omega
  rw [h0, add_zero]
  congr 1
  apply sum_congr rfl
  intro k hk; rw [mem_range] at hk
  rw [ys_gx σ c α (by omega : k < m), ys_gx σ c α (by omega : k + 1 < m)]
  congr 1
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  rw [sum_eq_single k]
  · simp
  · intro b _ hb
    split_ifs with h1 h2 <;> first | (exfalso; omega) | ring
  · intro hk'; exact absurd (mem_range.mpr hk) hk'

lemma mem_chain {σ : Equiv.Perm (Fin m)} {B : Finset (Fin m)} :
    B ∈ chain σ ↔ ∃ k, 1 ≤ k ∧ k ≤ m - 1 ∧ A σ k = B := by
  simp [chain, and_assoc]


/-- upper level sets lie on the chain of `σ` when `x ∈ C_σ` -/
lemma level_mem_chain {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ) (c : ℝ)
    (h1 : ∃ s, c ≤ x s) (h2 : ∃ s, x s < c) : univ.filter (fun s => c ≤ x s) ∈ chain σ := by
  classical
  obtain ⟨s1, hs1⟩ := h1
  obtain ⟨s2, hs2⟩ := h2
  have hex : ∃ j, j < m ∧ ys σ x j < c :=
    ⟨(σ.symm s2).val, (σ.symm s2).isLt, by rw [ys_fin, Equiv.apply_symm_apply]; exact hs2⟩
  set j0 := Nat.find hex with hj0
  obtain ⟨hj0m, hj0c⟩ := Nat.find_spec hex
  have hj0pos : j0 ≠ 0 := by
    intro h0
    rw [← hj0, h0] at hj0c
    have := ys_anti hx (i := 0) (j := (σ.symm s1).val) (Nat.zero_le _) (σ.symm s1).isLt
    rw [ys_fin, Equiv.apply_symm_apply] at this
    linarith
  have hk : ¬ (j0 - 1 < m ∧ ys σ x (j0 - 1) < c) := Nat.find_min hex (by omega)
  have hkc : c ≤ ys σ x (j0 - 1) := by
    by_contra h; exact hk ⟨by omega, lt_of_not_ge h⟩
  have e := A_eq_level hx (k := j0 - 1) (by omega) c hkc (by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0pos)]; exact hj0c)
  rw [← e]
  exact mem_chain.mpr ⟨j0 - 1 + 1, by omega, by omega, rfl⟩

end Choq

/-! ## Choquet facts used below -/

section Facts

variable {m : ℕ}

lemma chq_const (hm : 0 < m) (v : Finset (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) (c : ℝ) :
    chq v σ (fun _ => c) = c := by
  simpa using chq_affine hm v σ (fun _ => (0 : ℝ)) 0 c

lemma choquet_const (hm : 0 < m) (v : Finset (Fin m) → ℝ) (c : ℝ) :
    choquet v (fun _ => c) = c := chq_const hm v _ c

lemma choquet_indicator (hm : 0 < m) (v : Finset (Fin m) → ℝ) (h0 : v ∅ = 0) (h1 : v univ = 1)
    (E : Finset (Fin m)) : choquet v (fun s => if s ∈ E then 1 else 0) = v E := by
  classical
  by_cases hE : E = ∅
  · subst hE; simp [choquet_const hm, h0]
  by_cases hU : E = univ
  · subst hU; simp [choquet_const hm, h1]
  set x : Fin m → ℝ := fun s => if s ∈ E then 1 else 0 with hxdef
  set σ := dec x with hσ
  have hmem := level_mem_chain (dec_mem x) 1
    (by obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr hE; exact ⟨s, by simp [x, hs]⟩)
    (by
      obtain ⟨s, hs⟩ : ∃ s, s ∉ E := by
        by_contra h; push Not at h; exact hU (eq_univ_iff_forall.mpr h)
      exact ⟨s, by simp [x, hs]⟩)
  have e : univ.filter (fun s => (1 : ℝ) ≤ x s) = E := by
    ext s; by_cases h : s ∈ E <;> simp [x, h]
  rw [e] at hmem
  obtain ⟨k, hk1, hk2, hkE⟩ := mem_chain.mp hmem
  let α : ℕ → ℝ := fun j => if j + 1 = k then 1 else 0
  have hα : ∀ j, 0 ≤ α j := fun j => by simp only [α]; split_ifs <;> norm_num
  have hx : x = gx σ 0 α := by
    funext s
    simp only [gx, zero_add]
    rw [sum_eq_single (k - 1)]
    · simp only [α, Nat.sub_add_cancel hk1, if_true]
      rw [hkE]
    · intro j _ hj
      simp only [α]; split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
    · intro h; exfalso; exact h (mem_range.mpr (by omega))
  calc choquet v x = choquet v (gx σ 0 α) := by rw [← hx]
    _ = chq v σ (gx σ 0 α) := choquet_eq (gx_cone σ 0 hα) v
    _ = 0 + ∑ j ∈ range (m - 1), α j * v (A σ (j + 1)) := chq_gx hm v σ 0 α
    _ = v (A σ k) := by
      rw [zero_add, sum_eq_single (k - 1)]
      · simp [α, Nat.sub_add_cancel hk1]
      · intro j _ hj; simp only [α]; split_ifs with h
        · exfalso; omega
        · simp
      · intro h; exfalso; exact h (mem_range.mpr (by omega))
    _ = v E := by rw [hkE]

lemma chq_lin {n : ℕ} (hm : 0 < m) (v : Finset (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) (c0 : ℝ)
    (c : Fin n → ℝ) (Y : Fin n → Fin m → ℝ) :
    chq v σ (fun s => c0 + ∑ i, c i * Y i s) = c0 + ∑ i, c i * chq v σ (Y i) := by
  have hy : ∀ j, j < m → ys σ (fun s => c0 + ∑ i, c i * Y i s) j = c0 + ∑ i, c i * ys σ (Y i) j := by
    intro j hj; simp [ys, hj]
  unfold chq
  rw [hy (m - 1) (by omega)]
  have hs : ∀ k ∈ range (m - 1),
      (ys σ (fun s => c0 + ∑ i, c i * Y i s) k - ys σ (fun s => c0 + ∑ i, c i * Y i s) (k + 1)) *
        v (A σ (k + 1)) =
      ∑ i, c i * ((ys σ (Y i) k - ys σ (Y i) (k + 1)) * v (A σ (k + 1))) := by
    intro k hk; rw [mem_range] at hk
    rw [hy k (by omega), hy (k + 1) (by omega), add_sub_add_left_eq_sub, ← sum_sub_distrib,
      sum_mul]
    apply sum_congr rfl; intro i _; ring
  rw [sum_congr rfl hs, sum_comm]
  simp only [← mul_sum]
  rw [add_assoc, ← sum_add_distrib]
  congr 1; apply sum_congr rfl; intro i _; ring

lemma chq_bounds (hm : 0 < m) {v : Finset (Fin m) → ℝ} {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ}
    (hx : x ∈ Cone σ) (hv : ∀ B, v B ∈ Set.Icc (0 : ℝ) 1) :
    ys σ x (m - 1) ≤ chq v σ x ∧ chq v σ x ≤ ys σ x 0 := by
  unfold chq
  have hg : ∀ k ∈ range (m - 1), 0 ≤ ys σ x k - ys σ x (k + 1) := by
    intro k hk; rw [mem_range] at hk
    have := ys_anti hx (i := k) (j := k + 1) (by omega) (by omega); linarith
  constructor
  · have : 0 ≤ ∑ k ∈ range (m - 1), (ys σ x k - ys σ x (k + 1)) * v (A σ (k + 1)) :=
      sum_nonneg (fun k hk => mul_nonneg (hg k hk) (hv _).1)
    linarith
  · have h1 : ∑ k ∈ range (m - 1), (ys σ x k - ys σ x (k + 1)) * v (A σ (k + 1)) ≤
        ∑ k ∈ range (m - 1), (ys σ x k - ys σ x (k + 1)) :=
      sum_le_sum (fun k hk => by
        have := mul_le_mul_of_nonneg_left (hv (A σ (k + 1))).2 (hg k hk); linarith)
    rw [sum_range_sub'] at h1
    linarith

lemma choquet_mem (hm : 0 < m) {v : Finset (Fin m) → ℝ} (hv : ∀ B, v B ∈ Set.Icc (0 : ℝ) 1)
    {J : Set ℝ} (hJ : J.OrdConnected) {x : Fin m → ℝ} (hxJ : ∀ s, x s ∈ J) : choquet v x ∈ J := by
  have hb := chq_bounds hm (σ := dec x) (dec_mem x) hv
  have h1 : ys (dec x) x (m - 1) ∈ J := by
    rw [show m - 1 = (⟨m - 1, by omega⟩ : Fin m).val from rfl, ys_fin]; exact hxJ _
  have h2 : ys (dec x) x 0 ∈ J := by
    rw [show 0 = (⟨0, hm⟩ : Fin m).val from rfl, ys_fin]; exact hxJ _
  exact hJ.out h1 h2 hb

end Facts

/-! ## Setting of Section 7 -/

variable {K n : ℕ}

/-- `P(E) = ∑_{ω ∈ E} P ω` -/
def Pr (P : Fin K → ℝ) (E : Finset (Fin K)) : ℝ := ∑ ω ∈ E, P ω

/-- a probability on the finite state space `Ω = Fin K` -/
def IsProb (P : Fin K → ℝ) : Prop := (∀ ω, 0 ≤ P ω) ∧ ∑ ω, P ω = 1

/-- weighting function: nondecreasing on `[0,1]`, `w 0 = 0`, `w 1 = 1` -/
def IsWeighting (w : ℝ → ℝ) : Prop := MonotoneOn w (Set.Icc 0 1) ∧ w 0 = 0 ∧ w 1 = 1

/-- `V_w(Y)`: Choquet integral of `Y : Ω → ℝ` with respect to the capacity `w ∘ P`. -/
noncomputable def Vw (P : Fin K → ℝ) (w : ℝ → ℝ) (Y : Fin K → ℝ) : ℝ :=
  choquet (fun E => w (Pr P E)) Y

lemma Pr_mem {P : Fin K → ℝ} (hP : IsProb P) (E : Finset (Fin K)) : Pr P E ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg (fun ω _ => hP.1 ω), by
    rw [← hP.2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun ω _ _ => hP.1 ω)⟩

lemma w_mem {w : ℝ → ℝ} (hw : IsWeighting w) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    w t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by have := hw.1 ⟨le_refl 0, zero_le_one⟩ ht ht.1; rwa [hw.2.1] at this,
   by have := hw.1 ht ⟨zero_le_one, le_refl 1⟩ ht.2; rwa [hw.2.2] at this⟩

lemma K_pos {P : Fin K → ℝ} (hP : IsProb P) : 0 < K := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; have := hP.2; simp at this
  · exact h

lemma cap_mem {P : Fin K → ℝ} (hP : IsProb P) {w : ℝ → ℝ} (hw : IsWeighting w) (E : Finset (Fin K)) :
    w (Pr P E) ∈ Set.Icc (0 : ℝ) 1 := w_mem hw (Pr_mem hP E)

lemma Vw_const {P : Fin K → ℝ} (hP : IsProb P) (w : ℝ → ℝ) (c : ℝ) : Vw P w (fun _ => c) = c :=
  choquet_const (K_pos hP) _ c

lemma Vw_affine {P : Fin K → ℝ} (hP : IsProb P) (w : ℝ → ℝ) (Y : Fin K → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) : Vw P w (fun ω => a * Y ω + b) = a * Vw P w Y + b :=
  choquet_affine (K_pos hP) _ Y ha b

/-- two-valued variables: `V_w(a 1_{E^c} + b 1_E) = a + w(P(E)) (b - a)` for `a ≤ b` -/
lemma Vw_two {P : Fin K → ℝ} (hP : IsProb P) {w : ℝ → ℝ} (hw : IsWeighting w) (E : Finset (Fin K))
    {α β : ℝ} (hab : α ≤ β) :
    Vw P w (fun ω => if ω ∈ E then β else α) = α + w (Pr P E) * (β - α) := by
  have e : (fun ω => if ω ∈ E then β else α) =
      fun ω => (β - α) * (if ω ∈ E then 1 else 0) + α := by
    funext ω; split_ifs <;> ring
  rw [Vw, e, choquet_affine (K_pos hP) _ _ (sub_nonneg.mpr hab),
    choquet_indicator (K_pos hP) _ (by simp [Pr, hw.2.1]) (by simp [Pr, hP.2, hw.2.2])]
  ring

lemma Vw_mem {P : Fin K → ℝ} (hP : IsProb P) {w : ℝ → ℝ} (hw : IsWeighting w) {J : Set ℝ}
    (hJ : J.OrdConnected) {Y : Fin K → ℝ} (hY : ∀ ω, Y ω ∈ J) : Vw P w Y ∈ J :=
  choquet_mem (K_pos hP) (fun B => cap_mem hP hw B) hJ hY

/-- the box `B = ∏ J_i` -/
def Box (J : Fin n → Set ℝ) : Set (Fin n → ℝ) := {y | ∀ i, y i ∈ J i}

/-- `F` strictly increasing in each argument on `B` -/
def StrictMonoEach (F : (Fin n → ℝ) → ℝ) (J : Fin n → Set ℝ) : Prop :=
  ∀ y ∈ Box J, ∀ i, ∀ s ∈ J i, ∀ t ∈ J i, s < t → F (Function.update y i s) < F (Function.update y i t)

lemma update_mem_box {J : Fin n → Set ℝ} {y : Fin n → ℝ} (hy : y ∈ Box J) {i : Fin n} {s : ℝ}
    (hs : s ∈ J i) : Function.update y i s ∈ Box J := by
  intro j; by_cases h : j = i
  · subst h; simpa using hs
  · simp [Function.update_of_ne h, hy j]

lemma mono_box {J : Fin n → Set ℝ} {F : (Fin n → ℝ) → ℝ} (hF : StrictMonoEach F J)
    {y y' : Fin n → ℝ} (hy : y ∈ Box J) (hy' : y' ∈ Box J) (hle : ∀ i, y i ≤ y' i) : F y ≤ F y' := by
  classical
  have claim : ∀ S : Finset (Fin n), F y ≤ F (fun i => if i ∈ S then y' i else y i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      set z : Fin n → ℝ := fun i => if i ∈ S then y' i else y i with hz
      have hzB : z ∈ Box J := fun i => by simp only [z]; split_ifs; exact hy' i; exact hy i
      have e1 : (fun i => if i ∈ insert j S then y' i else y i) = Function.update z j (y' j) := by
        funext i; by_cases h : i = j
        · subst h; simp
        · simp [Function.update_of_ne h, h, z]
      have e2 : z = Function.update z j (y j) := by
        funext i; by_cases h : i = j
        · subst h; simp [z, hj]
        · simp [Function.update_of_ne h]
      rw [e1]
      refine le_trans ih ?_
      rcases eq_or_lt_of_le (hle j) with h | h
      · rw [← h, ← e2]
      · conv_lhs => rw [e2]
        exact (hF z hzB j _ (hy j) _ (hy' j) h).le
  have := claim univ
  simpa using this

/-! ## Lemma B (note Lemma lem:B): affinity from directional affinity -/

theorem lemmaB (J : Fin n → Set ℝ) (hJo : ∀ i, IsOpen (J i)) (hJne : ∀ i, (J i).Nonempty)
    (F : (Fin n → ℝ) → ℝ)
    (h1 : ∀ y ∈ Box J, ∀ k, ∃ κ ρ : ℝ, ∀ t, y k + t ∈ J k →
      F (Function.update y k (y k + t)) = κ + ρ * t)
    (h2 : ∀ y ∈ Box J, ∀ k j, k ≠ j → ∃ κ ρ : ℝ, ∀ t, y k + t ∈ J k → y j + t ∈ J j →
      F (Function.update (Function.update y k (y k + t)) j (y j + t)) = κ + ρ * t) :
    ∃ c0 : ℝ, ∃ c : Fin n → ℝ, ∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i := by
  classical
  -- affine along coordinate lines
  have affK : ∀ z ∈ Box J, ∀ k, ∃ κ ρ : ℝ, ∀ s ∈ J k, F (Function.update z k s) = κ + ρ * s := by
    intro z hz k
    obtain ⟨κ, ρ, h⟩ := h1 z hz k
    refine ⟨κ - ρ * z k, ρ, fun s hs => ?_⟩
    have := h (s - z k) (by simpa using hs)
    rw [show z k + (s - z k) = s by ring] at this
    rw [this]; ring
  -- base point and reference pairs a k < b k
  have hab : ∀ k, ∃ a b : ℝ, a ∈ J k ∧ b ∈ J k ∧ a < b := by
    intro k
    obtain ⟨a, ha⟩ := hJne k
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hJo k) a ha
    refine ⟨a, a + ε / 2, ha, hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith
  choose a b haJ hbJ hablt using hab
  let y0 : Fin n → ℝ := a
  have hy0 : y0 ∈ Box J := haJ
  let sl : Fin n → (Fin n → ℝ) → ℝ := fun k z =>
    (F (Function.update z k (b k)) - F (Function.update z k (a k))) / (b k - a k)
  have slope_eq : ∀ z ∈ Box J, ∀ k, ∀ s ∈ J k, ∀ s' ∈ J k,
      F (Function.update z k s) - F (Function.update z k s') = sl k z * (s - s') := by
    intro z hz k s hs s' hs'
    obtain ⟨κ, ρ, h⟩ := affK z hz k
    have hne : b k - a k ≠ 0 := ne_of_gt (sub_pos.mpr (hablt k))
    simp only [sl]
    rw [h s hs, h s' hs', h (b k) (hbJ k), h (a k) (haJ k)]
    field_simp; ring
  -- invariance of the slope under a change of another coordinate (2D argument)
  have inv_other : ∀ z ∈ Box J, ∀ k j, k ≠ j → ∀ t ∈ J j,
      sl k (Function.update z j t) = sl k z := by
    intro z hz k j hkj t ht
    let φ : ℝ → ℝ → ℝ := fun s t => F (Function.update (Function.update z k s) j t)
    have hφB : ∀ s ∈ J k, ∀ t ∈ J j, Function.update (Function.update z k s) j t ∈ Box J :=
      fun s hs t ht => update_mem_box (update_mem_box hz hs) ht
    -- affine in t for fixed s
    have aff_t : ∀ s ∈ J k, ∃ α β : ℝ, ∀ t ∈ J j, φ s t = α + β * t :=
      fun s hs => affK _ (update_mem_box hz hs) j
    -- interpolation in s for fixed t
    have interp : ∀ t ∈ J j, ∀ s ∈ J k,
        φ s t = φ (a k) t + (s - a k) / (b k - a k) * (φ (b k) t - φ (a k) t) := by
      intro t ht s hs
      have hcomm : ∀ s', Function.update (Function.update z k s') j t =
          Function.update (Function.update z j t) k s' := fun s' =>
        Function.update_comm hkj _ _ _
      obtain ⟨κ, ρ, h⟩ := affK _ (update_mem_box hz ht) k
      have hne : b k - a k ≠ 0 := ne_of_gt (sub_pos.mpr (hablt k))
      simp only [φ, hcomm]
      rw [h s hs, h (a k) (haJ k), h (b k) (hbJ k)]
      field_simp; ring
    obtain ⟨αa, βa, ha'⟩ := aff_t (a k) (haJ k)
    obtain ⟨αb, βb, hb'⟩ := aff_t (b k) (hbJ k)
    -- the diagonal through (a k, z j)
    have hzj : z j ∈ J j := hz j
    obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.mp (hJo k) (a k) (haJ k)
    obtain ⟨ε2, hε2, hb2⟩ := Metric.isOpen_iff.mp (hJo j) (z j) hzj
    set h := min ε1 ε2 / 2 with hh
    have hpos : 0 < h := by positivity
    have hle1 : h < ε1 := by have := min_le_left ε1 ε2; linarith
    have hle2 : h < ε2 := by have := min_le_right ε1 ε2; linarith
    have memk : ∀ r, |r| ≤ h → a k + r ∈ J k := fun r hr => hb1 (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; linarith)
    have memj : ∀ r, |r| ≤ h → z j + r ∈ J j := fun r hr => hb2 (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; linarith)
    set w := Function.update (Function.update z k (a k)) j (z j) with hw
    have hwB : w ∈ Box J := hφB _ (haJ k) _ hzj
    have hwk : w k = a k := by simp [w, Function.update_of_ne hkj]
    have hwj : w j = z j := by simp [w]
    obtain ⟨κ, ρ, hd⟩ := h2 w hwB k j hkj
    have g : ∀ r, |r| ≤ h → φ (a k + r) (z j + r) = κ + ρ * r := by
      intro r hr
      have := hd r (by rw [hwk]; exact memk r hr) (by rw [hwj]; exact memj r hr)
      rw [hwk, hwj] at this
      have e : Function.update (Function.update w k (a k + r)) j (z j + r) =
          Function.update (Function.update z k (a k + r)) j (z j + r) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hik : i = k
          · subst hik; simp [w, Function.update_apply, hij]
          · simp [w, Function.update_apply, hij, hik]
      rw [e] at this; exact this
    have hnh : |(-h)| ≤ h := by rw [abs_neg, abs_of_pos hpos]
    have hh' : |h| ≤ h := by rw [abs_of_pos hpos]
    have h0' : |(0 : ℝ)| ≤ h := by simp [hpos.le]
    have gp := g h hh'
    have gm := g (-h) hnh
    have g0 := g 0 h0'
    rw [interp _ (memj h hh') _ (memk h hh'), ha' _ (memj h hh'), hb' _ (memj h hh')] at gp
    rw [interp _ (memj _ hnh) _ (memk _ hnh), ha' _ (memj _ hnh), hb' _ (memj _ hnh)] at gm
    rw [interp _ (memj 0 h0') _ (memk 0 h0'), ha' _ (memj 0 h0'), hb' _ (memj 0 h0')] at g0
    have hba : 0 < b k - a k := sub_pos.mpr (hablt k)
    have hβ : βb = βa := by
      have key : 2 * h ^ 2 * (βb - βa) / (b k - a k) = 0 := by
        have e1 : a k + h - a k = h := by ring
        have e2 : a k + -h - a k = -h := by ring
        have e3 : a k + 0 - a k = 0 := by ring
        rw [e1] at gp; rw [e2] at gm; rw [e3] at g0
        field_simp at gp gm g0 ⊢
        nlinarith
      have : 2 * h ^ 2 * (βb - βa) = 0 := by
        rcases div_eq_zero_iff.mp key with h' | h'
        · exact h'
        · linarith
      have h2pos : 0 < 2 * h ^ 2 := by positivity
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    -- conclude
    have hne : b k - a k ≠ 0 := ne_of_gt hba
    have eL : sl k (Function.update z j t) = (φ (b k) t - φ (a k) t) / (b k - a k) := by
      simp only [sl, φ]
      rw [Function.update_comm hkj.symm t (b k) z, Function.update_comm hkj.symm t (a k) z]
    have eR : sl k z = (φ (b k) (z j) - φ (a k) (z j)) / (b k - a k) := by
      simp only [sl, φ]
      congr 2 <;> congr 1 <;> funext i <;> by_cases hi : i = j
      · subst hi; simp [Function.update_of_ne hkj.symm]
      · simp [Function.update_of_ne hi]
      · subst hi; simp [Function.update_of_ne hkj.symm]
      · simp [Function.update_of_ne hi]
    rw [eL, eR, ha' t ht, hb' t ht, ha' (z j) hzj, hb' (z j) hzj, hβ]
    ring
  have inv_self : ∀ z, ∀ k, ∀ t, sl k (Function.update z k t) = sl k z := by
    intro z k t; simp only [sl, Function.update_idem]
  -- constancy of the slopes on the box
  have const : ∀ k, ∀ z ∈ Box J, sl k z = sl k y0 := by
    intro k
    have claim : ∀ S : Finset (Fin n), ∀ z ∈ Box J, (∀ i ∉ S, z i = y0 i) → sl k z = sl k y0 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro z _ hz
        have : z = y0 := funext fun i => hz i (by simp)
        rw [this]
      | insert j S hj ih =>
        intro z hzB hz
        have hu : Function.update z j (y0 j) ∈ Box J := update_mem_box hzB (hy0 j)
        have hagree : ∀ i ∉ S, Function.update z j (y0 j) i = y0 i := by
          intro i hi
          by_cases h : i = j
          · subst h; simp
          · rw [Function.update_of_ne h]; exact hz i (by simp [h, hi])
        have e := ih _ hu hagree
        have e2 : sl k z = sl k (Function.update z j (y0 j)) := by
          by_cases hkj : k = j
          · subst hkj; rw [inv_self]
          · rw [inv_other z hzB k j hkj _ (hy0 j)]
        rw [e2, e]
    intro z hz; exact claim univ z hz (by simp)
  -- telescoping
  let c : Fin n → ℝ := fun k => sl k y0
  have tel : ∀ S : Finset (Fin n), ∀ y ∈ Box J, (∀ i ∉ S, y i = y0 i) →
      F y = F y0 + ∑ k ∈ S, c k * (y k - y0 k) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y _ hy
      have : y = y0 := funext fun i => hy i (by simp)
      rw [this]; simp
    | insert j S hj ih =>
      intro y hyB hy
      set z := Function.update y j (y0 j) with hz
      have hzB : z ∈ Box J := update_mem_box hyB (hy0 j)
      have hagree : ∀ i ∉ S, z i = y0 i := by
        intro i hi
        by_cases h : i = j
        · subst h; simp [z]
        · rw [hz, Function.update_of_ne h]; exact hy i (by simp [h, hi])
      have e := ih z hzB hagree
      have hzS : ∑ k ∈ S, c k * (z k - y0 k) = ∑ k ∈ S, c k * (y k - y0 k) := by
        apply sum_congr rfl; intro k hk
        have : k ≠ j := fun h => hj (h ▸ hk)
        rw [hz, Function.update_of_ne this]
      have hy_eq : y = Function.update z j (y j) := by
        rw [hz, Function.update_idem, Function.update_eq_self]
      have hz_eq : z = Function.update z j (y0 j) := by
        rw [hz, Function.update_idem]
      have step := slope_eq z hzB j (y j) (hyB j) (y0 j) (hy0 j)
      rw [← hy_eq, ← hz_eq, const j z hzB] at step
      rw [sum_insert hj, ← hzS]
      simp only [c]
      linarith
  refine ⟨F y0 - ∑ k, c k * y0 k, c, fun y hy => ?_⟩
  rw [tel univ y hy (by simp)]
  simp only [mul_sub, sum_sub_distrib]
  ring


/-! ## Allocations, ex ante and ex post -/

/-- an allocation in utility coordinates: `Y i ω = u_i(X_i(ω)) ∈ J_i` -/
def Alloc (J : Fin n → Set ℝ) (Y : Fin n → Fin K → ℝ) : Prop := ∀ i ω, Y i ω ∈ J i

/-- comonotonic allocation -/
def Comonotonic (Y : Fin n → Fin K → ℝ) : Prop :=
  ∀ i j ω ω', 0 ≤ (Y i ω - Y i ω') * (Y j ω - Y j ω')

/-- `W_ante = F(V_{w_1}(Y_1), …, V_{w_n}(Y_n))` -/
noncomputable def Wante (P : Fin K → ℝ) (w : Fin n → ℝ → ℝ) (F : (Fin n → ℝ) → ℝ)
    (Y : Fin n → Fin K → ℝ) : ℝ := F (fun i => Vw P (w i) (Y i))

/-- `W_post = V_{w_0}(H(Y))` -/
noncomputable def Wpost (P : Fin K → ℝ) (w0 : ℝ → ℝ) (H : (Fin n → ℝ) → ℝ)
    (Y : Fin n → Fin K → ℝ) : ℝ := Vw P w0 (fun ω => H (fun i => Y i ω))

/-- (ND): some event has `w_0(P(E)) ∈ (0,1)` -/
def ND (P : Fin K → ℝ) (w0 : ℝ → ℝ) : Prop := ∃ E, 0 < w0 (Pr P E) ∧ w0 (Pr P E) < 1

/-- two-valued comonotonic allocations (`a` on `E^c`, `b ≥ a` on `E`) in which at most two
individuals are non-constant -/
def TwoVal2 (J : Fin n → Set ℝ) (Y : Fin n → Fin K → ℝ) : Prop :=
  ∃ E : Finset (Fin K), ∃ a b : Fin n → ℝ, a ∈ Box J ∧ b ∈ Box J ∧ (∀ i, a i ≤ b i) ∧
    (univ.filter (fun i => a i ≠ b i)).card ≤ 2 ∧ Y = fun i ω => if ω ∈ E then b i else a i

lemma twoVal2_alloc {J : Fin n → Set ℝ} {Y : Fin n → Fin K → ℝ} (h : TwoVal2 J Y) : Alloc J Y := by
  obtain ⟨E, a, b, ha, hb, -, -, rfl⟩ := h
  intro i ω; simp only; split_ifs; exact hb i; exact ha i

lemma twoVal2_comon {J : Fin n → Set ℝ} {Y : Fin n → Fin K → ℝ} (h : TwoVal2 J Y) :
    Comonotonic Y := by
  obtain ⟨E, a, b, -, -, hab, -, rfl⟩ := h
  intro i j ω ω'
  have hi := hab i; have hj := hab j
  simp only
  split_ifs <;> nlinarith

lemma common_cone (Y : Fin n → Fin K → ℝ) (hY : Comonotonic Y) :
    ∃ σ : Equiv.Perm (Fin K), ∀ i, Y i ∈ Cone σ := by
  let S : Fin K → ℝ := fun ω => ∑ i, Y i ω
  refine ⟨dec S, fun i p q hpq => ?_⟩
  have hS := dec_mem S hpq
  simp only [Function.comp] at hS ⊢
  by_contra hlt; push Not at hlt
  have hall : ∀ j, Y j (dec S p) ≤ Y j (dec S q) := by
    intro j
    have := hY i j (dec S q) (dec S p)
    by_contra hj; push Not at hj
    nlinarith
  have : S (dec S p) < S (dec S q) :=
    Finset.sum_lt_sum (fun j _ => hall j) ⟨i, mem_univ _, hlt⟩
  linarith

lemma cone_lin {m : ℕ} {σ : Equiv.Perm (Fin m)} (Y : Fin n → Fin m → ℝ) (hY : ∀ i, Y i ∈ Cone σ)
    (c0 : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) : (fun s => c0 + ∑ i, c i * Y i s) ∈ Cone σ := by
  intro p q hpq
  simp only [Function.comp]
  apply add_le_add_right
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hY i hpq) (hc i))

/-- equation (2v) of the note for a two-valued allocation -/
lemma eq2v {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ} (hw : ∀ i, IsWeighting (w i))
    {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ} {F H : (Fin n → ℝ) → ℝ}
    (hF : StrictMonoEach F J) (hHF : ∀ y ∈ Box J, H y = F y) (E : Finset (Fin K))
    {a b : Fin n → ℝ} (ha : a ∈ Box J) (hb : b ∈ Box J) (hab : ∀ i, a i ≤ b i)
    (heq : Wante P w F (fun i ω => if ω ∈ E then b i else a i) =
      Wpost P w0 H (fun i ω => if ω ∈ E then b i else a i)) :
    F (fun i => a i + w i (Pr P E) * (b i - a i)) = F a + w0 (Pr P E) * (F b - F a) := by
  unfold Wante Wpost at heq
  have e1 : (fun i => Vw P (w i) (fun ω => if ω ∈ E then b i else a i)) =
      fun i => a i + w i (Pr P E) * (b i - a i) := by
    funext i; exact Vw_two hP (hw i) E (hab i)
  have e2 : (fun ω => H (fun i => if ω ∈ E then b i else a i)) =
      fun ω => if ω ∈ E then H b else H a := by
    funext ω; split_ifs <;> rfl
  rw [e1, e2, Vw_two hP hw0 E (by rw [hHF a ha, hHF b hb]; exact mono_box hF ha hb hab),
    hHF a ha, hHF b hb] at heq
  exact heq

lemma card_filter_le_one {a b : Fin n → ℝ} (k : Fin n) (h : ∀ l, l ≠ k → a l = b l) :
    (univ.filter (fun i => a i ≠ b i)).card ≤ 2 := by
  have : univ.filter (fun i => a i ≠ b i) ⊆ {k} := by
    intro l hl; simp only [mem_filter, mem_univ, true_and] at hl
    by_contra h'; exact hl (h l (by simpa using h'))
  exact le_trans (card_le_card this) (by simp)

lemma card_filter_le_two {a b : Fin n → ℝ} (k j : Fin n) (h : ∀ l, l ≠ k → l ≠ j → a l = b l) :
    (univ.filter (fun i => a i ≠ b i)).card ≤ 2 := by
  classical
  have : univ.filter (fun i => a i ≠ b i) ⊆ {k, j} := by
    intro l hl; simp only [mem_filter, mem_univ, true_and] at hl
    by_contra h'; simp only [mem_insert, mem_singleton, not_or] at h'
    exact hl (h l h'.1 h'.2)
  exact le_trans (card_le_card this) (card_le_two)

/-- a two-valued allocation built from `a ≤ b` -/
lemma twoVal2_mk {J : Fin n → Set ℝ} (E : Finset (Fin K)) {a b : Fin n → ℝ} (ha : a ∈ Box J)
    (hb : b ∈ Box J) (hab : ∀ i, a i ≤ b i) (hc : (univ.filter (fun i => a i ≠ b i)).card ≤ 2) :
    TwoVal2 J (fun i ω => if ω ∈ E then b i else a i) := ⟨E, a, b, ha, hb, hab, hc, rfl⟩

/-- two-valued comonotonic allocations with at most one non-constant individual -/
def TwoVal1 (J : Fin n → Set ℝ) (Y : Fin n → Fin K → ℝ) : Prop :=
  ∃ E : Finset (Fin K), ∃ a b : Fin n → ℝ, a ∈ Box J ∧ b ∈ Box J ∧ (∀ i, a i ≤ b i) ∧
    (univ.filter (fun i => a i ≠ b i)).card ≤ 1 ∧ Y = fun i ω => if ω ∈ E then b i else a i

lemma twoVal1_mk {J : Fin n → Set ℝ} (E : Finset (Fin K)) {a b : Fin n → ℝ} (ha : a ∈ Box J)
    (hb : b ∈ Box J) (hab : ∀ i, a i ≤ b i) (hc : (univ.filter (fun i => a i ≠ b i)).card ≤ 1) :
    TwoVal1 J (fun i ω => if ω ∈ E then b i else a i) := ⟨E, a, b, ha, hb, hab, hc, rfl⟩

lemma twoVal1_twoVal2 {J : Fin n → Set ℝ} {Y : Fin n → Fin K → ℝ} (h : TwoVal1 J Y) :
    TwoVal2 J Y := by
  obtain ⟨E, a, b, ha, hb, hab, hc, rfl⟩ := h
  exact ⟨E, a, b, ha, hb, hab, by omega, rfl⟩

lemma card_filter_le_one₁ {a b : Fin n → ℝ} (k : Fin n) (h : ∀ l, l ≠ k → a l = b l) :
    (univ.filter (fun i => a i ≠ b i)).card ≤ 1 := by
  have : univ.filter (fun i => a i ≠ b i) ⊆ {k} := by
    intro l hl; simp only [mem_filter, mem_univ, true_and] at hl
    by_contra h'; exact hl (h l (by simpa using h'))
  exact le_trans (card_le_card this) (by simp)

/-- necessity core: two-valued allocations with at most one non-constant individual -/
theorem nec_core {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, (J i).OrdConnected) (hJne : ∀ i, (J i).Nonempty)
    {F H : (Fin n → ℝ) → ℝ} (hF : StrictMonoEach F J)
    (heq : ∀ Y, TwoVal1 J Y → Wante P w F Y = Wpost P w0 H Y) :
    (∀ y ∈ Box J, H y = F y) ∧ (∀ i E, w i (Pr P E) = w0 (Pr P E)) ∧
    (ND P w0 → ∀ z ∈ Box J, ∀ k, ∃ κ ρ : ℝ, ∀ t, z k + t ∈ J k →
      F (Function.update z k (z k + t)) = κ + ρ * t) := by
  classical
  -- (H): constant allocations
  have hHF : ∀ y ∈ Box J, H y = F y := by
    intro y hy
    have := heq (fun i _ => y i) ⟨∅, y, y, hy, hy, fun i => le_rfl, by simp, by simp⟩
    unfold Wante Wpost at this
    simp only [Vw_const hP] at this
    exact this.symm
  obtain ⟨y, hy⟩ : (Box J).Nonempty := by
    choose z hz using hJne; exact ⟨z, hz⟩
  have two_pts : ∀ i, ∃ s t, s ∈ J i ∧ t ∈ J i ∧ s < t := by
    intro i
    obtain ⟨s, hs⟩ := hJne i
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hJo i) s hs
    refine ⟨s, s + ε / 2, hs, hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith
  -- (1) w_i = w_0 on range(P)
  have step1 : ∀ i E, w i (Pr P E) = w0 (Pr P E) := by
    intro i E
    set q0 := w0 (Pr P E) with hq0
    set qi := w i (Pr P E) with hqi
    have hq0m : q0 ∈ Set.Icc (0 : ℝ) 1 := cap_mem hP hw0 E
    have hqim : qi ∈ Set.Icc (0 : ℝ) 1 := cap_mem hP (hw i) E
    let g : ℝ → ℝ := fun t => F (Function.update y i t)
    have gs : ∀ s ∈ J i, ∀ t ∈ J i, s < t → g s < g t := fun s hs t ht hst => hF y hy i s hs t ht hst
    have fe : ∀ s ∈ J i, ∀ t ∈ J i, s ≤ t → g (s + qi * (t - s)) = g s + q0 * (g t - g s) := by
      intro s hs t ht hst
      have := eq2v hP hw hw0 hF hHF E (update_mem_box hy hs) (update_mem_box hy ht)
        (fun l => by
          by_cases h : l = i
          · subst h; simpa using hst
          · simp [Function.update_of_ne h])
        (heq _ (twoVal1_mk E (update_mem_box hy hs) (update_mem_box hy ht)
          (fun l => by
            by_cases h : l = i
            · subst h; simpa using hst
            · simp [Function.update_of_ne h])
          (card_filter_le_one₁ i (fun l hl => by simp [Function.update_of_ne hl]))))
      have e : (fun l => Function.update y i s l + w l (Pr P E) *
          (Function.update y i t l - Function.update y i s l)) =
          Function.update y i (s + qi * (t - s)) := by
        funext l; by_cases h : l = i
        · subst h; simp [qi]
        · simp [Function.update_of_ne h]
      rw [e] at this; exact this
    obtain ⟨s, t, hs, ht, hst⟩ := two_pts i
    have memm : ∀ q ∈ Set.Icc (0 : ℝ) 1, s + q * (t - s) ∈ J i := fun q hq =>
      (hJc i).out hs ht ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
    have hgst := gs s hs t ht hst
    rcases eq_or_lt_of_le hq0m.1 with h0 | h0
    · -- q0 = 0
      have := fe s hs t ht hst.le
      rw [← h0] at this
      by_contra hne
      have hqpos : 0 < qi := lt_of_le_of_ne hqim.1 (by intro h; exact hne (by rw [← h, h0]))
      have := gs s hs _ (memm qi hqim) (by nlinarith)
      linarith
    rcases eq_or_lt_of_le hq0m.2 with h1 | h1
    · -- q0 = 1
      have := fe s hs t ht hst.le
      rw [h1] at this
      by_contra hne
      have hqlt : qi < 1 := lt_of_le_of_ne hqim.2 (by intro h; exact hne (by rw [h, h1]))
      have := gs _ (memm qi hqim) t ht (by nlinarith)
      linarith
    -- 0 < q0 < 1
    have hqi0 : qi ≠ 0 := by
      intro h; have := fe s hs t ht hst.le; rw [h] at this; simp at this
      rcases this with h' | h'
      · linarith
      · linarith
    have hqi1 : qi ≠ 1 := by
      intro h; have := fe s hs t ht hst.le; rw [h] at this
      have : (1 - q0) * (g t - g s) = 0 := by ring_nf; ring_nf at this; linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    have hqI : qi ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hqim.1 (Ne.symm hqi0), lt_of_le_of_ne hqim.2 hqi1⟩
    have hA := LA.lemmaA (hJo i) (hJc i) (g := g) (q := qi) (q0 := q0)
      (fun a ha b hb hab => by
        rcases eq_or_lt_of_le hab with h | h
        · rw [h]
        · exact (gs a ha b hb h).le)
      hqI ⟨h0, h1⟩ (fun a ha b hb hab => by
        have := fe a ha b hb hab
        rw [show (1 - qi) * a + qi * b = a + qi * (b - a) by ring, this]; ring)
    exact hA.2 ⟨s, hs, t, ht, ne_of_lt hgst⟩
  refine ⟨hHF, step1, fun hND => ?_⟩
  -- (2) F is affine
  obtain ⟨E0, hE0a, hE0b⟩ := hND
  set q0 := w0 (Pr P E0) with hq0
  have hqall : ∀ i, w i (Pr P E0) = q0 := fun i => step1 i E0
  have affT : ∀ (T : Set ℝ), IsOpen T → T.OrdConnected → ∀ φ : ℝ → ℝ, MonotoneOn φ T →
      (∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≤ t2 →
        φ ((1 - q0) * t1 + q0 * t2) = (1 - q0) * φ t1 + q0 * φ t2) →
      ∃ κ ρ : ℝ, ∀ t ∈ T, φ t = κ + ρ * t := by
    intro T hTo hTc φ hφ hfe
    exact (LA.lemmaA hTo hTc hφ ⟨hE0a, hE0b⟩ ⟨hE0a, hE0b⟩ hfe).1
  have h1' : ∀ z ∈ Box J, ∀ k, ∃ κ ρ : ℝ, ∀ t, z k + t ∈ J k →
      F (Function.update z k (z k + t)) = κ + ρ * t := by
    intro z hz k
    let T : Set ℝ := {t | z k + t ∈ J k}
    have hTo : IsOpen T := (hJo k).preimage (continuous_const.add continuous_id)
    have hTc : T.OrdConnected := ⟨fun t1 h1 t2 h2 t ht =>
      (hJc k).out h1 h2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have memB : ∀ t ∈ T, Function.update z k (z k + t) ∈ Box J := fun t ht => update_mem_box hz ht
    have ord : ∀ t1 t2, t1 ≤ t2 → ∀ l,
        Function.update z k (z k + t1) l ≤ Function.update z k (z k + t2) l := by
      intro t1 t2 h l; by_cases hl : l = k
      · subst hl; simp; linarith
      · simp [Function.update_of_ne hl]
    obtain ⟨κ, ρ, hκ⟩ := affT T hTo hTc (fun t => F (Function.update z k (z k + t)))
      (fun t1 h1 t2 h2 h => mono_box hF (memB t1 h1) (memB t2 h2) (ord t1 t2 h))
      (fun t1 h1 t2 h2 h => by
        have := eq2v hP hw hw0 hF hHF E0 (memB t1 h1) (memB t2 h2) (ord t1 t2 h)
          (heq _ (twoVal1_mk E0 (memB t1 h1) (memB t2 h2) (ord t1 t2 h)
            (card_filter_le_one₁ k (fun l hl => by simp [Function.update_of_ne hl]))))
        have e : (fun l => Function.update z k (z k + t1) l + w l (Pr P E0) *
            (Function.update z k (z k + t2) l - Function.update z k (z k + t1) l)) =
            Function.update z k (z k + ((1 - q0) * t1 + q0 * t2)) := by
          funext l; by_cases hl : l = k
          · subst hl; simp [hqall]; ring
          · simp [Function.update_of_ne hl]
        rw [e] at this; beta_reduce; rw [this]; ring)
    exact ⟨κ, ρ, fun t ht => hκ t ht⟩
  exact h1'

/-- **Theorem 3.29, necessity (two-valued comonotonic allocations with at most two non-constant
individuals suffice).** -/
theorem nec_two {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, (J i).OrdConnected) (hJne : ∀ i, (J i).Nonempty)
    {F H : (Fin n → ℝ) → ℝ} (hF : StrictMonoEach F J) (hND : ND P w0)
    (heq : ∀ Y, TwoVal2 J Y → Wante P w F Y = Wpost P w0 H Y) :
    (∀ i E, w i (Pr P E) = w0 (Pr P E)) ∧
    ∃ c0 : ℝ, ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ (∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i) ∧
      (∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i) := by
  classical
  obtain ⟨hHF, step1, hcoord⟩ := nec_core hP hw hw0 hJo hJc hJne hF
    (fun Y hY => heq Y (twoVal1_twoVal2 hY))
  have h1' := hcoord hND
  obtain ⟨y, hy⟩ : (Box J).Nonempty := by
    choose z hz using hJne; exact ⟨z, hz⟩
  have two_pts : ∀ i, ∃ s t, s ∈ J i ∧ t ∈ J i ∧ s < t := by
    intro i
    obtain ⟨s, hs⟩ := hJne i
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hJo i) s hs
    refine ⟨s, s + ε / 2, hs, hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith
  -- (2) F is affine
  obtain ⟨E0, hE0a, hE0b⟩ := hND
  set q0 := w0 (Pr P E0) with hq0
  have hqall : ∀ i, w i (Pr P E0) = q0 := fun i => step1 i E0
  have affT : ∀ (T : Set ℝ), IsOpen T → T.OrdConnected → ∀ φ : ℝ → ℝ, MonotoneOn φ T →
      (∀ t1 ∈ T, ∀ t2 ∈ T, t1 ≤ t2 →
        φ ((1 - q0) * t1 + q0 * t2) = (1 - q0) * φ t1 + q0 * φ t2) →
      ∃ κ ρ : ℝ, ∀ t ∈ T, φ t = κ + ρ * t := by
    intro T hTo hTc φ hφ hfe
    exact (LA.lemmaA hTo hTc hφ ⟨hE0a, hE0b⟩ ⟨hE0a, hE0b⟩ hfe).1
  have h2' : ∀ z ∈ Box J, ∀ k j, k ≠ j → ∃ κ ρ : ℝ, ∀ t, z k + t ∈ J k → z j + t ∈ J j →
      F (Function.update (Function.update z k (z k + t)) j (z j + t)) = κ + ρ * t := by
    intro z hz k j hkj
    let T : Set ℝ := {t | z k + t ∈ J k ∧ z j + t ∈ J j}
    have hTo : IsOpen T := ((hJo k).preimage (continuous_const.add continuous_id)).inter
      ((hJo j).preimage (continuous_const.add continuous_id))
    have hTc : T.OrdConnected := ⟨fun t1 h1 t2 h2 t ht =>
      ⟨(hJc k).out h1.1 h2.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
       (hJc j).out h1.2 h2.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩⟩
    let pt : ℝ → Fin n → ℝ := fun t => Function.update (Function.update z k (z k + t)) j (z j + t)
    have memB : ∀ t ∈ T, pt t ∈ Box J := fun t ht =>
      update_mem_box (update_mem_box hz ht.1) ht.2
    have ptk : ∀ t, pt t k = z k + t := fun t => by simp [pt, Function.update_of_ne hkj]
    have ptj : ∀ t, pt t j = z j + t := fun t => by simp [pt]
    have pto : ∀ t l, l ≠ k → l ≠ j → pt t l = z l := fun t l h1 h2 => by
      simp [pt, Function.update_of_ne h1, Function.update_of_ne h2]
    have ord : ∀ t1 t2, t1 ≤ t2 → ∀ l, pt t1 l ≤ pt t2 l := by
      intro t1 t2 h l
      by_cases hl : l = j
      · subst hl; rw [ptj, ptj]; linarith
      · by_cases hk : l = k
        · subst hk; rw [ptk, ptk]; linarith
        · rw [pto _ _ hk hl, pto _ _ hk hl]
    obtain ⟨κ, ρ, hκ⟩ := affT T hTo hTc (fun t => F (pt t))
      (fun t1 h1 t2 h2 h => mono_box hF (memB t1 h1) (memB t2 h2) (ord t1 t2 h))
      (fun t1 h1 t2 h2 h => by
        have := eq2v hP hw hw0 hF hHF E0 (memB t1 h1) (memB t2 h2) (ord t1 t2 h)
          (heq _ (twoVal2_mk E0 (memB t1 h1) (memB t2 h2) (ord t1 t2 h)
            (card_filter_le_two k j (fun l hk hj => by rw [pto _ _ hk hj, pto _ _ hk hj]))))
        have e : (fun l => pt t1 l + w l (Pr P E0) * (pt t2 l - pt t1 l)) =
            pt ((1 - q0) * t1 + q0 * t2) := by
          funext l
          by_cases hl : l = j
          · subst hl; rw [ptj, ptj, ptj, hqall]; ring
          · by_cases hk : l = k
            · subst hk; rw [ptk, ptk, ptk, hqall]; ring
            · rw [pto _ _ hk hl, pto _ _ hk hl, pto _ _ hk hl]; ring
        rw [e] at this; beta_reduce; rw [this]; ring)
    exact ⟨κ, ρ, fun t ht1 ht2 => hκ t ⟨ht1, ht2⟩⟩
  obtain ⟨c0, c, hFc⟩ := lemmaB J hJo hJne F h1' h2'
  have hcpos : ∀ i, 0 < c i := by
    intro i
    obtain ⟨s, t, hs, ht, hst⟩ := two_pts i
    have h := hF y hy i s hs t ht hst
    rw [hFc _ (update_mem_box hy hs), hFc _ (update_mem_box hy ht)] at h
    have hd : ∑ l, c l * Function.update y i t l - ∑ l, c l * Function.update y i s l =
        c i * (t - s) := by
      rw [← sum_sub_distrib, sum_eq_single i]
      · simp; ring
      · intro l _ hl; simp [Function.update_of_ne hl]
      · simp
    have : 0 < c i * (t - s) := by linarith
    exact pos_of_mul_pos_left this (by linarith) |> fun h => by
      rcases lt_or_ge 0 (c i) with h' | h'
      · exact h'
      · nlinarith
  exact ⟨step1, c0, c, hcpos, hFc, fun y hy => by rw [hHF y hy, hFc y hy]⟩

/-- **Theorem 3.29, sufficiency.** -/
theorem suff {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ} (hw : ∀ i, IsWeighting (w i))
    {w0 : ℝ → ℝ} {J : Fin n → Set ℝ} (hJc : ∀ i, (J i).OrdConnected) {F H : (Fin n → ℝ) → ℝ}
    (hwi : ∀ i E, w i (Pr P E) = w0 (Pr P E)) (c0 : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hFc : ∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i) (hHc : ∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i) :
    ∀ Y, Alloc J Y → Comonotonic Y → Wante P w F Y = Wpost P w0 H Y := by
  intro Y hY hcom
  obtain ⟨σ, hσ⟩ := common_cone Y hcom
  have hVi : ∀ i, Vw P (w i) (Y i) = chq (fun E => w0 (Pr P E)) σ (Y i) := by
    intro i
    have hcap : (fun E => w i (Pr P E)) = (fun E => w0 (Pr P E)) := funext (hwi i)
    unfold Vw; rw [hcap, choquet_eq (hσ i)]
  have hmemB : (fun i => Vw P (w i) (Y i)) ∈ Box J :=
    fun i => Vw_mem hP (hw i) (hJc i) (fun ω => hY i ω)
  have hpost : (fun ω => H (fun i => Y i ω)) = fun ω => c0 + ∑ i, c i * Y i ω :=
    funext fun ω => hHc _ (fun i => hY i ω)
  unfold Wante Wpost
  rw [hpost, hFc _ hmemB]
  unfold Vw
  rw [choquet_eq (cone_lin Y hσ c0 c (fun i => (hc i).le)), chq_lin (K_pos hP)]
  congr 1; apply sum_congr rfl; intro i _
  rw [← hVi i]; rfl

/-- **Theorem 3.29 (CREDIT Part C, comonotonic allocations).** Under (ND), ex ante = ex post on
all comonotonic allocations iff `w_i = w_0` on `range(P)` for all `i` and `F`, `H` are the same
affine function with positive weights on `B`. -/
theorem comonotonic_iff {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, (J i).OrdConnected) (hJne : ∀ i, (J i).Nonempty)
    {F H : (Fin n → ℝ) → ℝ} (hF : StrictMonoEach F J) (hND : ND P w0) :
    (∀ Y, Alloc J Y → Comonotonic Y → Wante P w F Y = Wpost P w0 H Y) ↔
    ((∀ i E, w i (Pr P E) = w0 (Pr P E)) ∧
      ∃ c0 : ℝ, ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ (∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i) ∧
        (∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i)) := by
  constructor
  · intro h
    exact nec_two hP hw hw0 hJo hJc hJne hF hND
      (fun Y hY => h Y (twoVal2_alloc hY) (twoVal2_comon hY))
  · rintro ⟨hwi, c0, c, hc, hFc, hHc⟩
    exact suff hP hw hJc hwi c0 c hc hFc hHc

/-- the two-valued, at-most-two-non-constant allocations are comonotonic allocations -/
theorem twoVal2_sub {J : Fin n → Set ℝ} (Y : Fin n → Fin K → ℝ) (h : TwoVal2 J Y) :
    Alloc J Y ∧ Comonotonic Y := ⟨twoVal2_alloc h, twoVal2_comon h⟩

/-! ### One-agent moves do not suffice (note Prop oneagent, the last claim of Theorem 3.29) -/

noncomputable def wEx (t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then 3 / 5 * t else if t ≤ 2 / 3 then 1 / 5 + 9 / 10 * (t - 1 / 3)
  else 1 / 2 + 3 / 2 * (t - 2 / 3)
noncomputable def PEx : Fin 3 → ℝ := fun _ => 1 / 3
def JEx : Fin 2 → Set ℝ := fun _ => Set.Ioo 1 2
def FEx : (Fin 2 → ℝ) → ℝ := fun v => v 0 * v 1
noncomputable def YEx : Fin 2 → Fin 3 → ℝ := fun _ => ![6 / 5, 9 / 5, 6 / 5]

lemma wEx_third : wEx (1 / 3) = 1 / 5 := by norm_num [wEx]
lemma wEx_twothird : wEx (2 / 3) = 1 / 2 := by norm_num [wEx]

lemma chq3 (v : Finset (Fin 3) → ℝ) (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    chq v σ x = x (σ 2) + (x (σ 0) - x (σ 1)) * v (A σ 1) + (x (σ 1) - x (σ 2)) * v (A σ 2) := by
  simp [chq, ys, sum_range_succ]; ring

theorem one_agent_not_enough :
    IsProb PEx ∧ IsWeighting wEx ∧ ND PEx wEx ∧ StrictMonoEach FEx JEx ∧
    (∀ i, IsOpen (JEx i) ∧ (JEx i).OrdConnected ∧ (JEx i).Nonempty) ∧
    (∀ Y, Alloc JEx Y → (∃ i, ∀ j, j ≠ i → ∀ ω ω', Y j ω = Y j ω') →
      Wante PEx (fun _ => wEx) FEx Y = Wpost PEx wEx FEx Y) ∧
    (Alloc JEx YEx ∧ Comonotonic YEx ∧
      Wante PEx (fun _ => wEx) FEx YEx ≠ Wpost PEx wEx FEx YEx) := by
  have hP : IsProb PEx := ⟨fun _ => by norm_num [PEx], by simp [PEx]⟩
  refine ⟨hP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun s hs t ht hst => ?_, by norm_num [wEx], by norm_num [wEx]⟩
    simp only [wEx]
    split_ifs <;> nlinarith [hs.1, ht.2]
  · refine ⟨{0}, ?_⟩
    simp [Pr, PEx]; norm_num [wEx]
  · intro y hy i s hs t ht hst
    have hy0 := hy 0; have hy1 := hy 1
    simp only [JEx, Set.mem_Ioo] at hy0 hy1 hs ht
    fin_cases i
    · simp [FEx]; nlinarith
    · simp [FEx]; nlinarith
  · intro i; exact ⟨isOpen_Ioo, Set.ordConnected_Ioo, ⟨3 / 2, by norm_num, by norm_num⟩⟩
  · rintro Y hY ⟨i, hi⟩
    unfold Wante Wpost FEx
    fin_cases i
    · have hc : Y 1 = fun _ => Y 1 0 := funext fun ω => hi 1 (by decide) ω 0
      have hk : 0 ≤ Y 1 0 := le_of_lt (lt_trans zero_lt_one (hY 1 0).1)
      have e : (fun ω => Y 0 ω * Y 1 ω) = fun ω => Y 1 0 * Y 0 ω + 0 := by
        funext ω; rw [hc]; ring
      simp only
      rw [e, Vw_affine hP _ _ hk, hc, Vw_const hP]; ring
    · have hc : Y 0 = fun _ => Y 0 0 := funext fun ω => hi 0 (by decide) ω 0
      have hk : 0 ≤ Y 0 0 := le_of_lt (lt_trans zero_lt_one (hY 0 0).1)
      have e : (fun ω => Y 0 ω * Y 1 ω) = fun ω => Y 0 0 * Y 1 ω + 0 := by
        funext ω; rw [hc]; ring
      simp only
      rw [e, Vw_affine hP _ _ hk, hc, Vw_const hP]; ring
  · refine ⟨fun i ω => ?_, fun i j ω ω' => by simp only [YEx]; nlinarith, ?_⟩
    · fin_cases ω <;> simp [YEx, JEx] <;> norm_num
    set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 with hσ
    have hA1 : A σ 1 = {1} := by decide
    have hA2 : A σ 2 = {0, 1} := by decide
    have hcone : ∀ x : Fin 3 → ℝ, x 1 ≥ x 0 → x 0 ≥ x 2 → x ∈ Cone σ := by
      intro x h1 h2 a b hab
      fin_cases a <;> fin_cases b <;> simp [σ, Equiv.swap_apply_def] at hab ⊢ <;> linarith
    have hx : YEx 0 ∈ Cone σ := hcone _ (by norm_num [YEx]) (by norm_num [YEx])
    have hprod : (fun ω => FEx (fun i => YEx i ω)) ∈ Cone σ :=
      hcone _ (by norm_num [FEx, YEx]) (by norm_num [FEx, YEx])
    have hPr1 : Pr PEx {1} = 1 / 3 := by simp [Pr, PEx]
    have hPr2 : Pr PEx {0, 1} = 2 / 3 := by simp [Pr, PEx]; norm_num
    have v1 : Vw PEx wEx (YEx 0) = 33 / 25 := by
      unfold Vw; rw [choquet_eq hx, chq3, hA1, hA2, hPr1, hPr2, wEx_third, wEx_twothird]
      simp [σ, YEx, Equiv.swap_apply_def]; norm_num
    have v1' : Vw PEx wEx (YEx 1) = 33 / 25 := v1
    have v0 : Vw PEx wEx (fun ω => FEx (fun i => YEx i ω)) = 9 / 5 := by
      unfold Vw; rw [choquet_eq hprod, chq3, hA1, hA2, hPr1, hPr2, wEx_third, wEx_twothird]
      simp [σ, YEx, FEx, Equiv.swap_apply_def]; norm_num
    unfold Wante Wpost
    rw [v0]
    show Vw PEx wEx (YEx 0) * Vw PEx wEx (YEx 1) ≠ 9 / 5
    rw [v1, v1']; norm_num

/-! ## Theorem 3.30: anticomonotonic pairs -/

/-- allocations in which at most two individuals are non-constant and those two form an
anticomonotonic pair -/
def AntiPair2 (Y : Fin n → Fin K → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ (∀ l, l ≠ i → l ≠ j → ∀ ω ω', Y l ω = Y l ω') ∧
    ∀ ω ω', (Y i ω - Y i ω') * (Y j ω - Y j ω') ≤ 0

/-- additivity of `E ↦ w_0(P(E))` on disjoint events -/
def Additive (P : Fin K → ℝ) (w0 : ℝ → ℝ) : Prop :=
  ∀ A C : Finset (Fin K), Disjoint A C → w0 (Pr P (A ∪ C)) = w0 (Pr P A) + w0 (Pr P C)

lemma other_index (hn : 2 ≤ n) (k : Fin n) : ∃ j : Fin n, j ≠ k := by
  by_cases h : k.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩

lemma twoVal1_anti (hn : 2 ≤ n) {J : Fin n → Set ℝ} {Y : Fin n → Fin K → ℝ} (h : TwoVal1 J Y) :
    AntiPair2 Y := by
  classical
  obtain ⟨E, a, b, -, -, -, hc, rfl⟩ := h
  rw [Finset.card_le_one] at hc
  by_cases hk : ∃ k, a k ≠ b k
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨j, hj⟩ := other_index hn k
    have hoth : ∀ l, l ≠ k → a l = b l := by
      intro l hl; by_contra h'
      exact hl (hc l (by simpa using h') k (by simpa using hk))
    refine ⟨k, j, hj.symm, fun l hl _ ω ω' => by simp [hoth l hl], fun ω ω' => ?_⟩
    simp [hoth j hj]
  · push Not at hk
    obtain ⟨j, hj⟩ := other_index hn (⟨0, by omega⟩ : Fin n)
    refine ⟨⟨0, by omega⟩, j, hj.symm, fun l _ _ ω ω' => by simp [hk l], fun ω ω' => ?_⟩
    simp [hk]

lemma upd2_zero_j {y : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) {a : ℝ} :
    Function.update (Function.update y i a) j (y j + 0) = Function.update y i a := by
  ext l; simp only [Function.update_apply]; split_ifs with h1 h2 <;> subst_vars <;> simp_all

lemma upd2_zero_i {y : Fin n → ℝ} {i j : Fin n} {b : ℝ} :
    Function.update (Function.update y i (y i + 0)) j b = Function.update y j b := by
  simp

/-- **Theorem 3.30, necessity.** -/
theorem anti_nec (hn : 2 ≤ n) {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, (J i).OrdConnected) (hJne : ∀ i, (J i).Nonempty)
    {F H : (Fin n → ℝ) → ℝ} (hF : StrictMonoEach F J) (hND : ND P w0)
    (heq : ∀ Y, Alloc J Y → AntiPair2 Y → Wante P w F Y = Wpost P w0 H Y) :
    ((∀ i E, w i (Pr P E) = w0 (Pr P E)) ∧
      ∃ c0 : ℝ, ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ (∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i) ∧
        (∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i)) ∧ Additive P w0 := by
  classical
  obtain ⟨hHF, step1, hcoord⟩ := nec_core hP hw hw0 hJo hJc hJne hF
    (fun Y hY => heq Y (twoVal2_alloc (twoVal1_twoVal2 hY)) (twoVal1_anti hn hY))
  have h1' := hcoord hND
  obtain ⟨E0, hq0a, hq0b⟩ := hND
  set q := w0 (Pr P E0) with hqdef
  set q' := w0 (Pr P E0ᶜ) with hq'def
  have hq'm : q' ∈ Set.Icc (0 : ℝ) 1 := cap_mem hP hw0 _
  -- margins
  have marg : ∀ z ∈ Box J, ∀ k, ∃ ε > 0, ∀ r, |r| < ε → z k + r ∈ J k := by
    intro z hz k
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hJo k) (z k) (hz k)
    exact ⟨ε, hε, fun r hr => hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hr)⟩
  -- strict increase along a coordinate line through z
  have strict_line : ∀ z ∈ Box J, ∀ k, ∀ s t, z k + s ∈ J k → z k + t ∈ J k → s < t →
      F (Function.update z k (z k + s)) < F (Function.update z k (z k + t)) :=
    fun z hz k s t hs ht hst => hF z hz k _ hs _ ht (by linarith)
  -- (a) the diagonal directions: mixed terms vanish
  have h2' : ∀ y ∈ Box J, ∀ i j, i ≠ j → ∃ κ ρ : ℝ, ∀ t, y i + t ∈ J i → y j + t ∈ J j →
      F (Function.update (Function.update y i (y i + t)) j (y j + t)) = κ + ρ * t := by
    intro y hy i j hij
    let φ : ℝ → ℝ → ℝ := fun σ τ => F (Function.update (Function.update y i (y i + σ)) j (y j + τ))
    -- affine in σ for fixed τ
    have affσ : ∀ τ, y j + τ ∈ J j → ∃ κ ρ : ℝ, ∀ σ, y i + σ ∈ J i → φ σ τ = κ + ρ * σ := by
      intro τ hτ
      obtain ⟨κ, ρ, h⟩ := h1' _ (update_mem_box hy hτ) i
      refine ⟨κ, ρ, fun σ hσ => ?_⟩
      have hzi : Function.update y j (y j + τ) i = y i := by simp [Function.update_of_ne hij]
      have := h σ (by rw [hzi]; exact hσ)
      rw [hzi, Function.update_comm hij.symm] at this
      exact this
    have affτ : ∀ σ, y i + σ ∈ J i → ∃ κ ρ : ℝ, ∀ τ, y j + τ ∈ J j → φ σ τ = κ + ρ * τ := by
      intro σ hσ
      obtain ⟨κ, ρ, h⟩ := h1' _ (update_mem_box hy hσ) j
      refine ⟨κ, ρ, fun τ hτ => ?_⟩
      have hzj : Function.update y i (y i + σ) j = y j := by simp [Function.update_of_ne hij.symm]
      have := h τ (by rw [hzj]; exact hτ)
      rw [hzj] at this
      exact this
    obtain ⟨εi, hεi, hmi⟩ := marg y hy i
    obtain ⟨εj, hεj, hmj⟩ := marg y hy j
    set σ1 := εi / 2 with hσ1
    have hσ1pos : 0 < σ1 := by positivity
    have hσ1m : y i + σ1 ∈ J i := hmi _ (by rw [abs_of_pos hσ1pos]; linarith)
    have h0i : y i + 0 ∈ J i := by simpa using hy i
    have h0j : y j + 0 ∈ J j := by simpa using hy j
    obtain ⟨α0, γ0, hA0⟩ := affτ 0 h0i
    obtain ⟨α1, γ1, hA1⟩ := affτ σ1 hσ1m
    -- bi-affine representation
    have bi : ∀ σ τ, y i + σ ∈ J i → y j + τ ∈ J j →
        φ σ τ = α0 + γ0 * τ + σ / σ1 * ((α1 - α0) + (γ1 - γ0) * τ) := by
      intro σ τ hσ hτ
      obtain ⟨κ, ρ, h⟩ := affσ τ hτ
      have e0 := h 0 h0i; have e1 := h σ1 hσ1m; have es := h σ hσ
      rw [hA0 τ hτ] at e0; rw [hA1 τ hτ] at e1
      rw [mul_zero, add_zero] at e0
      have hk : κ = α0 + γ0 * τ := e0.symm
      have hρ : ρ * σ1 = (α1 - α0) + (γ1 - γ0) * τ := by linarith
      rw [es, hk, ← hρ]; field_simp
    set β := (α1 - α0) / σ1 with hβ
    set δ := (γ1 - γ0) / σ1 with hδ
    have bi' : ∀ σ τ, y i + σ ∈ J i → y j + τ ∈ J j →
        φ σ τ = α0 + β * σ + γ0 * τ + δ * σ * τ := by
      intro σ τ hσ hτ; rw [bi σ τ hσ hτ]; simp only [β, δ]; field_simp; ring
    have hyi : Function.update y i (y i + 0) = y := by simp
    have hyj : Function.update y j (y j + 0) = y := by simp
    -- β > 0 and γ0 > 0
    have hβpos : 0 < β := by
      have := strict_line y hy i 0 σ1 h0i hσ1m hσ1pos
      have e1 := bi' σ1 0 hσ1m h0j; have e0 := bi' 0 0 h0i h0j
      simp only [φ] at e1 e0
      rw [upd2_zero_j hij] at e1
      rw [upd2_zero_i, hyj] at e0
      rw [hyi] at this
      nlinarith
    set t1 := εj / 2 with ht1
    have ht1m : y j + t1 ∈ J j := hmj _ (by rw [abs_of_pos (by positivity)]; linarith)
    have hγpos : 0 < γ0 := by
      have := strict_line y hy j 0 t1 h0j ht1m (by positivity)
      have e1 := bi' 0 t1 h0i ht1m; have e0 := bi' 0 0 h0i h0j
      simp only [φ] at e1 e0
      rw [upd2_zero_i] at e1
      rw [upd2_zero_i, hyj] at e0
      rw [hyj] at this
      nlinarith
    -- the anticomonotonic allocation
    set t := min (εj / 2) (β * εi / (4 * γ0)) with htdef
    have htpos : 0 < t := lt_min (by positivity) (by positivity)
    have htm : y j + t ∈ J j := hmj _ (by
      rw [abs_of_pos htpos]; have := min_le_left (εj / 2) (β * εi / (4 * γ0)); linarith)
    have hγt : γ0 * t ≤ β * (εi / 4) := by
      have := min_le_right (εj / 2) (β * εi / (4 * γ0))
      calc γ0 * t ≤ γ0 * (β * εi / (4 * γ0)) := mul_le_mul_of_nonneg_left this hγpos.le
        _ = β * (εi / 4) := by field_simp
    have eqn : ∀ s, 0 < s → s < εi → γ0 * t ≤ β * s →
        γ0 * t * (q' + q - 1) + δ * q * q' * s * t = 0 := by
      intro s hs hsε hγs
      have hsm : y i + s ∈ J i := hmi _ (by rw [abs_of_pos hs]; exact hsε)
      have hqm : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0a.le, hq0b.le⟩
      have hqsm : y i + q * s ∈ J i := (hJc i).out (hy i) hsm ⟨by nlinarith, by nlinarith [hqm.2]⟩
      have hq'tm : y j + q' * t ∈ J j :=
        (hJc j).out (hy j) htm ⟨by nlinarith [hq'm.1], by nlinarith [hq'm.2]⟩
      let Y : Fin n → Fin K → ℝ := fun l ω =>
        if l = i then (if ω ∈ E0 then y i + s else y i)
        else if l = j then (if ω ∈ E0ᶜ then y j + t else y j) else y l
      have hYi : Y i = fun ω => if ω ∈ E0 then y i + s else y i := by funext ω; simp [Y]
      have hYj : Y j = fun ω => if ω ∈ E0ᶜ then y j + t else y j := by
        funext ω; simp [Y, hij.symm]
      have hYl : ∀ l, l ≠ i → l ≠ j → Y l = fun _ => y l := by
        intro l h1 h2; funext ω; simp [Y, h1, h2]
      have hYa : Alloc J Y := by
        intro l ω
        by_cases h1 : l = i
        · subst h1; rw [hYi]; simp only; split_ifs; exact hsm; exact hy _
        · by_cases h2 : l = j
          · subst h2; rw [hYj]; simp only; split_ifs; exact htm; exact hy _
          · rw [hYl l h1 h2]; exact hy l
      have hYanti : AntiPair2 Y := by
        refine ⟨i, j, hij, fun l h1 h2 ω ω' => by rw [hYl l h1 h2], fun ω ω' => ?_⟩
        rw [hYi, hYj]
        by_cases h1 : ω ∈ E0 <;> by_cases h2 : ω' ∈ E0 <;> simp [h1, h2] <;> nlinarith
      have h := heq Y hYa hYanti
      -- ex ante
      have hVi : Vw P (w i) (Y i) = y i + q * s := by
        rw [hYi, Vw_two hP (hw i) E0 (by linarith), step1 i E0]; ring
      have hVj : Vw P (w j) (Y j) = y j + q' * t := by
        rw [hYj, Vw_two hP (hw j) E0ᶜ (by linarith), step1 j E0ᶜ]; ring
      have hVl : ∀ l, l ≠ i → l ≠ j → Vw P (w l) (Y l) = y l := by
        intro l h1 h2; rw [hYl l h1 h2, Vw_const hP]
      have hante : Wante P w F Y = φ (q * s) (q' * t) := by
        unfold Wante; simp only [φ]
        congr 1; funext l
        by_cases h1 : l = i
        · subst h1; rw [hVi]; simp [Function.update_of_ne hij]
        · by_cases h2 : l = j
          · subst h2; rw [hVj]; simp
          · rw [hVl l h1 h2]; simp [Function.update_of_ne h1, Function.update_of_ne h2]
      -- ex post
      have hpt : ∀ ω, (fun l => Y l ω) = if ω ∈ E0 then Function.update y i (y i + s)
          else Function.update y j (y j + t) := by
        intro ω; funext l
        by_cases hω : ω ∈ E0 <;> by_cases h1 : l = i <;> by_cases h2 : l = j <;>
          simp [Y, hω, h1, h2, hij, hij.symm, Function.update_apply] <;> simp_all
      have hFs : F (Function.update y i (y i + s)) = α0 + β * s := by
        have := bi' s 0 hsm h0j; simp only [φ] at this
        rw [upd2_zero_j hij] at this
        rw [this]; ring
      have hFt : F (Function.update y j (y j + t)) = α0 + γ0 * t := by
        have := bi' 0 t h0i htm; simp only [φ] at this
        rw [upd2_zero_i] at this
        rw [this]; ring
      have hpost : Wpost P w0 H Y = α0 + γ0 * t + q * (β * s - γ0 * t) := by
        unfold Wpost
        have e : (fun ω => H (fun l => Y l ω)) =
            fun ω => if ω ∈ E0 then α0 + β * s else α0 + γ0 * t := by
          funext ω; rw [hpt ω]
          split_ifs
          · rw [hHF _ (update_mem_box hy hsm), hFs]
          · rw [hHF _ (update_mem_box hy htm), hFt]
        rw [e, Vw_two hP hw0 E0 (by linarith), hqdef]; ring
      rw [hante, hpost, bi' _ _ hqsm hq'tm] at h
      linear_combination h
    have hεi4 : 0 < εi / 4 := by positivity
    have e1 := eqn (εi / 4) hεi4 (by linarith) hγt
    have e2 := eqn (εi / 2) (by positivity) (by linarith) (by nlinarith)
    have hd : δ * q * q' * t * (εi / 4) = 0 := by linear_combination e2 - e1
    have hdq : δ * q * q' = 0 := by
      have : (δ * q * q') * (t * (εi / 4)) = 0 := by linear_combination hd
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exfalso; have : 0 < t * (εi / 4) := by positivity
        linarith
    have hsum : q' + q - 1 = 0 := by
      have : γ0 * t * (q' + q - 1) = 0 := by
        have := e1; rw [show δ * q * q' * (εi / 4) * t = (δ * q * q') * ((εi / 4) * t) by ring,
          hdq, zero_mul, add_zero] at this; exact this
      rcases mul_eq_zero.mp this with h | h
      · exfalso; have : 0 < γ0 * t := by positivity
        linarith
      · exact h
    have hq'pos : 0 < q' := by linarith
    have hδ0 : δ = 0 := by
      rcases mul_eq_zero.mp hdq with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact h'
        · exfalso; linarith
      · exfalso; linarith
    refine ⟨α0, β + γ0, fun r hri hrj => ?_⟩
    have := bi' r r hri hrj
    simp only [φ] at this
    rw [this, hδ0]; ring
  obtain ⟨c0, c, hFc⟩ := lemmaB J hJo hJne F h1' h2'
  obtain ⟨y, hy⟩ : (Box J).Nonempty := by
    choose z hz using hJne; exact ⟨z, hz⟩
  have hcpos : ∀ i, 0 < c i := by
    intro i
    obtain ⟨ε, hε, hm⟩ := marg y hy i
    have hs : y i + 0 ∈ J i := by simpa using hy i
    have ht : y i + ε / 2 ∈ J i := hm _ (by rw [abs_of_pos (by positivity)]; linarith)
    have h := strict_line y hy i 0 (ε / 2) hs ht (by positivity)
    rw [hFc _ (update_mem_box hy hs), hFc _ (update_mem_box hy ht)] at h
    have hd : ∑ l, c l * Function.update y i (y i + ε / 2) l -
        ∑ l, c l * Function.update y i (y i + 0) l = c i * (ε / 2) := by
      rw [← sum_sub_distrib, sum_eq_single i]
      · simp; ring
      · intro l _ hl; simp [Function.update_of_ne hl]
      · simp
    have : 0 < c i * (ε / 2) := by linarith
    rcases lt_or_ge 0 (c i) with h' | h'
    · exact h'
    · nlinarith
  have hHc : ∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i := fun y hy => by rw [hHF y hy, hFc y hy]
  refine ⟨⟨step1, c0, c, hcpos, hFc, hHc⟩, ?_⟩
  -- (b) additivity
  intro A C hAC
  have i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨j0, hj0⟩ := other_index hn (⟨0, by omega⟩ : Fin n)
  set a0 : Fin n := ⟨0, by omega⟩
  obtain ⟨ε0, hε0, hm0⟩ := marg y hy a0
  obtain ⟨ε1, hε1, hm1⟩ := marg y hy j0
  set r := min (ε0 * c a0) (ε1 * c j0) / 2 with hr
  have hrpos : 0 < r := by have := hcpos a0; have := hcpos j0; positivity
  have hr0 : y a0 + r / c a0 ∈ J a0 := hm0 _ (by
    rw [abs_of_pos (div_pos hrpos (hcpos a0)), div_lt_iff₀ (hcpos a0)]
    have := min_le_left (ε0 * c a0) (ε1 * c j0); linarith)
  have hr1 : y j0 + r / c j0 ∈ J j0 := hm1 _ (by
    rw [abs_of_pos (div_pos hrpos (hcpos j0)), div_lt_iff₀ (hcpos j0)]
    have := min_le_right (ε0 * c a0) (ε1 * c j0); linarith)
  let Y : Fin n → Fin K → ℝ := fun l ω =>
    if l = a0 then (if ω ∈ A then y a0 + r / c a0 else y a0)
    else if l = j0 then (if ω ∈ C then y j0 + r / c j0 else y j0) else y l
  have hYa0 : Y a0 = fun ω => if ω ∈ A then y a0 + r / c a0 else y a0 := by funext ω; simp [Y]
  have hYj0 : Y j0 = fun ω => if ω ∈ C then y j0 + r / c j0 else y j0 := by
    funext ω; simp [Y, hj0]
  have hYl : ∀ l, l ≠ a0 → l ≠ j0 → Y l = fun _ => y l := by
    intro l h1 h2; funext ω; simp [Y, h1, h2]
  have hYa : Alloc J Y := by
    intro l ω
    by_cases h1 : l = a0
    · subst h1; rw [hYa0]; simp only; split_ifs; exact hr0; exact hy _
    · by_cases h2 : l = j0
      · subst h2; rw [hYj0]; simp only; split_ifs; exact hr1; exact hy _
      · rw [hYl l h1 h2]; exact hy l
  have hYanti : AntiPair2 Y := by
    refine ⟨a0, j0, hj0.symm, fun l h1 h2 ω ω' => by rw [hYl l h1 h2], fun ω ω' => ?_⟩
    rw [hYa0, hYj0]
    have hdisj : ∀ x, x ∈ A → x ∉ C := fun x hx hxc => Finset.disjoint_left.mp hAC hx hxc
    have hr0' : 0 < r / c a0 := div_pos hrpos (hcpos a0)
    have hr1' : 0 < r / c j0 := div_pos hrpos (hcpos j0)
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω' ∈ A <;> by_cases h3 : ω ∈ C <;>
      by_cases h4 : ω' ∈ C <;> simp [h1, h2, h3, h4] <;>
      first | nlinarith | exact absurd h3 (hdisj _ h1) | exact absurd h4 (hdisj _ h2)
  have h := heq Y hYa hYanti
  have hV0 : Vw P (w a0) (Y a0) = y a0 + w0 (Pr P A) * (r / c a0) := by
    rw [hYa0, Vw_two hP (hw a0) A (by have := div_pos hrpos (hcpos a0); linarith), step1]; ring
  have hV1 : Vw P (w j0) (Y j0) = y j0 + w0 (Pr P C) * (r / c j0) := by
    rw [hYj0, Vw_two hP (hw j0) C (by have := div_pos hrpos (hcpos j0); linarith), step1]; ring
  have hVl : ∀ l, l ≠ a0 → l ≠ j0 → Vw P (w l) (Y l) = y l := by
    intro l h1 h2; rw [hYl l h1 h2, Vw_const hP]
  let V : Fin n → ℝ := fun l => Vw P (w l) (Y l)
  have hVB : V ∈ Box J := fun l => Vw_mem hP (hw l) (hJc l) (fun ω => hYa l ω)
  have hsplit : ∀ g : Fin n → ℝ, ∑ l, c l * g l =
      c a0 * g a0 + c j0 * g j0 + ∑ l ∈ (univ.erase a0).erase j0, c l * g l := by
    intro g
    rw [← add_sum_erase _ _ (mem_univ a0), ← add_sum_erase _ _ (mem_erase.mpr ⟨hj0, mem_univ j0⟩)]
    ring
  have hrest : ∀ g g' : Fin n → ℝ, (∀ l, l ≠ a0 → l ≠ j0 → g l = g' l) →
      ∑ l ∈ (univ.erase a0).erase j0, c l * g l = ∑ l ∈ (univ.erase a0).erase j0, c l * g' l := by
    intro g g' hg; apply sum_congr rfl; intro l hl
    simp only [mem_erase] at hl; rw [hg l hl.2.1 hl.1]
  have hante : Wante P w F Y = c0 + ∑ l, c l * y l + r * w0 (Pr P A) + r * w0 (Pr P C) := by
    unfold Wante; rw [hFc _ hVB, hsplit, hsplit y, hrest V y (fun l h1 h2 => hVl l h1 h2)]
    simp only [V]; rw [hV0, hV1]
    have := (hcpos a0).ne'; have := (hcpos j0).ne'
    field_simp; ring
  have hpost : Wpost P w0 H Y = c0 + ∑ l, c l * y l + r * w0 (Pr P (A ∪ C)) := by
    unfold Wpost
    have e : (fun ω => H (fun l => Y l ω)) =
        fun ω => if ω ∈ A ∪ C then c0 + ∑ l, c l * y l + r else c0 + ∑ l, c l * y l := by
      funext ω
      rw [hHc _ (fun l => hYa l ω), hsplit, hsplit y,
        hrest (fun l => Y l ω) y (fun l h1 h2 => by rw [hYl l h1 h2])]
      simp only [hYa0, hYj0]
      have hdisj : ω ∈ A → ω ∉ C := fun hx hxc => Finset.disjoint_left.mp hAC hx hxc
      have := (hcpos a0).ne'; have := (hcpos j0).ne'
      by_cases h1 : ω ∈ A
      · simp [h1, hdisj h1]; field_simp; ring
      · by_cases h2 : ω ∈ C
        · simp [h1, h2]; field_simp; ring
        · simp [h1, h2]
    rw [e, Vw_two hP hw0 (A ∪ C) (by linarith)]; ring
  rw [hante, hpost] at h
  have : r * (w0 (Pr P (A ∪ C)) - (w0 (Pr P A) + w0 (Pr P C))) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · linarith

lemma chq_eq_marginal (hm : 0 < m) (v : Finset (Fin m) → ℝ) (h0 : v ∅ = 0) (h1 : v univ = 1)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) :
    chq v σ x = ∑ j : Fin m, x (σ j) * (v (A σ (j.val + 1)) - v (A σ j.val)) := by
  have abel : ∀ N : ℕ, 1 ≤ N → ∀ (y V : ℕ → ℝ),
      ∑ j ∈ range N, y j * (V (j + 1) - V j) =
        y (N - 1) * V N - y 0 * V 0 + ∑ k ∈ range (N - 1), (y k - y (k + 1)) * V (k + 1) := by
    intro N hN y V
    induction N, hN using Nat.le_induction with
    | base => simp; ring
    | succ N hN ih =>
      rw [sum_range_succ, ih]
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel, sum_range_succ]
      ring
  have hA0 : A σ 0 = ∅ := by ext s; simp [A]
  have hAm : A σ m = univ := by ext s; simp [A]
  have := abel m hm (ys σ x) (fun k => v (A σ k))
  simp only [hA0, hAm, h0, h1, mul_zero, sub_zero, mul_one] at this
  rw [chq, ← this, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl; intro j _; rw [ys_fin]

lemma A_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    A σ (j.val + 1) = A σ j.val ∪ {σ j} ∧ Disjoint (A σ j.val) {σ j} := by
  constructor
  · ext s; simp only [A, mem_union, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
      · exact Or.inl h'
      · right; rw [← Equiv.apply_symm_apply σ s]; congr 1; exact Fin.ext h'
    · rintro (h | rfl)
      · omega
      · simp
  · rw [Finset.disjoint_singleton_right]; simp [A]

/-- with an additive capacity the Choquet integral is the expectation `∑ q_ω Y(ω)` -/
lemma Vw_additive {P : Fin K → ℝ} (hP : IsProb P) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0)
    (hadd : Additive P w0) (Y : Fin K → ℝ) :
    Vw P w0 Y = ∑ ω, w0 (Pr P {ω}) * Y ω := by
  have hK := K_pos hP
  unfold Vw choquet
  rw [chq_eq_marginal hK _ (by simp [Pr, hw0.2.1]) (by simp [Pr, hP.2, hw0.2.2])]
  have : ∀ j : Fin K, w0 (Pr P (A (dec Y) (j.val + 1))) - w0 (Pr P (A (dec Y) j.val)) =
      w0 (Pr P {dec Y j}) := by
    intro j
    obtain ⟨e, hd⟩ := A_succ (dec Y) j
    rw [e, hadd _ _ hd]; ring
  simp only [this]
  rw [← Equiv.sum_comp (dec Y) (fun ω => w0 (Pr P {ω}) * Y ω)]
  apply sum_congr rfl; intro j _; ring

lemma sum_singletons {P : Fin K → ℝ} (hP : IsProb P) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0)
    (hadd : Additive P w0) : ∑ ω, w0 (Pr P {ω}) = 1 := by
  classical
  have : ∀ S : Finset (Fin K), ∑ ω ∈ S, w0 (Pr P {ω}) = w0 (Pr P S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [Pr, hw0.2.1]
    | insert a S ha ih =>
      rw [sum_insert ha, ih, Finset.insert_eq, hadd _ _ (Finset.disjoint_singleton_left.mpr ha)]
  rw [this univ]; simp [Pr, hP.2, hw0.2.2]

/-- **Theorem 3.30, sufficiency (and equality on all allocations).** -/
theorem anti_suff_all {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    (hJc : ∀ i, (J i).OrdConnected) {F H : (Fin n → ℝ) → ℝ}
    (hwi : ∀ i E, w i (Pr P E) = w0 (Pr P E)) (c0 : ℝ) (c : Fin n → ℝ)
    (hFc : ∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i) (hHc : ∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i)
    (hadd : Additive P w0) :
    ∀ Y, Alloc J Y → Wante P w F Y = Wpost P w0 H Y := by
  intro Y hY
  have hVi : ∀ i, Vw P (w i) (Y i) = ∑ ω, w0 (Pr P {ω}) * Y i ω := by
    intro i
    have hcap : (fun E => w i (Pr P E)) = (fun E => w0 (Pr P E)) := funext (hwi i)
    have : Vw P (w i) (Y i) = Vw P w0 (Y i) := by unfold Vw; rw [hcap]
    rw [this, Vw_additive hP hw0 hadd]
  have hmemB : (fun i => Vw P (w i) (Y i)) ∈ Box J :=
    fun i => Vw_mem hP (hw i) (hJc i) (fun ω => hY i ω)
  have hH' : (fun ω => H (fun l => Y l ω)) = fun ω => c0 + ∑ i, c i * Y i ω :=
    funext fun ω => hHc _ (fun i => hY i ω)
  unfold Wante Wpost
  rw [hFc _ hmemB, hH', Vw_additive hP hw0 hadd]
  simp only [hVi, mul_add, sum_add_distrib, mul_sum]
  rw [← sum_mul univ (fun ω => w0 (Pr P {ω})) c0, sum_singletons hP hw0 hadd, one_mul]
  congr 1
  rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro ω _; ring

/-- **Theorem 3.30 (CREDIT Part C, anticomonotonic pairs).** -/
theorem anticomonotonic_iff (hn : 2 ≤ n) {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, (J i).OrdConnected) (hJne : ∀ i, (J i).Nonempty)
    {F H : (Fin n → ℝ) → ℝ} (hF : StrictMonoEach F J) (hND : ND P w0) :
    ((∀ Y, Alloc J Y → AntiPair2 Y → Wante P w F Y = Wpost P w0 H Y) ↔
      (((∀ i E, w i (Pr P E) = w0 (Pr P E)) ∧
        ∃ c0 : ℝ, ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ (∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i) ∧
          (∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i)) ∧ Additive P w0)) ∧
    ((∀ Y, Alloc J Y → AntiPair2 Y → Wante P w F Y = Wpost P w0 H Y) →
      (∀ Y, Alloc J Y → Wante P w F Y = Wpost P w0 H Y) ∧
      (∀ i (X : Fin K → ℝ), Vw P (w i) X = ∑ ω, w0 (Pr P {ω}) * X ω) ∧
      (∀ ω, 0 ≤ w0 (Pr P {ω})) ∧ ∑ ω, w0 (Pr P {ω}) = 1) := by
  have forward := anti_nec (H := H) hn hP hw hw0 hJo hJc hJne hF hND
  have back : (((∀ i E, w i (Pr P E) = w0 (Pr P E)) ∧
        ∃ c0 : ℝ, ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ (∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i) ∧
          (∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i)) ∧ Additive P w0) →
      ∀ Y, Alloc J Y → Wante P w F Y = Wpost P w0 H Y := by
    rintro ⟨⟨hwi, c0, c, -, hFc, hHc⟩, hadd⟩
    exact anti_suff_all hP hw hw0 hJc hwi c0 c hFc hHc hadd
  refine ⟨⟨forward, fun h Y hY _ => back h Y hY⟩, fun h => ⟨back (forward h), fun i X => ?_,
    fun ω => (cap_mem hP hw0 _).1, sum_singletons hP hw0 (forward h).2⟩⟩
  have hcap : (fun E => w i (Pr P E)) = (fun E => w0 (Pr P E)) := funext ((forward h).1.1 i)
  have : Vw P (w i) X = Vw P w0 X := by unfold Vw; rw [hcap]
  rw [this, Vw_additive hP hw0 (forward h).2]


/-! ## Proposition 3.32: degenerate cases -/

lemma A_mono {m : ℕ} (σ : Equiv.Perm (Fin m)) {a b : ℕ} (hab : a ≤ b) : A σ a ⊆ A σ b := by
  intro s; simp only [A, mem_filter, mem_univ, true_and]; omega

/-- a `{0,1}`-valued monotone normalised set function: the Choquet formula along `σ` picks one
coordinate `x (σ k)`, with `k` independent of `x` -/
lemma chq_01 {m : ℕ} (hm : 0 < m) (v : Finset (Fin m) → ℝ) (h0 : v ∅ = 0) (h1 : v univ = 1)
    (h01 : ∀ E, v E = 0 ∨ v E = 1) (hmono : ∀ S T, S ⊆ T → v S ≤ v T)
    (σ : Equiv.Perm (Fin m)) : ∃ k : Fin m, ∀ x, chq v σ x = x (σ k) := by
  classical
  have hA0 : A σ 0 = ∅ := by ext s; simp [A]
  have hAm : A σ m = univ := by ext s; simp [A]
  have hex : ∃ k, v (A σ (k + 1)) = 1 := ⟨m - 1, by rw [Nat.sub_add_cancel hm, hAm, h1]⟩
  set k0 := Nat.find hex with hk0
  have hk0m : k0 < m := by
    have := Nat.find_min' hex (show v (A σ (m - 1 + 1)) = 1 by rw [Nat.sub_add_cancel hm, hAm, h1])
    omega
  have hvA : ∀ j, v (A σ j) = if k0 < j then 1 else 0 := by
    intro j
    split_ifs with hj
    · have h := hmono _ _ (A_mono σ (show k0 + 1 ≤ j by omega))
      rw [Nat.find_spec hex] at h
      rcases h01 (A σ j) with h' | h'
      · rw [h'] at h; norm_num at h
      · exact h'
    · rcases Nat.eq_zero_or_pos j with h' | h'
      · rw [h', hA0, h0]
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have := Nat.find_min hex (show j' < k0 by omega)
        rcases h01 (A σ (j' + 1)) with h'' | h''
        · exact h''
        · exact absurd h'' this
  refine ⟨⟨k0, hk0m⟩, fun x => ?_⟩
  rw [chq_eq_marginal hm v h0 h1, sum_eq_single ⟨k0, hk0m⟩]
  · rw [hvA, hvA]; simp
  · intro j _ hj
    rw [hvA, hvA]
    have : j.val ≠ k0 := fun h => hj (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring
  · simp

/-- **Proposition 3.32(i) (CREDIT Part C, degenerate cases).** If `w_0(range P) ⊆ {0,1}`, ex ante
= ex post on all comonotonic allocations iff `w_i = w_0` on `range(P)` for all `i` and `H = F` on
`B`, for any `F` strictly increasing in each argument. -/
theorem degenerate_iff {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, (J i).OrdConnected) (hJne : ∀ i, (J i).Nonempty)
    {F H : (Fin n → ℝ) → ℝ} (hF : StrictMonoEach F J)
    (h01 : ∀ E, w0 (Pr P E) = 0 ∨ w0 (Pr P E) = 1) :
    (∀ Y, Alloc J Y → Comonotonic Y → Wante P w F Y = Wpost P w0 H Y) ↔
    ((∀ i E, w i (Pr P E) = w0 (Pr P E)) ∧ ∀ y ∈ Box J, H y = F y) := by
  constructor
  · intro h
    obtain ⟨hHF, hwi, -⟩ := nec_core hP hw hw0 hJo hJc hJne hF
      (fun Y hY => h Y (twoVal2_alloc (twoVal1_twoVal2 hY)) (twoVal2_comon (twoVal1_twoVal2 hY)))
    exact ⟨hwi, hHF⟩
  · rintro ⟨hwi, hHF⟩ Y hY hcom
    obtain ⟨σ, hσ⟩ := common_cone Y hcom
    have hmono : ∀ S T : Finset (Fin K), S ⊆ T → w0 (Pr P S) ≤ w0 (Pr P T) := by
      intro S T hST
      exact hw0.1 (Pr_mem hP S) (Pr_mem hP T)
        (sum_le_sum_of_subset_of_nonneg hST (fun ω _ _ => hP.1 ω))
    obtain ⟨k, hk⟩ := chq_01 (K_pos hP) (fun E => w0 (Pr P E)) (by simp [Pr, hw0.2.1])
      (by simp [Pr, hP.2, hw0.2.2]) h01 hmono σ
    have hVi : ∀ i, Vw P (w i) (Y i) = Y i (σ k) := by
      intro i
      have hcap : (fun E => w i (Pr P E)) = (fun E => w0 (Pr P E)) := funext (hwi i)
      unfold Vw; rw [hcap, choquet_eq (hσ i), hk]
    have hpost : (fun ω => H (fun i => Y i ω)) = fun ω => F (fun i => Y i ω) :=
      funext fun ω => hHF _ (fun i => hY i ω)
    have hcone : (fun ω => F (fun i => Y i ω)) ∈ Cone σ := by
      intro a b hab
      exact mono_box hF (fun i => hY i _) (fun i => hY i _) (fun i => hσ i hab)
    unfold Wante Wpost
    rw [hpost]
    simp only [hVi]
    unfold Vw; rw [choquet_eq hcone, hk]

/-- **Proposition 3.32(ii) (CREDIT Part C).** With `F` only nondecreasing the conclusions fail even
under (ND): two states with `P = (1/2,1/2)`, two individuals, `w_0 = w_1 = id`, `w_2(t) = t^2`,
`J_i = ℝ`, `F(v) = v_1`, `H(y) = y_1`. Ex ante = ex post on *all* allocations, but `w_2 ≠ w_0` on
`range(P)` and `F` is not affine with all weights positive. -/
theorem nondecreasing_counterexample :
    ∃ (P : Fin 2 → ℝ) (w : Fin 2 → ℝ → ℝ) (w0 : ℝ → ℝ) (J : Fin 2 → Set ℝ)
      (F H : (Fin 2 → ℝ) → ℝ),
      IsProb P ∧ (∀ i, IsWeighting (w i)) ∧ IsWeighting w0 ∧ ND P w0 ∧
      (∀ i, IsOpen (J i) ∧ (J i).OrdConnected ∧ (J i).Nonempty) ∧
      (∀ y y' : Fin 2 → ℝ, (∀ i, y i ≤ y' i) → F y ≤ F y') ∧
      (∀ Y, Alloc J Y → Wante P w F Y = Wpost P w0 H Y) ∧
      ¬ (∀ i E, w i (Pr P E) = w0 (Pr P E)) ∧
      ¬ (∃ c0 : ℝ, ∃ c : Fin 2 → ℝ, (∀ i, 0 < c i) ∧ ∀ y, F y = c0 + ∑ i, c i * y i) := by
  refine ⟨fun _ => 1 / 2, fun i => if i = 0 then (fun t => t) else (fun t => t ^ 2), fun t => t,
    fun _ => Set.univ, fun v => v 0, fun y => y 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => by norm_num, by simp⟩
  · intro i
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact ⟨fun a _ b _ h => h, rfl, rfl⟩
    · simp only [hi, ite_false]
      exact ⟨fun a ha b _ h => pow_le_pow_left₀ ha.1 h 2, by norm_num, by norm_num⟩
  · exact ⟨fun a _ b _ h => h, rfl, rfl⟩
  · exact ⟨{0}, by simp [Pr], by simp [Pr]; norm_num⟩
  · intro i; exact ⟨isOpen_univ, Set.ordConnected_univ, Set.univ_nonempty⟩
  · intro y y' h; exact h 0
  · intro Y _; rfl
  · intro h
    have := h 1 {0}
    simp [Pr] at this
    norm_num at this
  · rintro ⟨c0, c, hc, hF⟩
    have e0 := hF 0
    have e1 := hF (Pi.single 1 1)
    simp [Fin.sum_univ_two] at e0 e1
    have := hc 1
    linarith

end LPC.ExAnte


namespace AggExAnte
open LPC.ExAnte Finset

variable {K n : ℕ}

/-- the two-point probability `(P E, P Eᶜ)` induced by the partition `{E, Eᶜ}` -/
def P2 (P : Fin K → ℝ) (E : Finset (Fin K)) : Fin 2 → ℝ := ![Pr P E, Pr P Eᶜ]

/-- lift an allocation on the two cells to an `{E, Eᶜ}`-measurable allocation on `Ω` -/
def lift (E : Finset (Fin K)) (Z : Fin 2 → ℝ) : Fin K → ℝ := fun ω => if ω ∈ E then Z 0 else Z 1

lemma P2_prob {P : Fin K → ℝ} (hP : IsProb P) (E : Finset (Fin K)) : IsProb (P2 P E) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    exacts [(Pr_mem hP E).1, (Pr_mem hP Eᶜ).1]
  · rw [Fin.sum_univ_two]
    show Pr P E + Pr P Eᶜ = 1
    rw [← hP.2]; exact sum_add_sum_compl E P

lemma Vw_lift {P : Fin K → ℝ} (hP : IsProb P) {w : ℝ → ℝ} (hw : IsWeighting w)
    (E : Finset (Fin K)) (Z : Fin 2 → ℝ) : Vw P w (lift E Z) = Vw (P2 P E) w Z := by
  have h2 := P2_prob hP E
  have q0 : Pr (P2 P E) {0} = Pr P E := by simp [Pr, P2]
  have q1 : Pr (P2 P E) {1} = Pr P Eᶜ := by simp [Pr, P2]
  rcases le_total (Z 1) (Z 0) with h | h
  · have e1 : lift E Z = fun ω => if ω ∈ E then Z 0 else Z 1 := rfl
    have e2 : Z = fun i => if i ∈ ({0} : Finset (Fin 2)) then Z 0 else Z 1 := by
      funext i; fin_cases i <;> simp
    conv_rhs => rw [e2]
    rw [e1, Vw_two hP hw E h, Vw_two h2 hw {0} h, q0]
  · have e1 : lift E Z = fun ω => if ω ∈ Eᶜ then Z 1 else Z 0 := by
      funext ω; by_cases hω : ω ∈ E <;> simp [lift, hω]
    have e2 : Z = fun i => if i ∈ ({1} : Finset (Fin 2)) then Z 1 else Z 0 := by
      funext i; fin_cases i <;> simp
    conv_rhs => rw [e2]
    rw [e1, Vw_two hP hw Eᶜ h, Vw_two h2 hw {1} h, q1]

/-- `{E, Eᶜ}`-measurable allocations -/
def Meas2 (E : Finset (Fin K)) (Y : Fin n → Fin K → ℝ) : Prop :=
  ∀ i ω ω', (ω ∈ E ↔ ω' ∈ E) → Y i ω = Y i ω'

lemma Wante_lift {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ} (hw : ∀ i, IsWeighting (w i))
    (E : Finset (Fin K)) (F : (Fin n → ℝ) → ℝ) (Z : Fin n → Fin 2 → ℝ) :
    Wante P w F (fun i => lift E (Z i)) = Wante (P2 P E) w F Z := by
  unfold Wante; congr 1; funext i; exact Vw_lift hP (hw i) E (Z i)

lemma Wpost_lift {P : Fin K → ℝ} (hP : IsProb P) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0)
    (E : Finset (Fin K)) (H : (Fin n → ℝ) → ℝ) (Z : Fin n → Fin 2 → ℝ) :
    Wpost P w0 H (fun i => lift E (Z i)) = Wpost (P2 P E) w0 H Z := by
  unfold Wpost
  rw [← Vw_lift hP hw0 E]
  congr 1; funext ω
  by_cases h : ω ∈ E <;> simp [lift, h]

/-- agg:prop:selfconj, necessity -/
theorem selfconj_nec (hn : 2 ≤ n) {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, (J i).OrdConnected) (hJne : ∀ i, (J i).Nonempty)
    {F H : (Fin n → ℝ) → ℝ} (hF : StrictMonoEach F J) (E : Finset (Fin K))
    (hE : 0 < w0 (Pr P E) ∧ w0 (Pr P E) < 1)
    (heq : ∀ Y, Alloc J Y → Meas2 E Y → Wante P w F Y = Wpost P w0 H Y) :
    w0 (Pr P E) + w0 (Pr P Eᶜ) = 1 := by
  have h2 := P2_prob hP E
  have q0 : Pr (P2 P E) {0} = Pr P E := by simp [Pr, P2]
  have q1 : Pr (P2 P E) {1} = Pr P Eᶜ := by simp [Pr, P2]
  have hND : ND (P2 P E) w0 := ⟨{0}, by rw [q0]; exact hE⟩
  have H2 : ∀ Z : Fin n → Fin 2 → ℝ, Alloc J Z → AntiPair2 Z →
      Wante (P2 P E) w F Z = Wpost (P2 P E) w0 H Z := by
    intro Z hZ _
    rw [← Wante_lift hP hw E, ← Wpost_lift hP hw0 E]
    refine heq _ (fun i ω => ?_) (fun i ω ω' h => ?_)
    · unfold lift; split_ifs
      exacts [hZ i 0, hZ i 1]
    · simp only [lift, h]
  have := (anti_nec hn h2 hw hw0 hJo hJc hJne hF hND H2).2 {0} {1} (by decide)
  have u : ({0} ∪ {1} : Finset (Fin 2)) = univ := by decide
  have one : Pr (P2 P E) univ = 1 := by rw [← h2.2]; rfl
  rw [u, one, hw0.2.2, q0, q1] at this
  exact this.symm

/-- agg:prop:selfconj, the converse: given the conclusions of Theorem 5a and the equation at `E`,
ex ante = ex post on all `{E, Eᶜ}`-measurable allocations -/
theorem selfconj_suff {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    {F H : (Fin n → ℝ) → ℝ} (hJc : ∀ i, (J i).OrdConnected) (E : Finset (Fin K))
    (hwi : ∀ i A, w i (Pr P A) = w0 (Pr P A))
    (haff : ∃ c0 : ℝ, ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ (∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i) ∧
        (∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i))
    (hsum : w0 (Pr P E) + w0 (Pr P Eᶜ) = 1)
    (Y : Fin n → Fin K → ℝ) (hY : Alloc J Y) (hm : Meas2 E Y) :
    Wante P w F Y = Wpost P w0 H Y := by
  have h2 := P2_prob hP E
  have q0 : Pr (P2 P E) {0} = Pr P E := by simp [Pr, P2]
  have q1 : Pr (P2 P E) {1} = Pr P Eᶜ := by simp [Pr, P2]
  have one : Pr (P2 P E) univ = 1 := by rw [← h2.2]; rfl
  have nil : Pr (P2 P E) ∅ = 0 := by simp [Pr]
  have cells : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = univ := by decide
  have hwi2 : ∀ i A, w i (Pr (P2 P E) A) = w0 (Pr (P2 P E) A) := by
    intro i A
    rcases cells A with rfl | rfl | rfl | rfl
    · rw [nil, (hw i).2.1, hw0.2.1]
    · rw [q0]; exact hwi i E
    · rw [q1]; exact hwi i Eᶜ
    · rw [one, (hw i).2.2, hw0.2.2]
  have hadd : Additive (P2 P E) w0 := by
    intro A C hAC
    have key : ∀ A C : Finset (Fin 2), Disjoint A C → A = ∅ ∨ C = ∅ ∨ (A = {0} ∧ C = {1}) ∨
        (A = {1} ∧ C = {0}) := by decide
    have z : w0 (Pr (P2 P E) ∅) = 0 := by rw [nil, hw0.2.1]
    have u : ({0} ∪ {1} : Finset (Fin 2)) = univ := by decide
    have u' : ({1} ∪ {0} : Finset (Fin 2)) = univ := by decide
    rcases key A C hAC with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, empty_union, z, zero_add]
    · rw [h, union_empty, z, add_zero]
    · rw [h, h', u, one, hw0.2.2, q0, q1, hsum]
    · rw [h, h', u', one, hw0.2.2, q0, q1, add_comm, hsum]
  -- `Y` is a lift
  have pick : ∀ S : Finset (Fin K), ∀ i, (∀ ω ∈ S, ∀ ω' ∈ S, Y i ω = Y i ω') → ∀ d ∈ J i,
      ∃ z ∈ J i, ∀ ω ∈ S, Y i ω = z := by
    intro S i hS d hd
    rcases S.eq_empty_or_nonempty with h | ⟨ω0, h0⟩
    · exact ⟨d, hd, fun ω hω => by simp [h] at hω⟩
    · exact ⟨Y i ω0, hY i ω0, fun ω hω => hS ω hω ω0 h0⟩
  have Kpos := K_pos hP
  have hz : ∀ i, ∃ Z : Fin 2 → ℝ, (∀ c, Z c ∈ J i) ∧ Y i = lift E Z := by
    intro i
    obtain ⟨a, ha, h1⟩ := pick E i (fun ω h ω' h' => hm i ω ω' (iff_of_true h h')) _ (hY i ⟨0, Kpos⟩)
    obtain ⟨b, hb, h2'⟩ := pick Eᶜ i (fun ω h ω' h' => hm i ω ω'
      (iff_of_false (mem_compl.mp h) (mem_compl.mp h'))) _ (hY i ⟨0, Kpos⟩)
    refine ⟨![a, b], fun c => by fin_cases c; exacts [ha, hb], funext fun ω => ?_⟩
    by_cases hω : ω ∈ E
    · simp [lift, hω, h1 ω hω]
    · simp [lift, hω, h2' ω (mem_compl.mpr hω)]
  choose Z hZ hYZ using hz
  have : Y = fun i => lift E (Z i) := funext hYZ
  rw [this, Wante_lift hP hw E, Wpost_lift hP hw0 E]
  obtain ⟨c0, c, -, hFc, hHc⟩ := haff
  exact anti_suff_all h2 hw hw0 hJc hwi2 c0 c hFc hHc hadd Z (fun i k => hZ i k)

/-! ### exact instances: the equation at every event does not give additivity -/

/-- a step at `a` of height `h` -/
noncomputable def stp (a h t : ℝ) : ℝ := if a ≤ t then h else 0

lemma stp_mono (a h : ℝ) (hh : 0 ≤ h) : Monotone (stp a h) := by
  intro x y hxy
  unfold stp
  by_cases hx : a ≤ x
  · rw [if_pos hx, if_pos (le_trans hx hxy)]
  · rw [if_neg hx]; split_ifs
    exacts [hh, le_rfl]

/-- values 0, 1/4 at 1/3, 3/4 at 2/3, 1 at 1 -/
noncomputable def wU (t : ℝ) : ℝ := stp (1/3) (1/4) t + stp (2/3) (1/2) t + stp 1 (1/4) t

/-- values 0, 1/10, 1/5, 2/5, 3/5, 4/5, 9/10, 1 at `k/7`, `k = 0..7` -/
noncomputable def w7 (t : ℝ) : ℝ :=
  stp (1/7) (1/10) t + stp (2/7) (1/10) t + stp (3/7) (1/5) t + stp (4/7) (1/5) t
    + stp (5/7) (1/5) t + stp (6/7) (1/10) t + stp 1 (1/10) t

lemma wU_weighting : IsWeighting wU := by
  refine ⟨?_, by norm_num [wU, stp], by norm_num [wU, stp]⟩
  exact (((stp_mono _ _ (by norm_num)).add (stp_mono _ _ (by norm_num))).add
    (stp_mono _ _ (by norm_num))).monotoneOn _

lemma w7_weighting : IsWeighting w7 := by
  refine ⟨?_, by norm_num [w7, stp], by norm_num [w7, stp]⟩
  exact (((((((stp_mono _ _ (by norm_num)).add (stp_mono _ _ (by norm_num))).add
    (stp_mono _ _ (by norm_num))).add (stp_mono _ _ (by norm_num))).add
    (stp_mono _ _ (by norm_num))).add (stp_mono _ _ (by norm_num))).add
    (stp_mono _ _ (by norm_num))).monotoneOn _

noncomputable def PU : Fin 3 → ℝ := fun _ => 1/3
noncomputable def P7 : Fin 3 → ℝ := ![1/7, 2/7, 4/7]

def Fsum (y : Fin 2 → ℝ) : ℝ := y 0 + y 1

def Yind : Fin 2 → Fin 3 → ℝ := fun i ω => if ω = (![0, 1] : Fin 2 → Fin 3) i then 1 else 0

lemma events3 (E : Finset (Fin 3)) : E = ∅ ∨ E = {0} ∨ E = {1} ∨ E = {2} ∨ E = {0, 1} ∨ E = {0, 2}
    ∨ E = {1, 2} ∨ E = univ := by
  revert E; decide

/-- common conclusion for an instance `(P, w)` with `w(P E) + w(P Eᶜ) = 1` at every event -/
lemma instance_core (P : Fin 3 → ℝ) (hP : IsProb P) (w : ℝ → ℝ) (hw : IsWeighting w)
    (heq : ∀ E, w (Pr P E) + w (Pr P Eᶜ) = 1)
    (hne : w (Pr P {0}) + w (Pr P {1}) ≠ w (Pr P {0, 1})) :
    (∀ (E : Finset (Fin 3)) (Y : Fin 2 → Fin 3 → ℝ), Meas2 E Y →
      Wante P (fun _ => w) Fsum Y = Wpost P w Fsum Y) ∧
    ¬ Additive P w ∧
    Wante P (fun _ => w) Fsum Yind ≠ Wpost P w Fsum Yind := by
  refine ⟨fun E Y hm => ?_, fun h => ?_, ?_⟩
  · refine selfconj_suff hP (fun _ => hw) hw (J := fun _ => Set.univ) (fun _ => Set.ordConnected_univ)
      E (fun _ _ => rfl) ⟨0, fun _ => 1, fun _ => one_pos, ?_, ?_⟩ (heq E) Y
      (fun _ _ => Set.mem_univ _) hm
    · intro y _; simp [Fsum, Fin.sum_univ_two]
    · intro y _; simp [Fsum, Fin.sum_univ_two]
  · have := h {0} {1} (by decide)
    have u : ({0} ∪ {1} : Finset (Fin 3)) = {0, 1} := by decide
    rw [u] at this
    exact hne this.symm
  · have y0 : Yind 0 = fun ω => if ω ∈ ({0} : Finset (Fin 3)) then 1 else 0 := by
      funext ω; fin_cases ω <;> simp [Yind]
    have y1 : Yind 1 = fun ω => if ω ∈ ({1} : Finset (Fin 3)) then 1 else 0 := by
      funext ω; fin_cases ω <;> simp [Yind]
    have ys : (fun ω => Fsum (fun i => Yind i ω))
        = fun ω => if ω ∈ ({0, 1} : Finset (Fin 3)) then 1 else 0 := by
      funext ω; fin_cases ω <;> simp [Fsum, Yind]
    unfold Wante Wpost
    rw [ys, Vw_two hP hw _ zero_le_one]
    show Vw P w (Yind 0) + Vw P w (Yind 1) ≠ _
    rw [y0, y1, Vw_two hP hw _ zero_le_one, Vw_two hP hw _ zero_le_one]
    simpa using hne

theorem instance_uniform :
    IsProb PU ∧ IsWeighting wU ∧ (∀ E, wU (Pr PU E) + wU (Pr PU Eᶜ) = 1) ∧
    (∀ (E : Finset (Fin 3)) (Y : Fin 2 → Fin 3 → ℝ), Meas2 E Y →
      Wante PU (fun _ => wU) Fsum Y = Wpost PU wU Fsum Y) ∧
    ¬ Additive PU wU ∧
    Wante PU (fun _ => wU) Fsum Yind ≠ Wpost PU wU Fsum Yind := by
  have hP : IsProb PU := ⟨fun _ => by norm_num [PU], by norm_num [PU, Fin.sum_univ_three]⟩
  have card : ∀ E : Finset (Fin 3), Pr PU E = E.card * (1/3 : ℝ) := by
    intro E; simp [Pr, PU]
  have heq : ∀ E, wU (Pr PU E) + wU (Pr PU Eᶜ) = 1 := by
    intro E
    rw [card, card, card_compl, Fintype.card_fin]
    have : E.card ≤ 3 := by simpa using card_le_univ E
    have : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 ∨ E.card = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> norm_num [wU, stp]
  have c1 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hne : wU (Pr PU {0}) + wU (Pr PU {1}) ≠ wU (Pr PU {0, 1}) := by
    rw [card, card, card, c1, card_singleton, card_singleton]; norm_num [wU, stp]
  exact ⟨hP, wU_weighting, heq, instance_core PU hP wU wU_weighting heq hne⟩

theorem instance_seven :
    IsProb P7 ∧ IsWeighting w7 ∧ (∀ E, w7 (Pr P7 E) + w7 (Pr P7 Eᶜ) = 1) ∧
    (∀ (E : Finset (Fin 3)) (Y : Fin 2 → Fin 3 → ℝ), Meas2 E Y →
      Wante P7 (fun _ => w7) Fsum Y = Wpost P7 w7 Fsum Y) ∧
    ¬ Additive P7 w7 ∧
    Wante P7 (fun _ => w7) Fsum Yind ≠ Wpost P7 w7 Fsum Yind := by
  have hP : IsProb P7 := by
    refine ⟨fun i => by fin_cases i <;> norm_num [P7], by norm_num [P7, Fin.sum_univ_three]⟩
  have s : ∀ E : Finset (Fin 3), Pr P7 E = (if 0 ∈ E then 1/7 else 0) + (if 1 ∈ E then 2/7 else 0)
      + (if 2 ∈ E then 4/7 else 0) := by
    intro E
    have : Pr P7 E = ∑ i, if i ∈ E then P7 i else 0 := by
      rw [Pr, sum_ite_mem, univ_inter]
    rw [this, Fin.sum_univ_three]
    rfl
  have heq : ∀ E, w7 (Pr P7 E) + w7 (Pr P7 Eᶜ) = 1 := by
    intro E
    rw [s, s]
    simp only [mem_compl]
    by_cases a : (0 : Fin 3) ∈ E <;> by_cases b : (1 : Fin 3) ∈ E <;>
      by_cases c : (2 : Fin 3) ∈ E <;> simp only [a, b, c, if_true, if_false, not_true, not_false_iff]
      <;> norm_num [w7, stp]
  have hne : w7 (Pr P7 {0}) + w7 (Pr P7 {1}) ≠ w7 (Pr P7 {0, 1}) := by
    rw [s, s, s]; norm_num [w7, stp, Fin.ext_iff]
  exact ⟨hP, w7_weighting, heq, instance_core P7 hP w7 w7_weighting heq hne⟩

/-! ## agg:thm:5c(ii), the minimum aggregator with minimum weighting -/

noncomputable def wmin (t : ℝ) : ℝ := if t < 1 then 0 else 1

noncomputable def Fmin (y : Fin 2 → ℝ) : ℝ := min (y 0) (y 1)

noncomputable def Ph : Fin 2 → ℝ := fun _ => 1/2

lemma Vw_min (Z : Fin 2 → ℝ) : Vw Ph wmin Z = min (Z 0) (Z 1) := by
  have hP : IsProb Ph := ⟨fun _ => by norm_num [Ph], by norm_num [Ph]⟩
  have hw : IsWeighting wmin := by
    refine ⟨fun a _ b _ h => ?_, by norm_num [wmin], by norm_num [wmin]⟩
    unfold wmin; split_ifs <;> linarith
  have half : ∀ i : Fin 2, wmin (Pr Ph {i}) = 0 := by
    intro i; simp [Pr, Ph, wmin]; norm_num
  rcases le_total (Z 1) (Z 0) with h | h
  · have e : Z = fun i => if i ∈ ({0} : Finset (Fin 2)) then Z 0 else Z 1 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    rw [Vw_two hP hw _ h, half, min_eq_right h]; ring
  · have e : Z = fun i => if i ∈ ({1} : Finset (Fin 2)) then Z 1 else Z 0 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    rw [Vw_two hP hw _ h, half, min_eq_left h]; ring

theorem min_counterexample :
    IsProb Ph ∧ IsWeighting wmin ∧ ¬ ND Ph wmin ∧
    (∀ y y' : Fin 2 → ℝ, (∀ i, y i ≤ y' i) → Fmin y ≤ Fmin y') ∧
    (∀ Y : Fin 2 → Fin 2 → ℝ, Wante Ph (fun _ => wmin) Fmin Y = Wpost Ph wmin Fmin Y) ∧
    ¬ (∃ c0 : ℝ, ∃ c : Fin 2 → ℝ, ∀ y, Fmin y = c0 + ∑ i, c i * y i) := by
  refine ⟨⟨fun _ => by norm_num [Ph], by norm_num [Ph]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a _ b _ h => ?_, by norm_num [wmin], by norm_num [wmin]⟩
    unfold wmin; split_ifs <;> linarith
  · rintro ⟨E, h1, h2⟩
    unfold wmin at h1 h2
    split_ifs at h1 h2 <;> linarith
  · intro y y' h; exact min_le_min (h 0) (h 1)
  · intro Y
    unfold Wante Wpost Fmin
    simp only [Vw_min]
    exact min_min_min_comm _ _ _ _
  · rintro ⟨c0, c, h⟩
    have a := h ![0, 0]
    have b := h ![1, 0]
    have c' := h ![0, 1]
    have d := h ![1, 1]
    simp [Fmin, Fin.sum_univ_two] at a b c' d
    linarith

end AggExAnte

#print axioms AggExAnte.selfconj_nec
#print axioms AggExAnte.selfconj_suff
#print axioms AggExAnte.instance_uniform
#print axioms AggExAnte.instance_seven
#print axioms AggExAnte.min_counterexample
#print axioms LPC.ExAnte.degenerate_iff
#print axioms LPC.ExAnte.nondecreasing_counterexample
