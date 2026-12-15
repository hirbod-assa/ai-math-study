/-
eq:rdu:cortk, unconditional (opus/glue, 12 Dec 2026).

Document (APPROACH/claims/eq.tex, Corollary eq:rdu:cortk):
  "Assume ER and H-RDU with w = w_g, g = 0.71 (so n >= 8) and X = x in (0,x_0]; let agent 1 have
  the largest endowment mean. A competitive equilibrium exists iff E xi_1 <= x beta or xi_1 = x,
  where beta = 0.13338233...; equivalently: there is no equilibrium, at any price, whenever
  max_i E xi_i > x beta and P(xi_1 < x) > 0."

Glue.  wave5/A/eq_rdu_cortk_shape.lean (`EqRduCortkShape.cortk_of_shape`, copied unchanged) proved
the corollary (normalised x = 1) from the shape facts of eq:rdu:tk (i),(ii) as hypotheses.  Those
facts are proved in haiku/tk/eq_rdu_tk_shape.lean (`EqRduTkShape`, copied unchanged).  Both use the
SAME w_g, namely `EqTK.wTK` from the same EqTK.lean (byte-identical copies), so no agreement
lemma between two definitions of w_g is needed.  What is proved here:
* `wbar_isConcEnv`, `wbar_eq_wb`: the envelope of the cortk chain (`LPDEA.D437.wbar`, an sInf over
  concave majorants) and the explicit envelope `EqRduTkShape.wb` agree on [0,1] (both are the
  smallest concave majorant; `EqRduTkShape.env_unique`);
* hence gamma(w_g) = beta and beta(w_g) = sInf betaS = beta in the cortk encoding
  (`gamma_D437`, `beta_D437`), and w_g is cavex with p0 = p_i (`cavex`);
* `cortk_norm`: cortk_of_shape with every hypothesis discharged (x = 1, distortion agents);
* `scale`: the general wealth level x in (0,x_0] and the H-RDU utility u (u(y) = (u(x_0)/x_0) y on
  [0,x_0], u(x_0) > 0) reduce to x = 1 (rho_w(c Y) = c rho_w(Y), `rho_smul`);
* `eq_rdu_cortk_full`: the corollary as stated.

Encoding of the statement (`eq_rdu_cortk_full`):
* (Omega, P) probability space; ER = there is a random variable U with law uniform on (0,1) (the
  total wealth X = x is constant, so independence of U and X is automatic); ER implies P atomless
  (`EqUniformLaw.atomless_of_uniform`), which is all the proof uses.
* agents Fin (n+1) (any number >= 1 of agents; H-RDU, i.e. w_g = wbar on [0,1/N], holds iff N >= 8:
  conjunct `hrdu`; the contact condition itself is NOT needed as a hypothesis);
* agents are RDU with common weighting w_g and utility u with u(y) = (u(x_0)/x_0) y for y in
  [0,x_0], u(x_0) > 0 (concavity / monotonicity of u elsewhere are not used); U_i(Y) = rho_w(u(Y));
* endowments xi: a pointwise measurable allocation of the constant x (IsAlloc), agent i1 has the
  largest mean;
* competitive equilibrium (`CompEq`): a probability Q << P and measurable demands 0 <= Y_i <= x with
  sum_i Y_i = x P-a.s., E_Q Y_i <= E_Q xi_i, and Y_i maximises rho_w(u(Z)) over measurable
  0 <= Z <= x with E_Q Z <= E_Q xi_i;
* beta = EqRduTkShape.beta, pinned down in the statement: beta in (0.133382330, 0.133382331), the
  unique zero in (0,1) of 1 - w(p) - (1-p) w'(p), beta = beta(w_g) = inf{p : wbar affine on [p,1]}
  and beta = gamma(w_g) = max{p : w_g = wbar on [0,p]}, with wbar the smallest concave majorant;
* "xi_1 = x" is xi_{i1} = x P-a.s.
-/
import eq_rdu_cortk_shape
import eq_rdu_tk_shape

open MeasureTheory Set Filter EqBase

namespace EqRduCortkFull

/-! ## the shape facts in the encoding of the cortk chain -/

/-- the envelope of the cortk chain is the concave envelope of `w_g` -/
theorem wbar_isConcEnv : IsConcEnv EqTK.wTK (LPDEA.D437.wbar EqTK.wTK) := by
  have hL := LPDEA.D437.wbar_isLeast EqTK.wTK EqRduTkShape.wTK_cont
  exact ⟨hL.1.1, hL.1.2, fun h hc hm s hs => hL.2 h ⟨hc, hm⟩ s hs⟩

theorem wbar_eq_wb : ∀ s ∈ Icc (0:ℝ) 1, LPDEA.D437.wbar EqTK.wTK s = EqRduTkShape.wb s :=
  EqRduTkShape.env_unique wbar_isConcEnv

/-- `γ(w_g) = β` (cortk encoding) -/
theorem gamma_D437 : IsGreatest {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p,
    EqTK.wTK x = LPDEA.D437.wbar EqTK.wTK x} EqRduTkShape.beta := by
  have h := EqRduTkShape.gamma_eq_beta
  have hset : {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p, EqTK.wTK x = LPDEA.D437.wbar EqTK.wTK x} =
      gammaSet EqTK.wTK EqRduTkShape.wb := by
    ext p
    simp only [gammaSet, mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hall⟩
      exact ⟨hp, fun s hs => by
        rw [hall s hs, wbar_eq_wb s ⟨hs.1, hs.2.trans hp.2⟩]⟩
    · rintro ⟨hp, hall⟩
      exact ⟨hp, fun s hs => by
        rw [hall s hs, wbar_eq_wb s ⟨hs.1, hs.2.trans hp.2⟩]⟩
  rw [hset]; exact h

/-- `β(w_g) = β` (cortk encoding: infimum of the affinity set of `wbar`) -/
theorem beta_D437 : sInf (EqRduCorIII.betaS EqTK.wTK) = EqRduTkShape.beta := by
  have hset : EqRduCorIII.betaS EqTK.wTK = betaSet EqRduTkShape.wb := by
    ext p
    simp only [EqRduCorIII.betaS, betaSet, mem_ofPred_eq]
    constructor
    · rintro ⟨hp, a, b, hab⟩
      exact ⟨hp, a, b, fun s hs => by
        rw [← wbar_eq_wb s ⟨hp.1.trans hs.1, hs.2⟩]; exact hab s hs⟩
    · rintro ⟨hp, a, b, hab⟩
      exact ⟨hp, a, b, fun s hs => by
        rw [wbar_eq_wb s ⟨hp.1.trans hs.1, hs.2⟩]; exact hab s hs⟩
  rw [hset]; exact EqRduTkShape.beta_eq_inf_affine.csInf_eq

/-- `w_g` is cavex (rdu:tk (i)) -/
theorem cavex : ContinuousOn EqTK.wTK (Icc 0 1) ∧ EqRduTkShape.pI ∈ Icc (0:ℝ) 1 ∧
    ConcaveOn ℝ (Icc 0 EqRduTkShape.pI) EqTK.wTK ∧ ConvexOn ℝ (Icc EqRduTkShape.pI 1) EqTK.wTK :=
  ⟨EqRduTkShape.wTK_cont, ⟨EqRduTkShape.pI_pos.le, EqRduTkShape.pI_lt_one.le⟩,
    EqRduTkShape.concave_part.concaveOn, EqRduTkShape.convex_part.convexOn⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **eq:rdu:cortk, normalised (x = 1, distortion agents)**: every hypothesis of
`EqRduCortkShape.cortk_of_shape` discharged. -/
theorem cortk_norm {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P)
    (xi : Fin (n+1) → Ω → ℝ) (hxi : IsAlloc (fun _ => (1:ℝ)) xi) (i1 : Fin (n+1))
    (hmax : ∀ i, ∫ ω, xi i ω ∂P ≤ ∫ ω, xi i1 ω ∂P) :
    (∃ Q : Measure Ω, ∃ _ : IsProbabilityMeasure Q, Q ≪ P ∧ ∃ Y : Fin (n+1) → Ω → ℝ,
      (∀ i, Measurable (Y i)) ∧ (∀ i ω, 0 ≤ Y i ω) ∧ (∀ i ω, Y i ω ≤ 1) ∧
      (∀ᵐ ω ∂P, ∑ i, Y i ω = 1) ∧ (∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q) ∧
      ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
        ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P EqTK.wTK Z ≤ rho P EqTK.wTK (Y i)) ↔
    (∫ ω, xi i1 ω ∂P ≤ EqRduTkShape.beta ∨ P.real {ω | xi i1 ω < 1} = 0) := by
  obtain ⟨hc, hp0, hcav, hvex⟩ := cavex
  exact EqRduCortkShape.cortk_of_shape P ha hp0 hc hcav hvex gamma_D437 beta_D437
    EqRduTkShape.beta_pos EqRduTkShape.beta_lt_one xi hxi i1 hmax

/-! ## general wealth level `x` and the H-RDU utility -/

/-- `rho_w(c·Y) = c·rho_w(Y)` for `c > 0` -/
theorem rho_smul (μ : Measure Ω) (w : ℝ → ℝ) (Y : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    rho μ w (fun ω => c * Y ω) = c * rho μ w Y := by
  have hs : ∀ t, surv μ (fun ω => c * Y ω) t = surv μ Y (c⁻¹ * t) := by
    intro t
    unfold surv
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    rw [← div_eq_inv_mul, div_lt_iff₀ hc, mul_comm]
  unfold rho
  simp_rw [hs]
  rw [integral_comp_mul_left_Ioi (fun s => w (surv μ Y s)) 0 (inv_pos.2 hc), mul_zero, inv_inv,
    smul_eq_mul]

/-- competitive equilibrium of the document for RDU agents with weighting `w_g`, utility `u`,
constant total wealth `x`, endowments `xi`, price `Q`, demands `Y` -/
def CompEq {N : ℕ} (P : Measure Ω) (u : ℝ → ℝ) (x : ℝ) (xi : Fin N → Ω → ℝ)
    (Q : Measure Ω) (Y : Fin N → Ω → ℝ) : Prop :=
  IsProbabilityMeasure Q ∧ Q ≪ P ∧
    (∀ i, Measurable (Y i)) ∧ (∀ i ω, 0 ≤ Y i ω) ∧ (∀ i ω, Y i ω ≤ x) ∧
    (∀ᵐ ω ∂P, ∑ i, Y i ω = x) ∧ (∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q) ∧
    ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ x) →
      ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q →
        rho P EqTK.wTK (fun ω => u (Z ω)) ≤ rho P EqTK.wTK (fun ω => u (Y i ω))

/-- on `[0,x] ⊆ [0,x_0]` the RDU value is `(u(x_0)/x_0)·x·rho_w(Z/x)` -/
lemma rho_u (P : Measure Ω) {u : ℝ → ℝ} {x0 x : ℝ} (hx0 : 0 < x0)
    (hlin : ∀ y ∈ Icc (0:ℝ) x0, u y = u x0 / x0 * y) (hu0 : 0 < u x0)
    (hx : 0 < x) (hxx0 : x ≤ x0) {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ x) :
    rho P EqTK.wTK (fun ω => u (Z ω)) =
      (u x0 / x0 * x) * rho P EqTK.wTK (fun ω => Z ω / x) := by
  have hk : 0 < u x0 / x0 * x := by positivity
  rw [← rho_smul P EqTK.wTK _ hk]
  congr 1
  ext ω
  rw [hlin (Z ω) ⟨hZ0 ω, (hZ1 ω).trans hxx0⟩]
  field_simp

/-- an equilibrium at wealth `x` is, after division by `x`, a normalised one and conversely -/
theorem scale {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] {u : ℝ → ℝ} {x0 x : ℝ}
    (hx0 : 0 < x0) (hlin : ∀ y ∈ Icc (0:ℝ) x0, u y = u x0 / x0 * y) (hu0 : 0 < u x0)
    (hx : 0 < x) (hxx0 : x ≤ x0) (xi : Fin (n+1) → Ω → ℝ) :
    (∃ Q Y, CompEq P u x xi Q Y) ↔
    (∃ Q : Measure Ω, ∃ _ : IsProbabilityMeasure Q, Q ≪ P ∧ ∃ Y : Fin (n+1) → Ω → ℝ,
      (∀ i, Measurable (Y i)) ∧ (∀ i ω, 0 ≤ Y i ω) ∧ (∀ i ω, Y i ω ≤ 1) ∧
      (∀ᵐ ω ∂P, ∑ i, Y i ω = 1) ∧
      (∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, (fun i ω => xi i ω / x) i ω ∂Q) ∧
      ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
        ∫ ω, Z ω ∂Q ≤ ∫ ω, (fun i ω => xi i ω / x) i ω ∂Q →
          rho P EqTK.wTK Z ≤ rho P EqTK.wTK (Y i)) := by
  have hk : 0 < u x0 / x0 * x := by positivity
  constructor
  · rintro ⟨Q, Y, hQ, hQP, hYm, hY0, hY1, hYs, hbud, hopt⟩
    refine ⟨Q, hQ, hQP, fun i ω => Y i ω / x, fun i => (hYm i).div_const x,
      fun i ω => div_nonneg (hY0 i ω) hx.le, fun i ω => (div_le_one hx).2 (hY1 i ω), ?_, ?_, ?_⟩
    · filter_upwards [hYs] with ω h
      rw [← Finset.sum_div, h, div_self hx.ne']
    · intro i
      simp only [integral_div]
      exact div_le_div_of_nonneg_right (hbud i) hx.le
    · intro i Z hZm hZ0 hZ1 hZb
      simp only [integral_div] at hZb
      have hZb' : ∫ ω, x * Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q := by
        rw [integral_const_mul]
        have := mul_le_mul_of_nonneg_left hZb hx.le
        rwa [mul_div_cancel₀ _ hx.ne'] at this
      have h := hopt i (fun ω => x * Z ω) (hZm.const_mul x)
        (fun ω => mul_nonneg hx.le (hZ0 ω)) (fun ω => by nlinarith [hZ1 ω]) hZb'
      rw [rho_u P hx0 hlin hu0 hx hxx0 (fun ω => mul_nonneg hx.le (hZ0 ω))
          (fun ω => by nlinarith [hZ1 ω]),
        rho_u P hx0 hlin hu0 hx hxx0 (hY0 i) (hY1 i)] at h
      have e : (fun ω => x * Z ω / x) = Z := by
        ext ω; field_simp
      rw [e] at h
      exact le_of_mul_le_mul_left h hk
  · rintro ⟨Q, hQ, hQP, Y, hYm, hY0, hY1, hYs, hbud, hopt⟩
    refine ⟨Q, fun i ω => x * Y i ω, hQ, hQP, fun i => (hYm i).const_mul x,
      fun i ω => mul_nonneg hx.le (hY0 i ω), fun i ω => by nlinarith [hY1 i ω], ?_, ?_, ?_⟩
    · filter_upwards [hYs] with ω h
      rw [← Finset.mul_sum, h, mul_one]
    · intro i
      have := mul_le_mul_of_nonneg_left (hbud i) hx.le
      simp only [integral_div] at this
      show ∫ ω, x * Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q
      rw [integral_const_mul]
      rwa [mul_div_cancel₀ _ hx.ne'] at this
    · intro i Z hZm hZ0 hZ1 hZb
      have hZb' : ∫ ω, Z ω / x ∂Q ≤ ∫ ω, (fun i ω => xi i ω / x) i ω ∂Q := by
        simp only [integral_div]
        exact div_le_div_of_nonneg_right hZb hx.le
      have h := hopt i (fun ω => Z ω / x) (hZm.div_const x)
        (fun ω => div_nonneg (hZ0 ω) hx.le) (fun ω => (div_le_one hx).2 (hZ1 ω)) hZb'
      rw [rho_u P hx0 hlin hu0 hx hxx0 hZ0 hZ1,
        rho_u P hx0 hlin hu0 hx hxx0 (fun ω => mul_nonneg hx.le (hY0 i ω))
          (fun ω => by nlinarith [hY1 i ω])]
      have e : (fun ω => x * Y i ω / x) = Y i := by
        ext ω; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h hk.le

/-! ## the corollary -/

/-- **eq:rdu:cortk** (as stated in eq.tex).  See the header for the encoding. -/
theorem eq_rdu_cortk_full :
    -- β = 0.13338233...: the bracket, the defining equation, β = β(w_g), β = γ(w_g)
    (EqRduTkShape.beta ∈ Ioo (133382330/1000000000 : ℝ) (133382331/1000000000) ∧
      (∀ p ∈ Ioo (0:ℝ) 1,
        1 - EqTK.wTK p - (1 - p) * deriv EqTK.wTK p = 0 ↔ p = EqRduTkShape.beta) ∧
      sInf (EqRduCorIII.betaS EqTK.wTK) = EqRduTkShape.beta ∧
      IsGreatest {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p,
        EqTK.wTK x = LPDEA.D437.wbar EqTK.wTK x} EqRduTkShape.beta) ∧
    -- H-RDU with w = w_g holds for N agents iff N ≥ 8 ("so n ≥ 8")
    (∀ N : ℕ, 1 ≤ N →
      ((∀ s ∈ Icc (0:ℝ) (1 / (N:ℝ)), EqTK.wTK s = LPDEA.D437.wbar EqTK.wTK s) ↔ 8 ≤ N)) ∧
    -- the existence criterion and its equivalent form
    ∀ {Ω : Type _} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    (∃ U : Ω → ℝ, Measurable U ∧ P.map U = volume.restrict (Ioo 0 1)) →   -- ER
    ∀ {n : ℕ} (u : ℝ → ℝ) (x0 x : ℝ), 0 < x0 →
    (∀ y ∈ Icc (0:ℝ) x0, u y = u x0 / x0 * y) → 0 < u x0 →        -- u linear on [0,x0]
    0 < x → x ≤ x0 →                                                -- X ≡ x ∈ (0,x0]
    ∀ (xi : Fin (n+1) → Ω → ℝ), IsAlloc (fun _ => x) xi →
    ∀ (i1 : Fin (n+1)), (∀ i, ∫ ω, xi i ω ∂P ≤ ∫ ω, xi i1 ω ∂P) →  -- agent 1 has the largest mean
      ((∃ Q Y, CompEq P u x xi Q Y) ↔
        (∫ ω, xi i1 ω ∂P ≤ x * EqRduTkShape.beta ∨ xi i1 =ᵐ[P] fun _ => x)) ∧
      ((∃ i, x * EqRduTkShape.beta < ∫ ω, xi i ω ∂P) → 0 < P.real {ω | xi i1 ω < x} →
        ∀ Q Y, ¬ CompEq P u x xi Q Y) := by
  obtain ⟨-, ⟨j1, j2, -⟩, -, -⟩ := EqRduTkShape.eq_rdu_tk_all
  refine ⟨⟨j1, j2, beta_D437, gamma_D437⟩, fun N hN => ?_, ?_⟩
  · have h := EqRduTkShape.part_iv wbar_isConcEnv N hN
    exact h
  intro Ω _ P _ hER n u x0 x hx0 hlin hu0 hx hxx0 xi hxi i1 hmax
  obtain ⟨U, hUm, hU⟩ := hER
  have ha : EqAtomless.Atomless P := EqUniformLaw.atomless_of_uniform U hUm hU
  have hxle : ∀ i ω, xi i ω ≤ x := fun i ω => EqRduCor.alloc_bound hxi i ω
  -- normalised endowments
  set xi' : Fin (n+1) → Ω → ℝ := fun i ω => xi i ω / x with hxi'
  have hxi'a : IsAlloc (fun _ => (1:ℝ)) xi' :=
    ⟨fun i => (hxi.1 i).div_const x, fun i ω => div_nonneg (hxi.2.1 i ω) hx.le,
      fun ω => by simp only [hxi', ← Finset.sum_div, hxi.2.2 ω, div_self hx.ne']⟩
  have hmean : ∀ i, ∫ ω, xi' i ω ∂P = (∫ ω, xi i ω ∂P) / x := fun i => integral_div x _
  have hmax' : ∀ i, ∫ ω, xi' i ω ∂P ≤ ∫ ω, xi' i1 ω ∂P := fun i => by
    rw [hmean, hmean]; exact div_le_div_of_nonneg_right (hmax i) hx.le
  have hN := cortk_norm P ha xi' hxi'a i1 hmax'
  have hset : {ω | xi' i1 ω < 1} = {ω | xi i1 ω < x} := by
    ext ω; simp only [hxi', mem_ofPred_eq, div_lt_one hx]
  have hae : P.real {ω | xi i1 ω < x} = 0 ↔ xi i1 =ᵐ[P] fun _ => x := by
    rw [measureReal_eq_zero_iff, EventuallyEq, ae_iff]
    have : {ω | ¬ xi i1 ω = x} = {ω | xi i1 ω < x} := by
      ext ω; simp only [mem_ofPred_eq]
      exact ⟨fun h => lt_of_le_of_ne (hxle i1 ω) h, fun h => h.ne⟩
    rw [this]
  have hiff : (∃ Q Y, CompEq P u x xi Q Y) ↔
      (∫ ω, xi i1 ω ∂P ≤ x * EqRduTkShape.beta ∨ xi i1 =ᵐ[P] fun _ => x) := by
    rw [scale P hx0 hlin hu0 hx hxx0 xi, hN, hset, hae, hmean, div_le_iff₀ hx, mul_comm]
  refine ⟨hiff, fun ⟨i, hi⟩ hpos Q Y hQY => ?_⟩
  rcases hiff.1 ⟨Q, Y, hQY⟩ with h | h
  · linarith [hmax i]
  · rw [← hae] at h; linarith

end EqRduCortkFull

#print axioms EqRduCortkFull.cortk_norm
#print axioms EqRduCortkFull.scale
#print axioms EqRduCortkFull.eq_rdu_cortk_full
