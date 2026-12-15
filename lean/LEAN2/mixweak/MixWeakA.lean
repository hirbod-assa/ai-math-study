/-
dep:mix:weak, part (a) and the "only if" half of part (b)  (mixweak, 11 Dec 2026).

(a) Statement in words (APPROACH/claims/dep.tex, Theorem dep:mix:weak):
  "(a) For every G with finite mean, Delta_n >= b_n for every n >= 2, and
       K_inf/(4 mu) <= limsup_n b_n <= K_inf/mu.
   (b) For every non-degenerate G with finite mean: sup_n Delta_n < infinity iff K_inf < infinity."
  This file proves all of (a) and the direction "sup_n Delta_n < infinity ==> K_inf < infinity" of (b)
  (equivalently: K_inf = infinity ==> sup_n Delta_n = infinity). The other direction of (b) is in
  MixWeakB.lean (built on the coupling construction of MixSys, MixQuant, MixTail, MixConfig).

(b) Lean definitions against the document (dep.tex, subsection dep:mix, "Definitions"):
  * G : Measure ℝ with `LossLaw G`: a probability law with G((-inf,0)) = 0 (a law on [0,inf)),
    integrable identity (finite mean), and mean mu = ∫ x dG > 0. The document's convention is
    "G is a law on [0,inf) with mean mu in (0,inf)".
  * A coupling of n copies of G on (Ω, P) (`IsCoupling P G n X`): n measurable maps X_i : Ω → ℝ with
    P ∘ X_i⁻¹ = G (the dependence is arbitrary).
  * `floors P G n` = the set of s such that some coupling has X_1+...+X_n >= s P-a.s.;
    `W P G n = sSup (floors P G n)`. This is the document's W_n = sup{ess inf(X_1+...+X_n) : X_i ~ G}
    (an essential infimum is an a.s. lower bound, and every a.s. lower bound is <= the ess inf).
    The document takes "all joint laws on an atomless probability space"; here P is an arbitrary
    probability measure with `EqAtomless.Atomless P` (every set of positive mass has a subset of
    strictly smaller positive mass) wherever existence of couplings is needed.
  * `Delta P G n = n * mu - W P G n`  (document: Delta_n = n mu - W_n).
  * `b G n = n * ∫ max(x - n mu, 0) dG`  (document: b_n = n E(X - n mu)_+).
  * `surv G x = G((x,inf))` (document: Gbar(x) = P(X > x)).
  * `Kinf G = limsup_{x→inf} ofReal (x^2 * surv G x)` in [0,inf] (document: K_inf = limsup x^2 Gbar(x)).
  * The limsup bounds are stated in [0,inf] (ENNReal), as the document's proof says ("in [0,inf]");
    b_n >= 0, so ofReal (b G n) = b_n.

(c) Differences: none in content. Delta_n >= b_n is proved for every n (not only n >= 2).
  "sup_n Delta_n < inf" is formalised as `BddAbove (Delta P G '' Ici 2)` (n >= 2 as in the document).
-/
import dep_mix_weak
import AtomlessUniform

open MeasureTheory Filter Set
open scoped ENNReal

namespace MixWeak

variable {Ω : Type*} [MeasurableSpace Ω]

/-- a coupling of `n` copies of the law `G` on `(Ω, P)` -/
def IsCoupling (P : Measure Ω) (G : Measure ℝ) (n : ℕ) (X : Fin n → Ω → ℝ) : Prop :=
  ∀ i, Measurable (X i) ∧ P.map (X i) = G

/-- the a.s. lower bounds ("floors") of sums of couplings -/
def floors (P : Measure Ω) (G : Measure ℝ) (n : ℕ) : Set ℝ :=
  {s | ∃ X : Fin n → Ω → ℝ, IsCoupling P G n X ∧ ∀ᵐ ω ∂P, s ≤ ∑ i, X i ω}

noncomputable def W (P : Measure Ω) (G : Measure ℝ) (n : ℕ) : ℝ := sSup (floors P G n)

noncomputable def mean (G : Measure ℝ) : ℝ := ∫ x, x ∂G

noncomputable def Delta (P : Measure Ω) (G : Measure ℝ) (n : ℕ) : ℝ := n * mean G - W P G n

noncomputable def b (G : Measure ℝ) (n : ℕ) : ℝ := n * ∫ x, max (x - n * mean G) 0 ∂G

noncomputable def surv (G : Measure ℝ) (x : ℝ) : ℝ := G.real (Ioi x)

noncomputable def Kinf (G : Measure ℝ) : ℝ≥0∞ :=
  limsup (fun x : ℝ => ENNReal.ofReal (x ^ 2 * surv G x)) atTop

/-- `G` is a law on `[0,∞)` with finite mean `μ > 0` -/
structure LossLaw (G : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure G
  nonneg : G (Iio 0) = 0
  integrable : Integrable (fun x => x) G
  pos : 0 < mean G

variable {G : Measure ℝ}

theorem LossLaw.ae_nonneg (hG : LossLaw G) : ∀ᵐ x ∂G, 0 ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact hG.nonneg

theorem surv_antitone (hG : LossLaw G) : Antitone (surv G) := by
  have := hG.prob
  exact mixSurvival_antitone G (fun x => x)

theorem surv_nonneg (x : ℝ) : 0 ≤ surv G x := measureReal_nonneg

theorem integrable_stop (hG : LossLaw G) (y : ℝ) : Integrable (fun x => max (x - y) 0) G := by
  have := hG.prob
  exact (hG.integrable.sub (integrable_const y)).pos_part

/-- facts about one marginal of a coupling -/
theorem marginal_facts {P : Measure Ω} [IsProbabilityMeasure P] (hG : LossLaw G) {Y : Ω → ℝ}
    (hY : Measurable Y) (hmap : P.map Y = G) :
    Integrable Y P ∧ ∫ ω, Y ω ∂P = mean G ∧
    (∀ c, Integrable (fun ω => max (Y ω - c) 0) P ∧
      ∫ ω, max (Y ω - c) 0 ∂P = ∫ x, max (x - c) 0 ∂G) ∧ (∀ᵐ ω ∂P, 0 ≤ Y ω) := by
  have := hG.prob
  have hint : Integrable (fun x : ℝ => x) (P.map Y) := by rw [hmap]; exact hG.integrable
  refine ⟨?_, ?_, fun c => ⟨?_, ?_⟩, ?_⟩
  · exact (integrable_map_measure hint.aestronglyMeasurable hY.aemeasurable).1 hint
  · rw [mean, ← hmap]
    exact (integral_map (f := fun x : ℝ => x) hY.aemeasurable aestronglyMeasurable_id).symm
  · have h2 : Integrable (fun x : ℝ => max (x - c) 0) (P.map Y) := by
      rw [hmap]; exact integrable_stop hG c
    exact (integrable_map_measure h2.aestronglyMeasurable hY.aemeasurable).1 h2
  · rw [← hmap]
    exact (integral_map (f := fun x : ℝ => max (x - c) 0) hY.aemeasurable
      ((measurable_id.sub_const c).max measurable_const).aestronglyMeasurable).symm
  · apply ae_of_ae_map hY.aemeasurable
    rw [hmap]; exact hG.ae_nonneg

/-- every floor is at most `n μ - b_n` (the expectation form of the lower bound) -/
theorem floor_le {P : Measure Ω} [IsProbabilityMeasure P] (hG : LossLaw G) (n : ℕ) {s : ℝ}
    (hs : s ∈ floors P G n) : s ≤ n * mean G - b G n := by
  obtain ⟨X, hX, hsum⟩ := hs
  have hf := fun i => marginal_facts (P := P) hG (hX i).1 (hX i).2
  have hcm : s ≤ n * mean G := by
    have h := integral_mono_ae (integrable_const s)
      (integrable_finsetSum _ (fun i _ => (hf i).1)) hsum
    rw [integral_finsetSum _ (fun i _ => (hf i).1)] at h
    simpa [(hf _).2.1] using h
  have he := dep_mix_expectation P X s (mean G) (∫ x, max (x - n * mean G) 0 ∂G)
    (fun i => (hf i).1) (fun i => ((hf i).2.2.1 _).1) (fun i => (hf i).2.1)
    (fun i => ((hf i).2.2.1 _).2)
    (ae_all_iff.2 fun i => (hf i).2.2.2) hsum hG.pos.le hcm
  unfold b; linarith

/-- on an atomless space couplings exist: `0` is a floor -/
theorem zero_mem_floors {P : Measure Ω} [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    (hG : LossLaw G) (n : ℕ) : (0 : ℝ) ∈ floors P G n := by
  have := hG.prob
  obtain ⟨Z, hZ, hmap⟩ := AtomlessUniform.realise_atomless ha G
  refine ⟨fun _ => Z, fun _ => ⟨hZ, hmap⟩, ?_⟩
  filter_upwards [(marginal_facts (P := P) hG hZ hmap).2.2.2] with ω hω
  exact Finset.sum_nonneg fun _ _ => hω

theorem floors_bdd {P : Measure Ω} [IsProbabilityMeasure P] (hG : LossLaw G) (n : ℕ) :
    BddAbove (floors P G n) := ⟨_, fun _ hs => floor_le hG n hs⟩

theorem b_nonneg (n : ℕ) : 0 ≤ b G n :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => le_max_right _ _)

/-- **(a), first half.** `Δ_n ≥ b_n` for every `n` -/
theorem b_le_Delta {P : Measure Ω} [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    (hG : LossLaw G) (n : ℕ) : b G n ≤ Delta P G n := by
  have : W P G n ≤ n * mean G - b G n :=
    csSup_le ⟨0, zero_mem_floors ha hG n⟩ fun _ hs => floor_le hG n hs
  unfold Delta; linarith

/-- a floor bounds `W` from below -/
theorem le_W {P : Measure Ω} [IsProbabilityMeasure P] (hG : LossLaw G) (n : ℕ) {s : ℝ}
    (hs : s ∈ floors P G n) : s ≤ W P G n := le_csSup (floors_bdd hG n) hs

/-! ### Stop-loss estimates -/

theorem stop_eq (hG : LossLaw G) (y : ℝ) :
    ∫ x, max (x - y) 0 ∂G = ∫ t in Ioi y, surv G t := by
  have := hG.prob
  exact dep_mix_stopLoss G (fun x => x) hG.integrable y

theorem stop_le (hG : LossLaw G) {y K : ℝ} (hy : 0 < y)
    (hK : ∀ x ∈ Ioi y, x ^ 2 * surv G x ≤ K) :
    ∫ x, max (x - y) 0 ∂G ≤ K / y := by
  rw [stop_eq hG]
  have hK0 : 0 ≤ K := by
    have h := hK (y + 1) (by simp)
    have : 0 ≤ (y + 1) ^ 2 * surv G (y + 1) := mul_nonneg (sq_nonneg _) (surv_nonneg _)
    linarith
  have hint : IntegrableOn (surv G) (Ioi y) := by
    have hf : IntegrableOn (fun x : ℝ => K * x ^ (-2 : ℝ)) (Ioi y) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hy).const_mul K
    refine Integrable.mono' hf (surv_antitone hG).measurable.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hy.trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (surv_nonneg x), Real.rpow_neg hx0.le, Real.rpow_two,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [hK x hx]
  exact (dep_mix_tail_sandwich (surv G) hy (surv_antitone hG) (fun x => surv_nonneg x) hint hK).2

theorem stop_ge (hG : LossLaw G) {y : ℝ} (hy : 0 ≤ y) :
    y * surv G (2 * y) ≤ ∫ x, max (x - y) 0 ∂G := by
  have := hG.prob
  have h1 : ∫ x, (Ioi (2 * y)).indicator (fun _ => y) x ∂G = y * surv G (2 * y) := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, surv, mul_comm]
  rw [← h1]
  refine integral_mono ((integrable_const y).indicator measurableSet_Ioi) (integrable_stop hG y)
    fun x => ?_
  by_cases hx : x ∈ Ioi (2 * y)
  · rw [indicator_of_mem hx]
    have : 2 * y < x := hx
    exact le_max_of_le_left (by linarith)
  · rw [indicator_of_notMem hx]; exact le_max_right _ _

/-! ### The limsup bounds -/

/-- **(a), upper limsup bound.** `limsup b_n ≤ K_∞/μ` in `[0,∞]` -/
theorem limsup_b_le (hG : LossLaw G) :
    limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop ≤ Kinf G / ENNReal.ofReal (mean G) := by
  have hμ := hG.pos
  set μ := mean G
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hμ).ne')
    (Or.inl ENNReal.ofReal_ne_top), Kinf, (atTop_basis (α := ℝ)).limsup_eq_iInf_iSup]
  refine le_iInf fun y => le_iInf fun _ => ?_
  set y' := max y 1
  set f := fun x : ℝ => ENNReal.ofReal (x ^ 2 * surv G x)
  refine le_trans ?_ (biSup_mono (fun x (hx : x ∈ Ici y') => (le_max_left y 1).trans hx) :
    (⨆ x ∈ Ici y', f x) ≤ ⨆ x ∈ Ici y, f x)
  set S := ⨆ x ∈ Ici y', f x
  by_cases hS : S = ⊤
  · rw [hS]; exact le_top
  set K := S.toReal
  have hK : ∀ x ∈ Ici y', x ^ 2 * surv G x ≤ K := fun x hx =>
    (ENNReal.ofReal_le_iff_le_toReal hS).1 (le_iSup₂ (f := fun x (_ : x ∈ Ici y') => f x) x hx)
  have hy1 : (1 : ℝ) ≤ y' := le_max_right _ _
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (b G n) ≤ ENNReal.ofReal (K / μ) := by
    refine eventually_atTop.2 ⟨⌈y' / μ⌉₊, fun n hn => ENNReal.ofReal_le_ofReal ?_⟩
    have hn' : y' ≤ n * μ := by
      have := (Nat.ceil_le.1 hn); rwa [div_le_iff₀ hμ] at this
    have hnpos : 0 < (n : ℝ) * μ := by linarith
    have hn0 : (0 : ℝ) < n := by
      by_contra h; push_neg at h; nlinarith
    have hs := stop_le hG hnpos (fun x hx => hK x (by
      change y' ≤ x; exact hn'.trans (le_of_lt hx)))
    unfold b
    calc (n : ℝ) * ∫ x, max (x - n * μ) 0 ∂G ≤ n * (K / (n * μ)) :=
          mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = K / μ := by field_simp
  have hL := limsup_le_of_le (h := hev)
  calc limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop * ENNReal.ofReal μ
      ≤ ENNReal.ofReal (K / μ) * ENNReal.ofReal μ := mul_le_mul_left hL _
    _ = S := by
      have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_mul (div_nonneg hK0 hμ.le), div_mul_cancel₀ _ hμ.ne',
        ENNReal.ofReal_toReal hS]

/-- the real inequality behind the lower bound -/
theorem lower_core (hG : LossLaw G) {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hx1 : 2 * mean G ≤ x) (hx2 : 4 * mean G / (1 - θ) ≤ x) :
    θ * (x ^ 2 * surv G x) ≤ 4 * mean G * b G ⌊x / (2 * mean G)⌋₊ := by
  have hμ := hG.pos
  set μ := mean G
  set n := ⌊x / (2 * μ)⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hnl : x / (2 * μ) < n + 1 := Nat.lt_floor_add_one _
  have hnu : (n : ℝ) ≤ x / (2 * μ) := Nat.floor_le (by positivity)
  have h2n : x - 2 * μ < 2 * n * μ := by
    rw [div_lt_iff₀ (by positivity)] at hnl; linarith
  have h2n' : 2 * n * μ ≤ x := by
    rw [le_div_iff₀ (by positivity)] at hnu; linarith
  have hs := stop_ge hG (show 0 ≤ (n : ℝ) * μ by positivity)
  have hsv : surv G x ≤ surv G (2 * (n * μ)) := surv_antitone hG (by linarith)
  have hsx := surv_nonneg (G := G) x
  have hθx : θ * x ^ 2 ≤ (2 * n * μ) ^ 2 := by
    have h1 : 4 * μ ≤ (1 - θ) * x := by
      rw [div_le_iff₀ (by linarith)] at hx2; linarith
    have h3 : 0 ≤ x - 2 * μ := by linarith
    have h4 : (x - 2 * μ) ^ 2 ≤ (2 * n * μ) ^ 2 := pow_le_pow_left₀ h3 h2n.le 2
    nlinarith
  have hb : 4 * μ * b G n ≥ (2 * n * μ) ^ 2 * surv G (2 * (n * μ)) := by
    unfold b
    have : (n : ℝ) * ((n * μ) * surv G (2 * (n * μ))) ≤ n * ∫ x, max (x - n * μ) 0 ∂G :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    nlinarith
  calc θ * (x ^ 2 * surv G x) = (θ * x ^ 2) * surv G x := by ring
    _ ≤ (2 * n * μ) ^ 2 * surv G x := mul_le_mul_of_nonneg_right hθx hsx
    _ ≤ (2 * n * μ) ^ 2 * surv G (2 * (n * μ)) := mul_le_mul_of_nonneg_left hsv (sq_nonneg _)
    _ ≤ 4 * μ * b G n := hb

/-- **(a), lower limsup bound.** `K_∞/(4μ) ≤ limsup b_n` in `[0,∞]` -/
theorem le_limsup_b (hG : LossLaw G) :
    Kinf G / ENNReal.ofReal (4 * mean G) ≤ limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop := by
  have hμ := hG.pos
  set μ := mean G
  apply ENNReal.le_of_forall_lt_one_mul_le
  intro a ha
  have hat : a ≠ ⊤ := (ha.trans ENNReal.one_lt_top).ne
  set θ := a.toReal
  have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg
  have hθ1 : θ < 1 := by
    have := (ENNReal.toReal_lt_toReal hat ENNReal.one_ne_top).2 ha; simpa using this
  have haθ : a = ENNReal.ofReal θ := (ENNReal.ofReal_toReal hat).symm
  rw [← mul_div_assoc, limsup_eq_iInf_iSup_of_nat]
  refine le_iInf fun N => ENNReal.div_le_of_le_mul ?_
  set y := max (max (2 * μ) (4 * μ / (1 - θ))) (2 * μ * (N + 1))
  have hK : Kinf G ≤ ⨆ x ∈ Ici y, ENNReal.ofReal (x ^ 2 * surv G x) := by
    rw [Kinf, (atTop_basis (α := ℝ)).limsup_eq_iInf_iSup]
    exact iInf₂_le y trivial
  refine (mul_le_mul_right hK a).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hx => ?_
  have hx' : y ≤ x := hx
  have hx1 : 2 * μ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx'
  have hx2 : 4 * μ / (1 - θ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx'
  have hx3 : 2 * μ * (N + 1) ≤ x := le_trans (le_max_right _ _) hx'
  set n := ⌊x / (2 * μ)⌋₊
  have hnN : N ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    have : (N : ℝ) * (2 * μ) ≤ 2 * μ * (N + 1) := by nlinarith
    push_cast; linarith
  have hcore := lower_core hG hθ0 hθ1 hx1 hx2
  rw [haθ, ← ENNReal.ofReal_mul hθ0]
  calc ENNReal.ofReal (θ * (x ^ 2 * surv G x)) ≤ ENNReal.ofReal (b G n * (4 * μ)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (b G n) * ENNReal.ofReal (4 * μ) := ENNReal.ofReal_mul (b_nonneg n)
    _ ≤ (⨆ i, ⨆ (_ : i ≥ N), ENNReal.ofReal (b G i)) * ENNReal.ofReal (4 * μ) := by
        gcongr
        exact le_iSup₂ (f := fun i (_ : i ≥ N) => ENNReal.ofReal (b G i)) n hnN

/-- **Part (a)** in one statement -/
theorem part_a {P : Measure Ω} [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    (hG : LossLaw G) :
    (∀ n : ℕ, 2 ≤ n → b G n ≤ Delta P G n) ∧
    Kinf G / ENNReal.ofReal (4 * mean G) ≤ limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop ∧
    limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop ≤ Kinf G / ENNReal.ofReal (mean G) :=
  ⟨fun n _ => b_le_Delta ha hG n, le_limsup_b hG, limsup_b_le hG⟩

/-- **(b), "only if".** if `sup_{n ≥ 2} Δ_n < ∞` then `K_∞ < ∞` -/
theorem Kinf_lt_top_of_bdd {P : Measure Ω} [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    (hG : LossLaw G) (hB : BddAbove (Delta P G '' Ici 2)) : Kinf G < ⊤ := by
  obtain ⟨C, hC⟩ := hB
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (b G n) ≤ ENNReal.ofReal C := by
    refine eventually_atTop.2 ⟨2, fun n hn => ENNReal.ofReal_le_ofReal ?_⟩
    exact (b_le_Delta ha hG n).trans (hC ⟨n, hn, rfl⟩)
  have hL : limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop < ⊤ :=
    (limsup_le_of_le (h := hev)).trans_lt ENNReal.ofReal_lt_top
  have h4 : ENNReal.ofReal (4 * mean G) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith [hG.pos])).ne'
  by_contra hK
  rw [not_lt, top_le_iff] at hK
  have := le_limsup_b hG
  rw [hK, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_le_iff] at this
  exact hL.ne this

end MixWeak

#print axioms MixWeak.b_le_Delta
#print axioms MixWeak.limsup_b_le
#print axioms MixWeak.le_limsup_b
#print axioms MixWeak.part_a
#print axioms MixWeak.Kinf_lt_top_of_bdd
