/-
eq:layer:cex, part (ii) (APPROACH/claims/eq.tex, Proposition "counterexamples"):
"If h ∈ H is continuous and equals its convex envelope on [0,1/n], the identity
 □^n ρ_h(X) = ρ_{□^n h}(X) holds for every bounded X ≥ 0 (with enough randomness)."
(The cosine example "this includes C^1 distortions that are not S-shaped" is in LayerCexCos.lean.)

(b) Lean objects against the document's definitions (claims file, "Definitions"):
* H = nondecreasing h : [0,1] → [0,1] with h(0)=0, h(1)=1      -> `IsWeight h` (EqBase; h : ℝ → ℝ,
  monotone on [0,1]; only the values on [0,1] are ever used).
* ρ_h(Y) = ∫_0^∞ h(P(Y>t)) dt                                   -> `rho μ h Y` (EqBase).
* □^n h(s) = inf{Σ h(x_i) : x_i ∈ [0,1], Σ x_i = s}             -> `boxn n h s`.
* □^n ρ_h(X) = inf{Σ ρ_h(X_i) : X_i ≥ 0, Σ X_i = X}             -> `boxRho μ n h X := sInf (costs μ n h X)`,
  `costs` = the set of the costs Σ ρ_h(X_i) of the allocations (`IsAlloc`, EqBase: measurable,
  ≥ 0, summing to X pointwise).
* convex envelope (greatest convex minorant) of h on [0,1]     -> `convEnv h s` = sup of φ(s) over
  the φ convex on [0,1] with φ ≤ h on [0,1]. `convEnv_convex`, `convEnv_le`, `le_convEnv` show it is
  the greatest convex minorant.
* "h equals its convex envelope on [0,1/n]"                     -> `∀ s ∈ Icc 0 (1/n), convEnv h s = h s`.
* "bounded X ≥ 0"                                               -> X measurable, 0 ≤ X ≤ M pointwise.
* "enough randomness" = "the space carries a uniform variable independent of X" (claims file,
  Definitions)                                                  -> `U : Ω → ℝ` measurable, `IndepFun X U μ`,
  `μ.map U = volume.restrict (Ico 0 1)` (law of U uniform; AtomlessUniform.exists_uniform_Ico gives
  such a variable on every atomless space).

Main results:
* `boxn_eq`      : □^n h(s) = n h(s/n) on [0,1] (the document's g_n formula).
* `lower_bound`  : on ANY probability space, every allocation of a bounded X ≥ 0 costs at least
  ρ_{□^n h}(X). This is where the document cites "a known theorem for convex distortions"; here it is
  PROVED, not assumed: tangent lines of the convex envelope f at S_X(t)/n, then the weighted layer
  cake E K(Y) = ∫ k(t) P(Y>t) dt with K(y) = ∫_0^y k concave, hence subadditive.
* `attained_of_partition` : given events A_1..A_n partitioning Ω with P({X>t} ∩ A_i) = P(X>t)/n
  (an agent chosen with equal probabilities independently of X), the allocation X_i = X 1_{A_i}
  costs exactly ρ_{□^n h}(X).
* `partition_of_uniform` : such events exist when a uniform U independent of X exists.
* `identity` / `identity_sInf` : the layer identity □^n ρ_h(X) = ρ_{□^n h}(X), as `IsLeast` (the
  infimum is attained) and as an equality of `sInf`.

(c) Differences from the document:
* n ≥ 2 is assumed (the document's proof ends "for every n ≥ 2"; for n = 1 the identity is trivial).
* Continuity of h is NOT assumed: it is not needed (the document uses it only to show the
  envelope lies in H, which this proof does not need). The Lean theorem is therefore slightly stronger.
* The cited convex-distortion theorem is proved here (only in the form needed:
  Σ ρ_h(X_i) ≥ ∫ n f(S_X/n) for a convex minorant f of h), not taken as a hypothesis.
* The lower bound holds on any probability space; randomness is used only for attainment.
-/
import EqBase
import Mathlib.Analysis.Convex.Slope
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory Set EqBase

namespace LayerCexII

/-! ## Definitions -/

/-- `□^n h (s) = inf {Σ h(x_i) : x_i ∈ [0,1], Σ x_i = s}` -/
noncomputable def boxn (n : ℕ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {v | ∃ x : Fin n → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ ∑ i, x i = s ∧ v = ∑ i, h (x i)}

section risk
variable {Ω : Type*} [MeasurableSpace Ω]

/-- costs `Σ ρ_h(X_i)` of all allocations of `X` among `n` agents -/
def costs (μ : Measure Ω) (n : ℕ) (h : ℝ → ℝ) (X : Ω → ℝ) : Set ℝ :=
  {v | ∃ Y : Fin n → Ω → ℝ, IsAlloc X Y ∧ v = ∑ i, rho μ h (Y i)}

/-- `□^n ρ_h (X)` -/
noncomputable def boxRho (μ : Measure Ω) (n : ℕ) (h : ℝ → ℝ) (X : Ω → ℝ) : ℝ :=
  sInf (costs μ n h X)

end risk

/-- the values `φ(s)` of the convex minorants `φ` of `h` on `[0,1]` -/
def envSet (h : ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {v | ∃ φ : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) φ ∧ (∀ x ∈ Icc (0:ℝ) 1, φ x ≤ h x) ∧ v = φ s}

/-- convex envelope (greatest convex minorant) of `h` on `[0,1]` -/
noncomputable def convEnv (h : ℝ → ℝ) (s : ℝ) : ℝ := sSup (envSet h s)

/-! ## The convex envelope -/

section envelope
variable {h : ℝ → ℝ}

lemma weight_nonneg (hw : IsWeight h) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ h x := by
  have := hw.mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  rwa [hw.zero] at this

lemma zero_mem_envSet (hw : IsWeight h) (s : ℝ) : (0:ℝ) ∈ envSet h s :=
  ⟨fun _ => 0, convexOn_const 0 (convex_Icc 0 1), fun x hx => weight_nonneg hw hx, rfl⟩

lemma envSet_bdd {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : BddAbove (envSet h s) :=
  ⟨h s, by rintro v ⟨φ, -, hφ, rfl⟩; exact hφ s hs⟩

lemma convEnv_le (hw : IsWeight h) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : convEnv h s ≤ h s :=
  csSup_le ⟨0, zero_mem_envSet hw s⟩ (by rintro v ⟨φ, -, hφ, rfl⟩; exact hφ s hs)

lemma le_convEnv {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {φ : ℝ → ℝ} (hφc : ConvexOn ℝ (Icc 0 1) φ)
    (hφ : ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ h x) : φ s ≤ convEnv h s :=
  le_csSup (envSet_bdd hs) ⟨φ, hφc, hφ, rfl⟩

lemma convEnv_nonneg (hw : IsWeight h) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ convEnv h s :=
  le_csSup (envSet_bdd hs) (zero_mem_envSet hw s)

theorem convEnv_convex (hw : IsWeight h) : ConvexOn ℝ (Icc 0 1) (convEnv h) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  apply csSup_le ⟨0, zero_mem_envSet hw _⟩
  rintro v ⟨φ, hφc, hφ, rfl⟩
  calc φ (a • x + b • y) ≤ a • φ x + b • φ y := hφc.2 hx hy ha hb hab
    _ ≤ a • convEnv h x + b • convEnv h y := by
        simp only [smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_convEnv hx hφc hφ) ha)
          (mul_le_mul_of_nonneg_left (le_convEnv hy hφc hφ) hb)

/-- `convEnv h` is the greatest convex minorant of `h` on `[0,1]` -/
theorem convEnv_greatest (hw : IsWeight h) :
    ConvexOn ℝ (Icc 0 1) (convEnv h) ∧ (∀ s ∈ Icc (0:ℝ) 1, convEnv h s ≤ h s) ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) φ → (∀ x ∈ Icc (0:ℝ) 1, φ x ≤ h x) →
        ∀ s ∈ Icc (0:ℝ) 1, φ s ≤ convEnv h s :=
  ⟨convEnv_convex hw, fun _ hs => convEnv_le hw hs, fun _ hφc hφ _ hs => le_convEnv hs hφc hφ⟩

end envelope

/-! ## Tangent lines of a convex nonnegative `f` with `f 0 = 0` -/

section tangent
variable {f : ℝ → ℝ} (hfc : ConvexOn ℝ (Icc 0 1) f) (hf0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hfz : f 0 = 0)
include hfc hf0 hfz

lemma mono_of_convex : MonotoneOn f (Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.1 with h0 | hpos
  · have : x = y := le_antisymm hxy (h0 ▸ hx.1)
    rw [this]
  have hq0 : 0 ≤ x / y := div_nonneg hx.1 hy.1
  have hq1 : x / y ≤ 1 := (div_le_one hpos).2 hxy
  have key := hfc.2 hy (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc 0 1) hq0 (by linarith : 0 ≤ 1 - x / y)
    (by ring)
  have e : (x / y) • y + (1 - x / y) • (0:ℝ) = x := by
    simp only [smul_eq_mul, mul_zero, add_zero]; field_simp
  rw [e, hfz] at key
  simp only [smul_eq_mul, mul_zero, add_zero] at key
  have := hf0 y hy
  nlinarith

/-- right derivative of `f` at `b`, as the infimum of the slopes to the right -/
noncomputable def kap (f : ℝ → ℝ) (b : ℝ) : ℝ := sInf ((fun s => (f s - f b) / (s - b)) '' Ioc b 1)

variable {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1)
include hb

lemma slopes_nonempty : ((fun s => (f s - f b) / (s - b)) '' Ioc b 1).Nonempty :=
  ⟨_, mem_image_of_mem _ (⟨hb.2, le_rfl⟩ : (1:ℝ) ∈ Ioc b 1)⟩

lemma slopes_nonneg : ∀ σ ∈ (fun s => (f s - f b) / (s - b)) '' Ioc b 1, 0 ≤ σ := by
  rintro σ ⟨s, hs, rfl⟩
  exact div_nonneg (sub_nonneg.2 (mono_of_convex hfc hf0 hfz ⟨hb.1, hb.2.le⟩
    ⟨hb.1.trans hs.1.le, hs.2⟩ hs.1.le)) (sub_nonneg.2 hs.1.le)

lemma kap_nonneg : 0 ≤ kap f b :=
  le_csInf (slopes_nonempty hfc hf0 hfz hb) (slopes_nonneg hfc hf0 hfz hb)

lemma kap_le_slope {s : ℝ} (hs : s ∈ Ioc b 1) : kap f b ≤ (f s - f b) / (s - b) :=
  csInf_le ⟨0, slopes_nonneg hfc hf0 hfz hb⟩ (mem_image_of_mem _ hs)

lemma slope_le_kap {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hab : a < b) :
    (f b - f a) / (b - a) ≤ kap f b := by
  apply le_csInf (slopes_nonempty hfc hf0 hfz hb)
  rintro σ ⟨s, hs, rfl⟩
  exact hfc.slope_mono_adjacent ha ⟨hb.1.trans hs.1.le, hs.2⟩ hab hs.1

/-- the tangent line at `b` lies below `f` on `[0,1]` -/
lemma tangent {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : f b + kap f b * (a - b) ≤ f a := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have := slope_le_kap hfc hf0 hfz hb ha hab
    rw [div_le_iff₀ (sub_pos.2 hab)] at this
    have e : kap f b * (a - b) = -(kap f b * (b - a)) := by ring
    linarith
  · simp
  · have := kap_le_slope hfc hf0 hfz hb (⟨hab, ha.2⟩ : a ∈ Ioc b 1)
    rw [le_div_iff₀ (sub_pos.2 hab)] at this
    linarith

lemma kap_mono {b' : ℝ} (hb' : b' ∈ Ico (0:ℝ) 1) (hbb : b ≤ b') : kap f b ≤ kap f b' := by
  rcases eq_or_lt_of_le hbb with rfl | hlt
  · exact le_rfl
  exact (kap_le_slope hfc hf0 hfz hb (⟨hlt, hb'.2.le⟩ : b' ∈ Ioc b 1)).trans
    (slope_le_kap hfc hf0 hfz hb' ⟨hb.1, hb.2.le⟩ hlt)

end tangent

/-! ## The weighted layer cake and subadditivity of `K(y) = ∫_0^y k` -/

section layer
variable {k : ℝ → ℝ}

lemma K_subadd (hk : Antitone k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ t in (0:ℝ)..(x + y), k t ≤ (∫ t in (0:ℝ)..x, k t) + ∫ t in (0:ℝ)..y, k t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable k volume a b := fun a b => hk.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x (x + y))]
  have e : ∫ t in (0:ℝ)..y, k (t + x) = ∫ t in x..(x + y), k t := by
    rw [intervalIntegral.integral_comp_add_right k x]; simp [add_comm]
  have hle : ∫ t in (0:ℝ)..y, k (t + x) ≤ ∫ t in (0:ℝ)..y, k t :=
    intervalIntegral.integral_mono_on hy
      (hk.comp_monotone (fun a b (hab : a ≤ b) => by linarith : Monotone fun t => t + x)).intervalIntegrable
      (hi 0 y) (fun t ht => hk (by linarith [ht.1]))
  linarith

lemma K_nonneg (hk0 : ∀ t, 0 ≤ k t) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ∫ t in (0:ℝ)..y, k t :=
  intervalIntegral.integral_nonneg hy (fun t _ => hk0 t)

lemma K_le (hk : Antitone k) {y : ℝ} (hy : 0 ≤ y) : ∫ t in (0:ℝ)..y, k t ≤ y * k 0 := by
  have := intervalIntegral.integral_mono_on hy (hk.intervalIntegrable (μ := volume))
    (intervalIntegrable_const (c := k 0)) (fun t ht => hk ht.1)
  simpa using this

lemma K_sum (hk : Antitone k) {ι : Type*} (s : Finset ι) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∫ t in (0:ℝ)..(∑ i ∈ s, y i), k t ≤ ∑ i ∈ s, ∫ t in (0:ℝ)..y i, k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := K_subadd hk (hy a) (Finset.sum_nonneg (fun i _ => hy i) : 0 ≤ ∑ i ∈ s, y i)
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma K_continuous (hk : Antitone k) : Continuous fun y => ∫ t in (0:ℝ)..y, k t :=
  intervalIntegral.continuous_primitive (fun _ _ => hk.intervalIntegrable) 0

lemma K_integrable (hk : Antitone k) (hk0 : ∀ t, 0 ≤ k t) {Y : Ω → ℝ} (hm : Measurable Y)
    (h0 : ∀ ω, 0 ≤ Y ω) {M : ℝ} (hYM : ∀ ω, Y ω ≤ M) :
    Integrable (fun ω => ∫ t in (0:ℝ)..Y ω, k t) μ := by
  refine Integrable.of_bound ((K_continuous hk).measurable.comp hm).aestronglyMeasurable (M * k 0)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (K_nonneg hk0 (h0 ω))]
  exact (K_le hk (h0 ω)).trans (mul_le_mul_of_nonneg_right (hYM ω) (hk0 0))

/-- weighted layer cake: `E ∫_0^Y k = ∫_0^M k(t) P(Y > t) dt` for `0 ≤ Y ≤ M` -/
theorem wlayer (hk : Antitone k) (hk0 : ∀ t, 0 ≤ k t) {Y : Ω → ℝ} (hm : Measurable Y)
    (h0 : ∀ ω, 0 ≤ Y ω) {M : ℝ} (hM : 0 ≤ M) (hYM : ∀ ω, Y ω ≤ M) :
    ∫ ω, (∫ t in (0:ℝ)..Y ω, k t) ∂μ = ∫ t in (0:ℝ)..M, k t * surv μ Y t := by
  have hprod : Antitone fun t => k t * surv μ Y t := fun a b hab =>
    mul_le_mul (hk hab) (surv_antitone Y hab) (surv_nonneg _) (hk0 a)
  have hint : IntegrableOn (fun t => k t * surv μ Y t) (Ioc 0 M) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM).1 hprod.intervalIntegrable
  have lc := lintegral_comp_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall h0)
    hm.aemeasurable (fun _ _ => hk.intervalIntegrable) (Filter.Eventually.of_forall fun t => hk0 t)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => K_nonneg hk0 (h0 ω))
    ((K_continuous hk).measurable.comp hm).aestronglyMeasurable, lc,
    ← Ioc_union_Ioi_eq_Ioi hM, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have z : ∫⁻ t in Ioi M, μ {a | t < Y a} * ENNReal.ofReal (k t) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun t (ht : M < t) => by
      have : {a | t < Y a} = ∅ := by
        ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        linarith [hYM a]
      simp [this])]
    simp
  have e : ∫⁻ t in Ioc 0 M, μ {a | t < Y a} * ENNReal.ofReal (k t) =
      ∫⁻ t in Ioc 0 M, ENNReal.ofReal (k t * surv μ Y t) := by
    refine setLIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
    rw [ENNReal.ofReal_mul (hk0 t), surv, ofReal_measureReal, mul_comm]
  rw [z, add_zero, e, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => mul_nonneg (hk0 t) (surv_nonneg t)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      (fun t _ => mul_nonneg (hk0 t) (surv_nonneg t))), intervalIntegral.integral_of_le hM]

/-- the key inequality: for an allocation, `Σ_i ∫ k P(X_i>t) ≥ ∫ k P(X>t)` -/
theorem sum_weighted_ge (hk : Antitone k) (hk0 : ∀ t, 0 ≤ k t) {n : ℕ} {X : Ω → ℝ}
    {Y : Fin n → Ω → ℝ} (hY : IsAlloc X Y) {M : ℝ} (hM : 0 ≤ M) (hXM : ∀ ω, X ω ≤ M) :
    ∫ t in (0:ℝ)..M, k t * surv μ X t ≤ ∑ i, ∫ t in (0:ℝ)..M, k t * surv μ (Y i) t := by
  obtain ⟨hm, hnn, hsum⟩ := hY
  have hYM : ∀ i ω, Y i ω ≤ M := fun i ω => by
    have := Finset.single_le_sum (fun j _ => hnn j ω) (Finset.mem_univ i)
    rw [hsum ω] at this; linarith [hXM ω]
  have hXm : Measurable X := by
    have : X = fun ω => ∑ i, Y i ω := funext fun ω => (hsum ω).symm
    rw [this]; exact Finset.measurable_sum _ (fun i _ => hm i)
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => by rw [← hsum ω]; exact Finset.sum_nonneg (fun i _ => hnn i ω)
  rw [← wlayer hk hk0 hXm hX0 hM hXM]
  simp_rw [← wlayer (μ := μ) hk hk0 (hm _) (hnn _) hM (hYM _)]
  rw [← integral_finsetSum _ (fun i _ => K_integrable hk hk0 (hm i) (hnn i) (hYM i))]
  refine integral_mono (K_integrable hk hk0 hXm hX0 hXM)
    (integrable_finsetSum _ (fun i _ => K_integrable hk hk0 (hm i) (hnn i) (hYM i))) (fun ω => ?_)
  simp only
  rw [← hsum ω]
  exact K_sum hk _ _ (fun i => hnn i ω)

end layer

/-! ## The formula `□^n h (s) = n h(s/n)` -/

section box
variable {n : ℕ} {h f : ℝ → ℝ}

/-- standing hypotheses on the convex minorant `f` -/
structure GoodMinorant (n : ℕ) (h f : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Icc 0 1) f
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  zero : f 0 = 0
  le : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ h x
  eq : ∀ x ∈ Icc (0:ℝ) (1 / n), f x = h x

lemma div_mem (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    s / n ∈ Icc (0:ℝ) (1 / n) ∧ s / n ∈ Ico (0:ℝ) 1 ∧ s / n ∈ Icc (0:ℝ) 1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have h1 : s / n ≤ 1 / n := div_le_div_of_nonneg_right hs.2 hnp.le
  have h2 : 1 / (n:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
  have h0 : 0 ≤ s / n := div_nonneg hs.1 hnp.le
  exact ⟨⟨h0, h1⟩, ⟨h0, by linarith⟩, ⟨h0, by linarith⟩⟩

theorem boxn_eq (hn : 2 ≤ n) (hf : GoodMinorant n h f) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    boxn n h s = n * h (s / n) := by
  have hnp : (0:ℝ) < n := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  obtain ⟨hA, hB, hC⟩ := div_mem hn hs
  apply IsLeast.csInf_eq
  refine ⟨⟨fun _ => s / n, fun _ => hC, ?_, ?_⟩, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  · simp [Finset.sum_const, nsmul_eq_mul]
  · rintro v ⟨x, hx, hxs, rfl⟩
    have tan := fun i => tangent hf.convex hf.nonneg hf.zero hB (hx i)
    have h1 : ∑ i, (f (s / n) + kap f (s / n) * (x i - s / n)) ≤ ∑ i, h (x i) :=
      Finset.sum_le_sum (fun i _ => (tan i).trans (hf.le _ (hx i)))
    have h2 : ∑ i, (f (s / n) + kap f (s / n) * (x i - s / n)) = n * f (s / n) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hxs]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    rw [← hf.eq _ hA]; linarith

lemma boxn_zero (hn : 2 ≤ n) (hf : GoodMinorant n h f) : boxn n h 0 = 0 := by
  rw [boxn_eq hn hf ⟨le_rfl, zero_le_one⟩, zero_div, ← hf.eq 0 ⟨le_rfl, by positivity⟩, hf.zero,
    mul_zero]

end box

/-! ## The lower bound (any probability space) -/

section lower
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {h f : ℝ → ℝ}

/-- **Lower bound.** Every allocation of a bounded `X ≥ 0` costs at least `ρ_{□^n h}(X)`. -/
theorem lower_bound (hn : 2 ≤ n) (hw : IsWeight h) (hf : GoodMinorant n h f) {X : Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hXM : ∀ ω, X ω ≤ M) {Y : Fin n → Ω → ℝ} (hY : IsAlloc X Y) :
    rho μ (boxn n h) X ≤ ∑ i, rho μ h (Y i) := by
  have hnp : (0:ℝ) < n := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have hYM : ∀ i ω, Y i ω ≤ M := fun i ω => by
    have := Finset.single_le_sum (fun j _ => hY.2.1 j ω) (Finset.mem_univ i)
    rw [hY.2.2 ω] at this; linarith [hXM ω]
  set S := surv μ X
  have hSm := fun t => div_mem hn (surv_mem (μ := μ) (Y := X) t)
  set k : ℝ → ℝ := fun t => kap f (S t / n)
  have hfm := mono_of_convex hf.convex hf.nonneg hf.zero
  have hk : Antitone k := fun a b hab =>
    kap_mono hf.convex hf.nonneg hf.zero (hSm b).2.1 (hSm a).2.1
      (div_le_div_of_nonneg_right (surv_antitone X hab) hnp.le)
  have hk0 : ∀ t, 0 ≤ k t := fun t => kap_nonneg hf.convex hf.nonneg hf.zero (hSm t).2.1
  have hF : Antitone fun t => f (S t / n) := fun a b hab =>
    hfm (hSm b).2.2 (hSm a).2.2 (div_le_div_of_nonneg_right (surv_antitone X hab) hnp.le)
  have hkT : ∀ Z : Ω → ℝ, Antitone fun t => k t * surv μ Z t := fun Z a b hab =>
    mul_le_mul (hk hab) (surv_antitone Z hab) (surv_nonneg _) (hk0 a)
  -- ρ_g(X) = n ∫ f(S/n)
  have hg : rho μ (boxn n h) X = n * ∫ t in (0:ℝ)..M, f (S t / n) := by
    rw [rho_eq_interval (boxn_zero hn hf) hM hXM, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [boxn_eq hn hf (surv_mem t), hf.eq _ (hSm t).1]
  -- each agent
  have hi : ∀ i, (∫ t in (0:ℝ)..M, f (S t / n)) + (∫ t in (0:ℝ)..M, k t * surv μ (Y i) t)
      - (∫ t in (0:ℝ)..M, k t * S t) / n ≤ rho μ h (Y i) := by
    intro i
    rw [rho_eq_interval hw.zero hM (hYM i)]
    have i1 := hF.intervalIntegrable (μ := volume) (a := 0) (b := M)
    have i2 := (hkT (Y i)).intervalIntegrable (μ := volume) (a := 0) (b := M)
    have i3 := ((hkT X).intervalIntegrable (μ := volume) (a := 0) (b := M)).div_const (n:ℝ)
    have := intervalIntegral.integral_mono_on hM ((i1.add i2).sub i3)
      (wsurv_antitone hw (Y i)).intervalIntegrable (fun t _ => by
        have tan := tangent hf.convex hf.nonneg hf.zero (hSm t).2.1 (surv_mem (μ := μ) (Y := Y i) t)
        have := hf.le _ (surv_mem (μ := μ) (Y := Y i) t)
        have e : k t * (surv μ (Y i) t - S t / n) = k t * surv μ (Y i) t - k t * S t / n := by ring
        linarith)
    rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_div] at this
    exact this
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hK := sum_weighted_ge (μ := μ) hk hk0 hY hM hXM
  have e : (n:ℝ) * ((∫ t in (0:ℝ)..M, k t * S t) / n) = ∫ t in (0:ℝ)..M, k t * S t := by
    field_simp
  rw [hg]
  linarith

end lower

/-! ## Attainment (enough randomness) -/

section upper
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {h f : ℝ → ℝ}

/-- **Attainment.** If `A_1,…,A_n` partition `Ω` and `P({X>t} ∩ A_i) = P(X>t)/n` (an agent chosen with
equal probabilities independently of `X`), then `X_i = X 1_{A_i}` is an allocation of cost
`ρ_{□^n h}(X)`. -/
theorem attained_of_partition (hn : 2 ≤ n) (hf : GoodMinorant n h f) {X : Ω → ℝ}
    (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) {A : Fin n → Set Ω} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise fun i j => Disjoint (A i) (A j)) (hAc : ∀ ω, ∃ i, ω ∈ A i)
    (hAp : ∀ i, ∀ t, 0 < t → μ.real ({ω | t < X ω} ∩ A i) = μ.real {ω | t < X ω} / n) :
    IsAlloc X (fun i => (A i).indicator X) ∧
      ∑ i, rho μ h ((A i).indicator X) = rho μ (boxn n h) X := by
  refine ⟨⟨fun i => hXm.indicator (hAm i), fun i ω => Set.indicator_nonneg (fun ω _ => hX0 ω) ω,
    fun ω => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := hAc ω
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      have : ω ∉ A j := Set.disjoint_left.1 (hAd (Ne.symm hj)) hi
      simp [this]
    · simp
  have hT : ∀ i, ∀ t ∈ Ioi (0:ℝ), surv μ ((A i).indicator X) t = surv μ X t / n := by
    intro i t ht
    have : {ω | t < (A i).indicator X ω} = {ω | t < X ω} ∩ A i := by
      ext ω
      by_cases hω : ω ∈ A i
      · simp [hω]
      · simp only [mem_ofPred_eq, indicator_of_notMem hω, mem_inter_iff, hω, and_false, iff_false,
          not_lt]
        exact (mem_Ioi.1 ht).le
    unfold surv; rw [this, hAp i t ht]
  have hr : ∀ i, rho μ h ((A i).indicator X) = ∫ t in Ioi (0:ℝ), h (surv μ X t / n) := fun i =>
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hT i t ht])
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold rho
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  rw [boxn_eq hn hf (surv_mem t)]

/-- index of the cell of `[0,1)` containing `u` (clamped into `{0,…,n-1}`) -/
noncomputable def cell (n : ℕ) (u : ℝ) : ℕ := min (⌊(n:ℝ) * u⌋₊) (n - 1)

lemma measurable_cell (n : ℕ) : Measurable (cell n) :=
  (Nat.measurable_floor.comp (measurable_const.mul measurable_id)).min measurable_const

lemma cell_preimage (hn : 2 ≤ n) (i : Fin n) :
    Ico (0:ℝ) 1 ∩ cell n ⁻¹' {(i:ℕ)} = Ico ((i:ℝ) / n) (((i:ℝ) + 1) / n) := by
  have hnp : (0:ℝ) < n := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have hi := i.isLt
  ext u
  simp only [mem_inter_iff, mem_Ico, mem_preimage, mem_singleton_iff, cell]
  constructor
  · rintro ⟨⟨hu0, hu1⟩, hc⟩
    have hfl : ⌊(n:ℝ) * u⌋₊ < n := by
      rw [Nat.floor_lt (by positivity)]; nlinarith
    rw [min_eq_left (by omega)] at hc
    have h1 := Nat.floor_le (show 0 ≤ (n:ℝ) * u by positivity)
    have h2 := Nat.lt_floor_add_one ((n:ℝ) * u)
    rw [hc] at h1 h2
    constructor
    · rw [div_le_iff₀ hnp]; linarith
    · rw [lt_div_iff₀ hnp]; linarith
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ hnp] at h1
    rw [lt_div_iff₀ hnp] at h2
    have hi1 : (i:ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hu0 : 0 ≤ u := by
      by_contra hneg; push_neg at hneg
      have : (0:ℝ) ≤ i := by positivity
      nlinarith
    refine ⟨⟨hu0, by nlinarith⟩, ?_⟩
    have hfl : ⌊(n:ℝ) * u⌋₊ = i := by
      rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
    rw [hfl, min_eq_left (by omega)]

/-- a uniform `U` independent of `X` yields the partition used in `attained_of_partition` -/
theorem partition_of_uniform (hn : 2 ≤ n) {X U : Ω → ℝ} (hXm : Measurable X) (hUm : Measurable U)
    (hind : ProbabilityTheory.IndepFun X U μ) (hU : μ.map U = volume.restrict (Ico 0 1)) :
    ∃ A : Fin n → Set Ω, (∀ i, MeasurableSet (A i)) ∧ (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      (∀ ω, ∃ i, ω ∈ A i) ∧
      ∀ i, ∀ t, μ.real ({ω | t < X ω} ∩ A i) = μ.real {ω | t < X ω} / n := by
  have hnp : (0:ℝ) < n := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  refine ⟨fun i => U ⁻¹' (cell n ⁻¹' {(i:ℕ)}), fun i => hUm (measurable_cell n (measurableSet_singleton _)),
    fun i j hij => ?_, fun ω => ?_, fun i t => ?_⟩
  · refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
    simp only [mem_preimage, mem_singleton_iff] at h1 h2
    exact Fin.ext (h1.symm.trans h2)
  · refine ⟨⟨cell n (U ω), ?_⟩, rfl⟩
    have : n - 1 < n := by omega
    exact lt_of_le_of_lt (min_le_right _ _) this
  · have hmeas : MeasurableSet (cell n ⁻¹' {(i:ℕ)}) := measurable_cell n (measurableSet_singleton _)
    have hU1 : μ (U ⁻¹' (cell n ⁻¹' {(i:ℕ)})) = ENNReal.ofReal (1 / n) := by
      rw [← Measure.map_apply hUm hmeas, hU, Measure.restrict_apply hmeas, inter_comm,
        cell_preimage hn i, Real.volume_Ico]
      congr 1; field_simp; ring
    have hset : {ω | t < X ω} = X ⁻¹' Ioi t := rfl
    have := hind.measure_inter_preimage_eq_mul (Ioi t) (cell n ⁻¹' {(i:ℕ)}) measurableSet_Ioi hmeas
    rw [hset, measureReal_def, this, hU1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      measureReal_def]
    ring

end upper

/-! ## The identity -/

section identity
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ} {h : ℝ → ℝ}

/-- the hypotheses on `h` give a good convex minorant: the convex envelope itself -/
lemma goodMinorant_env (hn : 2 ≤ n) (hw : IsWeight h)
    (henv : ∀ s ∈ Icc (0:ℝ) (1 / n), convEnv h s = h s) : GoodMinorant n h (convEnv h) := by
  have h1n : (0:ℝ) ∈ Icc (0:ℝ) (1 / n) := ⟨le_rfl, by positivity⟩
  refine ⟨convEnv_convex hw, fun x hx => convEnv_nonneg hw hx, ?_, fun x hx => convEnv_le hw hx,
    henv⟩
  rw [henv 0 h1n, hw.zero]

/-- **eq:layer:cex (ii), lower bound and attainment from a partition.** -/
theorem identity_of_partition (hn : 2 ≤ n) (hw : IsWeight h)
    (henv : ∀ s ∈ Icc (0:ℝ) (1 / n), convEnv h s = h s)
    {X : Ω → ℝ} {M : ℝ} (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M)
    {A : Fin n → Set Ω} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise fun i j => Disjoint (A i) (A j)) (hAc : ∀ ω, ∃ i, ω ∈ A i)
    (hAp : ∀ i, ∀ t, 0 < t → μ.real ({ω | t < X ω} ∩ A i) = μ.real {ω | t < X ω} / n) :
    IsLeast (costs μ n h X) (rho μ (boxn n h) X) := by
  have hf := goodMinorant_env hn hw henv
  have hXM' : ∀ ω, X ω ≤ max M 0 := fun ω => (hXM ω).trans (le_max_left _ _)
  obtain ⟨ha, hc⟩ := attained_of_partition (μ := μ) hn hf hXm hX0 hAm hAd hAc hAp
  exact ⟨⟨_, ha, hc.symm⟩, by rintro v ⟨Y, hY, rfl⟩; exact lower_bound hn hw hf (le_max_right M 0) hXM' hY⟩

/-- **eq:layer:cex (ii).** Let `n ≥ 2`, `h ∈ H` equal to its convex envelope on `[0,1/n]`, `X` bounded,
`X ≥ 0`, and let the space carry a uniform `U` independent of `X`. Then the least cost of an allocation
of `X` among `n` agents with distortion `h` is `ρ_{□^n h}(X)` (and it is attained). -/
theorem identity (hn : 2 ≤ n) (hw : IsWeight h)
    (henv : ∀ s ∈ Icc (0:ℝ) (1 / n), convEnv h s = h s)
    {X U : Ω → ℝ} {M : ℝ} (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M)
    (hUm : Measurable U) (hind : ProbabilityTheory.IndepFun X U μ)
    (hU : μ.map U = volume.restrict (Ico 0 1)) :
    IsLeast (costs μ n h X) (rho μ (boxn n h) X) := by
  obtain ⟨A, hAm, hAd, hAc, hAp⟩ := partition_of_uniform hn hXm hUm hind hU
  exact identity_of_partition hn hw henv hXm hX0 hXM hAm hAd hAc (fun i t _ => hAp i t)

/-- the same, as the equality `□^n ρ_h(X) = ρ_{□^n h}(X)` of the infimum -/
theorem identity_sInf (hn : 2 ≤ n) (hw : IsWeight h)
    (henv : ∀ s ∈ Icc (0:ℝ) (1 / n), convEnv h s = h s)
    {X U : Ω → ℝ} {M : ℝ} (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω) (hXM : ∀ ω, X ω ≤ M)
    (hUm : Measurable U) (hind : ProbabilityTheory.IndepFun X U μ)
    (hU : μ.map U = volume.restrict (Ico 0 1)) :
    boxRho μ n h X = rho μ (boxn n h) X :=
  (identity hn hw henv hXm hX0 hXM hUm hind hU).csInf_eq

/-- the lower bound alone, on any probability space -/
theorem lower (hn : 2 ≤ n) (hw : IsWeight h)
    (henv : ∀ s ∈ Icc (0:ℝ) (1 / n), convEnv h s = h s)
    {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hXM : ∀ ω, X ω ≤ M) {Y : Fin n → Ω → ℝ} (hY : IsAlloc X Y) :
    rho μ (boxn n h) X ≤ ∑ i, rho μ h (Y i) :=
  lower_bound hn hw (goodMinorant_env hn hw henv) hM hXM hY

end identity

end LayerCexII

#print axioms LayerCexII.convEnv_greatest
#print axioms LayerCexII.boxn_eq
#print axioms LayerCexII.lower
#print axioms LayerCexII.attained_of_partition
#print axioms LayerCexII.partition_of_uniform
#print axioms LayerCexII.identity
#print axioms LayerCexII.identity_sInf
