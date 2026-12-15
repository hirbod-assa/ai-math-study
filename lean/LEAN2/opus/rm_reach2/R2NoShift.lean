/-
# rm:prud:reach, second sentence (no-shift obstruction), general bounded laws

Definitions used (laws are Borel measures on ℝ):
* `BddSupp μ`  : `μ` is concentrated on some `[-R, R]`.
* `SqStep μ ν` : the ⊑-step. Some coupling `γ` of `μ` and `ν` (a probability measure on ℝ×ℝ,
  the joint law of `(V, W)`) has `E[W - V] ≥ 0` and `E[(V - c)_+ (W - V)] ≥ 0` for all `c`.
  (The claim also asks the source law to be simple; we drop that requirement, which only
  enlarges the set of chains, so the statement proved here is stronger.)
* `IcxStep μ ν`: increasing-convex-order step, `∫ ψ dμ ≤ ∫ ψ dν` for every convex
  non-decreasing `ψ` (asked only when both integrals exist; for bounded laws every convex
  `ψ` is continuous, hence integrable, so this is the claim's definition).
* Balanced: equal first and second moments.

Main result `RMPrudReach2.balanced_no_chain`: a finite chain of such steps through
probability laws with bounded support, whose end laws are balanced, is constant at the ends.
Corollary `RMPrudReach2.balanced_unreachable`: for balanced `F ≠ G` no chain reaches `G`.

Invariant: `Phi μ t = ∫ ((x - t)_+)^2 dμ`, non-decreasing along every step, for every `t`.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Group.Bounded

open MeasureTheory Set Filter Topology

namespace RMPrudReach2

noncomputable section

/-- squared stop-loss kernel `((x - t)_+)^2` -/
def sq (t x : ℝ) : ℝ := (max (x - t) 0) ^ 2

/-- `Phi μ t = E_μ ((X - t)_+)^2` -/
def Phi (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, sq t x ∂μ

def BddSupp (μ : Measure ℝ) : Prop := ∃ R : ℝ, ∀ᵐ x ∂μ, |x| ≤ R

/-- the ⊑-step, through the joint law of `(V, W)` -/
def SqStep (μ ν : Measure ℝ) : Prop :=
  ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
    0 ≤ ∫ p, (p.2 - p.1) ∂γ ∧ ∀ c : ℝ, 0 ≤ ∫ p, max (p.1 - c) 0 * (p.2 - p.1) ∂γ

/-- the increasing-convex-order step -/
def IcxStep (μ ν : Measure ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ConvexOn ℝ univ ψ → Monotone ψ → Integrable ψ μ → Integrable ψ ν →
    ∫ x, ψ x ∂μ ≤ ∫ x, ψ x ∂ν

/-! ### pointwise facts -/

theorem continuous_sq (t : ℝ) : Continuous (sq t) := by
  unfold sq; fun_prop

theorem sq_tangent (t v w : ℝ) : sq t v + 2 * (max (v - t) 0 * (w - v)) ≤ sq t w := by
  unfold sq
  rcases le_total (v - t) 0 with h1 | h1 <;> rcases le_total (w - t) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;>
    nlinarith [sq_nonneg (w - v), sq_nonneg (w - t), sq_nonneg (v - t)]

theorem sq_identity (t v w : ℝ) (hv : t ≤ v) (hw : t ≤ w) :
    sq t w - sq t v - 2 * (max (v - t) 0 * (w - v)) = (w - v) ^ 2 := by
  unfold sq
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring

theorem convexOn_of_tangent {f d : ℝ → ℝ} (h : ∀ x y, f x + d x * (y - x) ≤ f y) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  have e1 := mul_le_mul_of_nonneg_left (h (a * x + (1 - a) * y) x) ha
  have e2 := mul_le_mul_of_nonneg_left (h (a * x + (1 - a) * y) y) hb
  have key : a * (f (a * x + (1 - a) * y) + d (a * x + (1 - a) * y) * (x - (a * x + (1 - a) * y)))
      + (1 - a) * (f (a * x + (1 - a) * y) + d (a * x + (1 - a) * y) *
        (y - (a * x + (1 - a) * y))) = f (a * x + (1 - a) * y) := by ring
  linarith

theorem sq_convex (t : ℝ) : ConvexOn ℝ univ (sq t) :=
  convexOn_of_tangent (d := fun v => 2 * max (v - t) 0) (fun v w => by
    have := sq_tangent t v w; linarith)

theorem sq_mono (t : ℝ) : Monotone (sq t) := by
  intro x y hxy
  unfold sq
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2

/-- `((x-c)_+)^2 - ((x-t)_+)^2` for `c ≤ t` -/
def psi2 (c t x : ℝ) : ℝ := sq c x - sq t x

theorem psi2_tangent {c t : ℝ} (hct : c ≤ t) (x y : ℝ) :
    psi2 c t x + (2 * max (x - c) 0 - 2 * max (x - t) 0) * (y - x) ≤ psi2 c t y := by
  unfold psi2 sq
  rcases le_total (x - c) 0 with h1 | h1 <;> rcases le_total (x - t) 0 with h2 | h2 <;>
    rcases le_total (y - c) 0 with h3 | h3 <;> rcases le_total (y - t) 0 with h4 | h4 <;>
    simp only [max_eq_left, max_eq_right, h1, h2, h3, h4] <;>
    nlinarith [sq_nonneg (y - x), sq_nonneg (y - c), sq_nonneg (x - c), sq_nonneg (y - t),
      sq_nonneg (x - t)]

theorem psi2_convex {c t : ℝ} (hct : c ≤ t) : ConvexOn ℝ univ (psi2 c t) :=
  convexOn_of_tangent (psi2_tangent hct)

theorem psi2_mono {c t : ℝ} (hct : c ≤ t) : Monotone (psi2 c t) := by
  intro x y hxy
  unfold psi2 sq
  rcases le_total (x - c) 0 with h1 | h1 <;> rcases le_total (x - t) 0 with h2 | h2 <;>
    rcases le_total (y - c) 0 with h3 | h3 <;> rcases le_total (y - t) 0 with h4 | h4 <;>
    simp only [max_eq_left, max_eq_right, h1, h2, h3, h4] <;> nlinarith

/-! ### integrability -/

theorem integrable_of_cont {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Continuous f) {K : Set α}
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  filter_upwards [hμ] with x hx using hC x hx

theorem integrable_bdd {μ : Measure ℝ} [IsFiniteMeasure μ] (hb : BddSupp μ) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f μ := by
  obtain ⟨R, hR⟩ := hb
  refine integrable_of_cont hf (isCompact_Icc (a := -R) (b := R)) ?_
  filter_upwards [hR] with x hx using abs_le.mp hx

theorem coupling_box {γ : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (h1 : γ.map Prod.fst = μ)
    (h2 : γ.map Prod.snd = ν) (hμ : BddSupp μ) (hν : BddSupp ν) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ᵐ p ∂γ, p ∈ K := by
  obtain ⟨R1, hR1⟩ := hμ
  obtain ⟨R2, hR2⟩ := hν
  refine ⟨Icc (-R1) R1 ×ˢ Icc (-R2) R2, isCompact_Icc.prod isCompact_Icc, ?_⟩
  have a1 : ∀ᵐ p ∂γ, |p.1| ≤ R1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact hR1)
  have a2 : ∀ᵐ p ∂γ, |p.2| ≤ R2 :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [h2]; exact hR2)
  filter_upwards [a1, a2] with p hp1 hp2
  exact ⟨abs_le.mp hp1, abs_le.mp hp2⟩

/-! ### monotonicity of `Phi` along steps -/

theorem phi_fst {γ : Measure (ℝ × ℝ)} {μ : Measure ℝ} (h1 : γ.map Prod.fst = μ) (t : ℝ) :
    Phi μ t = ∫ p, sq t p.1 ∂γ := by
  rw [Phi, ← h1, integral_map measurable_fst.aemeasurable
    (continuous_sq t).aestronglyMeasurable]

theorem phi_snd {γ : Measure (ℝ × ℝ)} {ν : Measure ℝ} (h2 : γ.map Prod.snd = ν) (t : ℝ) :
    Phi ν t = ∫ p, sq t p.2 ∂γ := by
  rw [Phi, ← h2, integral_map measurable_snd.aemeasurable
    (continuous_sq t).aestronglyMeasurable]

theorem sqStep_mono {μ ν : Measure ℝ} (hμ : BddSupp μ) (hν : BddSupp ν) (h : SqStep μ ν)
    (t : ℝ) : Phi μ t ≤ Phi ν t := by
  obtain ⟨γ, hγ, h1, h2, -, hc⟩ := h
  obtain ⟨K, hK, hγK⟩ := coupling_box h1 h2 hμ hν
  rw [phi_fst h1, phi_snd h2]
  have i1 : Integrable (fun p : ℝ × ℝ => sq t p.1) γ :=
    integrable_of_cont ((continuous_sq t).comp continuous_fst) hK hγK
  have i2 : Integrable (fun p : ℝ × ℝ => sq t p.2) γ :=
    integrable_of_cont ((continuous_sq t).comp continuous_snd) hK hγK
  have i3 : Integrable (fun p : ℝ × ℝ => max (p.1 - t) 0 * (p.2 - p.1)) γ :=
    integrable_of_cont (by fun_prop) hK hγK
  have hmono : ∫ p, (sq t p.1 + 2 * (max (p.1 - t) 0 * (p.2 - p.1))) ∂γ ≤ ∫ p, sq t p.2 ∂γ :=
    integral_mono (i1.add (i3.const_mul 2)) i2 (fun p => sq_tangent t p.1 p.2)
  rw [integral_add i1 (i3.const_mul 2), integral_const_mul] at hmono
  have := hc t
  linarith

theorem icxStep_mono {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : BddSupp μ) (hν : BddSupp ν) (h : IcxStep μ ν) (t : ℝ) : Phi μ t ≤ Phi ν t :=
  h (sq t) (sq_convex t) (sq_mono t) (integrable_bdd hμ (continuous_sq t))
    (integrable_bdd hν (continuous_sq t))

/-! ### the invariant below the support is fixed by the first two moments -/

theorem phi_moments {μ : Measure ℝ} [IsProbabilityMeasure μ] (hb : BddSupp μ) {t : ℝ}
    (ht : ∀ᵐ x ∂μ, t ≤ x) :
    Phi μ t = ∫ x, x ^ 2 ∂μ - 2 * t * ∫ x, x ∂μ + t ^ 2 := by
  have e : Phi μ t = ∫ x, (x ^ 2 - 2 * t * x + t ^ 2) ∂μ := by
    unfold Phi
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp only [sq, max_eq_left (sub_nonneg.mpr hx)]; ring
  have j1 : Integrable (fun x : ℝ => x ^ 2) μ := integrable_bdd hb (by fun_prop)
  have j2 : Integrable (fun x : ℝ => 2 * t * x) μ := integrable_bdd hb (by fun_prop)
  have j3 : Integrable (fun x : ℝ => x ^ 2 - 2 * t * x) μ := j1.sub j2
  rw [e, integral_add j3 (integrable_const _), integral_sub j1 j2,
    integral_const_mul]
  simp

/-! ### strictness at each step -/

theorem sqStep_eq {μ ν : Measure ℝ} (hμ : BddSupp μ) (hν : BddSupp ν) (h : SqStep μ ν)
    {c : ℝ} (hcμ : ∀ᵐ x ∂μ, c ≤ x) (hcν : ∀ᵐ x ∂ν, c ≤ x) (hΦ : Phi μ c = Phi ν c) :
    μ = ν := by
  obtain ⟨γ, hγ, h1, h2, -, hc⟩ := h
  obtain ⟨K, hK, hγK⟩ := coupling_box h1 h2 hμ hν
  have hΦ' := hΦ
  rw [phi_fst h1, phi_snd h2] at hΦ'
  have i1 : Integrable (fun p : ℝ × ℝ => sq c p.1) γ :=
    integrable_of_cont ((continuous_sq c).comp continuous_fst) hK hγK
  have i2 : Integrable (fun p : ℝ × ℝ => sq c p.2) γ :=
    integrable_of_cont ((continuous_sq c).comp continuous_snd) hK hγK
  have i3 : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0 * (p.2 - p.1)) γ :=
    integrable_of_cont (by fun_prop) hK hγK
  have i4 : Integrable (fun p : ℝ × ℝ => (p.2 - p.1) ^ 2) γ :=
    integrable_of_cont (by fun_prop) hK hγK
  have a1 : ∀ᵐ p ∂γ, c ≤ p.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact hcμ)
  have a2 : ∀ᵐ p ∂γ, c ≤ p.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [h2]; exact hcν)
  have e : ∫ p, (p.2 - p.1) ^ 2 ∂γ =
      ∫ p, (sq c p.2 - sq c p.1 - 2 * (max (p.1 - c) 0 * (p.2 - p.1))) ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [a1, a2] with p hp1 hp2
    exact (sq_identity c p.1 p.2 hp1 hp2).symm
  have i5 : Integrable (fun p : ℝ × ℝ => sq c p.2 - sq c p.1) γ := i2.sub i1
  have i6 : Integrable (fun p : ℝ × ℝ => 2 * (max (p.1 - c) 0 * (p.2 - p.1))) γ :=
    i3.const_mul 2
  rw [integral_sub i5 i6, integral_sub i2 i1, integral_const_mul] at e
  have hz : ∫ p, (p.2 - p.1) ^ 2 ∂γ = 0 := by
    have := hc c
    have h0 : 0 ≤ ∫ p, (p.2 - p.1) ^ 2 ∂γ := integral_nonneg (fun p => sq_nonneg _)
    linarith
  rw [integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) i4] at hz
  have hae : (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[γ] Prod.fst := by
    filter_upwards [hz] with p hp
    simp only [Pi.zero_apply] at hp
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hp
    linarith
  rw [← h1, ← h2]
  exact (Measure.map_congr hae).symm

theorem icxStep_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : BddSupp μ) (hν : BddSupp ν) (h : IcxStep μ ν) {c : ℝ}
    (hΦ : ∀ t ≤ c, Phi μ t = Phi ν t) (t : ℝ) : Phi μ t = Phi ν t := by
  rcases le_total t c with htc | hct
  · exact hΦ t htc
  · refine le_antisymm (icxStep_mono hμ hν h t) ?_
    have hp := h (psi2 c t) (psi2_convex hct) (psi2_mono hct)
      (integrable_bdd hμ ((continuous_sq c).sub (continuous_sq t)))
      (integrable_bdd hν ((continuous_sq c).sub (continuous_sq t)))
    simp only [psi2] at hp
    rw [integral_sub (integrable_bdd hμ (continuous_sq c)) (integrable_bdd hμ (continuous_sq t)),
      integral_sub (integrable_bdd hν (continuous_sq c)) (integrable_bdd hν (continuous_sq t))]
      at hp
    have := hΦ c le_rfl
    unfold Phi at this ⊢
    linarith

/-! ### `Phi` determines the law -/

/-- second difference of `sq`, tends to the indicator of `[a, ∞)` -/
def gfun (a h x : ℝ) : ℝ := (sq (a - 2 * h) x - 2 * sq (a - h) x + sq a x) / (2 * h ^ 2)

theorem gfun_bounds (a : ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ gfun a h x ∧ gfun a h x ≤ 1 := by
  have hd : 0 < 2 * h ^ 2 := by positivity
  unfold gfun
  rw [div_le_one hd]
  refine ⟨div_nonneg ?_ hd.le, ?_⟩ <;> unfold sq <;>
  rcases le_total (x - (a - 2 * h)) 0 with h1 | h1 <;>
    rcases le_total (x - (a - h)) 0 with h2 | h2 <;>
    rcases le_total (x - a) 0 with h3 | h3 <;>
    simp only [max_eq_left, max_eq_right, h1, h2, h3] <;> nlinarith

theorem gfun_one (a : ℝ) {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : a ≤ x) : gfun a h x = 1 := by
  have hd : 0 < 2 * h ^ 2 := by positivity
  unfold gfun sq
  rw [div_eq_one_iff_eq hd.ne', max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

theorem gfun_zero (a : ℝ) {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x ≤ a - 2 * h) : gfun a h x = 0 := by
  unfold gfun sq
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  simp

theorem continuous_gfun (a h : ℝ) : Continuous (gfun a h) := by
  unfold gfun
  exact ((((continuous_sq _).sub (continuous_const.mul (continuous_sq _))).add
    (continuous_sq _))).div_const _

theorem integral_gfun {μ : Measure ℝ} [IsFiniteMeasure μ] (hb : BddSupp μ) (a h : ℝ) :
    ∫ x, gfun a h x ∂μ = (Phi μ (a - 2 * h) - 2 * Phi μ (a - h) + Phi μ a) / (2 * h ^ 2) := by
  unfold gfun Phi
  have k1 : Integrable (fun x => sq (a - 2 * h) x) μ := integrable_bdd hb (continuous_sq _)
  have k2 : Integrable (fun x => 2 * sq (a - h) x) μ :=
    (integrable_bdd hb (continuous_sq _)).const_mul 2
  have k3 : Integrable (fun x => sq a x) μ := integrable_bdd hb (continuous_sq _)
  have k4 : Integrable (fun x => sq (a - 2 * h) x - 2 * sq (a - h) x) μ := k1.sub k2
  rw [integral_div, integral_add k4 k3, integral_sub k1 k2, integral_const_mul]

theorem tendsto_gfun {μ : Measure ℝ} [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun n : ℕ => ∫ x, gfun a (1 / ((n : ℝ) + 1)) x ∂μ) atTop
      (𝓝 (μ.real (Ici a))) := by
  rw [← integral_indicator_one measurableSet_Ici]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (continuous_gfun _ _).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine Eventually.of_forall (fun x => ?_)
    have := gfun_bounds a (h := 1 / ((n : ℝ) + 1)) (by positivity) x
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  · refine Eventually.of_forall (fun x => ?_)
    rcases le_or_gt a x with hx | hx
    · have hi : (Ici a).indicator (1 : ℝ → ℝ) x = 1 := by
        simp [indicator_of_mem (show x ∈ Ici a from hx)]
      rw [hi]
      refine tendsto_const_nhds.congr (fun n => ?_)
      exact (gfun_one a (by positivity) hx).symm
    · have hi : (Ici a).indicator (1 : ℝ → ℝ) x = 0 :=
        indicator_of_notMem (show x ∉ Ici a from fun h => absurd (mem_Ici.mp h) (not_le.mpr hx)) _
      rw [hi]
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (a - x))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hax : 0 < a - x := by linarith
      have hn' : (2 / (a - x)) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h2 : 2 * (1 / ((n : ℝ) + 1)) ≤ a - x := by
        rw [div_lt_iff₀ hax] at hn'
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      exact (gfun_zero a (by positivity) (by linarith)).symm

theorem phi_injective {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : BddSupp μ) (hν : BddSupp ν) (h : ∀ t, Phi μ t = Phi ν t) : μ = ν := by
  refine Measure.ext_of_Ici μ ν (fun a => ?_)
  have e : (fun n : ℕ => ∫ x, gfun a (1 / ((n : ℝ) + 1)) x ∂μ) =
      fun n : ℕ => ∫ x, gfun a (1 / ((n : ℝ) + 1)) x ∂ν := by
    funext n
    rw [integral_gfun hμ, integral_gfun hν, h, h, h]
  have l1 := tendsto_gfun (μ := μ) a
  have l2 := tendsto_gfun (μ := ν) a
  rw [e] at l1
  have hreal := tendsto_nhds_unique l1 l2
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

theorem icxStep_eq_law {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : BddSupp μ) (hν : BddSupp ν) (h : IcxStep μ ν) {c : ℝ}
    (hΦ : ∀ t ≤ c, Phi μ t = Phi ν t) : μ = ν :=
  phi_injective hμ hν (icxStep_eq hμ hν h hΦ)

/-! ### chains -/

theorem common_bound (L : ℕ → Measure ℝ) (N : ℕ) (hb : ∀ k ≤ N, BddSupp (L k)) :
    ∃ R : ℝ, ∀ k ≤ N, ∀ᵐ x ∂(L k), |x| ≤ R := by
  induction N with
  | zero =>
      obtain ⟨R, hR⟩ := hb 0 le_rfl
      exact ⟨R, fun k hk => by rw [Nat.le_zero.mp hk]; exact hR⟩
  | succ N ih =>
      obtain ⟨R, hR⟩ := ih (fun k hk => hb k (hk.trans (Nat.le_succ N)))
      obtain ⟨S, hS⟩ := hb (N + 1) le_rfl
      refine ⟨max R S, fun k hk => ?_⟩
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · filter_upwards [hR k (Nat.lt_succ_iff.mp hk')] with x hx using hx.trans (le_max_left _ _)
      · rw [le_antisymm hk hk']
        filter_upwards [hS] with x hx using hx.trans (le_max_right _ _)

/-- **No-shift obstruction.** A finite chain of ⊑-steps and increasing-convex-order steps
through probability laws with bounded support, whose end laws have equal first and second
moments, has equal end laws. -/
theorem balanced_no_chain (L : ℕ → Measure ℝ) (N : ℕ)
    (hprob : ∀ k ≤ N, IsProbabilityMeasure (L k)) (hbdd : ∀ k ≤ N, BddSupp (L k))
    (hstep : ∀ k < N, SqStep (L k) (L (k + 1)) ∨ IcxStep (L k) (L (k + 1)))
    (hmean : ∫ x, x ∂(L 0) = ∫ x, x ∂(L N))
    (hsecond : ∫ x, x ^ 2 ∂(L 0) = ∫ x, x ^ 2 ∂(L N)) : L 0 = L N := by
  obtain ⟨R, hR⟩ := common_bound L N hbdd
  have below : ∀ t ≤ -R, ∀ k ≤ N, ∀ᵐ x ∂(L k), t ≤ x := by
    intro t ht k hk
    filter_upwards [hR k hk] with x hx
    linarith [neg_abs_le x, abs_le.mp hx]
  -- monotonicity along the chain
  have smono : ∀ k < N, ∀ t, Phi (L k) t ≤ Phi (L (k + 1)) t := by
    intro k hk t
    have := hprob k hk.le
    have := hprob (k + 1) hk
    rcases hstep k hk with hs | hs
    · exact sqStep_mono (hbdd k hk.le) (hbdd (k + 1) hk) hs t
    · exact icxStep_mono (hbdd k hk.le) (hbdd (k + 1) hk) hs t
  have hm : ∀ t, Monotone (fun k : ℕ => Phi (L (min k N)) t) := by
    intro t
    apply monotone_nat_of_le_succ
    intro k
    by_cases hk : k < N
    · simp only [min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk)]
      exact smono k hk t
    · have hkn := Nat.le_of_not_gt hk
      simp only [min_eq_right hkn, min_eq_right (hkn.trans (Nat.le_succ k))]
      exact le_rfl
  -- the two ends agree below the supports
  have hends : ∀ t ≤ -R, Phi (L 0) t = Phi (L N) t := by
    intro t ht
    have := hprob 0 (Nat.zero_le N)
    have := hprob N le_rfl
    rw [phi_moments (hbdd 0 (Nat.zero_le N)) (below t ht 0 (Nat.zero_le N)),
      phi_moments (hbdd N le_rfl) (below t ht N le_rfl), hmean, hsecond]
  have hconst : ∀ t ≤ -R, ∀ k ≤ N, Phi (L k) t = Phi (L 0) t := by
    intro t ht k hk
    have h₁ := hm t (Nat.zero_le k)
    have h₂ := hm t hk
    simp only [min_eq_left (Nat.zero_le N), min_eq_left hk, min_self] at h₁ h₂
    exact le_antisymm (h₂.trans_eq (hends t ht).symm) h₁
  have hsame : ∀ k < N, L k = L (k + 1) := by
    intro k hk
    have := hprob k hk.le
    have := hprob (k + 1) hk
    have hΦ : ∀ t ≤ -R, Phi (L k) t = Phi (L (k + 1)) t := fun t ht => by
      rw [hconst t ht k hk.le, hconst t ht (k + 1) hk]
    rcases hstep k hk with hs | hs
    · exact sqStep_eq (hbdd k hk.le) (hbdd (k + 1) hk) hs (below (-R) le_rfl k hk.le)
        (below (-R) le_rfl (k + 1) hk) (hΦ (-R) le_rfl)
    · exact icxStep_eq_law (hbdd k hk.le) (hbdd (k + 1) hk) hs hΦ
  have hlast : ∀ k, k ≤ N → L 0 = L k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_succ_le hk)).trans (hsame k (Nat.lt_of_succ_le hk))
  exact hlast N le_rfl

/-- Second sentence of `rm:prud:reach`: for a balanced pair `F ≠ G` of laws with bounded
support (in particular simple laws) no finite chain of ⊑-steps and
increasing-convex-order steps leads from `F` to `G`. -/
theorem balanced_unreachable (F G : Measure ℝ)
    (hmean : ∫ x, x ∂F = ∫ x, x ∂G) (hsecond : ∫ x, x ^ 2 ∂F = ∫ x, x ^ 2 ∂G) (hne : F ≠ G) :
    ¬ ∃ (L : ℕ → Measure ℝ) (N : ℕ), L 0 = F ∧ L N = G ∧
      (∀ k ≤ N, IsProbabilityMeasure (L k)) ∧ (∀ k ≤ N, BddSupp (L k)) ∧
      (∀ k < N, SqStep (L k) (L (k + 1)) ∨ IcxStep (L k) (L (k + 1))) := by
  rintro ⟨L, N, h0, hN, hp, hb, hs⟩
  subst h0 hN
  exact hne (balanced_no_chain L N hp hb hs hmean hsecond)

/-! ### building blocks for the first sentence (constructive part, partial) -/

/-- A non-negative constant shift is a ⊑-step (used in the last step of the chain). -/
theorem shift_step (μ : Measure ℝ) [IsProbabilityMeasure μ] {d : ℝ} (hd : 0 ≤ d) :
    SqStep μ (μ.map (· + d)) := by
  have hf : Measurable (fun x : ℝ => (x, x + d)) := by fun_prop
  refine ⟨μ.map (fun x : ℝ => (x, x + d)), inferInstance, ?_, ?_,
    ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hf]
    rfl
  · rw [integral_map hf.aemeasurable (by fun_prop)]
    exact integral_nonneg (fun x => by simp [hd])
  · intro c
    rw [integral_map hf.aemeasurable (by fun_prop)]
    exact integral_nonneg (fun x => by
      simp only [add_sub_cancel_left]; exact mul_nonneg (le_max_right _ _) hd)

/-- Finite test (Lemma `rmP:prud:step`): when `V` takes values in a finite set `S`, the
condition for all `c` follows from `E H ≥ 0` and the conditions at the values `c ∈ S`. -/
theorem sqStep_of_finite_test {μ ν : Measure ℝ} (hμ : BddSupp μ) (hν : BddSupp ν)
    (γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure γ] (h1 : γ.map Prod.fst = μ)
    (h2 : γ.map Prod.snd = ν) (S : Finset ℝ) (hS : ∀ᵐ p ∂γ, p.1 ∈ S)
    (hmean : 0 ≤ ∫ p, (p.2 - p.1) ∂γ)
    (hat : ∀ v ∈ S, 0 ≤ ∫ p, max (p.1 - v) 0 * (p.2 - p.1) ∂γ) : SqStep μ ν := by
  obtain ⟨K, hK, hγK⟩ := coupling_box h1 h2 hμ hν
  have iH : Integrable (fun p : ℝ × ℝ => p.2 - p.1) γ :=
    integrable_of_cont (by fun_prop) hK hγK
  have iM : ∀ v : ℝ, Integrable (fun p : ℝ × ℝ => max (p.1 - v) 0 * (p.2 - p.1)) γ :=
    fun v => integrable_of_cont (by fun_prop) hK hγK
  refine ⟨γ, inferInstance, h1, h2, hmean, fun c => ?_⟩
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ∀ᵐ p ∂γ, False := by
      filter_upwards [hS] with p hp
      simp [hne] at hp
    have h0 := measure_univ (μ := γ)
    rw [ae_iff] at this
    simp at this
  set v1 := S.min' hSne
  rcases le_or_gt c v1 with hc | hc
  · -- below all values: `(V - c)_+ = (V - v1)_+ + (v1 - c)`
    have e : ∫ p, max (p.1 - c) 0 * (p.2 - p.1) ∂γ =
        ∫ p, (max (p.1 - v1) 0 * (p.2 - p.1) + (v1 - c) * (p.2 - p.1)) ∂γ := by
      refine integral_congr_ae ?_
      filter_upwards [hS] with p hp
      have hv : v1 ≤ p.1 := S.min'_le _ hp
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    rw [e, integral_add (iM v1) (iH.const_mul _), integral_const_mul]
    have := hat v1 (S.min'_mem hSne)
    have : 0 ≤ (v1 - c) * ∫ p, (p.2 - p.1) ∂γ := mul_nonneg (by linarith) hmean
    linarith
  · set Sb := S.filter (fun v => c < v)
    by_cases hb : Sb.Nonempty
    · set Sa := S.filter (fun v => v ≤ c)
      have ha : Sa.Nonempty := ⟨v1, Finset.mem_filter.mpr ⟨S.min'_mem hSne, hc.le⟩⟩
      set a := Sa.max' ha
      set b := Sb.min' hb
      have haS : a ∈ S := (Finset.mem_filter.mp (Sa.max'_mem ha)).1
      have hac : a ≤ c := (Finset.mem_filter.mp (Sa.max'_mem ha)).2
      have hbS : b ∈ S := (Finset.mem_filter.mp (Sb.min'_mem hb)).1
      have hcb : c < b := (Finset.mem_filter.mp (Sb.min'_mem hb)).2
      have hab : a < b := lt_of_le_of_lt hac hcb
      set θ := (b - c) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : 0 ≤ 1 - θ := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hθc : θ * a + (1 - θ) * b = c := by
        simp only [θ]; field_simp; ring
      have e : ∫ p, max (p.1 - c) 0 * (p.2 - p.1) ∂γ =
          ∫ p, (θ * (max (p.1 - a) 0 * (p.2 - p.1)) +
            (1 - θ) * (max (p.1 - b) 0 * (p.2 - p.1))) ∂γ := by
        refine integral_congr_ae ?_
        filter_upwards [hS] with p hp
        rcases le_or_gt p.1 c with hpc | hpc
        · have hpa : p.1 ≤ a := Sa.le_max' _ (Finset.mem_filter.mpr ⟨hp, hpc⟩)
          rw [max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith)]; ring
        · have hpb : b ≤ p.1 := Sb.min'_le _ (Finset.mem_filter.mpr ⟨hp, hpc⟩)
          rw [max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith)]
          have : p.1 - c = θ * (p.1 - a) + (1 - θ) * (p.1 - b) := by linarith
          rw [this]; ring
      rw [e, integral_add ((iM a).const_mul _) ((iM b).const_mul _), integral_const_mul,
        integral_const_mul]
      exact add_nonneg (mul_nonneg hθ0 (hat a haS)) (mul_nonneg hθ1 (hat b hbS))
    · -- above all values: the integrand vanishes
      have e : ∫ p, max (p.1 - c) 0 * (p.2 - p.1) ∂γ = ∫ p, (0 : ℝ) ∂γ := by
        refine integral_congr_ae ?_
        filter_upwards [hS] with p hp
        have : p.1 ≤ c := by
          by_contra hpc
          exact hb ⟨p.1, Finset.mem_filter.mpr ⟨hp, lt_of_not_ge hpc⟩⟩
        rw [max_eq_right (by linarith)]; ring
      rw [e, integral_zero]

end

end RMPrudReach2

#print axioms RMPrudReach2.balanced_no_chain
#print axioms RMPrudReach2.balanced_unreachable
#print axioms RMPrudReach2.shift_step
#print axioms RMPrudReach2.sqStep_of_finite_test
