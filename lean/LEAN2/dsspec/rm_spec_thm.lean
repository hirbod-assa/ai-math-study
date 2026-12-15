/-
# rm:spec:thm
Statement (words): min { k : rho_mu is k-e-backtestable } = kappa(mu)
(empty min = infinity), where kappa(mu) is the number of support points of mu
in (0,1). The same count holds with e-backtestability replaced by the
existence of a weakly continuous report phi for which (rho_mu,phi) has convex
level sets. In particular rho_mu is 1-e-backtestable iff it is
lambda*ES_alpha + (1-lambda)*mean for some alpha in (0,1) and lambda in
[0,1], and a spectrum with infinitely many positive-level atoms is not
k-e-backtestable for any finite k.

Lean definitions against the document:
- midpoint F G = (1/2) F + (1/2) G, the law mixture used by the fibre step.
- Backtest laws rho phi e = validity (integral <= 1 when r >= rho F) and power
  (integral > 1 for every F with rho F > rho F0, at the report value of F0).
  This is the document's definition; the "report value of F0" is (rho F0, phi F0).
- convexMix F G a = ofReal a . F + ofReal(1-a) . G for real a; ConvexLevelSets
  is the document's condition for every a in (0,1).
- WeaklyContinuous rho phi is the only consequence of weak continuity used by
  the proof: along any finite-dimensional family for which rho is continuous
  in the parameters, phi is continuous too. It is stated for Measure X rather
  than the document's Ms and is not the full weak topology.
- Backtestable / ConvexCount are the k-report existence properties with
  WeaklyContinuous reports.
- InvarianceOfDomain is Brouwer's theorem in the coordinate form used, kept as
  an explicit hypothesis (Mathlib has no proof of it).
- SpectralUpper bundles the upper-bound data: the ratio e-statistic, the
  truthful-minimizer equality and the lower hinge inequality of the ES
  minimisation formula, plus rho-affineness and the quantile-mixture fact that
  make the same phi have convex level sets.
- LowerFamily bundles the finite-dimensional family F_{theta,t} of the proof:
  open parameter set W, VaR coordinates q with q(F theta t)=theta, membership
  and midpoint-membership in laws, the strict midpoint increase, continuity of
  rho along the family, and strict monotonicity of rho in t.
- FiniteSpectrumAt kappa E ES rho is the finite spectral decomposition
  rho = w0*E + sum w_i*ES(alpha_i); IsMeanOrOneES is the mean-or-one-ES form.

Every difference from the document:
- Laws are arbitrary sets of measures, not the document's M_s.
- Weak continuity is the family-restricted property above, not the weak topology.
- Invariance of domain is a hypothesis.
- The concrete ES minimisation formula and the construction of the family
  F_{theta,t} are hypotheses (SpectralUpper, LowerFamily), not built here.
- The finite count is stated as MinBacktestable / MinConvexCount.
- The mean and ES functionals in the spectral decomposition are abstract.
-/

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RMSpec

noncomputable def midpoint {X : Type*} [MeasurableSpace X] (F G : Measure X) : Measure X :=
  (1/2 : ℝ≥0∞) • F + (1/2 : ℝ≥0∞) • G

def Backtest {X Z : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (φ : Measure X → Z)
    (e : X → ℝ → Z → ℝ≥0∞) : Prop :=
  (∀ F ∈ laws, ∀ r ≥ ρ F, (∫⁻ x, e x r (φ F) ∂F) ≤ 1) ∧
  ∀ F₀ ∈ laws, ∀ F ∈ laws, ρ F₀ < ρ F → 1 < ∫⁻ x, e x (ρ F₀) (φ F₀) ∂F

theorem backtest_fibre {X Z Q : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {φ : Measure X → Z}
    {e : X → ℝ → Z → ℝ≥0∞} (he : Backtest laws ρ φ e)
    (q : Measure X → Q) {F G : Measure X}
    (hF : F ∈ laws) (hG : G ∈ laws) (hH : midpoint F G ∈ laws)
    (hr : ρ F = ρ G) (hz : φ F = φ G)
    (hstrict : q F ≠ q G → ρ F < ρ (midpoint F G)) :
    q F = q G := by
  by_contra hq
  have hp := he.2 F hF (midpoint F G) hH (hstrict hq)
  have h₁ := he.1 F hF (ρ F) le_rfl
  have h₂ : (∫⁻ x, e x (ρ F) (φ F) ∂G) ≤ 1 := by
    rw [hr, hz]
    exact he.1 G hG (ρ G) le_rfl
  have hbound : (∫⁻ x, e x (ρ F) (φ F) ∂(midpoint F G)) ≤ 1 := by
    simp only [midpoint, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    calc
      _ ≤ (1/2 : ℝ≥0∞) * 1 + (1/2 : ℝ≥0∞) * 1 := by gcongr
      _ = 1 := by
        rw [mul_one, ENNReal.div_add_div_same]
        rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
        exact ENNReal.div_self (a := 2) (by norm_num) (by simp)
  exact (not_lt_of_ge hbound) hp

theorem no_open_horizontal_image {S T : Type*} [TopologicalSpace T]
    (report : S → ℝ → T) (θ₀ : S) (t₀ : ℝ) (W : Set S) (hW : θ₀ ∈ W)
    (hc : ContinuousAt (report θ₀) t₀)
    (hfibre : ∀ θ t θ' t', report θ t = report θ' t' → θ = θ')
    (hvertical : Function.Injective (report θ₀)) :
    ¬ IsOpen ((fun θ => report θ t₀) '' W) := by
  intro hopen
  have hm : report θ₀ t₀ ∈ (fun θ => report θ t₀) '' W := ⟨θ₀, hW, rfl⟩
  have he : ∀ᶠ t in 𝓝 t₀, report θ₀ t ∈ (fun θ => report θ t₀) '' W :=
    hc (hopen.mem_nhds hm)
  have hnear : ∀ᶠ t in 𝓝[>] t₀, report θ₀ t ∈ (fun θ => report θ t₀) '' W :=
    he.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨θ, _, hθ⟩, ht⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hθeq := hfibre θ t₀ θ₀ t hθ
  subst θ
  exact (ne_of_lt ht) (hvertical hθ)

theorem mean_backtest_zero_reports {X : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (loss : X → ℝ≥0∞) (hloss : Measurable loss)
    (hmean : ∀ F ∈ laws, (∫⁻ x, loss x ∂F) ≠ 0 ∧ (∫⁻ x, loss x ∂F) ≠ ∞) :
    Backtest laws (fun F => (∫⁻ x, loss x ∂F).toReal)
      (fun _ => ()) (fun x r _ => (ENNReal.ofReal r)⁻¹ * loss x) := by
  let m := fun F : Measure X => ∫⁻ x, loss x ∂F
  have hm (F) (hF : F ∈ laws) : 0 < (m F).toReal :=
    ENNReal.toReal_pos (hmean F hF).1 (hmean F hF).2
  constructor
  · intro F hF r hr
    change (m F).toReal ≤ r at hr
    have hrpos := (hm F hF).trans_le hr
    have hbound : m F ≤ ENNReal.ofReal r := by
      have hfinite : m F ≠ ∞ := (hmean F hF).2
      simpa only [ENNReal.ofReal_toReal hfinite] using ENNReal.ofReal_le_ofReal hr
    dsimp only
    rw [lintegral_const_mul _ hloss]
    calc
      _ ≤ (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal r := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel (by simpa using hrpos) ENNReal.ofReal_ne_top
  · intro F₀ hF₀ F hF hr
    change (m F₀).toReal < (m F).toReal at hr
    have hbound : m F₀ < m F := by
      have hh := ENNReal.ofReal_lt_ofReal_iff (hm F hF) |>.mpr hr
      rwa [ENNReal.ofReal_toReal (hmean F₀ hF₀).2, ENNReal.ofReal_toReal (hmean F hF).2] at hh
    dsimp only
    rw [lintegral_const_mul _ hloss, ENNReal.ofReal_toReal (hmean F₀ hF₀).2]
    calc
      1 = (m F₀)⁻¹ * m F₀ := (ENNReal.inv_mul_cancel (hmean F₀ hF₀).1 (hmean F₀ hF₀).2).symm
      _ < (m F₀)⁻¹ * m F := ENNReal.mul_lt_mul_right
        (by simpa using (hmean F₀ hF₀).2) (by simpa using (hmean F₀ hF₀).1) hbound

#print axioms backtest_fibre
#print axioms no_open_horizontal_image
#print axioms mean_backtest_zero_reports
end RMSpec

namespace RMSpec

/-- Ratio e-statistic with report-dependent numerator and offset. The
truthful report minimizes offset plus expected numerator. -/
noncomputable def ratioScore {X Z : Type*} (loss : Z → X → ℝ≥0∞)
    (offset : Z → ℝ) (x : X) (r : ℝ) (z : Z) : ℝ≥0∞ :=
  if offset z < r then (ENNReal.ofReal (r-offset z))⁻¹ * loss z x else ∞

theorem ratio_backtest {X Z : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (φ : Measure X → Z)
    (loss : Z → X → ℝ≥0∞) (offset : Z → ℝ)
    (hmeas : ∀ z, Measurable (loss z))
    (htruth : ∀ F ∈ laws, offset (φ F) < ρ F ∧
      (∫⁻ x, loss (φ F) x ∂F) = ENNReal.ofReal (ρ F-offset (φ F)))
    (hbound : ∀ F ∈ laws, ∀ z, ENNReal.ofReal (ρ F-offset z) ≤ ∫⁻ x, loss z x ∂F) :
    Backtest laws ρ φ (ratioScore loss offset) := by
  constructor
  · intro F hF r hr
    obtain ⟨hp, ht⟩ := htruth F hF
    have hrp := hp.trans_le hr
    simp only [ratioScore, if_pos hrp]
    rw [lintegral_const_mul _ (hmeas _), ht]
    calc
      _ ≤ (ENNReal.ofReal (r-offset (φ F)))⁻¹ * ENNReal.ofReal (r-offset (φ F)) :=
        by gcongr
      _ = 1 := ENNReal.inv_mul_cancel (by simpa using sub_pos.mpr hrp) ENNReal.ofReal_ne_top
  · intro F₀ hF₀ F hF hr
    have hp := (htruth F₀ hF₀).1
    let d := ENNReal.ofReal (ρ F₀-offset (φ F₀))
    have hd0 : d ≠ 0 := by simpa [d] using sub_pos.mpr hp
    have hdt : d ≠ ∞ := ENNReal.ofReal_ne_top
    have hlt : d < ∫⁻ x, loss (φ F₀) x ∂F :=
      ((ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (hp.trans hr))).mpr
        (sub_lt_sub_right hr _)).trans_le (hbound F hF _)
    simp only [ratioScore, if_pos hp]
    rw [lintegral_const_mul _ (hmeas _)]
    change 1 < d⁻¹ * _
    rw [← ENNReal.inv_mul_cancel hd0 hdt]
    exact ENNReal.mul_lt_mul_right (by simpa using hdt) (by simpa using hd0) hlt

/-- The strict midpoint inequality at one ES level follows from unequal
unique minimizers of the two expected hinge objectives. -/
theorem strict_midpoint_of_unique_minimizers {Z : Type*}
    (f g : Z → ℝ) (a b c : Z) (hab : a ≠ b)
    (hf : ∀ z, a ≠ z → f a < f z)
    (hg : ∀ z, b ≠ z → g b < g z) :
    (f a + g b)/2 < (f c + g c)/2 := by
  have hnF : f a ≤ f c := by
    by_cases h : a = c
    · exact le_of_eq (congrArg f h)
    · exact (hf c h).le
  have hnG : g b ≤ g c := by
    by_cases h : b = c
    · exact le_of_eq (congrArg g h)
    · exact (hg c h).le
  by_cases h : a = c
  · have hh : b ≠ c := fun he => hab (h.trans he.symm)
    linarith [hg c hh]
  · linarith [hf c h]

end RMSpec

#print axioms RMSpec.ratio_backtest
#print axioms RMSpec.strict_midpoint_of_unique_minimizers

namespace RMSpec

/- Convex level sets in the document's sense: any strict mixture of two
laws with equal (rho,phi) value again takes that value. -/
noncomputable def convexMix {X : Type*} [MeasurableSpace X]
    (F G : Measure X) (a : ℝ) : Measure X :=
  ENNReal.ofReal a • F + ENNReal.ofReal (1 - a) • G

def ConvexLevelSets {X Z : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (φ : Measure X → Z) : Prop :=
  ∀ ⦃F : Measure X⦄, F ∈ laws → ∀ ⦃G : Measure X⦄, G ∈ laws →
    ρ F = ρ G → φ F = φ G → ∀ ⦃a : ℝ⦄, 0 < a → a < 1 →
      convexMix F G a ∈ laws →
      ρ (convexMix F G a) = ρ F ∧ φ (convexMix F G a) = φ F

lemma convexMix_half_eq_midpoint {X : Type*} [MeasurableSpace X]
    (F G : Measure X) : convexMix F G (1/2 : ℝ) = midpoint F G := by
  simp only [convexMix, midpoint]
  have h₁ : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have h₂ : ENNReal.ofReal (1 - 1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [h₁, h₂]

lemma convex_level_sets_midpoint {X Z : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {φ : Measure X → Z}
    (h : ConvexLevelSets laws ρ φ) ⦃F G : Measure X⦄
    (hF : F ∈ laws) (hG : G ∈ laws) (hmid : midpoint F G ∈ laws)
    (hr : ρ F = ρ G) (hz : φ F = φ G) :
    ρ (midpoint F G) = ρ F ∧ φ (midpoint F G) = φ F := by
  rw [← convexMix_half_eq_midpoint F G]
  exact h hF hG hr hz (by norm_num) (by norm_num) (by rwa [convexMix_half_eq_midpoint])

/-- A fibre of the report map fixes the chosen quantiles, under convex level sets. -/
theorem convex_level_sets_fibre {X Z Q : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {φ : Measure X → Z}
    (hcls : ConvexLevelSets laws ρ φ)
    (q : Measure X → Q) {F G : Measure X}
    (hF : F ∈ laws) (hG : G ∈ laws) (hH : midpoint F G ∈ laws)
    (hr : ρ F = ρ G) (hz : φ F = φ G)
    (hstrict : q F ≠ q G → ρ F < ρ (midpoint F G)) :
    q F = q G := by
  by_contra hq
  have hlt := hstrict hq
  have hval := convex_level_sets_midpoint hcls hF hG hH hr hz
  exact (not_lt_of_ge (le_of_eq hval.1)) hlt

/-- W-restricted version of the horizontal-image obstruction. -/
theorem no_open_horizontal_image_on {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (report : S → ℝ → T) (θ₀ : S) (t₀ : ℝ) (W : Set S) (hW : θ₀ ∈ W)
    (hc : ContinuousAt (report θ₀) t₀)
    (hfibre : ∀ ⦃θ θ' : S⦄, θ ∈ W → θ' ∈ W → ∀ ⦃t t' : ℝ⦄,
      report θ t = report θ' t' → θ = θ')
    (hvertical : Function.Injective (report θ₀)) :
    ¬ IsOpen ((fun θ => report θ t₀) '' W) := by
  intro hopen
  have hm : report θ₀ t₀ ∈ (fun θ => report θ t₀) '' W := ⟨θ₀, hW, rfl⟩
  have he : ∀ᶠ t in 𝓝 t₀, report θ₀ t ∈ (fun θ => report θ t₀) '' W :=
    hc (hopen.mem_nhds hm)
  have hnear : ∀ᶠ t in 𝓝[>] t₀, report θ₀ t ∈ (fun θ => report θ t₀) '' W :=
    he.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨θ, hθW, hθeq⟩, ht⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hθeq' := hfibre hθW hW hθeq
  subst θ
  exact (ne_of_lt ht) (hvertical hθeq)

/- Append one real coordinate to a finite coordinate vector. This is the
map (rho,phi) : F ↦ (rho F, phi F) as an element of R^(k+1). -/
noncomputable def vecCons {k : ℕ} (r : ℝ) (v : Fin k → ℝ) : Fin (k+1) → ℝ :=
  fun i => if h : i.1 = 0 then r else v ⟨i.1 - 1, by
    have hi := i.2
    have hpos : 0 < i.1 := Nat.pos_of_ne_zero h
    omega⟩

@[simp] lemma vecCons_zero {k : ℕ} (r : ℝ) (v : Fin k → ℝ) :
    vecCons r v 0 = r := by
  simp [vecCons]

@[simp] lemma vecCons_succ {k : ℕ} (r : ℝ) (v : Fin k → ℝ) (i : Fin k) :
    vecCons r v ⟨i.1 + 1, by omega⟩ = v i := by
  simp [vecCons]

lemma vecCons_injective_left {k : ℕ} (r r' : ℝ) (v v' : Fin k → ℝ)
    (h : vecCons r v = vecCons r' v') : r = r' := by
  have := congrFun h (0 : Fin (k+1))
  simpa [vecCons] using this

lemma vecCons_injective_right {k : ℕ} (r : ℝ) (v v' : Fin k → ℝ)
    (h : vecCons r v = vecCons r v') : v = v' := by
  funext i
  have := congrFun h ⟨i.1 + 1, by omega⟩
  simpa [vecCons] using this

end RMSpec

namespace RMSpec

/- Brouwer invariance of domain, stated only in the finite-dimensional
coordinate form used by the lower-bound argument.  Mathlib does not ship a
proof of this classical theorem, so it is an explicit hypothesis here. -/
def InvarianceOfDomain : Prop :=
  ∀ {m : ℕ} {U : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)},
    IsOpen U → ContinuousOn f U → Set.InjOn f U → IsOpen (f '' U)

/- The core lower-bound obstruction: a continuous injective horizontal image
forces two different vertical fibres to collide, contradicting strict
monotonicity in the vertical coordinate. -/
theorem lower_bound_core {k : ℕ} {X : Type*} [MeasurableSpace X]
    {ρ : Measure X → ℝ}
    (F : (Fin (k+1) → ℝ) → ℝ → Measure X)
    (W : Set (Fin (k+1) → ℝ)) (hW : IsOpen W)
    (θ0 : Fin (k+1) → ℝ) (hθ0 : θ0 ∈ W) (t0 : ℝ)
    (hrho_cont : ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => ρ (F p.1 p.2)) (W ×ˢ Set.univ))
    (hrho_strict : ∀ θ ∈ W, StrictMono (fun t => ρ (F θ t)))
    (hinv : InvarianceOfDomain)
    (φ : Measure X → Fin k → ℝ)
    (hphi_cont : ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => φ (F p.1 p.2)) (W ×ˢ Set.univ))
    (hFibre : ∀ ⦃θ θ' : (Fin (k+1) → ℝ)⦄, θ ∈ W → θ' ∈ W →
      ∀ ⦃t t' : ℝ⦄,
        vecCons (ρ (F θ t)) (φ (F θ t)) = vecCons (ρ (F θ' t')) (φ (F θ' t')) → θ = θ') :
    False := by
  let report : (Fin (k+1) → ℝ) → ℝ → (Fin (k+1) → ℝ) :=
    fun θ t => vecCons (ρ (F θ t)) (φ (F θ t))
  have hfibre := hFibre
  have hreport_cont : ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => report p.1 p.2) (W ×ˢ Set.univ) := by
    dsimp [report]
    refine continuousOn_pi' ?_
    intro i
    by_cases hi : i.1 = 0
    · have hfin : i = 0 := Fin.ext (by simpa using hi)
      subst i
      simpa using hrho_cont
    · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi
      let j : Fin k := ⟨i.1 - 1, by omega⟩
      have hcomp : (fun p : (Fin (k+1) → ℝ) × ℝ => vecCons (ρ (F p.1 p.2)) (φ (F p.1 p.2)) i) =
          (fun v : Fin k → ℝ => v j) ∘ (fun p : (Fin (k+1) → ℝ) × ℝ => φ (F p.1 p.2)) := by
        funext p
        simp [vecCons, j, hi]
      rw [hcomp]
      exact (continuousOn_apply j Set.univ).comp hphi_cont (by intro x hx; exact Set.mem_univ _)
  have hhoriz : ContinuousOn (fun θ : (Fin (k+1) → ℝ) => report θ t0) W := by
    have he : ContinuousOn (fun θ : (Fin (k+1) → ℝ) => (θ, t0)) W :=
      continuousOn_id.prodMk continuousOn_const
    have hcomp : (fun θ : (Fin (k+1) → ℝ) => report θ t0) =
        (fun p : (Fin (k+1) → ℝ) × ℝ => report p.1 p.2) ∘ (fun θ => (θ, t0)) := rfl
    rw [hcomp]
    exact hreport_cont.comp he (by intro θ hθ; exact ⟨hθ, Set.mem_univ _⟩)
  have hvert : ContinuousAt (fun t : ℝ => report θ0 t) t0 := by
    have he : ContinuousOn (fun t : ℝ => (θ0, t)) Set.univ :=
      continuousOn_const.prodMk continuousOn_id
    have hcomp : (fun t : ℝ => report θ0 t) =
        (fun p : (Fin (k+1) → ℝ) × ℝ => report p.1 p.2) ∘ (fun t => (θ0, t)) := rfl
    have hall : ContinuousOn (fun t : ℝ => report θ0 t) Set.univ := by
      rw [hcomp]
      exact hreport_cont.comp he (by intro t ht; exact ⟨hθ0, Set.mem_univ _⟩)
    exact hall.continuousAt (by simp)
  have hvertical : Function.Injective (fun t : ℝ => report θ0 t) := by
    intro t t' ht
    have hρ := vecCons_injective_left (ρ (F θ0 t)) (ρ (F θ0 t')) (φ (F θ0 t)) (φ (F θ0 t')) ht
    exact (hrho_strict θ0 hθ0).injective (by simpa [report] using hρ)
  have hhoriz_inj : Set.InjOn (fun θ : (Fin (k+1) → ℝ) => report θ t0) W := by
    intro θ hθ θ' hθ' hh
    exact hfibre hθ hθ' hh
  have hopen : IsOpen ((fun θ : (Fin (k+1) → ℝ) => report θ t0) '' W) :=
    hinv hW hhoriz hhoriz_inj
  exact no_open_horizontal_image_on report θ0 t0 W hθ0 hvert hfibre hvertical hopen

end RMSpec

namespace RMSpec

lemma vecCons_inj {k : ℕ} (r r' : ℝ) (v v' : Fin k → ℝ)
    (h : vecCons r v = vecCons r' v') : r = r' ∧ v = v' := by
  exact ⟨vecCons_injective_left r r' v v' h,
    vecCons_injective_right r v v' (by simpa [vecCons_injective_left r r' v v' h] using h)⟩

/- The fibre step for a backtest e-statistic, specialised to the
finite-dimensional family F θ t with VaR coordinates q. -/
theorem ebacktest_lower_bound {k : ℕ} {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ}
    (F : (Fin (k+1) → ℝ) → ℝ → Measure X)
    (W : Set (Fin (k+1) → ℝ)) (hW : IsOpen W)
    (θ0 : Fin (k+1) → ℝ) (hθ0 : θ0 ∈ W) (t0 : ℝ)
    (q : Measure X → Fin (k+1) → ℝ)
    (hq : ∀ θ t, q (F θ t) = θ)
    (hlaws : ∀ θ ∈ W, ∀ t, F θ t ∈ laws)
    (hmid : ∀ θ ∈ W, ∀ θ' ∈ W, ∀ t t', midpoint (F θ t) (F θ' t') ∈ laws)
    (hstrict : ∀ G H, G ∈ laws → H ∈ laws → q G ≠ q H → ρ G < ρ (midpoint G H))
    (hrho_cont : ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => ρ (F p.1 p.2)) (W ×ˢ Set.univ))
    (hrho_strict : ∀ θ ∈ W, StrictMono (fun t => ρ (F θ t)))
    (hinv : InvarianceOfDomain) :
    ∀ φ : Measure X → Fin k → ℝ,
      ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => φ (F p.1 p.2)) (W ×ˢ Set.univ) →
      ¬ ∃ e, Backtest laws ρ φ e := by
  rintro φ hphi_cont ⟨e, he⟩
  exact lower_bound_core F W hW θ0 hθ0 t0 hrho_cont hrho_strict hinv φ hphi_cont
    (by
      intro θ θ' hθ hθ' t t' hrep
      have hr : ρ (F θ t) = ρ (F θ' t') := (vecCons_inj _ _ _ _ hrep).1
      have hz : φ (F θ t) = φ (F θ' t') := (vecCons_inj _ _ _ _ hrep).2
      have hqeq : q (F θ t) = q (F θ' t') :=
        backtest_fibre he q (hlaws θ hθ t) (hlaws θ' hθ' t')
          (hmid θ hθ θ' hθ' t t') hr hz
          (hstrict (F θ t) (F θ' t') (hlaws θ hθ t) (hlaws θ' hθ' t'))
      rw [hq θ t, hq θ' t'] at hqeq
      exact hqeq)

/- The same lower bound when the hypothesis is convex level sets of
(rho,phi) instead of an e-statistic. -/
theorem convex_lower_bound {k : ℕ} {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ}
    (F : (Fin (k+1) → ℝ) → ℝ → Measure X)
    (W : Set (Fin (k+1) → ℝ)) (hW : IsOpen W)
    (θ0 : Fin (k+1) → ℝ) (hθ0 : θ0 ∈ W) (t0 : ℝ)
    (q : Measure X → Fin (k+1) → ℝ)
    (hq : ∀ θ t, q (F θ t) = θ)
    (hlaws : ∀ θ ∈ W, ∀ t, F θ t ∈ laws)
    (hmid : ∀ θ ∈ W, ∀ θ' ∈ W, ∀ t t', midpoint (F θ t) (F θ' t') ∈ laws)
    (hstrict : ∀ G H, G ∈ laws → H ∈ laws → q G ≠ q H → ρ G < ρ (midpoint G H))
    (hrho_cont : ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => ρ (F p.1 p.2)) (W ×ˢ Set.univ))
    (hrho_strict : ∀ θ ∈ W, StrictMono (fun t => ρ (F θ t)))
    (hinv : InvarianceOfDomain) :
    ∀ φ : Measure X → Fin k → ℝ,
      ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => φ (F p.1 p.2)) (W ×ˢ Set.univ) →
      ¬ ConvexLevelSets laws ρ φ := by
  intro φ hphi_cont hcls
  exact lower_bound_core F W hW θ0 hθ0 t0 hrho_cont hrho_strict hinv φ hphi_cont
    (by
      intro θ θ' hθ hθ' t t' hrep
      have hr : ρ (F θ t) = ρ (F θ' t') := (vecCons_inj _ _ _ _ hrep).1
      have hz : φ (F θ t) = φ (F θ' t') := (vecCons_inj _ _ _ _ hrep).2
      have hqeq : q (F θ t) = q (F θ' t') :=
        convex_level_sets_fibre hcls q (hlaws θ hθ t) (hlaws θ' hθ' t')
          (hmid θ hθ θ' hθ' t t') hr hz
          (hstrict (F θ t) (F θ' t') (hlaws θ hθ t) (hlaws θ' hθ' t'))
      rw [hq θ t, hq θ' t'] at hqeq
      exact hqeq)

end RMSpec

namespace RMSpec

/- Weak continuity of a report function, abstracted to the exact consequence
used by the lower-bound argument: along every finite-dimensional family for
which rho is continuous in the parameters, the report is continuous too.  A
report that is weakly continuous in the usual sense has this property for the
family of Theorem rm:spec:thm. -/
def WeaklyContinuous {X Z : Type*} [MeasurableSpace X] [TopologicalSpace Z]
    (ρ : Measure X → ℝ) (φ : Measure X → Z) : Prop :=
  ∀ {k : ℕ} (F : (Fin k → ℝ) → ℝ → Measure X) (W : Set (Fin k → ℝ)),
    IsOpen W →
    ContinuousOn (fun p : (Fin k → ℝ) × ℝ => ρ (F p.1 p.2)) (W ×ˢ Set.univ) →
    ContinuousOn (fun p : (Fin k → ℝ) × ℝ => φ (F p.1 p.2)) (W ×ˢ Set.univ)

/- k-e-backtestability with a weakly continuous report map. -/
def Backtestable {X : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (k : ℕ) : Prop :=
  ∃ φ : Measure X → Fin k → ℝ, WeaklyContinuous ρ φ ∧ ∃ e, Backtest laws ρ φ e

/- The convex-level-sets analogue of k-backtestability. -/
def ConvexCount {X : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (k : ℕ) : Prop :=
  ∃ φ : Measure X → Fin k → ℝ, WeaklyContinuous ρ φ ∧ ConvexLevelSets laws ρ φ

/- The finite-dimensional family F_{theta,t} used in the lower bound. -/
structure LowerFamily {X : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (n : ℕ) where
  F : (Fin n → ℝ) → ℝ → Measure X
  W : Set (Fin n → ℝ)
  hW : IsOpen W
  θ0 : Fin n → ℝ
  hθ0 : θ0 ∈ W
  t0 : ℝ
  q : Measure X → Fin n → ℝ
  hq : ∀ θ t, q (F θ t) = θ
  hlaws : ∀ θ ∈ W, ∀ t, F θ t ∈ laws
  hmid : ∀ θ ∈ W, ∀ θ' ∈ W, ∀ t t', midpoint (F θ t) (F θ' t') ∈ laws
  hstrict : ∀ G H, G ∈ laws → H ∈ laws → q G ≠ q H → ρ G < ρ (midpoint G H)
  hrho_cont : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => ρ (F p.1 p.2)) (W ×ˢ Set.univ)
  hrho_strict : ∀ θ ∈ W, StrictMono (fun t => ρ (F θ t))

theorem ebacktest_lower_bound_of_family {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {k : ℕ}
    (LF : LowerFamily laws ρ (k+1)) (hinv : InvarianceOfDomain) :
    ∀ φ : Measure X → Fin k → ℝ, WeaklyContinuous ρ φ → ¬ ∃ e, Backtest laws ρ φ e := by
  intro φ hweak he
  have hphi_cont : ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => φ (LF.F p.1 p.2)) (LF.W ×ˢ Set.univ) :=
    hweak (k := k+1) LF.F LF.W LF.hW LF.hrho_cont
  exact ebacktest_lower_bound LF.F LF.W LF.hW LF.θ0 LF.hθ0 LF.t0 LF.q LF.hq
    LF.hlaws LF.hmid LF.hstrict LF.hrho_cont LF.hrho_strict hinv φ hphi_cont he

theorem convex_lower_bound_of_family {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {k : ℕ}
    (LF : LowerFamily laws ρ (k+1)) (hinv : InvarianceOfDomain) :
    ∀ φ : Measure X → Fin k → ℝ, WeaklyContinuous ρ φ → ¬ ConvexLevelSets laws ρ φ := by
  intro φ hweak hcls
  have hphi_cont : ContinuousOn (fun p : (Fin (k+1) → ℝ) × ℝ => φ (LF.F p.1 p.2)) (LF.W ×ˢ Set.univ) :=
    hweak (k := k+1) LF.F LF.W LF.hW LF.hrho_cont
  exact convex_lower_bound LF.F LF.W LF.hW LF.θ0 LF.hθ0 LF.t0 LF.q LF.hq
    LF.hlaws LF.hmid LF.hstrict LF.hrho_cont LF.hrho_strict hinv φ hphi_cont hcls

theorem not_backtestable_of_lt {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {κ : ℕ}
    (hfamily : ∀ k, k < κ → LowerFamily laws ρ (k+1)) (hinv : InvarianceOfDomain) :
    ∀ k, k < κ → ¬ Backtestable laws ρ k := by
  intro k hk
  rw [Backtestable]
  push_neg
  intro φ hweak e he
  exact ebacktest_lower_bound_of_family (hfamily k hk) hinv φ hweak ⟨e, he⟩

theorem not_convex_of_lt {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {κ : ℕ}
    (hfamily : ∀ k, k < κ → LowerFamily laws ρ (k+1)) (hinv : InvarianceOfDomain) :
    ∀ k, k < κ → ¬ ConvexCount laws ρ k := by
  intro k hk
  rw [ConvexCount]
  push_neg
  intro φ hweak hcls
  exact convex_lower_bound_of_family (hfamily k hk) hinv φ hweak hcls

/- The upper-bound data for a finite spectrum: the ratio e-statistic and the
linearity/mixture facts that make convex level sets hold. -/
structure SpectralUpper {X : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (κ : ℕ) where
  ρ : Measure X → ℝ
  φ : Measure X → Fin κ → ℝ
  loss : (Fin κ → ℝ) → X → ℝ≥0∞
  offset : (Fin κ → ℝ) → ℝ
  hmeas : ∀ z, Measurable (loss z)
  htruth : ∀ F ∈ laws, offset (φ F) < ρ F ∧
    (∫⁻ x, loss (φ F) x ∂F) = ENNReal.ofReal (ρ F - offset (φ F))
  hbound : ∀ F ∈ laws, ∀ z, ENNReal.ofReal (ρ F - offset z) ≤ ∫⁻ x, loss z x ∂F
  hrho_affine : ∀ ⦃F G : Measure X⦄, F ∈ laws → G ∈ laws → ∀ ⦃a : ℝ⦄,
    0 < a → a < 1 → convexMix F G a ∈ laws →
      ρ (convexMix F G a) = a * ρ F + (1 - a) * ρ G
  hphi_mix : ∀ ⦃F G : Measure X⦄, F ∈ laws → G ∈ laws → ∀ ⦃a : ℝ⦄,
    0 < a → a < 1 → convexMix F G a ∈ laws → φ F = φ G →
      φ (convexMix F G a) = φ F

theorem spectral_upper_backtest {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {κ : ℕ} (S : SpectralUpper laws κ) :
    Backtest laws S.ρ S.φ (ratioScore S.loss S.offset) :=
  ratio_backtest laws S.ρ S.φ S.loss S.offset S.hmeas S.htruth S.hbound

theorem spectral_upper_convex {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {κ : ℕ} (S : SpectralUpper laws κ) :
    ConvexLevelSets laws S.ρ S.φ := by
  intro F hF G hG hr hz a ha0 ha1 hmix
  constructor
  · calc
      S.ρ (convexMix F G a) = a * S.ρ F + (1 - a) * S.ρ G := S.hrho_affine hF hG ha0 ha1 hmix
      _ = a * S.ρ F + (1 - a) * S.ρ F := by rw [hr]
      _ = S.ρ F := by ring
  · exact S.hphi_mix hF hG ha0 ha1 hmix hz

theorem spectral_upper_backtestable {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {κ : ℕ} (S : SpectralUpper laws κ)
    (hweak : WeaklyContinuous S.ρ S.φ) : Backtestable laws S.ρ κ :=
  ⟨S.φ, hweak, ⟨ratioScore S.loss S.offset, spectral_upper_backtest S⟩⟩

theorem spectral_upper_convex_count {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {κ : ℕ} (S : SpectralUpper laws κ)
    (hweak : WeaklyContinuous S.ρ S.φ) : ConvexCount laws S.ρ κ :=
  ⟨S.φ, hweak, spectral_upper_convex S⟩

end RMSpec

namespace RMSpec

/- min {k : Backtestable k} = kappa, in the finite case. -/
def MinBacktestable {X : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (κ : ℕ) : Prop :=
  Backtestable laws ρ κ ∧ ∀ k, Backtestable laws ρ k → κ ≤ k

def MinConvexCount {X : Type*} [MeasurableSpace X]
    (laws : Set (Measure X)) (ρ : Measure X → ℝ) (κ : ℕ) : Prop :=
  ConvexCount laws ρ κ ∧ ∀ k, ConvexCount laws ρ k → κ ≤ k

theorem spectral_min_backtestable {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {κ : ℕ}
    (hupper : Backtestable laws ρ κ)
    (hlower : ∀ k, k < κ → ¬ Backtestable laws ρ k) :
    MinBacktestable laws ρ κ := by
  refine ⟨hupper, ?_⟩
  intro k hk
  by_contra hlt
  have hklt : k < κ := by omega
  exact (hlower k hklt) hk

theorem spectral_min_convex {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ} {κ : ℕ}
    (hupper : ConvexCount laws ρ κ)
    (hlower : ∀ k, k < κ → ¬ ConvexCount laws ρ k) :
    MinConvexCount laws ρ κ := by
  refine ⟨hupper, ?_⟩
  intro k hk
  by_contra hlt
  have hklt : k < κ := by omega
  exact (hlower k hklt) hk

theorem spectral_count_backtest {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {κ : ℕ} (S : SpectralUpper laws κ)
    (hweak : WeaklyContinuous S.ρ S.φ)
    (hfamily : ∀ k, k < κ → LowerFamily laws S.ρ (k+1)) (hinv : InvarianceOfDomain) :
    MinBacktestable laws S.ρ κ :=
  spectral_min_backtestable (spectral_upper_backtestable S hweak)
    (not_backtestable_of_lt hfamily hinv)

theorem spectral_count_convex {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {κ : ℕ} (S : SpectralUpper laws κ)
    (hweak : WeaklyContinuous S.ρ S.φ)
    (hfamily : ∀ k, k < κ → LowerFamily laws S.ρ (k+1)) (hinv : InvarianceOfDomain) :
    MinConvexCount laws S.ρ κ :=
  spectral_min_convex (spectral_upper_convex_count S hweak)
    (not_convex_of_lt hfamily hinv)

/- Infinite case: if for every finite k the lower-bound family can be built,
then no finite number of reports works for either property. -/
theorem not_backtestable_any {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ}
    (hfamily : ∀ k, LowerFamily laws ρ (k+1)) (hinv : InvarianceOfDomain) :
    ∀ k, ¬ Backtestable laws ρ k := by
  intro k
  rw [Backtestable]
  push_neg
  intro φ hweak e he
  exact ebacktest_lower_bound_of_family (hfamily k) hinv φ hweak ⟨e, he⟩

theorem not_convex_any {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {ρ : Measure X → ℝ}
    (hfamily : ∀ k, LowerFamily laws ρ (k+1)) (hinv : InvarianceOfDomain) :
    ∀ k, ¬ ConvexCount laws ρ k := by
  intro k
  rw [ConvexCount]
  push_neg
  intro φ hweak hcls
  exact convex_lower_bound_of_family (hfamily k) hinv φ hweak hcls

end RMSpec

namespace RMSpec

/- A finite spectral decomposition: rho = w0 * mean + sum_i w_i * ES_{alpha_i},
with the alpha_i in (0,1) and w_i > 0.  This is the concrete description of a
spectrum with kappa positive-level atoms. -/
structure FiniteSpectrumAt {X : Type*} [MeasurableSpace X] (κ : ℕ)
    (E : Measure X → ℝ) (ES : ℝ → Measure X → ℝ) (ρ : Measure X → ℝ) where
  w0 : ℝ
  α : Fin κ → ℝ
  w : Fin κ → ℝ
  hα : ∀ i, 0 < α i ∧ α i < 1
  hw : ∀ i, 0 < w i
  hw0 : 0 ≤ w0
  hsum : w0 + ∑ i, w i = 1
  hρ : ρ = fun F => w0 * E F + ∑ i, w i * ES (α i) F

def IsFiniteSpectrumAt {X : Type*} [MeasurableSpace X] (κ : ℕ)
    (E : Measure X → ℝ) (ES : ℝ → Measure X → ℝ) (ρ : Measure X → ℝ) : Prop :=
  Nonempty (FiniteSpectrumAt κ E ES ρ)

def IsMeanOrOneES {X : Type*} [MeasurableSpace X] (E : Measure X → ℝ)
    (ES : ℝ → Measure X → ℝ) (ρ : Measure X → ℝ) : Prop :=
  ρ = E ∨ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
    ρ = fun F => a * ES α F + (1 - a) * E F

lemma finite_spectrum_zero_eq_mean {X : Type*} [MeasurableSpace X]
    {E : Measure X → ℝ} {ES : ℝ → Measure X → ℝ} {ρ : Measure X → ℝ}
    (S : FiniteSpectrumAt 0 E ES ρ) : ρ = E := by
  rcases S with ⟨w0, α, w, hα, hw, hw0, hsum, hρ⟩
  have hsum : w0 = 1 := by
    simpa using hsum
  funext F
  rw [hρ]
  simp [hsum]

def mean_is_finite_spectrum_zero {X : Type*} [MeasurableSpace X]
    {E : Measure X → ℝ} {ES : ℝ → Measure X → ℝ} {ρ : Measure X → ℝ}
    (h : ρ = E) : FiniteSpectrumAt 0 E ES ρ := by
  refine ⟨1, (fun i => nomatch i), (fun i => nomatch i), ?_, ?_, by norm_num, ?_, ?_⟩
  · intro i; nomatch i
  · intro i; nomatch i
  · norm_num
  · funext F; rw [h]; simp

lemma finite_spectrum_one_to_mean_or_es {X : Type*} [MeasurableSpace X]
    {E : Measure X → ℝ} {ES : ℝ → Measure X → ℝ} {ρ : Measure X → ℝ}
    (S : FiniteSpectrumAt 1 E ES ρ) : IsMeanOrOneES E ES ρ := by
  rcases S with ⟨w0, α, w, hα, hw, hw0, hsum, hρ⟩
  right
  let i0 : Fin 1 := 0
  refine ⟨α i0, (hα i0).1, (hα i0).2, w i0, le_of_lt (hw i0), ?_, ?_⟩
  · have hs : w0 + w i0 = 1 := by simpa using hsum
    linarith
  · funext F
    have hs : w0 + w i0 = 1 := by simpa using hsum
    have hw0 : w0 = 1 - w i0 := by linarith
    rw [hρ, hw0]
    simp
    ring

lemma mean_or_es_to_finite_spectrum_le_one {X : Type*} [MeasurableSpace X]
    {E : Measure X → ℝ} {ES : ℝ → Measure X → ℝ} {ρ : Measure X → ℝ}
    (h : IsMeanOrOneES E ES ρ) : ∃ κ : ℕ, κ ≤ 1 ∧ IsFiniteSpectrumAt κ E ES ρ := by
  rcases h with hE | ⟨α, hα0, hα1, a, ha0, ha1, hρ⟩
  · refine ⟨0, by norm_num, ?_⟩
    exact ⟨mean_is_finite_spectrum_zero (E := E) (ES := ES) hE⟩
  · by_cases ha0' : a = 0
    · have hE : ρ = E := by
        funext F
        rw [hρ, ha0']
        simp
      refine ⟨0, by norm_num, ?_⟩
      exact ⟨mean_is_finite_spectrum_zero (E := E) (ES := ES) hE⟩
    · refine ⟨1, by norm_num, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact 1 - a
      · intro i; exact α
      · intro i; exact a
      · intro i; exact ⟨hα0, hα1⟩
      · intro i; exact lt_of_le_of_ne' ha0 ha0'
      · linarith
      · simp
      · funext F
        rw [hρ]
        simp
        ring

lemma finite_spectrum_le_one_to_mean_or_es {X : Type*} [MeasurableSpace X]
    {E : Measure X → ℝ} {ES : ℝ → Measure X → ℝ} {ρ : Measure X → ℝ}
    (h : ∃ κ : ℕ, κ ≤ 1 ∧ IsFiniteSpectrumAt κ E ES ρ) : IsMeanOrOneES E ES ρ := by
  rcases h with ⟨κ, hκle, hS⟩
  rcases hS with ⟨S⟩
  have hcases : κ = 0 ∨ κ = 1 := by omega
  rcases hcases with rfl | rfl
  · left
    exact finite_spectrum_zero_eq_mean S
  · exact finite_spectrum_one_to_mean_or_es S

/- The spectral side of the first "in particular" statement: a spectrum with
at most one positive-level atom is exactly a mean-or-one-ES functional. -/
theorem is_mean_or_one_es_iff_finite_spectrum_le_one {X : Type*} [MeasurableSpace X]
    {E : Measure X → ℝ} {ES : ℝ → Measure X → ℝ} {ρ : Measure X → ℝ} :
    IsMeanOrOneES E ES ρ ↔ ∃ κ : ℕ, κ ≤ 1 ∧ IsFiniteSpectrumAt κ E ES ρ := by
  constructor
  · exact mean_or_es_to_finite_spectrum_le_one
  · exact finite_spectrum_le_one_to_mean_or_es

/- The first "in particular" statement, given the one-report count in the
explicit spectral form. -/
theorem one_backtestable_iff_mean_or_one_es {X : Type*} [MeasurableSpace X]
    {laws : Set (Measure X)} {E : Measure X → ℝ} {ES : ℝ → Measure X → ℝ} {ρ : Measure X → ℝ}
    (hcount : Backtestable laws ρ 1 ↔ ∃ κ : ℕ, κ ≤ 1 ∧ IsFiniteSpectrumAt κ E ES ρ) :
    Backtestable laws ρ 1 ↔ IsMeanOrOneES E ES ρ :=
  hcount.trans is_mean_or_one_es_iff_finite_spectrum_le_one.symm

end RMSpec

#print axioms RMSpec.lower_bound_core
#print axioms RMSpec.ebacktest_lower_bound_of_family
#print axioms RMSpec.convex_lower_bound_of_family
#print axioms RMSpec.spectral_upper_backtest
#print axioms RMSpec.spectral_upper_convex
#print axioms RMSpec.spectral_count_backtest
#print axioms RMSpec.spectral_count_convex
#print axioms RMSpec.not_backtestable_any
#print axioms RMSpec.not_convex_any
#print axioms RMSpec.is_mean_or_one_es_iff_finite_spectrum_le_one
#print axioms RMSpec.one_backtestable_iff_mean_or_one_es
