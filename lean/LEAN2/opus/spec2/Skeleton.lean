/-
# rm:spec:thm -- the abstract skeleton of the lower bound and the definitions.

Definitions (faithful to rm:spec):
* `WeaklyContinuous φ`: continuity of the report `φ : M_s → ℝ^k` for uniform
  convergence of quantile functions on `[0,1]`.  Uniform convergence of
  quantile functions implies weak convergence, so this is *weaker* than weak
  continuity: every weakly continuous report satisfies it.  Hence the lower
  bound below (no weakly continuous report with fewer than κ coordinates) is
  at least as strong as the document's.  (For the upper bound, the report we
  exhibit is the VaR vector, which is trivially continuous in this sense; its
  weak continuity on M_s is the classical quantile-convergence fact, not
  re-proved here.)
* `IsBacktest ρ φ e`: `e` is a measurable `[0,∞]`-valued backtest e-statistic
  (validity, and power for every `(r,z)` in the range of `(ρ,φ)`).
* `ConvexLevelSets ρ φ`: the convex-level-sets property, with `H` ranging over
  elements of `M_s` whose law is the mixture (`IsMix`).
* `InvarianceOfDomain`: Brouwer's invariance of domain in `ℝ^m`.  It is kept
  as an explicit hypothesis; it is not available in Mathlib nor in
  ext/Brouwer-src, ext/fpt-src (which contain only the fixed-point theorem).

`lower_bound` is the topological core of the proof of rm:spec:thm.
-/

import Mathlib
import Core
import Mix

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace RMC

def WeaklyContinuous {k : ℕ} (φ : Ms → Fin k → ℝ) : Prop :=
  ∀ F : Ms, ∀ ε > 0, ∃ δ > 0, ∀ G : Ms,
    (∀ u ∈ Icc (0:ℝ) 1, |G.Q u - F.Q u| < δ) → dist (φ G) (φ F) < ε

structure IsBacktest {k : ℕ} (ρ : Ms → ℝ) (φ : Ms → Fin k → ℝ)
    (e : ℝ → ℝ → (Fin k → ℝ) → ℝ≥0∞) : Prop where
  meas : Measurable (fun q : ℝ × ℝ × (Fin k → ℝ) => e q.1 q.2.1 q.2.2)
  valid : ∀ (F : Ms) (r : ℝ), ρ F ≤ r → lawExp F (fun x => e x r (φ F)) ≤ 1
  power : ∀ F₀ F : Ms, ρ F₀ < ρ F → 1 < lawExp F (fun x => e x (ρ F₀) (φ F₀))

/-- `ρ` is `k`-e-backtestable. -/
def Backtestable (ρ : Ms → ℝ) (k : ℕ) : Prop :=
  ∃ φ : Ms → Fin k → ℝ, WeaklyContinuous φ ∧ ∃ e, IsBacktest ρ φ e

def ConvexLevelSets {k : ℕ} (ρ : Ms → ℝ) (φ : Ms → Fin k → ℝ) : Prop :=
  ∀ F G H : Ms, ∀ a : ℝ, 0 < a → a < 1 → ρ F = ρ G → φ F = φ G → IsMix H F G a →
    ρ H = ρ F ∧ φ H = φ F

/-- `(ρ,φ)` has convex level sets for some weakly continuous `φ : M_s → ℝ^k`. -/
def ConvexCount (ρ : Ms → ℝ) (k : ℕ) : Prop :=
  ∃ φ : Ms → Fin k → ℝ, WeaklyContinuous φ ∧ ConvexLevelSets ρ φ

def InvarianceOfDomain : Prop :=
  ∀ {m : ℕ} {U : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)},
    IsOpen U → ContinuousOn f U → Set.InjOn f U → IsOpen (f '' U)

/-! ### Padding: `k` reports can be padded to `k'` reports -/

noncomputable def padVec {k k' : ℕ} (h : k ≤ k') (z : Fin k → ℝ) : Fin k' → ℝ :=
  fun i => if hi : i.1 < k then z ⟨i.1, hi⟩ else 0

lemma padVec_castLE {k k' : ℕ} (h : k ≤ k') (z : Fin k → ℝ) (j : Fin k) :
    padVec h z (Fin.castLE h j) = z j := by
  simp [padVec]

lemma padVec_dist {k k' : ℕ} (h : k ≤ k') (z w : Fin k → ℝ) :
    dist (padVec h z) (padVec h w) ≤ dist z w := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  by_cases hi : i.1 < k
  · simp only [padVec, dif_pos hi]
    exact dist_le_pi_dist z w ⟨i.1, hi⟩
  · simp [padVec, hi]

lemma WeaklyContinuous.pad {k k' : ℕ} (h : k ≤ k') {φ : Ms → Fin k → ℝ}
    (hφ : WeaklyContinuous φ) : WeaklyContinuous (fun F => padVec h (φ F)) := by
  intro F ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hφ F ε hε
  exact ⟨δ, hδ, fun G hG => lt_of_le_of_lt (padVec_dist h _ _) (hδ' G hG)⟩

lemma Backtestable.mono {ρ : Ms → ℝ} {k k' : ℕ} (h : k ≤ k') (hb : Backtestable ρ k) :
    Backtestable ρ k' := by
  obtain ⟨φ, hφ, e, he⟩ := hb
  refine ⟨fun F => padVec h (φ F), hφ.pad h, fun x r z' => e x r (fun j => z' (Fin.castLE h j)),
    ?_, ?_, ?_⟩
  · have hm : Measurable (fun q : ℝ × ℝ × (Fin k' → ℝ) => (q.1, q.2.1, fun j : Fin k => q.2.2 (Fin.castLE h j))) := by
      refine measurable_fst.prodMk (measurable_snd.fst.prodMk ?_)
      refine measurable_pi_iff.2 (fun j => ?_)
      exact (measurable_pi_apply _).comp measurable_snd.snd
    exact he.meas.comp hm
  · intro F r hr
    have := he.valid F r hr
    simpa [padVec_castLE] using this
  · intro F₀ F hlt
    have := he.power F₀ F hlt
    simpa [padVec_castLE] using this

lemma ConvexCount.mono {ρ : Ms → ℝ} {k k' : ℕ} (h : k ≤ k') (hb : ConvexCount ρ k) :
    ConvexCount ρ k' := by
  obtain ⟨φ, hφ, hc⟩ := hb
  refine ⟨fun F => padVec h (φ F), hφ.pad h, ?_⟩
  intro F G H a ha0 ha1 hρ hz hmix
  have hz' : φ F = φ G := by
    funext j
    have := congrFun hz (Fin.castLE h j)
    simpa [padVec_castLE] using this
  obtain ⟨h1, h2⟩ := hc F G H a ha0 ha1 hρ hz' hmix
  refine ⟨h1, ?_⟩
  show padVec h (φ H) = padVec h (φ F)
  rw [h2]

/-! ### The abstract lower bound -/

/-- Data for the lower bound: an open parameter set `V ⊂ ℝ^{k+1} × ℝ` and a family of laws. -/
structure LowerData (ρ : Ms → ℝ) (k : ℕ) where
  V : Set ((Fin (k+1) → ℝ) × ℝ)
  hV : IsOpen V
  fam : (Fin (k+1) → ℝ) × ℝ → Ms
  hne : V.Nonempty
  hmix : ∀ p ∈ V, ∀ p' ∈ V, ∃ H : Ms, IsMix H (fam p) (fam p') (1/2)
  hstrict : ∀ p ∈ V, ∀ p' ∈ V, ∀ H : Ms, IsMix H (fam p) (fam p') (1/2) → p.1 ≠ p'.1 →
    ρ (fam p) = ρ (fam p') → ρ (fam p) < ρ H
  hρcont : ContinuousOn (fun p => ρ (fam p)) V
  hρmono : ∀ θ t t', (θ, t) ∈ V → (θ, t') ∈ V → t < t' → ρ (fam (θ, t)) < ρ (fam (θ, t'))
  hQcont : ∀ p ∈ V, ∀ δ > 0, ∃ η > 0, ∀ p' ∈ V, dist p' p < η →
    ∀ u ∈ Icc (0:ℝ) 1, |(fam p').Q u - (fam p).Q u| < δ

namespace LowerData
variable {ρ : Ms → ℝ} {k : ℕ} (L : LowerData ρ k)

lemma phi_contOn {φ : Ms → Fin k → ℝ} (hφ : WeaklyContinuous φ) :
    ContinuousOn (fun p => φ (L.fam p)) L.V := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hφ (L.fam p) ε hε
  obtain ⟨η, hη, hη'⟩ := L.hQcont p hp δ hδ
  exact ⟨η, hη, fun x hx hxp => hδ' (L.fam x) (hη' x hx hxp)⟩

/-- The topological step: if equal `(ρ,φ)`-values force equal `θ`, we get a contradiction. -/
lemma core (hIoD : InvarianceOfDomain) {φ : Ms → Fin k → ℝ} (hφ : WeaklyContinuous φ)
    (hfib : ∀ p ∈ L.V, ∀ p' ∈ L.V, ρ (L.fam p) = ρ (L.fam p') → φ (L.fam p) = φ (L.fam p') →
      p.1 = p'.1) : False := by
  let Ψ : (Fin (k+1) → ℝ) × ℝ → (Fin (k+1) → ℝ) :=
    fun p => Fin.cons (α := fun _ => ℝ) (ρ (L.fam p)) (φ (L.fam p))
  have hφc := L.phi_contOn hφ
  have hΨ : ContinuousOn Ψ L.V := by
    refine continuousOn_pi.2 (fun i => ?_)
    cases i using Fin.cases with
    | zero => simpa [Ψ] using L.hρcont
    | succ j =>
      simp only [Ψ, Fin.cons_succ]
      exact (continuous_apply j).comp_continuousOn hφc
  obtain ⟨p0, hp0⟩ := L.hne
  obtain ⟨θ0, t0⟩ := p0
  let W : Set (Fin (k+1) → ℝ) := {θ | (θ, t0) ∈ L.V}
  have hg : Continuous (fun θ : Fin (k+1) → ℝ => (θ, t0)) := continuous_id.prodMk continuous_const
  have hW : IsOpen W := L.hV.preimage hg
  have hf : ContinuousOn (fun θ : Fin (k+1) → ℝ => Ψ (θ, t0)) W :=
    hΨ.comp hg.continuousOn (fun θ hθ => hθ)
  have hinj : Set.InjOn (fun θ : Fin (k+1) → ℝ => Ψ (θ, t0)) W := by
    intro θ hθ θ' hθ' h
    have h2 : Ψ (θ, t0) = Ψ (θ', t0) := h
    have h' := Fin.cons_inj.1 h2
    exact hfib (θ, t0) hθ (θ', t0) hθ' h'.1 h'.2
  have hopen := hIoD hW hf hinj
  have hθ0 : θ0 ∈ W := hp0
  have hmem : Ψ (θ0, t0) ∈ (fun θ : Fin (k+1) → ℝ => Ψ (θ, t0)) '' W := ⟨θ0, hθ0, rfl⟩
  have hca : ContinuousAt Ψ (θ0, t0) := hΨ.continuousAt (L.hV.mem_nhds hp0)
  have hct : ContinuousAt (fun t : ℝ => Ψ (θ0, t)) t0 :=
    hca.comp (f := fun t : ℝ => (θ0, t)) (continuous_const.prodMk continuous_id).continuousAt
  have hev1 : ∀ᶠ t in 𝓝 t0, Ψ (θ0, t) ∈ (fun θ : Fin (k+1) → ℝ => Ψ (θ, t0)) '' W :=
    hct (hopen.mem_nhds hmem)
  have hev2 : ∀ᶠ t in 𝓝 t0, (θ0, t) ∈ L.V :=
    ((continuous_const.prodMk continuous_id : Continuous fun t : ℝ => (θ0, t)).continuousAt
      (x := t0)).eventually (L.hV.mem_nhds hp0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
  have ht1 : dist (t0 + ε / 2) t0 < ε := by
    rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith
  obtain ⟨⟨θ, hθW, hθ⟩, hV1⟩ := hball ht1
  have hρeq : ρ (L.fam (θ, t0)) = ρ (L.fam (θ0, t0 + ε / 2)) ∧
      φ (L.fam (θ, t0)) = φ (L.fam (θ0, t0 + ε / 2)) := by
    have h2 : Ψ (θ, t0) = Ψ (θ0, t0 + ε / 2) := hθ
    exact Fin.cons_inj.1 h2
  have hθeq : (θ, t0).1 = (θ0, t0 + ε / 2).1 := hfib _ hθW _ hV1 hρeq.1 hρeq.2
  have hθθ : θ = θ0 := hθeq
  subst hθθ
  have := L.hρmono θ t0 (t0 + ε / 2) hθW hV1 (by linarith)
  rw [hρeq.1] at this
  exact lt_irrefl _ this

end LowerData

end RMC
