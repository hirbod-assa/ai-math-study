/-
CxRestGap (dep:cxmin:rest part (ii): the gap functional and its transport bound; haiku/cxrest, 11 Dec 2026).

Statement in words (dep.tex, Proposition dep:cxmin:rest, part (ii), the transport bound only).
Let F = (F_1,...,F_n) be laws on ℝ with finite means. Write S_n(F) for the set of sums X_1+...+X_n with
X_i ~ F_i. Put π_S(t) = E(S - t)_+, m(t) = min_{S ∈ S_n(F)} π_S(t), and
G(F) = min_{S ∈ S_n(F)} sup_{t ∈ ℝ} [π_S(t) - m(t)].
Then changing the margins from F to F' changes G by at most 2 Σ_i W_1(F_i, F_i'), with
W_1(F,G) = ∫|F - G| dx.
Lean: `gap_transport` proves  ENNReal.ofReal |gap F - gap F'| ≤ 2 * Σ_i W1 (F i) (F' i),
and `gap_transport_real` the same with the real sum Σ_i (W1 (F i) (F' i)).toReal.

Definitions against the document.
* S_n(F) is replaced by Coup F: probability laws π on ℝ^n whose i-th coordinate has law F_i. A sum
  S = Σ_i X_i has law the image of π under y ↦ Σ_i y_i. The document's Lemma "the space does not
  matter" says that the set of laws of sums on an atomless space is exactly this set of images;
  that equivalence is used, not re-proved. `mm` (= m) and `gap` (= G) are infima over Coup F, and
  the document's minima are infima attained (its part (i)); attainment is not used below.
* `stop π t` = ∫ (Σ_i y_i - t)_+ dπ  (π_S(t) = E(S - t)_+, with S = Σ y_i under π).
* `mm F t` = inf over Coup F of stop π t (document's m(t)).
* `val F π` = sup_t [stop π t - mm F t] (document's sup_t [π_S(t) - m(t)] for S with law π).
* `gap F` = inf over Coup F of val F π (document's G(F), with min replaced by inf).
* `W1` = the document's W_1 (see CxRestQuant.lean), as an ENNReal lower integral.
* Hypotheses: every F_i is a probability law with finite mean (Integrable id); the document's
  "finite means" hypothesis.

Differences from the document.
* Infima (sInf) replace minima: the document's minima are attained, so the values agree, but this
  file does not prove attainment (that is part (i) and needs compactness; not attempted).
* The coupling is on ℝ^n, not an atomless space (see the Lemma above).
* The constant is the document's 2 Σ_i W_1(F_i, F_i'); no constant is lost.

Chain of the proof (as in dep.tex, proof of Lemma depP:cxmin:thm:G(b) and Lemma depP:cxmin:lem:transfer):
  (T) transfer: for π ∈ Coup F there is π' ∈ Coup F' with stop π' t ≤ stop π t + Δ for all t,
      where Δ = Σ_i W_1(F_i,F_i'). Proof: quantile couplings γ_i of (F_i,F_i') with E|X-Y| = W_1
      (CxRestQuant.coupling_W1); gluing ρ on ℝ^n × ℝ^n (CxRestGlue.glue); π' = law of the second
      coordinate; |(a-t)_+ - (b-t)_+| ≤ |a-b| and |Σ(b_i - a_i)| ≤ Σ|b_i - a_i|.
  (M) mm F' t ≥ mm F t - Δ, from (T) in the other direction.
  (V) val F' π' ≤ val F π + 2Δ and gap F' ≤ gap F + 2Δ (take an almost optimal π for F).
  Symmetry of W_1 gives the reverse inequality, hence |gap F - gap F'| ≤ 2Δ.
-/
import CxRestQuant
import CxRestGlue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace CxRest

variable {n : ℕ}

/-- The couplings of F = (F_1,...,F_n): probability laws on ℝ^n with i-th marginal F_i. -/
def Coup (F : Fin n → Measure ℝ) : Set (Measure (Fin n → ℝ)) :=
  {π | IsProbabilityMeasure π ∧ ∀ i, π.map (fun y => y i) = F i}

/-- The stop-loss transform π_S(t) = E(S - t)_+ for S = Σ_i y_i under π. -/
noncomputable def stop (π : Measure (Fin n → ℝ)) (t : ℝ) : ℝ :=
  ∫ y, max ((∑ i, y i) - t) 0 ∂π

/-- m(t): the infimum of π_S(t) over the sums. -/
noncomputable def mm (F : Fin n → Measure ℝ) (t : ℝ) : ℝ :=
  sInf ((fun π => stop π t) '' Coup F)

/-- sup_t [π_S(t) - m(t)] for the sum with law π. -/
noncomputable def val (F : Fin n → Measure ℝ) (π : Measure (Fin n → ℝ)) : ℝ :=
  ⨆ t : ℝ, (stop π t - mm F t)

/-- G(F): the gap functional (infimum form). -/
noncomputable def gap (F : Fin n → Measure ℝ) : ℝ :=
  sInf ((fun π => val F π) '' Coup F)

/-- Δ(F,F') = Σ_i W_1(F_i, F_i'). -/
noncomputable def Delta (F F' : Fin n → Measure ℝ) : ℝ :=
  ∑ i, (W1 (F i) (F' i)).toReal

theorem Delta_comm (F F' : Fin n → Measure ℝ) : Delta F F' = Delta F' F := by
  unfold Delta
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [W1_comm]

/-! ### Elementary inequalities -/

theorem abs_max_sub_zero_le (s t : ℝ) : |max (s - t) 0| ≤ |s| + |t| := by
  rw [abs_le]
  constructor
  · linarith [le_max_right (s - t) 0, abs_nonneg s, abs_nonneg t]
  · apply max_le <;> linarith [le_abs_self s, neg_le_abs t, abs_nonneg s, abs_nonneg t]

theorem max_sub_le_add (a b t : ℝ) : max (b - t) 0 ≤ max (a - t) 0 + |b - a| := by
  apply max_le
  · linarith [le_max_left (a - t) 0, le_abs_self (b - a)]
  · linarith [le_max_right (a - t) 0, abs_nonneg (b - a)]

theorem max_sub_pw (s μ t : ℝ) : max (s - t) 0 - max (μ - t) 0 ≤ |s - μ| := by
  simp only [max_def]
  split_ifs <;> linarith [le_abs_self (s - μ), neg_le_abs (s - μ), abs_nonneg (s - μ)]

theorem abs_sub_le_abs_add' (a b : ℝ) : |b - a| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, le_abs_self b, neg_abs_le a, neg_abs_le b,
    neg_le_abs a, neg_le_abs b]

/-! ### Integrability and basic facts about couplings -/

theorem integrable_coord {F : Fin n → Measure ℝ} {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F)
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (i : Fin n) :
    Integrable (fun y : Fin n → ℝ => y i) π := by
  have h := hF i
  rw [← hπ.2 i] at h
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).1 h

theorem integrable_stop_fun {F : Fin n → Measure ℝ} {π : Measure (Fin n → ℝ)} [IsFiniteMeasure π]
    (hπ : π ∈ Coup F)
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (t : ℝ) :
    Integrable (fun y : Fin n → ℝ => max ((∑ i, y i) - t) 0) π := by
  have hs : Integrable (fun y : Fin n → ℝ => ∑ i, y i) π :=
    integrable_finsetSum _ (fun i _ => integrable_coord hπ hF i)
  refine Integrable.mono' (hs.abs.add (integrable_const |t|))
    (by fun_prop : Measurable fun y : Fin n → ℝ => max ((∑ i, y i) - t) 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  exact abs_max_sub_zero_le _ _

theorem integral_coord {F : Fin n → Measure ℝ} {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F)
    (i : Fin n) : ∫ y, y i ∂π = ∫ x, x ∂(F i) := by
  have hm : Measurable (fun y : Fin n → ℝ => y i) := measurable_pi_apply i
  rw [← hπ.2 i]
  exact (integral_map hm.aemeasurable measurable_id.aestronglyMeasurable).symm

theorem integral_sum_coord {F : Fin n → Measure ℝ} {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F)
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) :
    ∫ y, ∑ i, y i ∂π = ∑ i, ∫ x, x ∂(F i) := by
  rw [integral_finsetSum _ (fun i _ => integrable_coord hπ hF i)]
  exact Finset.sum_congr rfl (fun i _ => integral_coord hπ i)

/-- The mean of every sum with margins F. -/
noncomputable def mean (F : Fin n → Measure ℝ) : ℝ := ∑ i, ∫ x, x ∂(F i)

theorem stop_nonneg (π : Measure (Fin n → ℝ)) (t : ℝ) : 0 ≤ stop π t :=
  integral_nonneg fun y => le_max_right _ _

theorem stop_ge_lin {F : Fin n → Measure ℝ} {π : Measure (Fin n → ℝ)} [IsProbabilityMeasure π]
    (hπ : π ∈ Coup F) (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (t : ℝ) :
    mean F - t ≤ stop π t := by
  have hint : Integrable (fun y : Fin n → ℝ => (∑ i, y i) - t) π :=
    (integrable_finsetSum _ (fun i _ => integrable_coord hπ hF i)).sub (integrable_const t)
  have h1 : ∫ y, ((∑ i, y i) - t) ∂π = mean F - t := by
    rw [integral_sub (integrable_finsetSum _ (fun i _ => integrable_coord hπ hF i))
      (integrable_const t), integral_sum_coord hπ hF, integral_const]
    simp [mean]
  rw [← h1]
  exact integral_mono hint (integrable_stop_fun hπ hF t) fun y => le_max_left _ _

/-- The coupling set is nonempty: the product law. -/
theorem coup_pi_mem (F : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)] :
    Measure.pi F ∈ Coup F := by
  refine ⟨inferInstance, fun i => ?_⟩
  rw [Measure.pi_map_eval]
  simp

theorem mm_ge {F : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (t : ℝ) :
    max (mean F - t) 0 ≤ mm F t := by
  apply le_csInf ⟨_, Set.mem_image_of_mem _ (coup_pi_mem F)⟩
  rintro _ ⟨π, hπ, rfl⟩
  haveI : IsProbabilityMeasure π := hπ.1
  exact max_le (stop_ge_lin hπ hF t) (stop_nonneg π t)

theorem mm_le_stop {F : Fin n → Measure ℝ} {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F) (t : ℝ) :
    mm F t ≤ stop π t := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨π', _, rfl⟩; exact stop_nonneg π' t⟩
  · exact Set.mem_image_of_mem _ hπ

theorem val_bdd {F : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F) :
    BddAbove (Set.range fun t : ℝ => stop π t - mm F t) := by
  haveI : IsProbabilityMeasure π := hπ.1
  refine ⟨∫ y, |(∑ i, y i) - mean F| ∂π, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hI : Integrable (fun y : Fin n → ℝ => |(∑ i, y i) - mean F|) π :=
    ((integrable_finsetSum _ (fun i _ => integrable_coord hπ hF i)).sub
      (integrable_const _)).abs
  have e : ∫ y, (max ((∑ i, y i) - t) 0 - max (mean F - t) 0) ∂π =
      stop π t - max (mean F - t) 0 := by
    unfold stop
    rw [integral_sub (integrable_stop_fun hπ hF t) (integrable_const _), integral_const]
    simp
  have hstop : stop π t - max (mean F - t) 0 ≤ ∫ y, |(∑ i, y i) - mean F| ∂π := by
    rw [← e]
    exact integral_mono ((integrable_stop_fun hπ hF t).sub (integrable_const _)) hI
      fun y => max_sub_pw _ _ _
  have := mm_ge hF t
  simp only
  linarith [hstop]

theorem val_nonneg {F : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (F i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F) :
    0 ≤ val F π := by
  have h0 : 0 ≤ stop π 0 - mm F 0 := by linarith [mm_le_stop hπ 0]
  unfold val
  exact le_trans h0 (le_ciSup (val_bdd hF hπ) 0)

/-! ### Transfer (T): changing the margins moves every stop-loss transform by at most Δ -/

theorem integrable_abs_fst {μ : Measure (ℝ × ℝ)} {G : Measure ℝ} (h : μ.map Prod.fst = G)
    (hG : Integrable (id : ℝ → ℝ) G) : Integrable (fun p : ℝ × ℝ => |p.1|) μ := by
  have h' : Integrable (fun x : ℝ => |x|) G := hG.abs
  rw [← h] at h'
  exact (integrable_map_measure h'.1 measurable_fst.aemeasurable).1 h'

theorem integrable_abs_snd {μ : Measure (ℝ × ℝ)} {G : Measure ℝ} (h : μ.map Prod.snd = G)
    (hG : Integrable (id : ℝ → ℝ) G) : Integrable (fun p : ℝ × ℝ => |p.2|) μ := by
  have h' : Integrable (fun x : ℝ => |x|) G := hG.abs
  rw [← h] at h'
  exact (integrable_map_measure h'.1 measurable_snd.aemeasurable).1 h'

theorem transfer (F F' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    [∀ i, IsProbabilityMeasure (F' i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hF' : ∀ i, Integrable (id : ℝ → ℝ) (F' i))
    {π : Measure (Fin n → ℝ)} (hπ : π ∈ Coup F) :
    ∃ π' ∈ Coup F', ∀ t : ℝ, stop π' t ≤ stop π t + Delta F F' := by
  have hπmem := hπ
  obtain ⟨hπp, hπm⟩ := hπ
  haveI := hπp
  have hc : ∀ i, ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧ γ.map Prod.fst = F i ∧
      γ.map Prod.snd = F' i ∧ ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂γ = W1 (F i) (F' i) :=
    fun i => coupling_W1 (F i) (F' i)
  choose γ hγp h1 h2 hint using hc
  haveI : ∀ i, IsProbabilityMeasure (γ i) := hγp
  obtain ⟨ρ, hρp, hρ1, hρ2⟩ := glue π γ (fun i => by rw [h1 i, hπm i])
  haveI := hρp
  have hq : ∀ i, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 i, p.2 i)) := fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  -- the new coupling and its membership in Coup F'
  have hmem : ρ.map Prod.snd ∈ Coup F' := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance,
      fun i => ?_⟩
    rw [Measure.map_map (measurable_pi_apply i) measurable_snd]
    have e : ((fun y : Fin n → ℝ => y i) ∘ Prod.snd) =
        Prod.snd ∘ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 i, p.2 i)) := rfl
    rw [e, ← Measure.map_map measurable_snd (hq i), hρ2 i, h2 i]
  refine ⟨ρ.map Prod.snd, hmem, ?_⟩
  intro t
  -- integrability of the pieces under ρ
  have hIB : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => max ((∑ i, p.1 i) - t) 0) ρ := by
    refine (integrable_map_measure
      (by fun_prop : Measurable fun y : Fin n → ℝ => max ((∑ i, y i) - t) 0).aestronglyMeasurable
      measurable_fst.aemeasurable).1 ?_
    rw [hρ1]
    exact integrable_stop_fun hπmem hF t
  have hIA : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => max ((∑ i, p.2 i) - t) 0) ρ := by
    refine (integrable_map_measure
      (by fun_prop : Measurable fun y : Fin n → ℝ => max ((∑ i, y i) - t) 0).aestronglyMeasurable
      measurable_snd.aemeasurable).1 ?_
    exact integrable_stop_fun hmem hF' t
  have hγint : ∀ i, Integrable (fun p : ℝ × ℝ => |p.2 - p.1|) (γ i) := by
    intro i
    refine Integrable.mono' ((integrable_abs_fst (h1 i) (hF i)).add
      (integrable_abs_snd (h2 i) (hF' i)))
      (by fun_prop : Measurable fun p : ℝ × ℝ => |p.2 - p.1|).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    show ‖|p.2 - p.1|‖ ≤ |p.1| + |p.2|
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_sub_le_abs_add' p.1 p.2
  have hDi : ∀ i, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => |p.2 i - p.1 i|) ρ := by
    intro i
    refine (integrable_map_measure
      (by fun_prop : Measurable fun p : ℝ × ℝ => |p.2 - p.1|).aestronglyMeasurable
      (hq i).aemeasurable).1 ?_
    rw [hρ2 i]
    exact hγint i
  have hD : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, |p.2 i - p.1 i|) ρ :=
    integrable_finsetSum _ (fun i _ => hDi i)
  -- the pointwise comparison
  have hpt : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
      max ((∑ i, p.2 i) - t) 0 ≤ max ((∑ i, p.1 i) - t) 0 + ∑ i, |p.2 i - p.1 i| := by
    intro p
    have h1' := max_sub_le_add (∑ i, p.1 i) (∑ i, p.2 i) t
    have h2' : |(∑ i, p.2 i) - ∑ i, p.1 i| ≤ ∑ i, |p.2 i - p.1 i| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    linarith
  -- the stop-loss transforms as integrals over ρ
  have hA : stop (ρ.map Prod.snd) t = ∫ p, max ((∑ i, p.2 i) - t) 0 ∂ρ := by
    unfold stop
    exact integral_map measurable_snd.aemeasurable
      (by fun_prop : Measurable fun y : Fin n → ℝ => max ((∑ i, y i) - t) 0).aestronglyMeasurable
  have hB : stop π t = ∫ p, max ((∑ i, p.1 i) - t) 0 ∂ρ := by
    rw [← hρ1]
    unfold stop
    exact integral_map measurable_fst.aemeasurable
      (by fun_prop : Measurable fun y : Fin n → ℝ => max ((∑ i, y i) - t) 0).aestronglyMeasurable
  have hterm : ∀ i, ∫ p, |p.2 i - p.1 i| ∂ρ ≤ (W1 (F i) (F' i)).toReal := by
    intro i
    have e : ∫ p, |p.2 i - p.1 i| ∂ρ = ∫ p : ℝ × ℝ, |p.2 - p.1| ∂(γ i) := by
      rw [← hρ2 i, integral_map (hq i).aemeasurable
        (by fun_prop : Measurable fun p : ℝ × ℝ => |p.2 - p.1|).aestronglyMeasurable]
    rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => abs_nonneg _)
      (by fun_prop : Measurable fun p : ℝ × ℝ => |p.2 - p.1|).aestronglyMeasurable]
    have hW : ∫⁻ p, ENNReal.ofReal |p.2 - p.1| ∂(γ i) = W1 (F i) (F' i) := by
      rw [← hint i]
      congr 1
      funext p
      rw [abs_sub_comm]
    rw [hW]
  calc stop (ρ.map Prod.snd) t
      = ∫ p, max ((∑ i, p.2 i) - t) 0 ∂ρ := hA
    _ ≤ ∫ p, (max ((∑ i, p.1 i) - t) 0 + ∑ i, |p.2 i - p.1 i|) ∂ρ :=
        integral_mono hIA (hIB.add hD) hpt
    _ = (∫ p, max ((∑ i, p.1 i) - t) 0 ∂ρ) + ∑ i, ∫ p, |p.2 i - p.1 i| ∂ρ := by
        rw [integral_add hIB hD, integral_finsetSum _ (fun i _ => hDi i)]
    _ ≤ stop π t + ∑ i, (W1 (F i) (F' i)).toReal := by
        rw [hB]
        have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
        linarith
    _ = stop π t + Delta F F' := rfl

theorem mm_shift (F F' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    [∀ i, IsProbabilityMeasure (F' i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hF' : ∀ i, Integrable (id : ℝ → ℝ) (F' i))
    (t : ℝ) : mm F t - Delta F F' ≤ mm F' t := by
  apply le_csInf ⟨_, Set.mem_image_of_mem _ (coup_pi_mem F')⟩
  rintro _ ⟨π', hπ', rfl⟩
  obtain ⟨π, hπ, hle⟩ := transfer F' F hF' hF hπ'
  have h1 := mm_le_stop hπ t
  have h2 := hle t
  have hD := Delta_comm F F'
  linarith

/-! ### The gap bound (V) -/

theorem gap_le (F F' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    [∀ i, IsProbabilityMeasure (F' i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hF' : ∀ i, Integrable (id : ℝ → ℝ) (F' i)) :
    gap F' ≤ gap F + 2 * Delta F F' := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hne : ((fun π => val F π) '' Coup F).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (coup_pi_mem F)⟩
  have hlt : sInf ((fun π => val F π) '' Coup F) < gap F + ε := by
    unfold gap; linarith
  obtain ⟨_, ⟨π, hπ, rfl⟩, hvπ0⟩ := exists_lt_of_csInf_lt hne hlt
  have hvπ : val F π < gap F + ε := hvπ0
  obtain ⟨π', hπ', hstop⟩ := transfer F F' hF hF' hπ
  have hval : val F' π' ≤ val F π + 2 * Delta F F' := by
    unfold val
    apply ciSup_le
    intro t
    have hb := le_ciSup (val_bdd hF hπ) t
    have hs := hstop t
    have hm := mm_shift F F' hF hF' t
    linarith
  have hgap : gap F' ≤ val F' π' := by
    unfold gap
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨π'', hπ'', rfl⟩; exact val_nonneg hF' hπ''⟩
    · exact Set.mem_image_of_mem _ hπ'
  linarith

/-! ### The transport bound (ii) -/

/-- Real form of the transport bound: |G(F) - G(F')| ≤ 2 Σ_i W_1(F_i,F_i'). -/
theorem gap_transport_real (F F' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    [∀ i, IsProbabilityMeasure (F' i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hF' : ∀ i, Integrable (id : ℝ → ℝ) (F' i)) :
    |gap F - gap F'| ≤ 2 * ∑ i, (W1 (F i) (F' i)).toReal := by
  have h1 := gap_le F F' hF hF'
  have h2 := gap_le F' F hF' hF
  rw [Delta_comm] at h2
  have hD : Delta F F' = ∑ i, (W1 (F i) (F' i)).toReal := rfl
  rw [hD] at h1 h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- The transport bound of dep:cxmin:rest (ii), in ENNReal form with W_1 = ∫|F-G|dx. -/
theorem gap_transport (F F' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (F i)]
    [∀ i, IsProbabilityMeasure (F' i)]
    (hF : ∀ i, Integrable (id : ℝ → ℝ) (F i)) (hF' : ∀ i, Integrable (id : ℝ → ℝ) (F' i)) :
    ENNReal.ofReal |gap F - gap F'| ≤ 2 * ∑ i, W1 (F i) (F' i) := by
  have hfin : ∀ i, W1 (F i) (F' i) ≠ ⊤ := fun i => (W1_lt_top (hF i) (hF' i)).ne
  have hr := gap_transport_real F F' hF hF'
  calc ENNReal.ofReal |gap F - gap F'|
      ≤ ENNReal.ofReal (2 * ∑ i, (W1 (F i) (F' i)).toReal) := ENNReal.ofReal_le_ofReal hr
    _ = 2 * ∑ i, W1 (F i) (F' i) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
          (fun i _ => ENNReal.toReal_nonneg)]
        simp only [ENNReal.ofReal_toReal (hfin _)]
        norm_num

#print axioms transfer
#print axioms mm_shift
#print axioms gap_le
#print axioms gap_transport_real
#print axioms gap_transport

end CxRest
