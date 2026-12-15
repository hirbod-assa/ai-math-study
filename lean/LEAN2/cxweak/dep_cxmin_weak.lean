/-
dep:cxmin:weak, on every atomless probability space (cxweak, 11 Dec 2026).

(a) Label dep:cxmin:weak (APPROACH/claims/dep.tex; proof depP:cxmin:sec:uni in
APPROACH/proofs/dep.tex). Statement in words:
"Let n = 3 and F = (2/5)δ_{2/5} + (3/5)[(7/10)U[0,2/5] + (3/10)U[2/5,1]]. Then S_3(F,F,F) has
no cx-minimum. For every η ∈ (0,1/500], the law F_η obtained by replacing the atom by
(2/5)U[2/5-η/2, 2/5+η/2] has a unimodal density, positive exactly on (0,1), and
S_3(F_η,F_η,F_η) has no cx-minimum. In particular the weak form of the conjecture (bounded
interval, unimodal) is false at n = 3."
Here S_3(F,F,F) is the set of sums X_1+X_2+X_3 with X_i ~ F on an atomless probability space;
X ≤_cx Y iff E φ(X) ≤ E φ(Y) for every convex φ; a cx-minimum of a set is an element ≤_cx all
elements; F is unimodal if it has a density f and some m with f nondecreasing on (essinf F, m)
and nonincreasing on (m, esssup F).

(b) Lean definitions against the document (the convention is that of cxstrong/dep:cxmin:strong):
* `CxwLaws.Fw`, `CxwLaws.Feta η`: the two mixtures, literally (`CxwLaws.unif a b` = U[a,b]).
* `DepStrongII.CouplingF P Fm Y`: Y : Fin 3 → Ω → ℝ, each Y c measurable with law Fm; the sums
  Y 0 + Y 1 + Y 2 are the elements of S_3(Fm,Fm,Fm).
* atomless space: `EqAtomless.Atomless P`.
* cx-minimum: S* = Σ Y* with ∫ φ(S*) ≤ ∫ φ(S) for every convex φ : ℝ → ℝ and every S in S_3
  (Bochner integrals, as in cxstrong). The stronger stop-loss form (no element minimises
  E(S-t)_+ at every t; here already at t = 43/40 and t = 23/20 together) is also proved
  (`*_no_stoploss_minimum`), so the treatment of non-integrable φ(S) does not matter.
* unimodal density positive exactly on (0,1): `CxwLaws.dens η` with
  `Feta η = volume.withDensity (ofReal ∘ dens η)`, `0 < dens η x ↔ x ∈ Ioo 0 1`,
  `MonotoneOn (dens η) (Ioo 0 (2/5))`, `AntitoneOn (dens η) (Ioo (2/5) 1)` (mode m = 2/5), and
  essinf F_η = 0, esssup F_η = 1 in distribution-function form
  (`cdf (Feta η) x = 0 ↔ x ≤ 0`, `cdf (Feta η) x = 1 ↔ 1 ≤ x`).
Main theorems: `dep_cxmin_weak` (everything), `Fw_no_cx_minimum`, `Fw_no_stoploss_minimum`,
`Fw_certificate` (every element has (4/7)(E(S-43/40)_+ - U1) + (3/7)(E(S-23/20)_+ - U2) ≥
633/448000 while couplings with E(S-t_j)_+ ≤ U_j exist: Certificate 1 of the document),
`Feta_no_cx_minimum`, `Feta_unimodal`, `weak_conjecture_false`.

How the proof goes (the document's proof, with one change of route for F_η):
* lower bound for every coupling: the piecewise linear dual ψ of the document's table
  (CxwDual.lower_bound, 3∫ψ dF = 1421/64000, 3∫ψ dF_η = 1421/64000 - 3η/20);
* upper bounds: the document's two coupling tables, lifted to couplings of F (and directly of F_η,
  the atom cell being replaced by a uniform cell of width η) on the atomless space through ONE
  uniform variable (CxwEngine), with E(S - t1)_+ ≤ 4501/128000 + (539/1600)η and
  E(S - t2)_+ ≤ 13/8000 + (7/32)η (CxwData; at η = 0 these are the document's U1, U2).
* contradiction: 1421/64000 - 3η/20 > (4/7)(U1 + 539η/1600) + (3/7)(U2 + 7η/32) for η ≤ 1/500.

(c) Differences from the document.
* F_η is handled by a direct certificate (dual value of F_η computed exactly, couplings of F_η
  built directly) instead of the W_1-stability argument (transfer lemma + continuity of m_F). The
  statement proved is the same; the margin is 633/448000 - (3/20 + 77/400 + 3/32) η
  = 633/448000 - (349/800) η, positive for every η ≤ 1/500 (about 5.4e-4 at η = 1/500; the
  document gets 477/2240000 by W_1 transfer).
* The three-uniform joint mix of the document's lifting lemma is replaced by a shared position with
  alternating directions plus a chord bound; the bounds U1 = 4501/128000, U2 = 13/8000 come out
  the same (checked exactly).
* The multiset masses are spread over the three cyclic orderings rather than all six (same margins,
  same law of the sum).
Nothing is weakened: the claim is proved in full, on every atomless probability space.
-/
import CxwData

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section
namespace DepCxminWeak
open DepStrong DepStrongAtomless DepStrongII CxwEngine CxwLaws CxwDual CxwData

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lev1 : ((86 : ℤ) : ℝ) / 80 = 43/40 := by norm_num
theorem lev2 : ((92 : ℤ) : ℝ) / 80 = 23/20 := by norm_num

/-- the two witness couplings of the certificate, for the cell law with parameter η -/
theorem witnesses (ha : EqAtomless.Atomless P) {Fm : Measure ℝ} [IsProbabilityMeasure Fm]
    {η : ℝ} (hη : 0 ≤ η)
    (hcdf : ∀ x, Fm (Iic x) =
      ENNReal.ofReal (∑ i ∈ Finset.range 41, (tgt i : ℝ) / 9600 * cellG (loI η i) (wdI η i) x)) :
    (∃ Y, CouplingF P Fm Y ∧ stopLoss P Y (43/40) ≤ 4501/128000 + 539/1600 * η) ∧
    (∃ Y, CouplingF P Fm Y ∧ stopLoss P Y (23/20) ≤ 13/8000 + 7/32 * η) := by
  constructor
  · obtain ⟨Y, hYm, hYl, hYs⟩ := construct ha good1 hη
    refine ⟨Y, fun c => ⟨hYm c, map_eq_of_cdf (hYm c) _ hcdf (hYl c)⟩, ?_⟩
    rw [lev1] at hYs
    linarith
  · obtain ⟨Y, hYm, hYl, hYs⟩ := construct ha good2 hη
    refine ⟨Y, fun c => ⟨hYm c, map_eq_of_cdf (hYm c) _ hcdf (hYl c)⟩, ?_⟩
    rw [lev2] at hYs
    linarith

/-- the core: a law on [0,1] with the cell distribution function of parameter η ∈ [0,1/500] and
dual value 1421/64000 - 3η/20 has no element of S_3 minimising both stop-losses -/
theorem core (ha : EqAtomless.Atomless P) {Fm : Measure ℝ} [IsProbabilityMeasure Fm]
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1/500) (hsupp : ∀ᵐ x ∂Fm, x ∈ Icc (0:ℝ) 1)
    (hD : 3 * ∫ x, psi x ∂Fm = 1421/64000 - 3 * η / 20)
    (hcdf : ∀ x, Fm (Iic x) =
      ENNReal.ofReal (∑ i ∈ Finset.range 41, (tgt i : ℝ) / 9600 * cellG (loI η i) (wdI η i) x)) :
    ¬ ∃ Y, CouplingF P Fm Y ∧ ∀ Y', CouplingF P Fm Y' → ∀ t : ℝ,
      stopLoss P Y t ≤ stopLoss P Y' t := by
  rintro ⟨Y, hY, hmin⟩
  obtain ⟨⟨Y1, hY1, h1⟩, ⟨Y2, hY2, h2⟩⟩ := witnesses ha hη hcdf
  have m1 := hmin Y1 hY1 (43/40)
  have m2 := hmin Y2 hY2 (23/20)
  have low := lower_bound hsupp hY
  linarith

theorem stop_convex (t : ℝ) : ConvexOn ℝ univ (fun s => stop t s) := by
  unfold stop
  exact ((convexOn_id convex_univ).sub (concaveOn_const _ convex_univ)).sup
    (convexOn_const 0 convex_univ)

theorem Fw_cdf_cells (x : ℝ) : Fw (Iic x) =
    ENNReal.ofReal (∑ i ∈ Finset.range 41, (tgt i : ℝ) / 9600 * cellG (loI 0 i) (wdI 0 i) x) := by
  rw [Fw_Iic, cells_cdf_zero]

theorem Feta_cdf_cells {η : ℝ} (hη : 0 < η) (x : ℝ) : Feta η (Iic x) =
    ENNReal.ofReal (∑ i ∈ Finset.range 41, (tgt i : ℝ) / 9600 * cellG (loI η i) (wdI η i) x) := by
  rw [Feta_Iic hη, cells_cdf_eta hη]

/-- **F, stop-loss form**: no element of S_3(F,F,F) minimises E(S-t)_+ at every t -/
theorem Fw_no_stoploss_minimum (ha : EqAtomless.Atomless P) :
    ¬ ∃ Y, CouplingF P Fw Y ∧ ∀ Y', CouplingF P Fw Y' → ∀ t : ℝ,
      stopLoss P Y t ≤ stopLoss P Y' t :=
  core ha le_rfl (by norm_num) Fw_supp (by rw [int_psi_Fw]; ring) Fw_cdf_cells

/-- **F**: S_3(F,F,F) has no cx-minimum, on every atomless probability space -/
theorem Fw_no_cx_minimum (ha : EqAtomless.Atomless P) :
    ¬ ∃ Y, CouplingF P Fw Y ∧ ∀ Y', CouplingF P Fw Y' → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
      ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂P ≤ ∫ ω, φ (Y' 0 ω + Y' 1 ω + Y' 2 ω) ∂P := by
  rintro ⟨Y, hY, hmin⟩
  exact Fw_no_stoploss_minimum ha ⟨Y, hY, fun Y' hY' t => hmin Y' hY' _ (stop_convex t)⟩

/-- **Certificate 1 for F**: every element of S_3(F,F,F) has weighted regret at least 633/448000
against the bounds U1 = 4501/128000, U2 = 13/8000, which are attained up to equality-or-better by
explicit elements -/
theorem Fw_certificate (ha : EqAtomless.Atomless P) :
    (∀ Y, CouplingF P Fw Y →
      4/7 * (stopLoss P Y (43/40) - 4501/128000) + 3/7 * (stopLoss P Y (23/20) - 13/8000) ≥
        633/448000) ∧
    (∃ Y, CouplingF P Fw Y ∧ stopLoss P Y (43/40) ≤ 4501/128000) ∧
    (∃ Y, CouplingF P Fw Y ∧ stopLoss P Y (23/20) ≤ 13/8000) := by
  obtain ⟨⟨Y1, hY1, h1⟩, ⟨Y2, hY2, h2⟩⟩ := witnesses (P := P) ha le_rfl Fw_cdf_cells
  refine ⟨fun Y hY => ?_, ⟨Y1, hY1, by linarith⟩, ⟨Y2, hY2, by linarith⟩⟩
  have := lower_bound Fw_supp hY
  rw [int_psi_Fw] at this
  linarith

/-- **F_η, stop-loss form** -/
theorem Feta_no_stoploss_minimum (ha : EqAtomless.Atomless P) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1/500) :
    ¬ ∃ Y, CouplingF P (Feta η) Y ∧ ∀ Y', CouplingF P (Feta η) Y' → ∀ t : ℝ,
      stopLoss P Y t ≤ stopLoss P Y' t := by
  haveI := Feta_prob hη
  exact core ha hη.le hη1 (Feta_supp hη hη1) (int_psi_Feta hη hη1) (Feta_cdf_cells hη)

/-- **F_η**: S_3(F_η,F_η,F_η) has no cx-minimum, for every η ∈ (0, 1/500] -/
theorem Feta_no_cx_minimum (ha : EqAtomless.Atomless P) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/500) :
    ¬ ∃ Y, CouplingF P (Feta η) Y ∧ ∀ Y', CouplingF P (Feta η) Y' → ∀ φ : ℝ → ℝ,
      ConvexOn ℝ univ φ →
      ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂P ≤ ∫ ω, φ (Y' 0 ω + Y' 1 ω + Y' 2 ω) ∂P := by
  rintro ⟨Y, hY, hmin⟩
  exact Feta_no_stoploss_minimum ha hη hη1 ⟨Y, hY, fun Y' hY' t => hmin Y' hY' _ (stop_convex t)⟩

/-- **F_η has a unimodal density, positive exactly on (0,1)** -/
theorem Feta_unimodal {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/500) :
    IsProbabilityMeasure (Feta η) ∧
    Feta η = volume.withDensity (fun x => ENNReal.ofReal (dens η x)) ∧
    (∀ x, 0 ≤ dens η x) ∧
    (∀ x, 0 < dens η x ↔ x ∈ Ioo (0:ℝ) 1) ∧
    MonotoneOn (dens η) (Ioo 0 (2/5)) ∧ AntitoneOn (dens η) (Ioo (2/5) 1) ∧
    (∀ x, cdf (Feta η) x = 0 ↔ x ≤ 0) ∧ (∀ x, cdf (Feta η) x = 1 ↔ 1 ≤ x) :=
  ⟨Feta_prob hη, Feta_eq_withDensity hη, dens_nonneg hη hη1, dens_pos_iff hη hη1,
    (dens_unimodal hη hη1).1, (dens_unimodal hη hη1).2, cdf_Feta_eq_zero_iff hη hη1,
    cdf_Feta_eq_one_iff hη hη1⟩

/-- **dep:cxmin:weak**, on every atomless probability space -/
theorem dep_cxmin_weak (ha : EqAtomless.Atomless P) :
    (¬ ∃ Y, CouplingF P Fw Y ∧ ∀ Y', CouplingF P Fw Y' → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
      ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂P ≤ ∫ ω, φ (Y' 0 ω + Y' 1 ω + Y' 2 ω) ∂P) ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/500 →
      (IsProbabilityMeasure (Feta η) ∧
        Feta η = volume.withDensity (fun x => ENNReal.ofReal (dens η x)) ∧
        (∀ x, 0 ≤ dens η x) ∧ (∀ x, 0 < dens η x ↔ x ∈ Ioo (0:ℝ) 1) ∧
        MonotoneOn (dens η) (Ioo 0 (2/5)) ∧ AntitoneOn (dens η) (Ioo (2/5) 1) ∧
        (∀ x, cdf (Feta η) x = 0 ↔ x ≤ 0) ∧ (∀ x, cdf (Feta η) x = 1 ↔ 1 ≤ x)) ∧
      (¬ ∃ Y, CouplingF P (Feta η) Y ∧ ∀ Y', CouplingF P (Feta η) Y' → ∀ φ : ℝ → ℝ,
        ConvexOn ℝ univ φ →
        ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂P ≤ ∫ ω, φ (Y' 0 ω + Y' 1 ω + Y' 2 ω) ∂P) :=
  ⟨Fw_no_cx_minimum ha, fun η hη hη1 => ⟨Feta_unimodal hη hη1, Feta_no_cx_minimum ha hη hη1⟩⟩

/-- **In particular**: there is a law with a unimodal density, positive exactly on the bounded
interval (0,1), such that S_3(F,F,F) has no cx-minimum on any atomless probability space (the
weak form of the conjecture fails at n = 3). -/
theorem weak_conjecture_false :
    ∃ (Fm : Measure ℝ) (f : ℝ → ℝ), IsProbabilityMeasure Fm ∧
      Fm = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      (∀ x, 0 < f x ↔ x ∈ Ioo (0:ℝ) 1) ∧ (∀ x, 0 ≤ f x) ∧
      (∃ m, MonotoneOn f (Ioo 0 m) ∧ AntitoneOn f (Ioo m 1)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
        EqAtomless.Atomless P →
        ¬ ∃ Y, CouplingF P Fm Y ∧ ∀ Y', CouplingF P Fm Y' → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
          ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂P ≤ ∫ ω, φ (Y' 0 ω + Y' 1 ω + Y' 2 ω) ∂P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := Feta_unimodal (η := 1/500) (by norm_num) le_rfl
  exact ⟨Feta (1/500), dens (1/500), h1, h2, h4, h3, ⟨2/5, h5, h6⟩,
    fun P _ ha => Feta_no_cx_minimum (P := P) ha (by norm_num) le_rfl⟩

end DepCxminWeak

#print axioms DepCxminWeak.dep_cxmin_weak
#print axioms DepCxminWeak.Fw_no_cx_minimum
#print axioms DepCxminWeak.Fw_no_stoploss_minimum
#print axioms DepCxminWeak.Fw_certificate
#print axioms DepCxminWeak.Feta_no_cx_minimum
#print axioms DepCxminWeak.Feta_no_stoploss_minimum
#print axioms DepCxminWeak.Feta_unimodal
#print axioms DepCxminWeak.weak_conjecture_false
