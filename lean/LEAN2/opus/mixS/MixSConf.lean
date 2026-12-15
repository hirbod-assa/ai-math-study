/-
MixSConf (opus/mixS, 12 Dec 2026): configurations and how they give floors for dep:mix:S.

Document: APPROACH/proofs/dep.tex, Lemma depP:mix:sym (configurations) and the finite / continuum
mixture lemma depP:mix:sharp-lem-mix in the explicit form in which it is used (the components are
built by explicit measurable formulas, so no measurable-selection theorem is needed; this is the
route of Remark depP:mix:sharp-rem-sel, "the convex weights are chosen by an explicit Borel rule").

* `IsConfI ρ m Z I s`: a random vector `Z = (Z_1,...,Z_m)` on a probability space `(Ω', ρ)`, measurable,
  whose intensity functional is `I` (for every measurable `f ≥ 0`, `E Σ_i f(Z_i) = I f`) and whose
  sum is `≥ s` almost surely.  `IsConf ρ m Z B s` is the case `I f = m ∫ f dB`, i.e. the intensity
  is `m B` (document: "the intensity equals mB").
* `mem_floors_of_conf` (Lemma depP:mix:sym): a configuration of `G` with floor `s` gives a coupling
  of `m` copies of `G` on every atomless probability space with floor `s`, so `s ∈ floors P G m`.
  A uniform cyclic relabelling replaces the uniform random permutation of the document.
* `conf_mix2`: two-component mixture (choose a component with a uniform selector).
* `conf_param`: continuum mixture over a parameter `θ ~ ν` of a jointly measurable family.
* `conf_cons`: prepend a deterministic point `x` (the jackpot value).
-/
import MixSys

open MeasureTheory Filter Set
open scoped ENNReal

namespace MixSO
open MixWeak MixSys

noncomputable abbrev Lu : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance Lu_prob : IsProbabilityMeasure Lu := ⟨by simp [Lu, Real.volume_Ioo]⟩

theorem ae_Lu : ∀ᵐ v ∂Lu, v ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

/-- a configuration with intensity functional `I` and floor `s` -/
def IsConfI {Ω' : Type*} [MeasurableSpace Ω'] (ρ : Measure Ω') (m : ℕ) (Z : Ω' → Fin m → ℝ)
    (I : (ℝ → ℝ≥0∞) → ℝ≥0∞) (s : ℝ) : Prop :=
  Measurable Z ∧ (∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ ω, ∑ i, f (Z ω i) ∂ρ = I f) ∧
    ∀ᵐ ω ∂ρ, s ≤ ∑ i, Z ω i

/-- a configuration of `m` points with intensity `m B` and floor `s` -/
def IsConf {Ω' : Type*} [MeasurableSpace Ω'] (ρ : Measure Ω') (m : ℕ) (Z : Ω' → Fin m → ℝ)
    (B : Measure ℝ) (s : ℝ) : Prop :=
  IsConfI ρ m Z (fun f => (m : ℝ≥0∞) * ∫⁻ x, f x ∂B) s

theorem IsConfI.mono_floor {Ω' : Type*} [MeasurableSpace Ω'] {ρ : Measure Ω'} {m : ℕ}
    {Z : Ω' → Fin m → ℝ} {I : (ℝ → ℝ≥0∞) → ℝ≥0∞} {s s' : ℝ} (h : IsConfI ρ m Z I s)
    (hs : s' ≤ s) : IsConfI ρ m Z I s' :=
  ⟨h.1, h.2.1, h.2.2.mono fun _ hω => hs.trans hω⟩

theorem IsConfI.congr {Ω' : Type*} [MeasurableSpace Ω'] {ρ : Measure Ω'} {m : ℕ}
    {Z : Ω' → Fin m → ℝ} {I I' : (ℝ → ℝ≥0∞) → ℝ≥0∞} {s : ℝ} (h : IsConfI ρ m Z I s)
    (hI : ∀ f : ℝ → ℝ≥0∞, Measurable f → I f = I' f) : IsConfI ρ m Z I' s :=
  ⟨h.1, fun f hf => (h.2.1 f hf).trans (hI f hf), h.2.2⟩

/-! ### Cyclic symmetrisation and realisation (Lemma depP:mix:sym) -/

/-- reduction of a natural number to `Fin n` -/
def toFin (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩

/-- a uniform index from a uniform phase -/
noncomputable def idx (n : ℕ) (hn : 1 ≤ n) (v : ℝ) : Fin n := toFin n hn ⌊(n : ℝ) * v⌋₊

theorem measurable_idx {n : ℕ} (hn : 1 ≤ n) : Measurable (idx n hn) :=
  (measurable_from_nat (f := toFin n hn)).comp ((measurable_const_mul (n : ℝ)).nat_floor)

/-- the cyclically relabelled vector -/
noncomputable def symZ {Ω' : Type*} {m : ℕ} (hm : 1 ≤ m) (Z : Ω' → Fin m → ℝ) (p : Ω' × ℝ) :
    Fin m → ℝ := fun i => Z p.1 (i + idx m hm p.2)

theorem measurable_symZ {Ω' : Type*} [MeasurableSpace Ω'] {m : ℕ} (hm : 1 ≤ m)
    {Z : Ω' → Fin m → ℝ} (hZ : Measurable Z) : Measurable (symZ hm Z) := by
  rw [measurable_pi_iff]
  intro i
  have h2 : Measurable fun p : Ω' × ℝ => (i + idx m hm p.2 : Fin m) :=
    (measurable_of_countable (fun k : Fin m => i + k)).comp ((measurable_idx hm).comp measurable_snd)
  have : (fun p : Ω' × ℝ => symZ hm Z p i) = fun p => (fun q : Ω' × Fin m => Z q.1 q.2) (p.1, i + idx m hm p.2) := rfl
  rw [this]
  exact (measurable_from_prod_countable_left (f := fun q : Ω' × Fin m => Z q.1 q.2) fun k => (measurable_pi_apply k).comp hZ).comp
    (measurable_fst.prodMk h2)

theorem symZ_marginal {Ω' : Type*} [MeasurableSpace Ω'] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {m : ℕ} (hm : 1 ≤ m) {Z : Ω' → Fin m → ℝ} {B : Measure ℝ} {s : ℝ} (hc : IsConf ρ m Z B s)
    (i : Fin m) :
    ((ρ.prod Lu).map (symZ hm Z)).map (fun x => x i) = B := by
  have : NeZero m := ⟨by omega⟩
  have hZ := hc.1
  have hS := measurable_symZ hm hZ
  rw [Measure.map_map (measurable_pi_apply i) hS, Measure.ext_iff_lintegral]
  intro f hf
  have hfm : Measurable fun p : Ω' × ℝ => f (Z p.1 (i + idx m hm p.2)) :=
    hf.comp ((measurable_pi_apply i).comp hS)
  rw [lintegral_map hf ((measurable_pi_apply i).comp hS)]
  change ∫⁻ p, f (Z p.1 (i + idx m hm p.2)) ∂(ρ.prod Lu) = _
  rw [lintegral_prod _ hfm.aemeasurable]
  have hinner : ∀ ω, (m : ℝ≥0∞) * ∫⁻ v, f (Z ω (i + idx m hm v)) ∂Lu = ∑ k, f (Z ω k) := by
    intro ω
    have h := floor_index m (fun k : ℕ => f (Z ω (i + toFin m hm k)))
    rw [show (∫⁻ v, f (Z ω (i + idx m hm v)) ∂Lu) =
      ∫⁻ v in Ioo (0 : ℝ) 1, f (Z ω (i + toFin m hm ⌊(m : ℝ) * v⌋₊)) from rfl, h]
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => f (Z ω (i + toFin m hm k))) m]
    have e1 : ∀ k : Fin m, toFin m hm (k : ℕ) = k := fun k => Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp_rw [e1]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun k => f (Z ω k))
  have hmne : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have key : (m : ℝ≥0∞) * ∫⁻ ω, ∫⁻ v, f (Z ω (i + idx m hm v)) ∂Lu ∂ρ = (m : ℝ≥0∞) * ∫⁻ x, f x ∂B := by
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)]
    simp_rw [hinner]
    exact hc.2.1 f hf
  exact (ENNReal.mul_right_inj hmne (ENNReal.natCast_ne_top m)).1 key

theorem symZ_floor {Ω' : Type*} [MeasurableSpace Ω'] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {m : ℕ} (hm : 1 ≤ m) {Z : Ω' → Fin m → ℝ} {I : (ℝ → ℝ≥0∞) → ℝ≥0∞} {s : ℝ}
    (hc : IsConfI ρ m Z I s) : ∀ᵐ x ∂((ρ.prod Lu).map (symZ hm Z)), s ≤ ∑ i, x i := by
  have : NeZero m := ⟨by omega⟩
  have hS := measurable_symZ hm hc.1
  rw [ae_map_iff hS.aemeasurable (measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))]
  refine (Measure.quasiMeasurePreserving_fst.ae hc.2.2).mono fun p hp => ?_
  have : ∑ i, symZ hm Z p i = ∑ i, Z p.1 i :=
    Equiv.sum_comp (Equiv.addRight (idx m hm p.2)) (fun k => Z p.1 k)
  rw [this]; exact hp

/-- **Lemma depP:mix:sym.** A configuration of `m ≥ 1` points of `G` with floor `s` gives, on every
atomless probability space, a coupling of `m` copies of `G` whose sum is `≥ s` a.s. -/
theorem mem_floors_of_conf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) {Ω' : Type*} [MeasurableSpace Ω'] {ρ : Measure Ω'}
    [IsProbabilityMeasure ρ] {m : ℕ} (hm : 1 ≤ m) {Z : Ω' → Fin m → ℝ} {G : Measure ℝ} {s : ℝ}
    (hc : IsConf ρ m Z G s) : s ∈ floors P G m := by
  have hS := measurable_symZ hm hc.1
  set π : Measure (Fin m → ℝ) := (ρ.prod Lu).map (symZ hm Z) with hπ
  have : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  obtain ⟨ϑ, hϑ, hmap⟩ := AtomlessUniform.realise_atomless ha π
  refine ⟨fun i ω => ϑ ω i, fun i => ⟨(measurable_pi_apply i).comp hϑ, ?_⟩, ?_⟩
  · show P.map ((fun x : Fin m → ℝ => x i) ∘ ϑ) = G
    rw [← Measure.map_map (measurable_pi_apply i) hϑ, hmap]
    exact symZ_marginal hm hc i
  · have h := symZ_floor hm hc
    rw [← hπ, ← hmap] at h
    exact ae_of_ae_map hϑ.aemeasurable h

/-! ### Mixtures -/

theorem lintegral_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] {F : α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z.1 ∂(μ.prod ν) = ∫⁻ x, F x ∂μ := by
  rw [← lintegral_map hF measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem lintegral_snd_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] {F : β → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ z, F z.2 ∂(μ.prod ν) = ∫⁻ y, F y ∂ν := by
  rw [← lintegral_map hF measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

theorem Lu_Iio {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Lu (Iio p) = ENNReal.ofReal p := by
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Iio p ∩ Ioo (0 : ℝ) 1 = Ioo 0 p := by
    ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, h2, by linarith⟩
  rw [this, Real.volume_Ioo, sub_zero]

theorem Lu_Ici {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Lu (Ici p) = ENNReal.ofReal (1 - p) := by
  rw [Measure.restrict_apply measurableSet_Ici]
  have : Ici p ∩ Ioo (0 : ℝ) 1 = Ico p 1 \ {0} := by
    ext u; simp only [mem_inter_iff, mem_Ici, mem_Ioo, Set.mem_sdiff, mem_Ico, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2.ne'⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, lt_of_le_of_ne (hp0.trans h1) (Ne.symm h2), h3⟩
  rw [this, measure_sdiff_null (Real.volume_singleton), Real.volume_Ico]

/-- **Two-component mixture.** With probability `p` use the first configuration, else the second. -/
theorem conf_mix2 {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {ρ₁ : Measure Ω₁}
    {ρ₂ : Measure Ω₂} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {m : ℕ}
    {Z₁ : Ω₁ → Fin m → ℝ} {Z₂ : Ω₂ → Fin m → ℝ} {I₁ I₂ : (ℝ → ℝ≥0∞) → ℝ≥0∞} {s : ℝ}
    (h₁ : IsConfI ρ₁ m Z₁ I₁ s) (h₂ : IsConfI ρ₂ m Z₂ I₂ s) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsConfI (Lu.prod (ρ₁.prod ρ₂)) m
      (fun q => if q.1 < p then Z₁ q.2.1 else Z₂ q.2.2)
      (fun f => ENNReal.ofReal p * I₁ f + ENNReal.ofReal (1 - p) * I₂ f) s := by
  have hsel : MeasurableSet {q : ℝ × (Ω₁ × Ω₂) | q.1 < p} :=
    measurableSet_lt measurable_fst measurable_const
  have hZ : Measurable fun q : ℝ × (Ω₁ × Ω₂) => if q.1 < p then Z₁ q.2.1 else Z₂ q.2.2 :=
    Measurable.ite hsel (h₁.1.comp (measurable_fst.comp measurable_snd))
      (h₂.1.comp (measurable_snd.comp measurable_snd))
  refine ⟨hZ, fun f hf => ?_, ?_⟩
  · have m1 : Measurable fun ω => ∑ i, f (Z₁ ω i) :=
      Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp h₁.1)
    have m2 : Measurable fun ω => ∑ i, f (Z₂ ω i) :=
      Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp h₂.1)
    have hF : Measurable fun q : ℝ × (Ω₁ × Ω₂) =>
        ∑ i, f ((if q.1 < p then Z₁ q.2.1 else Z₂ q.2.2) i) :=
      Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp hZ)
    rw [lintegral_prod _ hF.aemeasurable]
    have hin : ∀ u : ℝ, ∫⁻ ω : Ω₁ × Ω₂, ∑ i, f ((if (u, ω).1 < p then Z₁ (u, ω).2.1
        else Z₂ (u, ω).2.2) i) ∂(ρ₁.prod ρ₂) =
        (Iio p).indicator (fun _ => I₁ f) u + (Ici p).indicator (fun _ => I₂ f) u := by
      intro u
      by_cases h : u < p
      · simp only [h, ite_true]
        rw [lintegral_fst_prob ρ₁ ρ₂ m1, h₁.2.1 f hf, indicator_of_mem (show u ∈ Iio p from h),
          indicator_of_notMem (show u ∉ Ici p from fun h' => absurd h (not_lt.2 h')), add_zero]
      · simp only [h, ite_false]
        rw [lintegral_snd_prob ρ₁ ρ₂ m2, h₂.2.1 f hf, indicator_of_notMem (show u ∉ Iio p from h),
          indicator_of_mem (show u ∈ Ici p from not_lt.1 h), zero_add]
    simp_rw [hin]
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Iio),
      lintegral_indicator_const measurableSet_Iio, lintegral_indicator_const measurableSet_Ici,
      Lu_Iio hp0 hp1, Lu_Ici hp0 hp1, mul_comm (I₁ f), mul_comm (I₂ f)]
  · have a1 : ∀ᵐ q ∂(Lu.prod (ρ₁.prod ρ₂)), s ≤ ∑ i, Z₁ q.2.1 i :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h₁.2.2)
    have a2 : ∀ᵐ q ∂(Lu.prod (ρ₁.prod ρ₂)), s ≤ ∑ i, Z₂ q.2.2 i :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h₂.2.2)
    filter_upwards [a1, a2] with q hq1 hq2
    by_cases h : q.1 < p
    · simp only [h, ite_true]; exact hq1
    · simp only [h, ite_false]; exact hq2

/-- **Continuum mixture** over a parameter `θ ~ ν` of a jointly measurable family of configurations
with a common floor. -/
theorem conf_param {Θ Ω' : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω'] (ν : Measure Θ)
    [SFinite ν] {ρ : Measure Ω'} [IsProbabilityMeasure ρ] {m : ℕ} {Z : Θ × Ω' → Fin m → ℝ}
    (hZ : Measurable Z) {I : Θ → (ℝ → ℝ≥0∞) → ℝ≥0∞} {s : ℝ}
    (h : ∀ θ, IsConfI ρ m (fun ω => Z (θ, ω)) (I θ) s) :
    IsConfI (ν.prod ρ) m Z (fun f => ∫⁻ θ, I θ f ∂ν) s := by
  refine ⟨hZ, fun f hf => ?_, ?_⟩
  · have hF : Measurable fun q : Θ × Ω' => ∑ i, f (Z q i) :=
      Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp hZ)
    rw [lintegral_prod _ hF.aemeasurable]
    exact lintegral_congr fun θ => (h θ).2.1 f hf
  · have hS : MeasurableSet {q : Θ × Ω' | s ≤ ∑ i, Z q i} :=
      measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp hZ)
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 (ae_of_all _ fun θ => (h θ).2.2)

/-- **Prepending a point** (the jackpot value). -/
theorem conf_cons {Ω' : Type*} [MeasurableSpace Ω'] {ρ : Measure Ω'} [IsProbabilityMeasure ρ]
    {m : ℕ} {Z : Ω' → Fin m → ℝ} {I : (ℝ → ℝ≥0∞) → ℝ≥0∞} {s : ℝ} (h : IsConfI ρ m Z I s)
    (x : ℝ) : IsConfI ρ (m + 1) (fun ω => Fin.cons x (Z ω)) (fun f => f x + I f) (x + s) := by
  refine ⟨?_, fun f hf => ?_, ?_⟩
  · rw [measurable_pi_iff]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact measurable_const
    · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp h.1
  · simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, h.2.1 f hf]
  · refine h.2.2.mono fun ω hω => ?_
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    linarith

end MixSO

#print axioms MixSO.mem_floors_of_conf
#print axioms MixSO.conf_mix2
#print axioms MixSO.conf_param
#print axioms MixSO.conf_cons
