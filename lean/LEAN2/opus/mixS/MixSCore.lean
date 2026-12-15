/-
MixSCore (opus/mixS, 12 Dec 2026): **the core lemma** (APPROACH/proofs/dep.tex, Lemma
depP:mix:sharp-lem-T3), for a measurable family of laws indexed by a parameter `θ`.

Statement (`core_lemma`).  Let `J ≥ 2`, `ε > 0`, `R`, `dinv` reals and `m` a natural number.  For each
`θ` let `B θ` be a probability law on `[0, L θ]`, `α θ = (α_1,...,α_J)` points of `[0, L θ]` with
`α_J - α_1 > 0`, `1/(α_J - α_1) ≤ dinv` (document: `|d|_∞ = 1/(α_J - α_1)`), which form an
`ε`-absorber with constant `R` (`y ∈ conv S_ε(y)` whenever `Σ y = m'` and `min y ≥ R`), and masses
`a θ j > 0` with `Σ_j a θ j < 1` and `A' = Σ_j a_j δ_{α_j} ≤ B θ`.  If
`m a_j - 1 - 2 L dinv ≥ R` for all `j` (document: condition (sharp-eq-T3cond)), then the explicit
configuration `coreCfg` (three uniforms: rounding `V_1`, sampling phase `U`, count draw `V_3`) has
intensity `m B θ` and sum `≥ m mean(B θ) - ε` almost surely, for every `θ`, and it is jointly
measurable in `(θ, V_1, U, V_3)`.

Differences from the document: (i) the document's hypothesis `a ≤ 1` is replaced by `a < 1` (the
applications halve the atom masses, so `a ≤ 1/2`); (ii) measurability of the family is part of the
statement (needed for the continuum mixtures over the jackpot value and over `ξ`); the hypotheses on
the family are measurability of `θ ↦ B θ((-∞,t])`, of `θ ↦ mean(B θ)` and of `L, α, a`.
-/
import MixSCoreP

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixSO
open MixS MixWeak MixSys

/-- the hypotheses of the core lemma for a family -/
structure CoreHyp {Θ : Type*} [MeasurableSpace Θ] {J : ℕ} (hJ : 2 ≤ J) (ε R dinv : ℝ) (m : ℕ)
    (B : Θ → Measure ℝ) (L : Θ → ℝ) (α a : Θ → Fin J → ℝ) : Prop where
  blaw : ∀ θ, BLaw (B θ) (L θ)
  mB : ∀ t, Measurable fun θ => B θ (Iic t)
  mmean : Measurable fun θ => ∫ x, x ∂(B θ)
  mα : Measurable α
  ma : Measurable a
  α0 : ∀ θ j, 0 ≤ α θ j
  αL : ∀ θ j, α θ j ≤ L θ
  spread : ∀ θ, 0 < α θ (i1 hJ) - α θ (i0 hJ)
  dinv_ge : ∀ θ, 1 / (α θ (i1 hJ) - α θ (i0 hJ)) ≤ dinv
  a0 : ∀ θ j, 0 < a θ j
  a1 : ∀ θ, asum (a θ) < 1
  dom : ∀ θ, Aat (α θ) (a θ) ≤ B θ
  absorb : ∀ θ (m' : ℕ) (y : Fin J → ℝ), ∑ j, y j = m' → (∀ j, R ≤ y j) →
    y ∈ convexHull ℝ (absS (α θ) ε m' y)
  big : ∀ θ j, R ≤ m * a θ j - 1 - 2 * L θ * dinv

/-- the probability space of the core configuration: three independent uniforms -/
noncomputable abbrev ρ3 : Measure ((ℝ × ℝ) × ℝ) := (Lu.prod Lu).prod Lu

section defs
variable {Θ : Type*} {J : ℕ} (hJ : 2 ≤ J) (ε : ℝ) (m : ℕ) (B : Θ → Measure ℝ) (α a : Θ → Fin J → ℝ)

/-- `D_θ` -/
noncomputable def cD (θ : Θ) : Measure ℝ := Dlaw (B θ) (α θ) (a θ)

/-- `N_D` -/
noncomputable def cN (θ : Θ) (v : ℝ) : ℕ := NDf m (asum (a θ)) v

/-- `ᾱ_A` -/
noncomputable def cab (θ : Θ) : ℝ := (∑ j, a θ j * α θ j) / asum (a θ)

/-- `S_D` -/
noncomputable def cS (θ : Θ) (v U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (cN m a θ v), qf (cD B α a θ) ((U + k) / (cN m a θ v))

/-- `z` -/
noncomputable def cz (θ : Θ) (v U : ℝ) : ℝ :=
  ((cN m a θ v : ℝ) - m * (1 - asum (a θ))) * ((∫ x, x ∂(cD B α a θ)) - cab α a θ) +
    (cS m B α a θ v U - cN m a θ v * ∫ x, x ∂(cD B α a θ))

/-- `y` -/
noncomputable def cy (θ : Θ) (v U : ℝ) : Fin J → ℝ :=
  yv m (cN m a θ v) (a θ) (cz m B α a θ v U) (dvec hJ (α θ))

/-- **the core configuration** -/
noncomputable def coreCfg (p : Θ × ((ℝ × ℝ) × ℝ)) : Fin m → ℝ :=
  coreZ m (cD B α a p.1) (α p.1) (cN m a p.1 p.2.1.1) p.2.1.2
    (kvec (m := m) (lam ε (α p.1) (cy hJ m B α a p.1 p.2.1.1 p.2.1.2)) p.2.2)

end defs

theorem ae_pair' : ∀ᵐ q ∂(Lu.prod Lu), q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_fst.ae ae_Lu).and (Measure.quasiMeasurePreserving_snd.ae ae_Lu)

theorem measurable_comp_nat {X : Type*} [MeasurableSpace X] {N : X → ℕ} (hN : Measurable N)
    {G : X → ℕ → ℝ} (hG : ∀ n, Measurable fun x => G x n) : Measurable fun x => G x (N x) := by
  have h : Measurable fun q : X × ℕ => G q.1 q.2 := measurable_from_prod_countable_left hG
  exact h.comp (measurable_id.prodMk hN)

section main
variable {Θ : Type*} [MeasurableSpace Θ] {J : ℕ} {hJ : 2 ≤ J} {ε R dinv : ℝ} {m : ℕ}
  {B : Θ → Measure ℝ} {L : Θ → ℝ} {α a : Θ → Fin J → ℝ}

theorem CoreHyp.dinv_nonneg (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) : 0 ≤ dinv :=
  (div_nonneg zero_le_one (H.spread θ).le).trans (H.dinv_ge θ)

theorem CoreHyp.asum_pos (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) : 0 < asum (a θ) :=
  Finset.sum_pos (fun j _ => H.a0 θ j) ⟨i0 hJ, Finset.mem_univ _⟩

theorem CoreHyp.Dblaw (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) : BLaw (cD B α a θ) (L θ) :=
  Dlaw_blaw (H.blaw θ) (H.a0 θ) (H.a1 θ) (H.dom θ)

theorem CoreHyp.meanB (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) :
    ∫ x, x ∂(B θ) = (1 - asum (a θ)) * ∫ x, x ∂(cD B α a θ) + ∑ j, a θ j * α θ j :=
  mean_B (H.blaw θ) (H.a0 θ) (H.a1 θ) (H.dom θ)

theorem CoreHyp.mean_cD (H : CoreHyp hJ ε R dinv m B L α a) (θ : Θ) :
    ∫ x, x ∂(cD B α a θ) = ((∫ x, x ∂(B θ)) - ∑ j, a θ j * α θ j) / (1 - asum (a θ)) := by
  have h1 := one_sub_pos (H.a1 θ)
  rw [H.meanB θ]; field_simp; ring

theorem CoreHyp.m_asum (H : CoreHyp hJ ε R dinv m B L α a) : Measurable fun θ => asum (a θ) :=
  Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp H.ma

theorem CoreHyp.m_sa (H : CoreHyp hJ ε R dinv m B L α a) :
    Measurable fun θ => ∑ j, a θ j * α θ j :=
  Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp H.ma).mul ((measurable_pi_apply j).comp H.mα)

theorem CoreHyp.m_meanD (H : CoreHyp hJ ε R dinv m B L α a) :
    Measurable fun θ => ∫ x, x ∂(cD B α a θ) := by
  have : (fun θ => ∫ x, x ∂(cD B α a θ)) =
      fun θ => ((∫ x, x ∂(B θ)) - ∑ j, a θ j * α θ j) / (1 - asum (a θ)) :=
    funext H.mean_cD
  rw [this]
  exact (H.mmean.sub H.m_sa).div (measurable_const.sub H.m_asum)

theorem CoreHyp.m_cD_Iic (H : CoreHyp hJ ε R dinv m B L α a) (t : ℝ) :
    Measurable fun θ => cD B α a θ (Iic t) := by
  have e : ∀ θ, cD B α a θ (Iic t) = (ENNReal.ofReal (1 - asum (a θ)))⁻¹ *
      (B θ (Iic t) - ∑ j, ENNReal.ofReal (a θ j) * (Iic t).indicator 1 (α θ j)) := by
    intro θ
    rw [cD, Dlaw, Measure.smul_apply, Measure.sub_apply measurableSet_Iic (H.dom θ),
      Aat_apply _ _ measurableSet_Iic, smul_eq_mul]
  simp_rw [e]
  refine (ENNReal.measurable_ofReal.comp (measurable_const.sub H.m_asum)).inv.mul ?_
  refine (H.mB t).sub (Finset.measurable_sum _ fun j _ => ?_)
  exact (ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp H.ma)).mul
    ((measurable_const.indicator measurableSet_Iic).comp ((measurable_pi_apply j).comp H.mα))

theorem CoreHyp.m_qf (H : CoreHyp hJ ε R dinv m B L α a) :
    Measurable fun p : Θ × ℝ => qf (cD B α a p.1) p.2 :=
  measurable_qf_param (fun θ => (H.Dblaw θ).prob) H.m_cD_Iic

variable {X : Type*} [MeasurableSpace X] {f : X → Θ} {g h : X → ℝ}

theorem CoreHyp.m_qf2 (H : CoreHyp hJ ε R dinv m B L α a) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => qf (cD B α a (f x)) (g x) := by
  have h2 := H.m_qf
  have h3 : Measurable fun x => (f x, g x) := hf.prodMk hg
  exact Measurable.comp (g := fun p : Θ × ℝ => qf (cD B α a p.1) p.2) (f := fun x => (f x, g x)) h2 h3

theorem CoreHyp.m_cN2 (H : CoreHyp hJ ε R dinv m B L α a) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => cN m a (f x) (g x) := by
  unfold cN NDf
  have h1 : Measurable fun x => asum (a (f x)) := H.m_asum.comp hf
  have h2 : Measurable fun x => (m : ℝ) * (1 - asum (a (f x))) + g x :=
    (measurable_const.mul (measurable_const.sub h1)).add hg
  exact h2.nat_floor

theorem CoreHyp.m_cNr (H : CoreHyp hJ ε R dinv m B L α a) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => (cN m a (f x) (g x) : ℝ) :=
  Measurable.comp (g := fun n : ℕ => (n : ℝ)) (f := fun x => cN m a (f x) (g x))
    measurable_from_nat (H.m_cN2 hf hg)

theorem CoreHyp.m_cS2 (H : CoreHyp hJ ε R dinv m B L α a) (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) : Measurable fun x => cS m B α a (f x) (g x) (h x) := by
  unfold cS
  refine measurable_comp_nat (G := fun x n => ∑ k ∈ Finset.range n,
    qf (cD B α a (f x)) ((h x + k) / n)) (H.m_cN2 hf hg) fun n => ?_
  refine Finset.measurable_sum _ fun k _ => ?_
  exact H.m_qf2 hf ((hh.add measurable_const).div measurable_const)

theorem CoreHyp.m_cz2 (H : CoreHyp hJ ε R dinv m B L α a) (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) : Measurable fun x => cz m B α a (f x) (g x) (h x) := by
  have hN := H.m_cNr hf hg
  have hab : Measurable fun x => cab α a (f x) := (H.m_sa.div H.m_asum).comp hf
  have hmD : Measurable fun x => ∫ y, y ∂(cD B α a (f x)) := H.m_meanD.comp hf
  have has : Measurable fun x => asum (a (f x)) := H.m_asum.comp hf
  unfold cz
  exact ((hN.sub (measurable_const.mul (measurable_const.sub has))).mul (hmD.sub hab)).add
    ((H.m_cS2 hf hg hh).sub (hN.mul hmD))

theorem measurable_dvec (hJ : 2 ≤ J) {Y : Type*} [MeasurableSpace Y] {f : Y → Fin J → ℝ}
    (hf : Measurable f) : Measurable fun x => dvec hJ (f x) := by
  rw [measurable_pi_iff]; intro j
  unfold dvec
  exact measurable_const.div (((measurable_pi_apply _).comp hf).sub ((measurable_pi_apply _).comp hf))

theorem CoreHyp.m_cy2 (H : CoreHyp hJ ε R dinv m B L α a) (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) : Measurable fun x => cy hJ m B α a (f x) (g x) (h x) := by
  have hN := H.m_cNr hf hg
  have has : Measurable fun x => asum (a (f x)) := H.m_asum.comp hf
  have hd := measurable_dvec hJ (H.mα.comp hf)
  have hz := H.m_cz2 hf hg hh
  rw [measurable_pi_iff]; intro j
  unfold cy yv
  exact ((measurable_const.sub hN).mul (((measurable_pi_apply j).comp (H.ma.comp hf)).div has)).add
    (hz.mul ((measurable_pi_apply j).comp hd))

theorem measurable_ext {Y : Type*} [MeasurableSpace Y] {f : Y → Fin J → ℝ} (hf : Measurable f)
    (j : ℕ) : Measurable fun x => ext (f x) j := by
  unfold ext
  by_cases h : j < J
  · simp only [h, dif_pos]; exact (measurable_pi_apply _).comp hf
  · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const

theorem measurable_coreZ {Y : Type*} [MeasurableSpace Y] {D : Y → Measure ℝ}
    (hD : ∀ {u : Y → ℝ}, Measurable u → Measurable fun x => qf (D x) (u x))
    {α' k : Y → Fin J → ℝ} (hα : Measurable α')
    (hk : Measurable k) {N : Y → ℕ} (hN : Measurable N) {U : Y → ℝ} (hU : Measurable U) (m : ℕ) :
    Measurable fun x => coreZ m (D x) (α' x) (N x) (U x) (k x) := by
  rw [measurable_pi_iff]; intro i
  unfold coreZ coreZn
  have hNr : Measurable fun x => (N x : ℝ) := measurable_from_nat.comp hN
  have hKr : ∀ j, Measurable fun x => Kr (k x) j := fun j =>
    Finset.measurable_sum _ fun j' _ => measurable_ext hk j'
  refine Measurable.ite (measurableSet_lt measurable_const hN) ?_ ?_
  · exact hD ((hU.add measurable_const).div hNr)
  · refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ (measurable_ext hα j) measurable_const
    exact (measurableSet_le (hKr j) (measurable_const.sub hNr)).inter
      (measurableSet_lt (measurable_const.sub hNr) (hKr (j + 1)))

theorem CoreHyp.m_coreCfg (H : CoreHyp hJ ε R dinv m B L α a) :
    Measurable (coreCfg hJ ε m B α a) := by
  have h1 : Measurable fun p : Θ × ((ℝ × ℝ) × ℝ) => p.1 := measurable_fst
  have h2 : Measurable fun p : Θ × ((ℝ × ℝ) × ℝ) => p.2.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable fun p : Θ × ((ℝ × ℝ) × ℝ) => p.2.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have h4 : Measurable fun p : Θ × ((ℝ × ℝ) × ℝ) => p.2.2 := measurable_snd.comp measurable_snd
  have hy : Measurable fun p : Θ × ((ℝ × ℝ) × ℝ) => cy hJ m B α a p.1 p.2.1.1 p.2.1.2 :=
    H.m_cy2 h1 h2 h3
  have hα1 : Measurable fun p : Θ × ((ℝ × ℝ) × ℝ) => α p.1 :=
    Measurable.comp (g := α) (f := fun p : Θ × ((ℝ × ℝ) × ℝ) => p.1) H.mα h1
  have hl : Measurable fun p : Θ × ((ℝ × ℝ) × ℝ) =>
      (lam ε (α p.1) (cy hJ m B α a p.1 p.2.1.1 p.2.1.2) : Kt J m → ℝ) :=
    Measurable.comp (g := fun q : (Fin J → ℝ) × (Fin J → ℝ) => (lam ε q.1 q.2 : Kt J m → ℝ))
      (f := fun p : Θ × ((ℝ × ℝ) × ℝ) => (α p.1, cy hJ m B α a p.1 p.2.1.1 p.2.1.2))
      (measurable_lam ε) (hα1.prodMk hy)
  have hk : Measurable fun p : Θ × ((ℝ × ℝ) × ℝ) =>
      kvec (m := m) (lam ε (α p.1) (cy hJ m B α a p.1 p.2.1.1 p.2.1.2)) p.2.2 :=
    Measurable.comp (g := fun q : (Kt J m → ℝ) × ℝ => kvec q.1 q.2)
      (f := fun p : Θ × ((ℝ × ℝ) × ℝ) =>
        ((lam ε (α p.1) (cy hJ m B α a p.1 p.2.1.1 p.2.1.2) : Kt J m → ℝ), p.2.2))
      measurable_kvec (hl.prodMk h4)
  have hN : Measurable fun p : Θ × ((ℝ × ℝ) × ℝ) => cN m a p.1 p.2.1.1 := H.m_cN2 h1 h2
  unfold coreCfg
  exact measurable_coreZ (D := fun p : Θ × ((ℝ × ℝ) × ℝ) => cD B α a p.1)
    (fun hu => H.m_qf2 h1 hu) hα1 hk hN h3 m

end main

end MixSO
