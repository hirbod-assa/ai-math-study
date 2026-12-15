/-
CMLattice (opus/mixdecr2, 12 Dec 2026): complete mixability from lattice approximations
(the 2011 complete-mixability paper, proof of Theorem 2.4 after Lemma 2.8), in an abstract form without densities.

`cm_of_shift_mono`: let d >= 2, P a probability law on R with mean μ > a, P((-inf,a]) = 0,
P([a + (d+1)(μ-a), inf)) = 0, and such that translating an interval [u,v) (u >= a) to the right does
not increase its mass. Then there is a joint law on R^(d+1) with all marginals P and
Σ z_i = (d+1) μ almost surely.

Proof: for each m the law is discretised on the lattice a + h Z, h = (μ-a)/(m+1) (x -> a + h⌊(x-a)/h⌋),
mixed with a small multiple of the uniform lattice law so that the lattice mass function has
centre exactly m+1 (the paper's λ_N), which is non-increasing; `cone_of_decr` (CMDiscrete) and
`jl_of_cone` (CMJoint) give a joint law with constant sum (d+1) μ; `cm_closure` (CMClosure) passes
to the limit m -> inf.
-/
import CMJoint
import CMClosure

open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace MixDecr2

/-- the lattice index of `x` -/
noncomputable def Jf (a h : ℝ) (x : ℝ) : ℤ := ⌊(x - a) / h⌋

theorem Jf_meas (a h : ℝ) : Measurable (Jf a h) :=
  Measurable.floor (by fun_prop)

theorem Jf_preimage (a : ℝ) {h : ℝ} (hh : 0 < h) (j : ℤ) :
    Jf a h ⁻¹' {j} = Ico (a + j * h) (a + (j + 1) * h) := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, Jf, Int.floor_eq_iff, mem_Ico]
  rw [le_div_iff₀ hh, div_lt_iff₀ hh]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem Jf_bounds (a : ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (Jf a h x : ℝ) * h ≤ x - a ∧ x - a < ((Jf a h x : ℝ) + 1) * h := by
  have h1 := Int.floor_le ((x - a) / h)
  have h2 := Int.lt_floor_add_one ((x - a) / h)
  rw [le_div_iff₀ hh] at h1
  rw [div_lt_iff₀ hh] at h2
  exact ⟨h1, h2⟩

/-- integral of a function of a finitely-valued integer map -/
theorem sf_integral {P : Measure ℝ} [IsFiniteMeasure P] {J : ℝ → ℤ} (hJ : Measurable J) (L : ℕ)
    (hae : ∀ᵐ x ∂P, 0 ≤ J x ∧ J x ≤ L) (F : ℤ → ℝ) :
    Integrable (fun x => F (J x)) P ∧
      ∫ x, F (J x) ∂P = ∑ j ∈ Finset.range (L + 1), F j * P.real (J ⁻¹' {(j : ℤ)}) := by
  set G : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (L + 1),
    F j * (J ⁻¹' {(j : ℤ)}).indicator (1 : ℝ → ℝ) x
  have hmeas : ∀ j : ℕ, MeasurableSet (J ⁻¹' {(j : ℤ)}) := fun j => hJ (measurableSet_singleton _)
  have hint : ∀ j ∈ Finset.range (L + 1), Integrable
      (fun x => F j * (J ⁻¹' {(j : ℤ)}).indicator (1 : ℝ → ℝ) x) P := fun j _ =>
    ((integrable_const (1 : ℝ)).indicator (hmeas j)).const_mul _
  have hG : Integrable G P := integrable_finset_sum _ hint
  have hae' : (fun x => F (J x)) =ᵐ[P] G := by
    filter_upwards [hae] with x hx
    simp only [G]
    rw [Finset.sum_eq_single (J x).toNat]
    · rw [indicator_of_mem (by simp [Int.toNat_of_nonneg hx.1])]
      simp [Int.toNat_of_nonneg hx.1]
    · intro j _ hj
      rw [indicator_of_notMem (by
        simp only [mem_preimage, mem_singleton_iff]; intro h; apply hj; omega), mul_zero]
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  refine ⟨hG.congr hae'.symm, ?_⟩
  rw [integral_congr_ae hae', integral_finset_sum _ hint]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_indicator_one (hmeas j)]

theorem csum_add (d p : ℕ) (A B : ℤ → ℝ) : csum d p (A + B) = csum d p A + csum d p B := by
  simp only [csum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- the uniform mass function on `{0,…,L}` -/
noncomputable def Uf (L : ℕ) : ℤ → ℝ := fun x => if 0 ≤ x ∧ x ≤ (L : ℤ) then 1 / ((L : ℝ) + 1) else 0

theorem Uf_nat (L : ℕ) {j : ℕ} (hj : j ∈ Finset.range (L + 1)) : Uf L j = 1 / ((L : ℝ) + 1) := by
  have := Finset.mem_range.1 hj
  simp only [Uf]; rw [if_pos ⟨by positivity, by exact_mod_cast (show j ≤ L by omega)⟩]

theorem Uf_sum (L : ℕ) : ∑ j ∈ Finset.range (L + 1), Uf L j = 1 := by
  rw [Finset.sum_congr rfl (fun j hj => Uf_nat L hj), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  push_cast; field_simp

theorem Uf_csum (d p : ℕ) : csum d p (Uf (Lv d p)) = ((d : ℝ) - 1) * (p + 1) / 2 := by
  unfold csum
  rw [Finset.sum_congr rfl (fun j hj => by rw [Uf_nat (Lv d p) hj]), ← Finset.sum_mul,
    Finset.sum_sub_distrib, sum_range_cast, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL : ((Lv d p : ℕ) : ℝ) = ((d : ℝ) + 1) * (p + 1) := by simp only [Lv]; push_cast; ring
  push_cast
  rw [hL]
  have : (0 : ℝ) < ((d : ℝ) + 1) * (p + 1) + 1 := by positivity
  field_simp
  ring

/-- the lattice approximation at step `m`: a joint law with constant sum whose marginals are the
discretised law mixed with a small multiple of the uniform lattice law -/
theorem approx {d : ℕ} (hd : 2 ≤ d) {P : Measure ℝ} [IsProbabilityMeasure P] {a μ : ℝ}
    (haμ : a < μ) (hint : Integrable (fun x => x) P) (hμ : ∫ x, x ∂P = μ) (hlo : P (Iic a) = 0)
    (hhi : P (Ici (a + ((d : ℝ) + 1) * (μ - a))) = 0)
    (hshift : ∀ h : ℝ, 0 < h → ∀ u v : ℝ, a ≤ u → u ≤ v → P (Ico (u + h) (v + h)) ≤ P (Ico u v))
    (m : ℕ) :
    ∃ (π : Measure (Fin (d + 1) → ℝ)) (lam : ℝ), IsProbabilityMeasure π ∧ 0 ≤ lam ∧
      lam ≤ 2 / ((m : ℝ) + 3) ∧
      π (Set.pi univ (fun _ => Icc a (a + ((d : ℝ) + 1) * (μ - a))))ᶜ = 0 ∧
      (∀ᵐ z ∂π, ∑ i, z i = ((d : ℝ) + 1) * μ) ∧
      ∀ (i : Fin (d + 1)) (g : ℝ →ᵇ ℝ), ∃ r : ℝ, |r| ≤ ‖g‖ ∧
        ∫ z, g (z i) ∂π = (1 - lam) * ∫ x, g (a + (μ - a) / ((m : ℝ) + 1) *
          (Jf a ((μ - a) / ((m : ℝ) + 1)) x : ℝ)) ∂P + lam * r := by
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = (μ - a) / ((m : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hh_def]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hh : 0 < h := by rw [hh_def]; exact div_pos (by linarith) hm1
  have hhm : h * ((m : ℝ) + 1) = μ - a := by rw [hh_def]; field_simp
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = Lv d m := ⟨_, rfl⟩
  have hLr : (L : ℝ) = ((d : ℝ) + 1) * ((m : ℝ) + 1) := by
    rw [hL_def]; simp only [Lv]; push_cast; ring
  have hhL : h * L = ((d : ℝ) + 1) * (μ - a) := by rw [hLr, ← hhm]; ring
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- a.e. range of the lattice index
  have hae1 : ∀ᵐ x ∂P, a < x := by
    rw [ae_iff]; exact measure_mono_null (fun x (hx : ¬ a < x) => (not_lt.1 hx : x ≤ a)) hlo
  have hae2 : ∀ᵐ x ∂P, x < a + h * L := by
    rw [ae_iff, hhL]
    exact measure_mono_null (fun x (hx : ¬ x < a + ((d : ℝ) + 1) * (μ - a)) => not_lt.1 hx) hhi
  have hJae : ∀ᵐ x ∂P, 0 ≤ Jf a h x ∧ Jf a h x ≤ (L : ℤ) := by
    filter_upwards [hae1, hae2] with x h1 h2
    constructor
    · exact Int.floor_nonneg.2 (div_nonneg (by linarith) hh.le)
    · rw [Jf, Int.floor_le_iff]
      rw [div_lt_iff₀ hh]; push_cast; nlinarith
  have hJm := Jf_meas a h
  -- the lattice mass function of the discretised law
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℤ → ℝ, A0 = fun j => P.real (Jf a h ⁻¹' {j}) := ⟨_, rfl⟩
  have hA0nn : ∀ x, 0 ≤ A0 x := fun x => by rw [hA0]; exact measureReal_nonneg
  have hA0supp : ∀ x : ℤ, (x < 0 ∨ (L : ℤ) < x) → A0 x = 0 := by
    intro x hx
    have : P (Jf a h ⁻¹' {x}) = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hJae)
      simp only [mem_preimage, mem_singleton_iff] at hy
      simp only [mem_ofPred_eq, hy]; omega
    rw [hA0]; simp [measureReal_def, this]
  have hA0dec : ∀ k : ℕ, k < L → A0 ((k + 1 : ℕ) : ℤ) ≤ A0 k := by
    intro k _
    rw [hA0]
    simp only [Jf_preimage a hh, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have := hshift h hh (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by nlinarith)
    convert this using 2
    · push_cast; congr 1 <;> ring
  have hsf := sf_integral hJm L hJae
  have hsum0 : ∑ j ∈ Finset.range (L + 1), A0 j = 1 := by
    have := (hsf (fun _ => 1)).2
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    rw [hA0]; exact this.symm
  -- the centre of the discretised law
  have hm0 : csum d m A0 = ∫ x, ((Jf a h x : ℝ) - ((m : ℝ) + 1)) ∂P := by
    have := (hsf (fun j => (j : ℝ) - ((m : ℝ) + 1))).2
    rw [this, csum, ← hL_def, hA0]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hI1 : Integrable (fun x => ((Jf a h x : ℝ) - ((m : ℝ) + 1))) P :=
    (hsf (fun j => (j : ℝ) - ((m : ℝ) + 1))).1
  have hIa : Integrable (fun x : ℝ => (x - a) / h) P :=
    (hint.sub (integrable_const a)).div_const h
  have hI2 : Integrable (fun x : ℝ => (x - a) / h - ((m : ℝ) + 1)) P :=
    hIa.sub (integrable_const _)
  have hint2 : ∫ x : ℝ, ((x - a) / h - ((m : ℝ) + 1)) ∂P = 0 := by
    rw [integral_sub hIa (integrable_const _),
      integral_div, integral_sub hint (integrable_const a), hμ]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hhm]; field_simp; ring
  have hm0le : csum d m A0 ≤ 0 := by
    rw [hm0, ← hint2]
    refine integral_mono hI1 hI2 fun x => ?_
    have := (Jf_bounds a hh x).1
    have : (Jf a h x : ℝ) ≤ (x - a) / h := by rw [le_div_iff₀ hh]; exact this
    linarith
  have hm0ge : -1 ≤ csum d m A0 := by
    have h3 : ∫ x : ℝ, ((x - a) / h - ((m : ℝ) + 1) - 1) ∂P = -1 := by
      rw [integral_sub hI2 (integrable_const _), hint2]; simp
    rw [hm0, ← h3]
    refine integral_mono (hI2.sub (integrable_const _)) hI1 fun x => ?_
    have := (Jf_bounds a hh x).2
    have : (x - a) / h < (Jf a h x : ℝ) + 1 := by rw [div_lt_iff₀ hh]; exact this
    simp only; linarith
  -- the correction by the uniform lattice law
  obtain ⟨m0, hm0def⟩ : ∃ m0 : ℝ, m0 = csum d m A0 := ⟨_, rfl⟩
  rw [← hm0def] at hm0le hm0ge
  obtain ⟨mU, hmUdef⟩ : ∃ mU : ℝ, mU = ((d : ℝ) - 1) * ((m : ℝ) + 1) / 2 := ⟨_, rfl⟩
  have hmU : ((m : ℝ) + 1) / 2 ≤ mU := by rw [hmUdef]; nlinarith
  have hden : 0 < mU - m0 := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = -m0 / (mU - m0) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg (by linarith) hden.le
  have hlam1 : lam ≤ 2 / ((m : ℝ) + 3) := by
    rw [hlam, div_le_div_iff₀ hden (by positivity)]; nlinarith
  have hlam1' : lam ≤ 1 := by
    have : 2 / ((m : ℝ) + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) m; linarith
    linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℤ → ℝ, A = (1 - lam) • A0 + lam • Uf L := ⟨_, rfl⟩
  have hAx : ∀ x, A x = (1 - lam) * A0 x + lam * Uf L x := fun x => by rw [hAdef]; simp
  have hUnn : ∀ x, 0 ≤ Uf L x := fun x => by
    simp only [Uf]; split_ifs
    · positivity
    · exact le_rfl
  have hAnn : ∀ x, 0 ≤ A x := fun x => by
    rw [hAx]; exact add_nonneg (mul_nonneg (by linarith) (hA0nn x)) (mul_nonneg hlam0 (hUnn x))
  have hAsupp : ∀ x : ℤ, (x < 0 ∨ ((Lv d m : ℕ) : ℤ) < x) → A x = 0 := by
    intro x hx
    rw [← hL_def] at hx
    rw [hAx, hA0supp x hx]
    simp only [Uf]; rw [if_neg (by omega)]; simp
  have hAdec : ∀ k : ℕ, k < Lv d m → A ((k + 1 : ℕ) : ℤ) ≤ A k := by
    intro k hk
    rw [← hL_def] at hk
    rw [hAx, hAx, Uf_nat L (Finset.mem_range.2 (by omega)), Uf_nat L (Finset.mem_range.2 (by omega))]
    have := mul_le_mul_of_nonneg_left (hA0dec k hk) (show (0 : ℝ) ≤ 1 - lam by linarith)
    linarith
  have hAc : csum d m A = 0 := by
    rw [hAdef, csum_add, csum_smul, csum_smul, ← hm0def, hL_def, Uf_csum, ← hmUdef, hlam]
    field_simp; ring
  have hcone := cone_of_decr hd hAsupp hAnn hAdec hAc
  obtain ⟨π, hπf, hπm, hπs⟩ := jl_of_cone hcone a h
  -- lattice form of the marginals
  have hπm' : ∀ (i : Fin (d + 1)) (t : Set ℝ), MeasurableSet t → π ((fun z => z i) ⁻¹' t) =
      ∑ j ∈ Finset.range (L + 1), ENNReal.ofReal (A j) * t.indicator 1 (a + h * (j : ℝ)) := by
    intro i t ht
    rw [hπm i t ht, tsum_eq_sum (s := (Finset.range (L + 1)).map Nat.castEmbedding) (fun x hx => by
      have : A x = 0 := hAsupp x (by
        rw [← hL_def]
        by_contra hcon
        push Not at hcon
        apply hx
        rw [Finset.mem_map]
        exact ⟨x.toNat, Finset.mem_range.2 (by omega), by simp [Int.toNat_of_nonneg hcon.1]⟩)
      simp [this]), Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hSumA : ∑ j ∈ Finset.range (L + 1), A j = 1 := by
    simp_rw [hAx]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum0, Uf_sum]; ring
  have hπp : IsProbabilityMeasure π := by
    constructor
    have := hπm' 0 univ MeasurableSet.univ
    simp only [preimage_univ, indicator_univ, Pi.one_apply, mul_one] at this
    rw [this, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hAnn _), hSumA, ENNReal.ofReal_one]
  have hlat : ∀ j ∈ Finset.range (L + 1),
      a + h * (j : ℝ) ∈ Icc a (a + ((d : ℝ) + 1) * (μ - a)) := by
    intro j hj
    have hj' : (j : ℝ) ≤ L := by exact_mod_cast (show j ≤ L by have := Finset.mem_range.1 hj; omega)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    constructor
    · nlinarith
    · rw [← hhL]; nlinarith
  refine ⟨π, lam, hπp, hlam0, hlam1, ?_, ?_, ?_⟩
  · have hsub : (Set.pi univ (fun _ : Fin (d + 1) => Icc a (a + ((d : ℝ) + 1) * (μ - a))))ᶜ ⊆
        ⋃ i, (fun z : Fin (d + 1) → ℝ => z i) ⁻¹' (Icc a (a + ((d : ℝ) + 1) * (μ - a)))ᶜ := by
      intro z hz
      rw [mem_compl_iff, Set.mem_univ_pi, not_forall] at hz
      obtain ⟨i, hi⟩ := hz
      exact mem_iUnion.2 ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    rw [hπm' i _ measurableSet_Icc.compl]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [indicator_of_notMem (fun hc => absurd (hlat j hj) hc), mul_zero]
  · filter_upwards [hπs] with z hz
    rw [hz]; push_cast; rw [← hL_def, hhL]; ring
  · intro i g
    have hmap : π.map (fun z => z i) =
        ∑ j ∈ Finset.range (L + 1), ENNReal.ofReal (A j) • Measure.dirac (a + h * (j : ℝ)) := by
      refine Measure.ext fun t ht => ?_
      rw [Measure.map_apply (measurable_pi_apply i) ht, hπm' i t ht, Measure.coe_finsetSum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Measure.smul_apply, Measure.dirac_apply' _ ht, smul_eq_mul]
    have hint_g : ∫ z, g (z i) ∂π = ∑ j ∈ Finset.range (L + 1), A j * g (a + h * (j : ℝ)) := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable g.continuous.aestronglyMeasurable,
        hmap, integral_finsetSum_measure (fun j _ => by
          refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
          exact integrable_dirac (by simp))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hAnn _), smul_eq_mul]
    refine ⟨∑ j ∈ Finset.range (L + 1), Uf L j * g (a + h * (j : ℝ)), ?_, ?_⟩
    · calc |∑ j ∈ Finset.range (L + 1), Uf L j * g (a + h * (j : ℝ))|
          ≤ ∑ j ∈ Finset.range (L + 1), |Uf L j * g (a + h * (j : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (L + 1), Uf L j * ‖g‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hUnn _)]
            exact mul_le_mul_of_nonneg_left (by
              rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm _) (hUnn _)
        _ = ‖g‖ := by rw [← Finset.sum_mul, Uf_sum, one_mul]
    · have hsfg := (hsf (fun j => g (a + h * (j : ℝ)))).2
      rw [hint_g, hsfg]
      simp_rw [hAx]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA0]; simp only [Int.cast_natCast]; ring

theorem tendsto_two_div : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 3)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem tendsto_step {c : ℝ} : Tendsto (fun k : ℕ => c / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Complete mixability from the shift-monotonicity of the law** (the abstract form of
the 2011 complete-mixability paper, Theorem 2.4, for `n = d+1 ≥ 3`). -/
theorem cm_of_shift_mono {d : ℕ} (hd : 2 ≤ d) {P : Measure ℝ} [IsProbabilityMeasure P] {a μ : ℝ}
    (haμ : a < μ) (hint : Integrable (fun x => x) P) (hμ : ∫ x, x ∂P = μ) (hlo : P (Iic a) = 0)
    (hhi : P (Ici (a + ((d : ℝ) + 1) * (μ - a))) = 0)
    (hshift : ∀ h : ℝ, 0 < h → ∀ u v : ℝ, a ≤ u → u ≤ v → P (Ico (u + h) (v + h)) ≤ P (Ico u v)) :
    ∃ ρ : Measure (Fin (d + 1) → ℝ), IsProbabilityMeasure ρ ∧ (∀ i, ρ.map (fun z => z i) = P) ∧
      ∀ᵐ z ∂ρ, ∑ i, z i = ((d : ℝ) + 1) * μ := by
  choose π lam hπp hlam0 hlam1 hπC hπs hπg using
    fun m => approx hd haμ hint hμ hlo hhi hshift m
  have hlamto : Tendsto lam atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_two_div hlam0 hlam1
  refine cm_closure (C := Icc a (a + ((d : ℝ) + 1) * (μ - a))) isCompact_Icc π hπp hπC ?_
    (((d : ℝ) + 1) * μ) (fun _ => 0) tendsto_const_nhds
    (fun k => by filter_upwards [hπs k] with z hz; simp [hz])
  intro i g
  choose r hr1 hr2 using fun k => hπg k i g
  simp_rw [hr2]
  have hI : Tendsto (fun k : ℕ => ∫ x, g (a + (μ - a) / ((k : ℝ) + 1) *
      (Jf a ((μ - a) / ((k : ℝ) + 1)) x : ℝ)) ∂P) atTop (𝓝 (∫ x, g x ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun x => g.norm_coe_le_norm _)
      (Eventually.of_forall fun x => ?_)
    · have h1 : Measurable (fun x => ((Jf a ((μ - a) / ((k : ℝ) + 1)) x : ℤ) : ℝ)) :=
        (measurable_from_top (f := fun j : ℤ => (j : ℝ))).comp (Jf_meas a _)
      exact (g.continuous.measurable.comp
        (measurable_const.add (measurable_const.mul h1))).aestronglyMeasurable
    · have hφ : Tendsto (fun k : ℕ => a + (μ - a) / ((k : ℝ) + 1) *
          (Jf a ((μ - a) / ((k : ℝ) + 1)) x : ℝ)) atTop (𝓝 x) := by
        have hstep : Tendsto (fun k : ℕ => x - (μ - a) / ((k : ℝ) + 1)) atTop (𝓝 x) := by
          simpa using (tendsto_const_nhds (x := x)).sub (tendsto_step (c := μ - a))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hstep tendsto_const_nhds
          (fun k => ?_) (fun k => ?_)
        · have hh : 0 < (μ - a) / ((k : ℝ) + 1) := div_pos (by linarith) (by positivity)
          have := (Jf_bounds a hh x).2
          simp only; nlinarith
        · have hh : 0 < (μ - a) / ((k : ℝ) + 1) := div_pos (by linarith) (by positivity)
          have := (Jf_bounds a hh x).1
          simp only; nlinarith
      exact (g.continuous.tendsto x).comp hφ
  have hlr : Tendsto (fun k => lam k * r k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (by simpa using hlamto.mul_const ‖g‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlam0 k)]
    exact mul_le_mul_of_nonneg_left (hr1 k) (hlam0 k)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlamto).mul hI
  have := this.add hlr
  simpa using this

end MixDecr2

#print axioms MixDecr2.cm_of_shift_mono
