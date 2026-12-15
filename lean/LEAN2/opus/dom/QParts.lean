/-
eq:ups:Q, module 4: parts (i) and (ii) of Theorem eq:ups:Q.

(ii) any probability space, RDU agents with convex w_i and concave increasing u_i ≥ 0:
     K(X) is convex.                                     -> `part_ii`
     Proof: M = aY + bZ; u_i(M_i) ≥ a u_i(Y_i) + b u_i(Z_i) pointwise; monotonicity of ρ_w and
     concavity of ρ_w for convex w (QConvexW.rho_concave_of_convex).
(i)  ER, RDU agents with concave w_i and arbitrary increasing u_i, any n, any (bounded) X:
     K(X) is convex and every Pareto optimum is λ-optimal.  -> `part_i`
     Proof: law transfer (QTransfer.transfer_mix) gives an allocation T with
     law(X,T) = a law(X,Y) + b law(X,Z); hence S_{u_i(T_i)} = a S_{u_i(Y_i)} + b S_{u_i(Z_i)} and
     concavity of w_i gives the inequality (QBase.choq_mixture); separation (QBase.lamopt_of_convex).
-/
import QConvexW
import QTransfer

open MeasureTheory ProbabilityTheory Set Filter EqBase
open scoped ENNReal

namespace EqUpsQFull

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma alloc_le {n : ℕ} {X : Ω → ℝ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc X Y) (i : Fin n) (ω : Ω) :
    Y i ω ≤ X ω := by
  rw [← hY.2.2 ω]
  exact Finset.single_le_sum (fun j _ => hY.2.1 j ω) (Finset.mem_univ i)

lemma ext_monotone {u : ℝ → ℝ} (hum : MonotoneOn u (Ici 0)) :
    Monotone (fun x => u (max x 0)) := fun x y h =>
  hum (le_max_right x 0) (le_max_right y 0) (max_le_max h le_rfl)

lemma comp_ext {u : ℝ → ℝ} {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω) :
    (fun ω => u (Y ω)) = fun ω => u (max (Y ω) 0) := by
  funext ω; rw [max_eq_left (hY ω)]

/-- `K(X)` as the downward closure of the utility map on allocations -/
lemma Kr_eq {n : ℕ} (w u : Fin n → ℝ → ℝ) (X : Ω → ℝ) :
    Kr μ w u X = {v | ∃ a : {Y : Fin n → Ω → ℝ // IsAlloc X Y},
      v ≤ fun i => rdu μ (w i) (u i) (a.1 i)} := by
  ext v; constructor
  · rintro ⟨v', ⟨Y, hY, hv'⟩, hle⟩
    exact ⟨⟨Y, hY⟩, fun i => (hle i).trans (hv' i).le⟩
  · rintro ⟨⟨Y, hY⟩, hle⟩
    exact ⟨_, ⟨Y, hY, fun i => rfl⟩, hle⟩

/-- separation: convex `K` ⇒ every Pareto optimum is λ-optimal for some `λ ∈ Δ_n` -/
theorem lamopt_of_Kr_convex {n : ℕ} (hn : 0 < n) {w u : Fin n → ℝ → ℝ} {X : Ω → ℝ}
    (hK : Convex ℝ (Kr μ w u X)) {Y : Fin n → Ω → ℝ} (hY : IsPOr μ w u X Y) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ IsLamOptr μ w u X lam Y := by
  rw [Kr_eq] at hK
  obtain ⟨lam, h0, h1, hopt⟩ := lamopt_of_convex hn
    (fun (a : {Y : Fin n → Ω → ℝ // IsAlloc X Y}) i => rdu μ (w i) (u i) (a.1 i)) hK ⟨Y, hY.1⟩
    (fun ⟨z, hz1, hz2⟩ => hY.2 ⟨z.1, z.2, hz1, hz2⟩)
  exact ⟨lam, h0, h1, hY.1, fun Z hZ => hopt ⟨Z, hZ⟩⟩

/-! ### Part (ii) -/

/-- **Theorem eq:ups:Q (ii).** On any probability space, for RDU agents with convex weighting
functions `w_i` and concave, increasing, nonnegative utilities `u_i`, `K(X)` is convex
(`X` bounded). -/
theorem part_ii [IsProbabilityMeasure μ] {n : ℕ} (w u : Fin n → ℝ → ℝ)
    (hw : ∀ i, IsWeight (w i)) (hwc : ∀ i, ConvexOn ℝ (Icc 0 1) (w i))
    (huc : ∀ i, ConcaveOn ℝ (Ici 0) (u i)) (hum : ∀ i, MonotoneOn (u i) (Ici 0))
    (hu0 : ∀ i x, 0 ≤ x → 0 ≤ u i x) (X : Ω → ℝ) {M : ℝ} (hXM : ∀ ω, X ω ≤ M) :
    Convex ℝ (Kr μ w u X) := by
  rintro v ⟨v1, ⟨Y, hY, hv1⟩, hle1⟩ v' ⟨v2, ⟨Z, hZ, hv2⟩, hle2⟩ a b ha hb hab
  set M0 := max M 0
  let T : Fin n → Ω → ℝ := fun i ω => a * Y i ω + b * Z i ω
  have hT : IsAlloc X T := by
    refine ⟨fun i => ((hY.1 i).const_mul a).add ((hZ.1 i).const_mul b), fun i ω => ?_, fun ω => ?_⟩
    · have := hY.2.1 i ω; have := hZ.2.1 i ω; positivity
    · simp only [T]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hY.2.2, hZ.2.2]
      rw [← add_mul, hab, one_mul]
  refine ⟨_, ⟨T, hT, fun i => rfl⟩, fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hbd : ∀ {V : Fin n → Ω → ℝ}, IsAlloc X V → ∀ ω, V i ω ∈ Icc (0:ℝ) M0 := fun hV ω =>
    ⟨hV.2.1 i ω, ((alloc_le hV i ω).trans (hXM ω)).trans (le_max_left _ _)⟩
  have hmeas : ∀ {V : Fin n → Ω → ℝ}, IsAlloc X V → Measurable (fun ω => u i (V i ω)) := by
    intro V hV
    rw [comp_ext (hV.2.1 i)]
    exact (ext_monotone (hum i)).measurable.comp (hV.1 i)
  have hub : ∀ {V : Fin n → Ω → ℝ}, IsAlloc X V → ∀ ω, u i (V i ω) ≤ u i M0 := fun hV ω =>
    hum i (hbd hV ω).1 (le_max_right M 0) (hbd hV ω).2
  have hnn : ∀ {V : Fin n → Ω → ℝ}, IsAlloc X V → ∀ ω, 0 ≤ u i (V i ω) := fun hV ω =>
    hu0 i _ (hbd hV ω).1
  have hrd : ∀ {V : Fin n → Ω → ℝ}, IsAlloc X V →
      rdu μ (w i) (u i) (V i) = rho μ (w i) (fun ω => u i (V i ω)) := fun hV =>
    choq_eq_rho (hw i) (hnn hV)
  have hconc := rho_concave_of_convex (μ := μ) (hw i) (hwc i) (hmeas hY) (hmeas hZ) (hnn hY)
    (hnn hZ) (hub hY) (hub hZ) ha hb hab
  have hmono : rho μ (w i) (fun ω => a * u i (Y i ω) + b * u i (Z i ω)) ≤
      rho μ (w i) (fun ω => u i (T i ω)) := by
    refine rho_mono (hw i) (hu0 i _ (le_max_right M 0)) (hub hT) (fun ω => ?_)
    have := (huc i).2 (hbd hY ω).1 (hbd hZ ω).1 ha hb hab
    simpa [smul_eq_mul, T] using this
  rw [hrd hT]
  have e1 := hle1 i; have e2 := hle2 i
  rw [hv1 i, hrd hY] at e1; rw [hv2 i, hrd hZ] at e2
  have := mul_le_mul_of_nonneg_left e1 ha
  have := mul_le_mul_of_nonneg_left e2 hb
  linarith

/-! ### Part (i) -/

/-- Mixture of two allocations' laws realised as one allocation (ER). -/
theorem mix_alloc [IsProbabilityMeasure μ] {n : ℕ} {X U : Ω → ℝ} (hX : Measurable X)
    (hER : ER μ X U) {Y Z : Fin n → Ω → ℝ} (hY : IsAlloc X Y) (hZ : IsAlloc X Z) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ T : Fin n → Ω → ℝ, IsAlloc X T ∧ ∀ (i : Fin n) (φ : ℝ → ℝ), Measurable φ → ∀ s : ℝ,
      μ.real {ω | s < φ (T i ω)} =
        a * μ.real {ω | s < φ (Y i ω)} + (1 - a) * μ.real {ω | s < φ (Z i ω)} := by
  set Yv : Ω → (Fin n → ℝ) := fun ω i => Y i ω
  set Zv : Ω → (Fin n → ℝ) := fun ω i => Z i ω
  have hYv : Measurable Yv := measurable_pi_iff.mpr hY.1
  have hZv : Measurable Zv := measurable_pi_iff.mpr hZ.1
  have hab : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add ha (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  obtain ⟨T0, hT0, hlaw⟩ := transfer_mix hX hER hYv hZv hab
  set G : Set (ℝ × (Fin n → ℝ)) := {q | (∀ i, 0 ≤ q.2 i) ∧ ∑ i, q.2 i = q.1} with hGdef
  have hG : MeasurableSet G := by
    have : G = (⋂ i, {q : ℝ × (Fin n → ℝ) | 0 ≤ q.2 i}) ∩ {q | ∑ i, q.2 i = q.1} := by
      ext q; simp [G, mem_iInter]
    rw [this]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => measurableSet_le measurable_const
      ((measurable_pi_apply i).comp measurable_snd)) (measurableSet_eq_fun ?_ measurable_fst)
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd
  have hnullY : μ.map (fun ω => (X ω, Yv ω)) Gᶜ = 0 := by
    rw [Measure.map_apply (hX.prodMk hYv) hG.compl]
    have : (fun ω => (X ω, Yv ω)) ⁻¹' Gᶜ = ∅ := by
      ext ω; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact ⟨fun i => hY.2.1 i ω, hY.2.2 ω⟩
    rw [this, measure_empty]
  have hnullZ : μ.map (fun ω => (X ω, Zv ω)) Gᶜ = 0 := by
    rw [Measure.map_apply (hX.prodMk hZv) hG.compl]
    have : (fun ω => (X ω, Zv ω)) ⁻¹' Gᶜ = ∅ := by
      ext ω; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact ⟨fun i => hZ.2.1 i ω, hZ.2.2 ω⟩
    rw [this, measure_empty]
  have hnullT : μ ((fun ω => (X ω, T0 ω)) ⁻¹' Gᶜ) = 0 := by
    rw [← Measure.map_apply (hX.prodMk hT0) hG.compl, hlaw, Measure.add_apply,
      Measure.smul_apply, Measure.smul_apply, hnullY, hnullZ]
    simp
  have hSm : MeasurableSet {ω | (X ω, T0 ω) ∈ G} := (hX.prodMk hT0) hG
  set T1 : Ω → (Fin n → ℝ) := fun ω => if (X ω, T0 ω) ∈ G then T0 ω else Yv ω
  have hT1 : Measurable T1 := Measurable.ite hSm hT0 hYv
  have hT1G : ∀ ω, (X ω, T1 ω) ∈ G := by
    intro ω
    by_cases h : (X ω, T0 ω) ∈ G
    · simp only [T1, if_pos h]; exact h
    · simp only [T1, if_neg h]; exact ⟨fun i => hY.2.1 i ω, hY.2.2 ω⟩
  have hae : (fun ω => (X ω, T1 ω)) =ᵐ[μ] fun ω => (X ω, T0 ω) := by
    have : ∀ᵐ ω ∂μ, (X ω, T0 ω) ∈ G := by
      rw [ae_iff]
      simpa [preimage, mem_compl_iff] using hnullT
    filter_upwards [this] with ω hω
    simp only [T1, if_pos hω]
  have hlaw1 : μ.map (fun ω => (X ω, T1 ω)) =
      ENNReal.ofReal a • μ.map (fun ω => (X ω, Yv ω)) +
        ENNReal.ofReal (1 - a) • μ.map (fun ω => (X ω, Zv ω)) := by
    rw [Measure.map_congr hae, hlaw]
  refine ⟨fun i ω => T1 ω i, ⟨fun i => (measurable_pi_apply i).comp hT1,
    fun i ω => (hT1G ω).1 i, fun ω => (hT1G ω).2⟩, fun i φ hφ s => ?_⟩
  set B : Set (ℝ × (Fin n → ℝ)) := {q | s < φ (q.2 i)}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (hφ.comp ((measurable_pi_apply i).comp measurable_snd))
  have k1 : μ.real {ω | s < φ (T1 ω i)} = (μ.map (fun ω => (X ω, T1 ω)) B).toReal := by
    rw [Measure.map_apply (hX.prodMk hT1) hB]; rfl
  have k2 : μ.map (fun ω => (X ω, Yv ω)) B = μ {ω | s < φ (Y i ω)} := by
    rw [Measure.map_apply (hX.prodMk hYv) hB]; rfl
  have k3 : μ.map (fun ω => (X ω, Zv ω)) B = μ {ω | s < φ (Z i ω)} := by
    rw [Measure.map_apply (hX.prodMk hZv) hB]; rfl
  rw [k1, hlaw1, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, k2, k3,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (by linarith)]
  rfl

/-- **Theorem eq:ups:Q (i).** Under ER, for RDU agents with concave weighting functions `w_i`
and arbitrary increasing utilities `u_i` (no sign, continuity or concavity condition), any
`n ≥ 1` and any bounded random total `X`: `K(X)` is convex and every Pareto optimum is
λ-optimal for some `λ ∈ Δ_n`. -/
theorem part_i [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (w u : Fin n → ℝ → ℝ)
    (hw : ∀ i, IsWeight (w i)) (hwc : ∀ i, ConcaveOn ℝ (Icc 0 1) (w i))
    (hum : ∀ i, MonotoneOn (u i) (Ici 0)) {X U : Ω → ℝ} (hX : Measurable X) {M : ℝ}
    (hXM : ∀ ω, X ω ≤ M) (hER : ER μ X U) :
    Convex ℝ (Kr μ w u X) ∧
      ∀ Y, IsPOr μ w u X Y → ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
        IsLamOptr μ w u X lam Y := by
  have hK : Convex ℝ (Kr μ w u X) := by
    rintro v ⟨v1, ⟨Y, hY, hv1⟩, hle1⟩ v' ⟨v2, ⟨Z, hZ, hv2⟩, hle2⟩ a b ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    obtain ⟨T, hT, hTlaw⟩ := mix_alloc hX hER hY hZ ha (by linarith)
    refine ⟨_, ⟨T, hT, fun i => rfl⟩, fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set M0 := max M 0
    set L := min (u i 0) 0
    set H := max (u i M0) 0
    have hbd : ∀ {V : Fin n → Ω → ℝ}, IsAlloc X V → ∀ ω, L ≤ u i (V i ω) ∧ u i (V i ω) ≤ H := by
      intro V hV ω
      have h0 : V i ω ∈ Icc (0:ℝ) M0 :=
        ⟨hV.2.1 i ω, ((alloc_le hV i ω).trans (hXM ω)).trans (le_max_left _ _)⟩
      exact ⟨(min_le_left _ _).trans (hum i (Set.mem_Ici.mpr (le_refl (0:ℝ))) h0.1 h0.1),
        (hum i h0.1 (le_max_right M 0) h0.2).trans (le_max_left _ _)⟩
    have hS : ∀ t, surv μ (fun ω => u i (T i ω)) t =
        a * surv μ (fun ω => u i (Y i ω)) t + (1 - a) * surv μ (fun ω => u i (Z i ω)) t := by
      intro t
      unfold surv
      rw [comp_ext (hT.2.1 i), comp_ext (hY.2.1 i), comp_ext (hZ.2.1 i)]
      exact hTlaw i _ (ext_monotone (hum i)).measurable t
    have hmix := choq_mixture (μ := μ) (hw i) (hwc i) (min_le_right _ _) (le_max_right _ _)
      (fun ω => (hbd hT ω).1) (fun ω => (hbd hT ω).2) (fun ω => (hbd hY ω).1)
      (fun ω => (hbd hY ω).2) (fun ω => (hbd hZ ω).1) (fun ω => (hbd hZ ω).2) ha (by linarith)
      (by ring) hS
    have e1 := hle1 i; have e2 := hle2 i
    rw [hv1 i] at e1; rw [hv2 i] at e2
    have := mul_le_mul_of_nonneg_left e1 ha
    have := mul_le_mul_of_nonneg_left e2 (by linarith : (0:ℝ) ≤ 1 - a)
    have hmix' : a * rdu μ (w i) (u i) (Y i) + (1 - a) * rdu μ (w i) (u i) (Z i) ≤
        rdu μ (w i) (u i) (T i) := hmix
    linarith
  exact ⟨hK, fun Y hY => lamopt_of_Kr_convex hn hK hY⟩

#print axioms part_ii
#print axioms mix_alloc
#print axioms part_i

end EqUpsQFull
