/-
dep:mix:weak, part (b), and the whole theorem  (mixweak, 11 Dec 2026).

(a) Statement in words (APPROACH/claims/dep.tex, Theorem dep:mix:weak):
  "(a) For every G with finite mean, Delta_n >= b_n for every n >= 2, and
       K_inf/(4 mu) <= limsup_n b_n <= K_inf/mu.
   (b) For every non-degenerate G with finite mean: sup_n Delta_n < infinity iff K_inf < infinity."

(b) Lean definitions: those of MixWeakA.lean (couplings `IsCoupling`, `W`, `Delta`, `b`, `Kinf`,
  `LossLaw`), unchanged. "Non-degenerate" is `∀ c, G ≠ Measure.dirac c` (G is not a point mass).
  The probability space (Ω, P) is arbitrary with `EqAtomless.Atomless P` (the document's convention:
  joint laws on an atomless probability space).

  The "if" direction (K_inf < inf ==> sup_n Delta_n < inf) follows the document's proof
  (Lemma depP:mix:weak-engine and Lemma depP:mix:weak-cor): for every large n a coupling is built
  from five independent uniforms (tail phase V_0, rounding V_1, band phases V_2, V_3, and V_4 for a
  uniform cyclic relabelling, which replaces the random permutation of Lemma depP:mix:sym), and its
  sum is >= n mu - (t + delta + A + mu) everywhere, with t <= n E(X - (n Gamma/2 - mu_lo))_+ <= 4K'/Gamma.
  The five uniforms are realised on Ω by `AtomlessUniform.realise_atomless` (this is where the
  atomless assumption is used). For the finitely many small n, Delta_n <= n mu (W_n >= 0).

(c) Differences from the document's proof (not from the statement):
  * the document's condition (C2) uses tau_n <= 2 sqrt(K n); here the band edge A is chosen so that
    E[X; X > A] <= p_lo (mu - mu_lo)/2, and the crude bound S_T >= 0 is used instead (MixQuant);
  * the body-block errors are bounded by A and mu instead of A - a and a;
  * the bounds are not the document's explicit constants (only boundedness is claimed in (b)).
  The statement is proved exactly as written; no extra hypothesis.
-/
import MixConfig

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace MixEng
open MixWeak MixSys

variable {G : Measure ℝ} {B : Bands G} {n : ℕ}

theorem measurable_Z (j : ℕ) : Measurable (Z B n j) := by
  have hN : Measurable fun θ : (ℝ × ℝ) × (ℝ × ℝ) => (Nhi B n θ.1 : ℝ) :=
    measurable_from_nat.comp (measurable_Nhi.comp measurable_fst)
  have hNl : Measurable fun θ : (ℝ × ℝ) × (ℝ × ℝ) => (Nlo B n θ.1 : ℝ) :=
    measurable_from_nat.comp (measurable_Nlo.comp measurable_fst)
  have hk : Measurable fun θ : (ℝ × ℝ) × (ℝ × ℝ) => ((j - Nhi B n θ.1 : ℕ) : ℝ) :=
    (measurable_from_nat (f := fun m : ℕ => ((j - m : ℕ) : ℝ))).comp
      (measurable_Nhi.comp measurable_fst)
  unfold Z
  refine Measurable.ite ?_ (by fun_prop) (Measurable.ite ?_ ?_ ?_)
  · exact measurableSet_le (measurable_mlow.comp (measurable_fst.comp measurable_fst))
      measurable_const
  · exact measurableSet_lt measurable_const (measurable_Nhi.comp measurable_fst)
  · show Measurable fun θ : (ℝ × ℝ) × (ℝ × ℝ) =>
      B.α + (B.g - B.α) * (θ.2.1 + j) / (Nhi B n θ.1 : ℝ)
    fun_prop
  · show Measurable fun θ : (ℝ × ℝ) × (ℝ × ℝ) =>
      0 + B.α * (θ.2.2 + ((j - Nhi B n θ.1 : ℕ) : ℝ)) / (Nlo B n θ.1 : ℝ)
    fun_prop

/-- reduction of a natural number to `Fin n` -/
def toFin (n : ℕ) (hn : 1 ≤ n) (m : ℕ) : Fin n := ⟨m % n, Nat.mod_lt _ (by omega)⟩

/-- the cyclic index from the fifth uniform -/
noncomputable def idx (n : ℕ) (hn : 1 ≤ n) (v : ℝ) : Fin n := toFin n hn ⌊(n : ℝ) * v⌋₊

theorem measurable_idx (hn : 1 ≤ n) : Measurable (idx n hn) :=
  (measurable_from_nat (f := toFin n hn)).comp ((measurable_const_mul (n : ℝ)).nat_floor)

noncomputable def νΘ : Measure (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) := Lu.prod ν4

instance νΘ_prob : IsProbabilityMeasure νΘ := by unfold νΘ; infer_instance

/-- the loss in slot `k` -/
noncomputable def Ψ (B : Bands G) (n : ℕ) (p : ((ℝ × ℝ) × (ℝ × ℝ)) × Fin n) : ℝ :=
  Q G (Z B n (p.2 : ℕ) p.1)

theorem measurable_Ψ : Measurable (Ψ B n) := measurable_from_prod_countable_left fun k =>
  Q_meas.comp (measurable_Z (B := B) (n := n) (k : ℕ))

/-- the coupling on the phase space: coordinate `i` reads slot `i + I` -/
noncomputable def Xc (B : Bands G) (n : ℕ) (hn : 1 ≤ n) (i : Fin n)
    (θ : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ :=
  Ψ B n (θ.2, i + idx n hn θ.1)

theorem measurable_Xc (hn : 1 ≤ n) (i : Fin n) : Measurable (Xc B n hn i) := by
  have hI : Measurable fun θ : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => (i + idx n hn θ.1 : Fin n) :=
    (measurable_of_countable (fun k : Fin n => i + k)).comp ((measurable_idx hn).comp measurable_fst)
  exact measurable_Ψ.comp (measurable_snd.prodMk hI)

/-- **The law of each coordinate is `G`.** -/
theorem law_Xc (hG : LossLaw G) (hgood : Good B n) (i : Fin n) :
    νΘ.map (Xc B n hgood.one_le i) = G := by
  have hn := hgood.one_le
  haveI : NeZero n := ⟨by omega⟩
  have := hG.prob
  rw [Measure.ext_iff_lintegral]
  intro f hf
  rw [lintegral_map hf (measurable_Xc hn i)]
  set c : Fin n → ℝ≥0∞ := fun k => ∫⁻ w, f (Q G (Z B n (k : ℕ) w)) ∂ν4
  have hmeasF : Measurable fun θ : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => f (Xc B n hn i θ) :=
    hf.comp (measurable_Xc hn i)
  unfold νΘ
  rw [lintegral_prod _ hmeasF.aemeasurable]
  have hinner : (fun v : ℝ => ∫⁻ w, f (Xc B n hn i (v, w)) ∂ν4) =
      fun v => c (i + idx n hn v) := rfl
  rw [hinner]
  have hfi := floor_index n (fun m : ℕ => c (i + toFin n hn m))
  have hsum1 : ∑ m ∈ Finset.range n, c (i + toFin n hn m) = ∑ k : Fin n, c (i + k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ => c (i + toFin n hn m)) n]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : toFin n hn (k : ℕ) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rw [this]
  have hsum2 : ∑ k : Fin n, c (i + k) = ∑ k : Fin n, c k := Equiv.sum_comp (Equiv.addLeft i) c
  have hsum3 : ∑ k : Fin n, c k = ∫⁻ w, ∑ j ∈ Finset.range n, f (Q G (Z B n j w)) ∂ν4 := by
    rw [lintegral_finsetSum (Finset.range n) (f := fun (j : ℕ) w => f (Q G (Z B n j w)))
      (fun j _ => hf.comp (Q_meas.comp (measurable_Z j)))]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫⁻ w, f (Q G (Z B n j w)) ∂ν4) n
  have hint := intensity hG hgood (f := fun u => f (Q G u)) (hf.comp (Q_meas (G := G)))
  rw [lintegral_Q hG hf] at hint
  have key : (n : ℝ≥0∞) * ∫⁻ v, c (i + idx n hn v) ∂Lu = (n : ℝ≥0∞) * ∫⁻ x, f x ∂G := by
    rw [← hint]
    calc (n : ℝ≥0∞) * ∫⁻ v, c (i + idx n hn v) ∂Lu
        = ∑ m ∈ Finset.range n, c (i + toFin n hn m) := hfi
      _ = _ := by rw [hsum1, hsum2, hsum3]
  exact (ENNReal.mul_right_inj (by exact_mod_cast (show n ≠ 0 by omega))
    (ENNReal.natCast_ne_top n)).1 key

theorem sum_Xc (hG : LossLaw G) (hgood : Good B n) :
    ∀ᵐ θ ∂νΘ, n * mean G - (tc B n + B.δ + B.A + mean G) ≤ ∑ i, Xc B n hgood.one_le i θ := by
  have hn := hgood.one_le
  haveI : NeZero n := ⟨by omega⟩
  unfold νΘ
  refine (Measure.quasiMeasurePreserving_snd.ae ae_box).mono fun θ h => ?_
  have hb := sum_bound hG hgood h.1 h.2.1 h.2.2.1 h.2.2.2
  have : ∑ i : Fin n, Xc B n hn i θ = ∑ j ∈ Finset.range n, Q G (Z B n j θ.2) := by
    calc ∑ i : Fin n, Xc B n hn i θ = ∑ k : Fin n, Q G (Z B n (k : ℕ) θ.2) :=
          Equiv.sum_comp (Equiv.addRight (idx n hn θ.1)) (fun k : Fin n => Q G (Z B n (k : ℕ) θ.2))
      _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ => Q G (Z B n j θ.2)) n
  rw [this]; exact hb

/-- **The engine.** For good `n`, `Δ_n ≤ t + δ + A + μ`. -/
theorem Delta_le_of_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) (hG : LossLaw G) (hgood : Good B n) :
    Delta P G n ≤ tc B n + B.δ + B.A + mean G := by
  have hn := hgood.one_le
  obtain ⟨ϑ, hϑ, hmap⟩ := AtomlessUniform.realise_atomless ha (νΘ : Measure (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))))
  set X : Fin n → Ω → ℝ := fun i ω => Xc B n hn i (ϑ ω)
  have hX : IsCoupling P G n X := fun i => ⟨(measurable_Xc hn i).comp hϑ, by
    show Measure.map (Xc B n hn i ∘ ϑ) P = G
    rw [← Measure.map_map (measurable_Xc hn i) hϑ, hmap, law_Xc hG hgood i]⟩
  have hs : ∀ᵐ ω ∂P, n * mean G - (tc B n + B.δ + B.A + mean G) ≤ ∑ i, X i ω := by
    have := sum_Xc (B := B) hG hgood
    rw [← hmap] at this
    exact ae_of_ae_map hϑ.aemeasurable this
  have hW := le_W hG n ⟨X, hX, hs⟩
  unfold Delta; linarith

end MixEng

namespace MixWeak
open MixEng

variable {Ω : Type*} [MeasurableSpace Ω] {G : Measure ℝ}

/-- `K_∞ < ∞` gives a real `K'` and `x0` with `x^2 Ḡ(x) ≤ K'` for `x ≥ x0` -/
theorem tail_bound_of_Kinf (hK : Kinf G < ⊤) :
    ∃ K' x0 : ℝ, 0 ≤ K' ∧ ∀ x, x0 ≤ x → x ^ 2 * surv G x ≤ K' := by
  set b := Kinf G + 1
  have hb : Kinf G < b := ENNReal.lt_add_right hK.ne one_ne_zero
  have hbt : b ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hK.ne, ENNReal.one_ne_top⟩
  have hev := eventually_lt_of_limsup_lt hb (by isBoundedDefault)
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 hev
  refine ⟨b.toReal, x0, ENNReal.toReal_nonneg, fun x hx => ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hbt).1 (hx0 x hx).le

/-- **(b), "if".** -/
theorem bdd_of_Kinf_lt_top {P : Measure Ω} [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    (hG : LossLaw G) (hnd : ∀ c, G ≠ Measure.dirac c) (hK : Kinf G < ⊤) :
    BddAbove (Delta P G '' Ici 2) := by
  obtain ⟨B⟩ := exists_bands hG hnd
  obtain ⟨K', x0, hK'0, hK'⟩ := tail_bound_of_Kinf hK
  have hΓ := B.Γ_pos hG
  have hδ := B.δ_pos hG
  have hmlo := B.mlo_nonneg hG
  have hμ := hG.pos
  -- eventually all conditions hold
  have hlim := tendsto_natCast_atTop_atTop (R := ℝ)
  have e1 := hlim.eventually_ge_atTop 1
  have e2 := hlim.eventually_ge_atTop (4 * B.mlo / B.Γ)
  have e3 := hlim.eventually_ge_atTop (4 * max x0 0 / B.Γ)
  have e4 := hlim.eventually_ge_atTop (8 * K' / B.Γ ^ 2)
  have e5 := hlim.eventually_ge_atTop (2 * (B.mlo / B.δ + 2) / B.α)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((((e1.and e2).and e3).and e4).and e5)
  set C := 4 * K' / B.Γ + 3 * B.A
  refine ⟨max C (N0 * mean G), ?_⟩
  rintro _ ⟨n, _, rfl⟩
  by_cases hnN : N0 ≤ n
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hN0 n hnN
    have hn1 : 1 ≤ n := by exact_mod_cast h1
    have hnpos : (0 : ℝ) < n := by linarith
    rw [div_le_iff₀ hΓ] at h2 h3
    rw [div_le_iff₀ (by positivity)] at h4
    rw [div_le_iff₀ B.hα0] at h5
    set c := Mc B n - B.mlo
    have hMc : Mc B n = n * B.Γ / 2 := rfl
    have hc4 : n * B.Γ / 4 ≤ c := by simp only [c]; rw [hMc]; linarith
    have hcpos : 0 < c := by have : 0 < n * B.Γ := by positivity
                             linarith
    have hcx0 : x0 ≤ c := by linarith [le_max_left x0 0]
    have hstop : ∫ x, max (x - c) 0 ∂G ≤ K' / c :=
      stop_le hG hcpos fun x hx => hK' x (hcx0.trans (le_of_lt hx))
    have hnstop : n * ∫ x, max (x - c) 0 ∂G ≤ 4 * K' / B.Γ := by
      calc n * ∫ x, max (x - c) 0 ∂G ≤ n * (K' / c) := mul_le_mul_of_nonneg_left hstop hnpos.le
        _ ≤ n * (K' / (n * B.Γ / 4)) := by
            gcongr
        _ = 4 * K' / B.Γ := by field_simp
    have hgood : Good B n := by
      refine ⟨hn1, ?_, ?_, ?_⟩
      · rw [hMc]; nlinarith
      · calc n * ∫ x, max (x - (Mc B n - B.mlo)) 0 ∂G ≤ 4 * K' / B.Γ := hnstop
          _ ≤ Mc B n := by
            rw [hMc, div_le_iff₀ hΓ]
            nlinarith
      · have heT := B.eT_le hG
        have h6 : (n * B.eT + B.mlo) / B.δ ≤ n * B.α / 2 + B.mlo / B.δ := by
          rw [div_le_iff₀ hδ, add_mul, div_mul_cancel₀ _ hδ.ne']
          nlinarith
        nlinarith
    have hD := Delta_le_of_good ha hG hgood
    have ht := tc_le (B := B) hG hn1
    have hδA := B.δ_le hG
    have hμA := B.hmuA
    exact le_max_of_le_left (by
      calc Delta P G n ≤ tc B n + B.δ + B.A + mean G := hD
        _ ≤ C := by simp only [C]; linarith)
  · push Not at hnN
    have hW : 0 ≤ W P G n := le_W hG n (zero_mem_floors ha hG n)
    refine le_max_of_le_right ?_
    unfold Delta
    have : (n : ℝ) ≤ N0 := by exact_mod_cast hnN.le
    nlinarith

/-- **Part (b).** -/
theorem part_b {P : Measure Ω} [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    (hG : LossLaw G) (hnd : ∀ c, G ≠ Measure.dirac c) :
    BddAbove (Delta P G '' Ici 2) ↔ Kinf G < ⊤ :=
  ⟨Kinf_lt_top_of_bdd ha hG, bdd_of_Kinf_lt_top ha hG hnd⟩

/-- **Theorem dep:mix:weak**, parts (a) and (b), on any atomless probability space. -/
theorem dep_mix_weak {P : Measure Ω} [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P)
    (hG : LossLaw G) :
    ((∀ n : ℕ, 2 ≤ n → b G n ≤ Delta P G n) ∧
      Kinf G / ENNReal.ofReal (4 * mean G) ≤ limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop ∧
      limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop ≤ Kinf G / ENNReal.ofReal (mean G)) ∧
    ((∀ c, G ≠ Measure.dirac c) → (BddAbove (Delta P G '' Ici 2) ↔ Kinf G < ⊤)) :=
  ⟨part_a ha hG, part_b ha hG⟩

end MixWeak

#print axioms MixEng.law_Xc
#print axioms MixEng.Delta_le_of_good
#print axioms MixWeak.bdd_of_Kinf_lt_top
#print axioms MixWeak.part_b
#print axioms MixWeak.dep_mix_weak
