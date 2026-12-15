/-
Claim ins:prop:B12 (trivial equilibria of the pro-rata recovery game), claims/ins.tex l.232-235.
(a) Statement in words: (a) if N I0(M) <= A + N (1+rho) E I0(X) (the insurer cannot default when
  all use the no-default optimum I0), the symmetric profile I0 is a Nash equilibrium, for any N,
  law and f.  (b) If A = 0, "nobody insures" is a Nash equilibrium.
(b) Definitions:
  * players `Fin N`; losses `X i : Ω → ℝ` measurable, values in [0,M], all with the law of a
    reference player (`IdentDistrib`).  NO assumption on the dependence (the document says
    "independent, or all equal"): the result is therefore for any coupling.
  * `Adm I`: I 0 = 0, I and x - I x nondecreasing (the set C; a function on [0,M] extends).
  * f : distortion (monotone on [0,1], f 0 = 0, f 1 = 1).  rho_f(Z) = ∫_0^M f(P(Z > s)) ds for
    0 <= Z <= M (the integrand vanishes for s >= M).
  * premium P(I) = (1+rho) E I(X); total promise T = Σ_j I_j(X_j); paid fraction
    R = 1 if T = 0, else min 1 ((A + Σ P_j)/T); cost J_i = rho_f(X_i - R I_i(X_i)) + P_i.
  * `IsNash p`: no player lowers her cost by another admissible contract.
  * I0 is "the no-default optimum": it is admissible and minimises
    rho_f(X - I(X)) + P(I) over admissible I  (hypothesis `hopt`).
(c) Differences: independence/comonotonicity of the losses is not used.
-/
import Mathlib

namespace InsB12

open MeasureTheory ProbabilityTheory Finset Set

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

structure Distortion where
  φ : ℝ → ℝ
  mono : MonotoneOn φ (Icc 0 1)
  zero : φ 0 = 0
  one : φ 1 = 1

def Adm (I : ℝ → ℝ) : Prop := I 0 = 0 ∧ Monotone I ∧ Monotone (fun x => x - I x)

noncomputable def rho (f : Distortion) (M : ℝ) (Z : Ω → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..M, f.φ (μ.real {ω | s < Z ω})

lemma prob_mem (E : Set Ω) : μ.real E ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

lemma integrand_anti (f : Distortion) (Z : Ω → ℝ) :
    Antitone (fun s => f.φ (μ.real {ω | s < Z ω})) := by
  intro s t h
  refine f.mono (prob_mem μ _) (prob_mem μ _) (measureReal_mono ?_)
  intro ω hω
  exact lt_of_le_of_lt h hω

lemma rho_mono (f : Distortion) {M : ℝ} (hM : 0 ≤ M) {Z Z' : Ω → ℝ} (h : ∀ ω, Z ω ≤ Z' ω) :
    rho μ f M Z ≤ rho μ f M Z' := by
  refine intervalIntegral.integral_mono_on hM (integrand_anti μ f Z).intervalIntegrable
    (integrand_anti μ f Z').intervalIntegrable (fun s _ => ?_)
  refine f.mono (prob_mem μ _) (prob_mem μ _) (measureReal_mono ?_)
  intro ω hω
  exact lt_of_lt_of_le hω (h ω)

variable {N : ℕ} (X : Fin N → Ω → ℝ) (f : Distortion) (M A r : ℝ)

noncomputable def prem (i : Fin N) (I : ℝ → ℝ) : ℝ := (1+r) * ∫ ω, I (X i ω) ∂μ

noncomputable def total (p : Fin N → ℝ → ℝ) (ω : Ω) : ℝ := ∑ j, p j (X j ω)

noncomputable def frac (p : Fin N → ℝ → ℝ) (ω : Ω) : ℝ :=
  if total X p ω = 0 then 1 else min 1 ((A + ∑ j, prem μ X r j (p j)) / total X p ω)

noncomputable def J (i : Fin N) (p : Fin N → ℝ → ℝ) : ℝ :=
  rho μ f M (fun ω => X i ω - frac μ X A r p ω * p i (X i ω)) + prem μ X r i (p i)

noncomputable def J0 (i : Fin N) (I : ℝ → ℝ) : ℝ :=
  rho μ f M (fun ω => X i ω - I (X i ω)) + prem μ X r i I

def IsNash (p : Fin N → ℝ → ℝ) : Prop :=
  (∀ i, Adm (p i)) ∧
    ∀ i, ∀ I', Adm I' → J μ X f M A r i p ≤ J μ X f M A r i (Function.update p i I')

lemma Adm.nonneg {I : ℝ → ℝ} (h : Adm I) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ I x := by
  have := h.2.1 hx; rw [h.1] at this; exact this

lemma frac_le_one (p : Fin N → ℝ → ℝ) (ω : Ω) : frac μ X A r p ω ≤ 1 := by
  unfold frac; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

variable {μ X f M A r}

/-- Part (a). -/
theorem partA (hM : 0 ≤ M) (i0 : Fin N) (hid : ∀ i, IdentDistrib (X i) (X i0) μ μ)
    (hX0 : ∀ i ω, 0 ≤ X i ω) (hXM : ∀ i ω, X i ω ≤ M)
    (I0 : ℝ → ℝ) (hI0 : Adm I0) (hopt : ∀ I, Adm I → J0 μ X f M r i0 I0 ≤ J0 μ X f M r i0 I)
    (hsolv : N * I0 M ≤ A + N * ((1+r) * ∫ ω, I0 (X i0 ω) ∂μ)) :
    IsNash μ X f M A r (fun _ => I0) := by
  have hmeas : ∀ I : ℝ → ℝ, Adm I → Measurable I := fun I h => h.2.1.measurable
  -- the no-default cost does not depend on the player
  have hprem : ∀ i I, Adm I → prem μ X r i I = prem μ X r i0 I := by
    intro i I hI
    unfold prem
    congr 1
    exact ((hid i).comp (hmeas I hI)).integral_eq
  have hJ0 : ∀ i I, Adm I → J0 μ X f M r i I = J0 μ X f M r i0 I := by
    intro i I hI
    unfold J0
    rw [hprem i I hI]
    congr 1
    unfold rho
    congr 1; funext s
    congr 1
    have hm : Measurable (fun x => x - I x) := measurable_id.sub (hmeas I hI)
    have := ((hid i).comp hm).measure_mem_eq (s := Ioi s) measurableSet_Ioi
    unfold Measure.real
    congr 1
  -- no default when all use I0
  have hfrac : ∀ ω, frac μ X A r (fun _ => I0) ω = 1 := by
    intro ω
    unfold frac
    split_ifs with h
    · rfl
    · have htot_nonneg : 0 ≤ total X (fun _ => I0) ω :=
        sum_nonneg (fun j _ => hI0.nonneg (hX0 j ω))
      have htot : 0 < total X (fun _ => I0) ω := lt_of_le_of_ne htot_nonneg (Ne.symm h)
      have h1 : total X (fun _ => I0) ω ≤ N * I0 M := by
        unfold total
        calc ∑ j, I0 (X j ω) ≤ ∑ _j : Fin N, I0 M := sum_le_sum (fun j _ => hI0.2.1 (hXM j ω))
          _ = N * I0 M := by simp
      have h2 : ∑ j, prem μ X r j I0 = N * ((1+r) * ∫ ω, I0 (X i0 ω) ∂μ) := by
        rw [sum_congr rfl (fun j _ => hprem j I0 hI0)]
        simp [prem]
      apply min_eq_left
      rw [le_div_iff₀ htot, h2, one_mul]
      linarith
  refine ⟨fun _ => hI0, fun i I' hI' => ?_⟩
  have e1 : J μ X f M A r i (fun _ => I0) = J0 μ X f M r i I0 := by
    unfold J J0
    simp_rw [hfrac, one_mul]
  have e2 : J0 μ X f M r i I' ≤ J μ X f M A r i (Function.update (fun _ => I0) i I') := by
    unfold J J0
    rw [Function.update_self]
    refine add_le_add (rho_mono μ f hM (fun ω => ?_)) le_rfl
    have h1 := frac_le_one μ X A r (Function.update (fun _ => I0) i I') ω
    have h2 := hI'.nonneg (hX0 i ω)
    nlinarith
  rw [e1]
  refine le_trans ?_ e2
  rw [hJ0 i I0 hI0, hJ0 i I' hI']
  exact hopt I' hI'

/-- Part (b): with no capital, "nobody insures" is a Nash equilibrium. -/
theorem partB (hM : 0 ≤ M) (hX0 : ∀ i ω, 0 ≤ X i ω)
    (hr : -1 ≤ r) : IsNash μ X f M 0 r (fun _ => fun _ => 0) := by
  have h0 : Adm (fun _ : ℝ => (0:ℝ)) :=
    ⟨rfl, monotone_const, fun a b h => by simpa using h⟩
  refine ⟨fun _ => h0, fun i I' hI' => ?_⟩
  set P := prem μ X r i I' with hP
  have hPnn : 0 ≤ P := by
    rw [hP]; unfold prem
    exact mul_nonneg (by linarith) (integral_nonneg (fun ω => hI'.nonneg (hX0 i ω)))
  have e1 : J μ X f M 0 r i (fun _ => fun _ => 0) = rho μ f M (X i) := by
    simp [J, prem]
  have hupd : ∀ j, j ≠ i → Function.update (fun (_ : Fin N) => fun _ : ℝ => (0:ℝ)) i I' j
      = fun _ => 0 := fun j hj => Function.update_of_ne hj _ _
  have htot : ∀ ω, total X (Function.update (fun _ => fun _ => 0) i I') ω = I' (X i ω) := by
    intro ω
    unfold total
    rw [sum_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj; rw [hupd j hj]
    · simp
  have hsum : ∑ j, prem μ X r j (Function.update (fun (_ : Fin N) => fun _ : ℝ => (0:ℝ)) i I' j)
      = P := by
    rw [sum_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj; rw [hupd j hj]; simp [prem]
    · simp
  have hrec : ∀ ω, frac μ X 0 r (Function.update (fun _ => fun _ => 0) i I') ω * I' (X i ω)
      ≤ P := by
    intro ω
    unfold frac
    rw [htot ω, hsum, zero_add]
    split_ifs with h
    · rw [h, mul_zero]; exact hPnn
    · have hpos : 0 < I' (X i ω) := lt_of_le_of_ne (hI'.nonneg (hX0 i ω)) (Ne.symm h)
      calc min 1 (P / I' (X i ω)) * I' (X i ω)
          ≤ P / I' (X i ω) * I' (X i ω) := mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = P := div_mul_cancel₀ _ h
  rw [e1]
  unfold J
  rw [Function.update_self, ← hP]
  -- rho (X - received) >= rho (X) - P
  have key : rho μ f M (X i) - P ≤ rho μ f M (fun ω => X i ω - P) := by
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun s => f.φ (μ.real {ω | s < X i ω})) volume a b :=
      fun a b => (integrand_anti μ f (X i)).intervalIntegrable
    have hshift : rho μ f M (fun ω => X i ω - P)
        = ∫ s in P..(M+P), f.φ (μ.real {ω | s < X i ω}) := by
      unfold rho
      rw [show (∫ s in P..(M+P), f.φ (μ.real {ω | s < X i ω}))
          = ∫ s in (0:ℝ)..M, f.φ (μ.real {ω | s + P < X i ω}) by
        rw [intervalIntegral.integral_comp_add_right
          (fun s => f.φ (μ.real {ω | s < X i ω})) P, zero_add]]
      congr 1; funext s; congr 2
      ext ω
      simp only [mem_setOf_eq, lt_sub_iff_add_lt]
    have h1 : rho μ f M (X i)
        ≤ ∫ s in (0:ℝ)..(M+P), f.φ (μ.real {ω | s < X i ω}) := by
      unfold rho
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 M) (hi M (M+P))]
      have : 0 ≤ ∫ s in M..(M+P), f.φ (μ.real {ω | s < X i ω}) := by
        refine intervalIntegral.integral_nonneg (by linarith) (fun s _ => ?_)
        rw [← f.zero]
        exact f.mono (by norm_num) (prob_mem μ _) measureReal_nonneg
      linarith
    have h2 : ∫ s in (0:ℝ)..P, f.φ (μ.real {ω | s < X i ω}) ≤ P := by
      have : ∫ s in (0:ℝ)..P, f.φ (μ.real {ω | s < X i ω}) ≤ ∫ _s in (0:ℝ)..P, (1:ℝ) := by
        refine intervalIntegral.integral_mono_on hPnn (hi _ _) intervalIntegrable_const
          (fun s _ => ?_)
        rw [← f.one]
        exact f.mono (prob_mem μ _) (by norm_num) measureReal_le_one
      simpa using this
    rw [hshift]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 P) (hi P (M+P))] at h1
    linarith
  have hm := rho_mono μ f hM (Z := fun ω => X i ω - P)
    (Z' := fun ω => X i ω - frac μ X 0 r (Function.update (fun _ => fun _ => 0) i I') ω
      * I' (X i ω)) (fun ω => by have := hrec ω; linarith)
  linarith

#print axioms partA
#print axioms partB

end InsB12
