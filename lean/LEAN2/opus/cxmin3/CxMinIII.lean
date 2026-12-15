/-
CxMinIII (dep:cxmin:rest part (iii), the two smallest failures; opus/cxmin, 11 Dec 2026).

n = 3, margins all equal to the uniform law on k atoms.  General (measure-theoretic) couplings
π ∈ Coup are allowed; no Birkhoff-type reduction is used (none holds in dimension 3).

Certificate form (as in the proof text, Lemma depP:cxmin:thm:T1):
* lower bound for EVERY coupling: integer weights v on the atoms with
    v(a) + v(b) + v(c) ≤ c1 (a+b+c-t1)_+ + c2 (a+b+c-t2)_+   for all atoms a, b, c
  (checked by `decide` over all k^3 index triples), hence
    c1 E(S-t1)_+ + c2 E(S-t2)_+ ≥ 3 · mean(v)   (π-a.e. the coordinates are atoms);
* upper bounds: two explicit equally weighted scenario couplings (each atom equally often in
  each coordinate, checked by `decide`) with exact stop-loss values at t1 and at t2;
* a cx-minimum would satisfy both upper bounds at once (convex order ⇒ stop-loss order),
  contradicting the lower bound.

Law 1: uniform on {0,1,5,7,13}; t = (15,17), (c1,c2) = (1,1), v = (-4,-4,0,2,8):
  every S has E(S-15)_+ + E(S-17)_+ ≥ 6/5; couplings give 9/10 at 15 and 1/5 at 17.
Law 2: uniform on {0,1,4,5,7,12}; t = (14,15), (c1,c2) = (3,6), v = (-14,-14,-2,1,7,28):
  every S has 3E(S-14)_+ + 6E(S-15)_+ ≥ 3; couplings give 1/2 at 14 and 1/6 at 15.
-/
import CxMinI

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace CxMin
open CxRest

/-! ### Finite equally weighted laws -/

section avg

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- the law putting mass 1/m on each of T 0, ..., T (m-1) (with multiplicity) -/
noncomputable def avg {m : ℕ} (T : Fin m → α) : Measure α :=
  (m : ℝ≥0∞)⁻¹ • ∑ s, Measure.dirac (T s)

lemma avg_apply {m : ℕ} (T : Fin m → α) {B : Set α} (hB : MeasurableSet B) :
    avg T B = (m : ℝ≥0∞)⁻¹ * ∑ s, B.indicator 1 (T s) := by
  rw [avg, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Measure.dirac_apply' _ hB

lemma isProb_avg {m : ℕ} (hm : m ≠ 0) (T : Fin m → α) : IsProbabilityMeasure (avg T) := by
  constructor
  rw [avg_apply T MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hm) (ENNReal.natCast_ne_top m)

lemma integrable_avg {m : ℕ} (hm : m ≠ 0) (T : Fin m → α) (f : α → ℝ) :
    Integrable f (avg T) :=
  (integrable_finsetSum_measure.2 fun s _ => integrable_dirac enorm_lt_top).smul_measure
    (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hm))

lemma integral_avg {m : ℕ} (T : Fin m → α) (f : α → ℝ) :
    ∫ x, f x ∂(avg T) = (m : ℝ)⁻¹ * ∑ s, f (T s) := by
  rw [avg, integral_smul_measure,
    integral_finsetSum_measure (fun s _ => integrable_dirac enorm_lt_top)]
  simp [integral_dirac]

end avg

lemma sum_comp_fiber {m k : ℕ} (g : Fin m → Fin k) (r : ℕ)
    (hg : ∀ j, (Finset.univ.filter (fun s => g s = j)).card = r)
    {M : Type*} [AddCommMonoid M] (f : Fin k → M) : ∑ s, f (g s) = r • ∑ j, f j := by
  rw [← Finset.sum_fiberwise' Finset.univ g f, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, hg]

/-- the uniform law on the atoms A 0, ..., A (k-1) -/
noncomputable abbrev unifM {k : ℕ} (A : Fin k → ℝ) : Measure ℝ := avg A

lemma scen_map {m k r : ℕ} (A : Fin k → ℝ) (idx : Fin m → Fin 3 → Fin k) (hmk : m = r * k)
    (hr : r ≠ 0) (hfib : ∀ i j, (Finset.univ.filter (fun s => idx s i = j)).card = r)
    (i : Fin 3) :
    (avg (fun s i => A (idx s i))).map (fun y => y i) = unifM A := by
  ext B hB
  rw [Measure.map_apply (measurable_pi_apply i) hB, avg_apply _ (measurable_pi_apply i hB),
    unifM, avg_apply _ hB]
  have hfs := sum_comp_fiber (fun s => idx s i) r (hfib i)
    (fun j => B.indicator (1 : ℝ → ℝ≥0∞) (A j))
  beta_reduce at hfs
  have e : ∑ s, ((fun y : Fin 3 → ℝ => y i) ⁻¹' B).indicator 1 (fun i => A (idx s i)) =
      ∑ s, B.indicator (1 : ℝ → ℝ≥0∞) (A (idx s i)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : A (idx s i) ∈ B
    · rw [Set.indicator_of_mem (show (fun i' => A (idx s i')) ∈ (fun y : Fin 3 → ℝ => y i) ⁻¹' B
        from h), Set.indicator_of_mem h]
      rfl
    · rw [Set.indicator_of_notMem (show (fun i' => A (idx s i')) ∉ (fun y : Fin 3 → ℝ => y i) ⁻¹' B
        from h), Set.indicator_of_notMem h]
  rw [e, hfs, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hr' : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr
  rw [hmk, Nat.cast_mul, ENNReal.mul_inv (Or.inl hr') (Or.inl (ENNReal.natCast_ne_top r)),
    mul_comm (r : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hr' (ENNReal.natCast_ne_top r),
    mul_one]

lemma scen_mem {m k r : ℕ} (A : Fin k → ℝ) (idx : Fin m → Fin 3 → Fin k) (hmk : m = r * k)
    (hr : r ≠ 0) (hk : k ≠ 0)
    (hfib : ∀ i j, (Finset.univ.filter (fun s => idx s i = j)).card = r) :
    avg (fun s i => A (idx s i)) ∈ Coup (fun _ : Fin 3 => unifM A) :=
  ⟨isProb_avg (by rw [hmk]; exact Nat.mul_ne_zero hr hk) _,
    fun i => scen_map A idx hmk hr hfib i⟩

lemma stop_avg {m : ℕ} (T : Fin m → Fin 3 → ℝ) (t : ℝ) :
    stop (avg T) t = (m : ℝ)⁻¹ * ∑ s, max ((∑ i, T s i) - t) 0 :=
  integral_avg T _

/-! ### The lower bound for every coupling -/

/-- a measurable function with prescribed values `v j` at the atoms `A j` -/
noncomputable def lookup {k : ℕ} (A : Fin k → ℝ) (v : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ l, Set.indicator {A l} (fun _ => v l) x

lemma measurable_lookup {k : ℕ} (A : Fin k → ℝ) (v : Fin k → ℝ) : Measurable (lookup A v) := by
  unfold lookup
  exact Finset.measurable_sum _ fun l _ => measurable_const.indicator (measurableSet_singleton _)

lemma lookup_at {k : ℕ} (A : Fin k → ℝ) (v : Fin k → ℝ) (hA : Function.Injective A) (j : Fin k) :
    lookup A v (A j) = v j := by
  unfold lookup
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [Set.indicator_apply, hA.eq_iff, Ne.symm hl]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma ae_atoms {k : ℕ} (A : Fin k → ℝ) {π : Measure (Fin 3 → ℝ)}
    (hπ : π ∈ Coup (fun _ : Fin 3 => unifM A)) : ∀ᵐ y ∂π, ∀ i, y i ∈ Set.range A := by
  rw [ae_all_iff]
  intro i
  have hR : MeasurableSet (Set.range A) := (Set.finite_range A).measurableSet
  have h0 : unifM A (Set.range A)ᶜ = 0 := by
    rw [unifM, avg_apply _ hR.compl]
    simp [Set.indicator_apply]
  have h1 : π ((fun y : Fin 3 → ℝ => y i) ⁻¹' (Set.range A)ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply i) hR.compl, hπ.2 i]; exact h0
  rw [ae_iff]
  exact h1

theorem dual_bound {k : ℕ} (hk : k ≠ 0) (A : Fin k → ℝ) (hA : Function.Injective A)
    (v : Fin k → ℝ) (G : (Fin 3 → ℝ) → ℝ) {π : Measure (Fin 3 → ℝ)}
    (hπ : π ∈ Coup (fun _ : Fin 3 => unifM A)) (hG : Integrable G π)
    (hpt : ∀ j1 j2 j3 : Fin k, v j1 + v j2 + v j3 ≤ G ![A j1, A j2, A j3]) :
    3 * ((k : ℝ)⁻¹ * ∑ j, v j) ≤ ∫ y, G y ∂π := by
  set φ := lookup A v
  have hφm : Measurable φ := measurable_lookup A v
  have hcoord : ∀ i : Fin 3, Integrable (fun y : Fin 3 → ℝ => φ (y i)) π := fun i =>
    (integrable_map_measure hφm.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).1
      (by rw [hπ.2 i]; exact integrable_avg hk A φ)
  have hval : ∀ i : Fin 3, ∫ y, φ (y i) ∂π = (k : ℝ)⁻¹ * ∑ j, v j := by
    intro i
    rw [← integral_map (measurable_pi_apply i).aemeasurable hφm.aestronglyMeasurable, hπ.2 i,
      unifM, integral_avg]
    congr 1
    exact Finset.sum_congr rfl fun j _ => lookup_at A v hA j
  have hae : ∀ᵐ y ∂π, φ (y 0) + φ (y 1) + φ (y 2) ≤ G y := by
    filter_upwards [ae_atoms A hπ] with y hy
    obtain ⟨j0, h0⟩ := hy 0
    obtain ⟨j1, h1⟩ := hy 1
    obtain ⟨j2, h2⟩ := hy 2
    have hyv : y = ![A j0, A j1, A j2] := by
      funext i; fin_cases i <;> simp [h0, h1, h2]
    have e0 : φ (y 0) = v j0 := by rw [← h0]; exact lookup_at A v hA j0
    have e1 : φ (y 1) = v j1 := by rw [← h1]; exact lookup_at A v hA j1
    have e2 : φ (y 2) = v j2 := by rw [← h2]; exact lookup_at A v hA j2
    rw [e0, e1, e2, hyv]
    exact hpt j0 j1 j2
  have h01 : Integrable (fun y : Fin 3 → ℝ => φ (y 0) + φ (y 1)) π := (hcoord 0).add (hcoord 1)
  have h012 : Integrable (fun y : Fin 3 → ℝ => φ (y 0) + φ (y 1) + φ (y 2)) π :=
    h01.add (hcoord 2)
  have hsum : ∫ y, (φ (y 0) + φ (y 1) + φ (y 2)) ∂π = 3 * ((k : ℝ)⁻¹ * ∑ j, v j) := by
    rw [integral_add h01 (hcoord 2), integral_add (hcoord 0) (hcoord 1), hval, hval, hval]
    ring
  rw [← hsum]
  exact integral_mono_ae h012 hG hae

/-- the two-level lower bound in the form used below -/
theorem two_level_bound {k : ℕ} (hk : k ≠ 0) (A : Fin k → ℝ) (hA : Function.Injective A)
    (v : Fin k → ℝ) (c1 c2 t1 t2 : ℝ)
    (hpt : ∀ j1 j2 j3 : Fin k, v j1 + v j2 + v j3 ≤
      c1 * max (A j1 + A j2 + A j3 - t1) 0 + c2 * max (A j1 + A j2 + A j3 - t2) 0)
    {π : Measure (Fin 3 → ℝ)} (hπ : π ∈ Coup (fun _ : Fin 3 => unifM A)) :
    3 * ((k : ℝ)⁻¹ * ∑ j, v j) ≤ c1 * stop π t1 + c2 * stop π t2 := by
  have hF : ∀ i : Fin 3, Integrable (id : ℝ → ℝ) ((fun _ : Fin 3 => unifM A) i) :=
    fun _ => integrable_avg hk A id
  have := hπ.1
  have i1 := (integrable_stop_fun (π := π) hπ hF t1).const_mul c1
  have i2 := (integrable_stop_fun (π := π) hπ hF t2).const_mul c2
  have h := dual_bound hk A hA v
    (fun y => c1 * max ((∑ i, y i) - t1) 0 + c2 * max ((∑ i, y i) - t2) 0) hπ (i1.add i2)
    (fun j1 j2 j3 => by simpa [Fin.sum_univ_three] using hpt j1 j2 j3)
  have e : ∫ y, (c1 * max ((∑ i, y i) - t1) 0 + c2 * max ((∑ i, y i) - t2) 0) ∂π =
      c1 * stop π t1 + c2 * stop π t2 := by
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul]; rfl
  rw [e] at h
  exact h

/-! ### Law 1: uniform on {0,1,5,7,13} -/

def a1 : Fin 5 → ℤ := ![0, 1, 5, 7, 13]
def v1 : Fin 5 → ℤ := ![-4, -4, 0, 2, 8]
/-- a coupling with E(S-15)_+ = 9/10 (10 scenarios, each atom twice per coordinate) -/
def I1a : Fin 10 → Fin 3 → Fin 5 := ![![0, 0, 4], ![0, 4, 2], ![1, 0, 4], ![1, 3, 3], ![2, 2, 2],
  ![2, 4, 0], ![3, 1, 3], ![3, 3, 1], ![4, 1, 1], ![4, 2, 0]]
/-- a coupling with E(S-17)_+ = 1/5 (5 scenarios, a permutation triple) -/
def I1b : Fin 5 → Fin 3 → Fin 5 := ![![0, 4, 1], ![1, 0, 4], ![2, 3, 2], ![3, 1, 3], ![4, 2, 0]]

lemma a1_inj : Function.Injective a1 := by decide
lemma cert1 : ∀ j1 j2 j3 : Fin 5, v1 j1 + v1 j2 + v1 j3 ≤
    1 * max (a1 j1 + a1 j2 + a1 j3 - 15) 0 + 1 * max (a1 j1 + a1 j2 + a1 j3 - 17) 0 := by
  decide
lemma fib1a : ∀ i j, (Finset.univ.filter (fun s => I1a s i = j)).card = 2 := by decide
lemma fib1b : ∀ i j, (Finset.univ.filter (fun s => I1b s i = j)).card = 1 := by decide
lemma val1a : (∑ s : Fin 10, max ((∑ i : Fin 3, a1 (I1a s i)) - 15) 0) = 9 := by decide
lemma val1b : (∑ s : Fin 5, max ((∑ i : Fin 3, a1 (I1b s i)) - 17) 0) = 1 := by decide
lemma sumv1 : ∑ j, v1 j = 2 := by decide

/-- dep:cxmin:rest (iii), first smallest failure: for n = 3 and the uniform law on
{0,1,5,7,13}, S_3 has no cx-minimum. -/
theorem no_cxMin_law1 :
    ¬ ∃ π, IsCxMinimum (fun _ : Fin 3 => unifM (fun j => (a1 j : ℝ))) π := by
  rintro ⟨π, hmin⟩
  set A : Fin 5 → ℝ := fun j => (a1 j : ℝ) with hAdef
  have hA : Function.Injective A := Int.cast_injective.comp a1_inj
  have hF : ∀ i : Fin 3, Integrable (id : ℝ → ℝ) ((fun _ : Fin 3 => unifM A) i) :=
    fun _ => integrable_avg (by norm_num) A id
  have hCa := scen_mem A I1a (r := 2) (by norm_num) (by norm_num) (by norm_num) fib1a
  have hCb := scen_mem A I1b (r := 1) (by norm_num) (by norm_num) (by norm_num) fib1b
  have u1 := stop_le_of_cxMin hF hmin hCa 15
  have u2 := stop_le_of_cxMin hF hmin hCb 17
  rw [stop_avg] at u1 u2
  have w1 : ∑ s : Fin 10, max ((∑ i : Fin 3, A (I1a s i)) - 15) 0 = 9 := by
    have := val1a; simp only [hAdef]; exact_mod_cast this
  have w2 : ∑ s : Fin 5, max ((∑ i : Fin 3, A (I1b s i)) - 17) 0 = 1 := by
    have := val1b; simp only [hAdef]; exact_mod_cast this
  rw [w1] at u1
  rw [w2] at u2
  have hl := two_level_bound (by norm_num) A hA (fun j => (v1 j : ℝ)) 1 1 15 17
    (fun j1 j2 j3 => by have := cert1 j1 j2 j3; simp only [hAdef]; exact_mod_cast this) hmin.1
  have hs : ∑ j, (v1 j : ℝ) = 2 := by exact_mod_cast sumv1
  rw [hs] at hl
  norm_num at u1 u2 hl
  linarith

/-! ### Law 2: uniform on {0,1,4,5,7,12} -/

def a2 : Fin 6 → ℤ := ![0, 1, 4, 5, 7, 12]
def v2 : Fin 6 → ℤ := ![-14, -14, -2, 1, 7, 28]
/-- a coupling with E(S-14)_+ = 1/2 (12 scenarios, each atom twice per coordinate) -/
def I2a : Fin 12 → Fin 3 → Fin 6 := ![![0, 4, 4], ![0, 5, 2], ![1, 1, 5], ![1, 5, 1], ![2, 0, 5],
  ![2, 3, 3], ![3, 2, 3], ![3, 3, 2], ![4, 0, 4], ![4, 4, 0], ![5, 1, 1], ![5, 2, 0]]
/-- a coupling with E(S-15)_+ = 1/6 (6 scenarios, a permutation triple) -/
def I2b : Fin 6 → Fin 3 → Fin 6 := ![![0, 0, 5], ![1, 4, 4], ![2, 5, 0], ![3, 3, 3], ![4, 2, 2],
  ![5, 1, 1]]

lemma a2_inj : Function.Injective a2 := by decide
lemma cert2 : ∀ j1 j2 j3 : Fin 6, v2 j1 + v2 j2 + v2 j3 ≤
    3 * max (a2 j1 + a2 j2 + a2 j3 - 14) 0 + 6 * max (a2 j1 + a2 j2 + a2 j3 - 15) 0 := by
  decide
lemma fib2a : ∀ i j, (Finset.univ.filter (fun s => I2a s i = j)).card = 2 := by decide
lemma fib2b : ∀ i j, (Finset.univ.filter (fun s => I2b s i = j)).card = 1 := by decide
lemma val2a : (∑ s : Fin 12, max ((∑ i : Fin 3, a2 (I2a s i)) - 14) 0) = 6 := by decide
lemma val2b : (∑ s : Fin 6, max ((∑ i : Fin 3, a2 (I2b s i)) - 15) 0) = 1 := by decide
lemma sumv2 : ∑ j, v2 j = 6 := by decide

/-- dep:cxmin:rest (iii), second smallest failure: for n = 3 and the uniform law on
{0,1,4,5,7,12}, S_3 has no cx-minimum. -/
theorem no_cxMin_law2 :
    ¬ ∃ π, IsCxMinimum (fun _ : Fin 3 => unifM (fun j => (a2 j : ℝ))) π := by
  rintro ⟨π, hmin⟩
  set A : Fin 6 → ℝ := fun j => (a2 j : ℝ) with hAdef
  have hA : Function.Injective A := Int.cast_injective.comp a2_inj
  have hF : ∀ i : Fin 3, Integrable (id : ℝ → ℝ) ((fun _ : Fin 3 => unifM A) i) :=
    fun _ => integrable_avg (by norm_num) A id
  have hCa := scen_mem A I2a (r := 2) (by norm_num) (by norm_num) (by norm_num) fib2a
  have hCb := scen_mem A I2b (r := 1) (by norm_num) (by norm_num) (by norm_num) fib2b
  have u1 := stop_le_of_cxMin hF hmin hCa 14
  have u2 := stop_le_of_cxMin hF hmin hCb 15
  rw [stop_avg] at u1 u2
  have w1 : ∑ s : Fin 12, max ((∑ i : Fin 3, A (I2a s i)) - 14) 0 = 6 := by
    have := val2a; simp only [hAdef]; exact_mod_cast this
  have w2 : ∑ s : Fin 6, max ((∑ i : Fin 3, A (I2b s i)) - 15) 0 = 1 := by
    have := val2b; simp only [hAdef]; exact_mod_cast this
  rw [w1] at u1
  rw [w2] at u2
  have hl := two_level_bound (by norm_num) A hA (fun j => (v2 j : ℝ)) 3 6 14 15
    (fun j1 j2 j3 => by have := cert2 j1 j2 j3; simp only [hAdef]; exact_mod_cast this) hmin.1
  have hs : ∑ j, (v2 j : ℝ) = 6 := by exact_mod_cast sumv2
  rw [hs] at hl
  norm_num at u1 u2 hl
  linarith

end CxMin

#print axioms CxMin.dual_bound
#print axioms CxMin.no_cxMin_law1
#print axioms CxMin.no_cxMin_law2
