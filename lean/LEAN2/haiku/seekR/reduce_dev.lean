/-
eq:seek:cex, market layer (worker haiku, seek).

Standalone file. The reduced economy (InBox, V, IsEqE) is copied verbatim from eq_seek_cex.lean.

Market (the claim's economy, measure-theoretic):
* (Ω, P) a probability space, X : Ω → ℝ with X = 1 or 2, P(X=1)=2/3, P(X=2)=1/3;
* ER: U : Ω → ℝ uniform on [0,1] and independent of X, in the form
  P(U ≤ t, X = x) = t · P(X = x) for t ∈ [0,1] (for a two-valued X this is independence);
* U_agent(Y) = max(E[Y²], E[Y²/4 + 5Y/4]) (the claim's U);
* choice set {Z : 0 ≤ Z ≤ X}; allocation (Y_i) : Σ Y_i = X a.s., Y_i ≥ 0;
* price Q ≪ P, Q a probability: Q = ψ·P with ψ ≥ 0 a.s., ∫ψ dP = 1 (Radon–Nikodym);
  E_Q[Z] := ∫ ψ Z dP;
* competitive equilibrium: each Y_i is a maximiser of U_agent over the choice set under the
  budget E_Q[Z] ≤ E_Q[X/n] (endowments X/n, identical agents).

Proved here: the chord bound (U_agent(Z) ≤ V(q(Z)) for the profile q(Z)), the lifting lemma
(reduced equilibrium ⇒ market competitive equilibrium with a jackpot allocation).
NOT here: the reduction lemma (market equilibrium ⇒ reduced equilibrium), see the report.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

open MeasureTheory Finset

namespace EqSeekMkt

/-! ## Reduced economy (copied from eq_seek_cex.lean) -/

def InBox (q : ℝ × ℝ) : Prop := 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1

noncomputable def V (q : ℝ × ℝ) : ℝ := max (2/3 * q.1 + 4/3 * q.2) (q.1 + 7/6 * q.2)

def IsEqE (n : ℕ) (π1 π2 : ℝ) (p : Fin n → ℝ × ℝ) : Prop :=
  0 ≤ π1 ∧ 0 ≤ π2 ∧ 0 < π1 + π2 ∧
  (∀ i, InBox (p i) ∧ π1 * (p i).1 + π2 * (p i).2 ≤ (π1 + π2) / n ∧
    ∀ q, InBox q → π1 * q.1 + π2 * q.2 ≤ (π1 + π2) / n → V q ≤ V (p i)) ∧
  ∑ i, (p i).1 = 1 ∧ ∑ i, (p i).2 = 1

/-! ## Market definitions -/

section Market

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The utility of the claim: `U(Y) = max(E[Y²], E[Y²/4 + 5Y/4])`. -/
noncomputable def Ut (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  max (∫ ω, Y ω ^ 2 ∂P) (∫ ω, (1/4 * Y ω ^ 2 + 5/4 * Y ω) ∂P)

/-- Choice set `{Z : 0 ≤ Z ≤ X}` (random variables, a.s. bounds). -/
def Choice (P : Measure Ω) (X Z : Ω → ℝ) : Prop :=
  Measurable Z ∧ ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω

/-- Two-valued total wealth with ER variable `U` (uniform on [0,1], independent of `X`). -/
structure Setup (P : Measure Ω) (X U : Ω → ℝ) : Prop where
  Xmeas : Measurable X
  Umeas : Measurable U
  Xval : ∀ ω, X ω = 1 ∨ X ω = 2
  Xlaw1 : P.real {ω | X ω = 1} = 2/3
  Xlaw2 : P.real {ω | X ω = 2} = 1/3
  Uunif : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0:ℝ) 1
  Uind : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ,
    P.real ({ω | U ω ≤ t} ∩ {ω | X ω = x}) = t * P.real {ω | X ω = x}

/-- Price `Q = ψ·P` with `Q` a probability measure (Radon–Nikodym form of `Q ≪ P`). -/
def IsDensity (P : Measure Ω) (ψ : Ω → ℝ) : Prop :=
  Measurable ψ ∧ (∀ᵐ ω ∂P, 0 ≤ ψ ω) ∧ ∫ ω, ψ ω ∂P = 1

/-- Allocation `(Y_i)` in `A_n(X)`: measurable, nonnegative, summing to `X` a.s. -/
def IsAllocM (P : Measure Ω) {n : ℕ} (X : Ω → ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  (∀ i, Measurable (Y i)) ∧ ∀ᵐ ω ∂P, (∀ i, 0 ≤ Y i ω) ∧ ∑ i, Y i ω = X ω

/-- Competitive equilibrium with identical agents, endowments `X/n`, price `ψ·P`:
each `Y i` maximises `U` over `{0 ≤ Z ≤ X}` subject to `E_Q[Z] ≤ E_Q[X/n]`
(`E_Q[Z] = ∫ ψ Z dP`), and `(Y i)` is an allocation. -/
def IsCompEq (P : Measure Ω) (X : Ω → ℝ) (n : ℕ) (Y : Fin n → Ω → ℝ) (ψ : Ω → ℝ) : Prop :=
  IsDensity P ψ ∧ IsAllocM P X Y ∧ ∀ i : Fin n,
    (∫ ω, ψ ω * Y i ω ∂P ≤ ∫ ω, ψ ω * (X ω / (n:ℝ)) ∂P) ∧
    ∀ Z : Ω → ℝ, Choice P X Z → ∫ ω, ψ ω * Z ω ∂P ≤ ∫ ω, ψ ω * (X ω / (n:ℝ)) ∂P →
      Ut P Z ≤ Ut P (Y i)

/-! ## Integral helpers -/

lemma int_comb (P : Measure Ω) [IsProbabilityMeasure P] {A1 A2 : Set Ω}
    (h1 : MeasurableSet A1) (h2 : MeasurableSet A2) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (k1 k2 : ℝ) :
    ∫ ω, (k1 * A1.indicator Z ω + k2 * A2.indicator Z ω) ∂P
      = k1 * ∫ ω, A1.indicator Z ω ∂P + k2 * ∫ ω, A2.indicator Z ω ∂P := by
  rw [integral_add ((hZ.indicator h1).const_mul k1) ((hZ.indicator h2).const_mul k2),
    integral_const_mul, integral_const_mul]

lemma int_two_const (P : Measure Ω) [IsProbabilityMeasure P] {A1 A2 : Set Ω}
    (h1 : MeasurableSet A1) (h2 : MeasurableSet A2) (c1 c2 : ℝ) :
    ∫ ω, A1.indicator (fun _ => c1) ω ∂P = c1 * P.real A1 := by
  rw [integral_indicator_const c1 h1, smul_eq_mul, mul_comm]

lemma ind_le_mass (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {Z : Ω → ℝ} (hZint : Integrable Z P) {c : ℝ} (hb : ∀ᵐ ω ∂P, ω ∈ A → Z ω ≤ c) :
    ∫ ω, A.indicator Z ω ∂P ≤ c * P.real A := by
  have h := integral_mono_ae (hZint.indicator hA) ((integrable_const c).indicator hA)
    (show (fun ω => A.indicator Z ω) ≤ᵐ[P] (fun ω => A.indicator (fun _ => c) ω) from by
      filter_upwards [hb] with ω hω
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA]; exact hω hωA
      · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA])
  rw [integral_indicator_const c hA, smul_eq_mul, mul_comm] at h
  exact h

lemma ind_nonneg (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} {Z : Ω → ℝ}
    (hb : ∀ᵐ ω ∂P, 0 ≤ Z ω) : 0 ≤ ∫ ω, A.indicator Z ω ∂P := by
  apply integral_nonneg_of_ae
  filter_upwards [hb] with ω hω
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA]; exact hω
  · rw [Set.indicator_of_notMem hωA]; simp

/-- Chord bound (the content of the chord lemma for this `U`): for a choice `Z`, with
`m_k = E[Z 1_{X=k}]` and the profile `q = (3/2 m_1, 3/2 m_2)` (so `q_k = m_k/(k P(X=k))`),
`U(Z) ≤ V(q)` and `q` lies in the box. -/
lemma chord_bounds (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hX : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP1 : P.real {ω | X ω = 1} = 2/3) (hP2 : P.real {ω | X ω = 2} = 1/3)
    (hZ : Choice P X Z) :
    Ut P Z ≤ V (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P,
                3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P) ∧
    InBox (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P,
           3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P) := by
  obtain ⟨hZm, hZb⟩ := hZ
  have hA1 : MeasurableSet {ω | X ω = 1} := hXm (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hXm (measurableSet_singleton 2)
  have hZint : Integrable Z P := Integrable.of_bound hZm.aestronglyMeasurable 2 (by
    filter_upwards [hZb] with ω hω
    have hx : X ω ≤ 2 := by rcases hX ω with h | h <;> linarith
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2])
  have hZ2 : Integrable (fun ω => Z ω ^ 2) P :=
    Integrable.of_bound (hZm.pow_const 2).aestronglyMeasurable 4 (by
    filter_upwards [hZb] with ω hω
    have hx : X ω ≤ 2 := by rcases hX ω with h | h <;> linarith
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hω.1, hω.2])
  have hG : Integrable (fun ω => 1/4 * Z ω ^ 2 + 5/4 * Z ω) P :=
    (hZ2.const_mul (1/4)).add (hZint.const_mul (5/4))
  have hb1 : (fun ω => Z ω ^ 2) ≤ᵐ[P]
      (fun ω => 1 * {ω | X ω = 1}.indicator Z ω + 2 * {ω | X ω = 2}.indicator Z ω) := by
    filter_upwards [hZb] with ω hω
    obtain ⟨h0, h1⟩ := hω
    rcases hX ω with h | h
    · have hz : Z ω ≤ 1 := by linarith
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h]
      norm_num
      nlinarith
    · have hz : Z ω ≤ 2 := by linarith
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h]
      norm_num
      nlinarith
  have hb2 : (fun ω => 1/4 * Z ω ^ 2 + 5/4 * Z ω) ≤ᵐ[P]
      (fun ω => 3/2 * {ω | X ω = 1}.indicator Z ω + 7/4 * {ω | X ω = 2}.indicator Z ω) := by
    filter_upwards [hZb] with ω hω
    obtain ⟨h0, h1⟩ := hω
    rcases hX ω with h | h
    · have hz : Z ω ≤ 1 := by linarith
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h]
      norm_num
      nlinarith
    · have hz : Z ω ≤ 2 := by linarith
      simp only [Set.indicator_apply, Set.mem_setOf_eq, h]
      norm_num
      nlinarith
  have hI1 : ∫ ω, Z ω ^ 2 ∂P ≤ ∫ ω, (1 * {ω | X ω = 1}.indicator Z ω + 2 * {ω | X ω = 2}.indicator Z ω) ∂P :=
    integral_mono_ae hZ2
    (((hZint.indicator hA1).const_mul 1).add ((hZint.indicator hA2).const_mul 2)) hb1
  have hI2 : ∫ ω, (1/4 * Z ω ^ 2 + 5/4 * Z ω) ∂P ≤ ∫ ω, (3/2 * {ω | X ω = 1}.indicator Z ω + 7/4 * {ω | X ω = 2}.indicator Z ω) ∂P :=
    integral_mono_ae hG
    (((hZint.indicator hA1).const_mul (3/2)).add ((hZint.indicator hA2).const_mul (7/4))) hb2
  have hc1 := int_comb P hA1 hA2 hZint 1 2
  have hc2 := int_comb P hA1 hA2 hZint (3/2) (7/4)
  have hm1 : ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P ≤ 1 * P.real {ω | X ω = 1} :=
    ind_le_mass P hA1 hZint (by
      filter_upwards [hZb] with ω hω hωA
      have h' : X ω = 1 := hωA
      linarith [hω.2])
  have hm2 : ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P ≤ 2 * P.real {ω | X ω = 2} :=
    ind_le_mass P hA2 hZint (by
      filter_upwards [hZb] with ω hω hωA
      have h' : X ω = 2 := hωA
      linarith [hω.2])
  have hn1 : 0 ≤ ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P := ind_nonneg P (hZb.mono fun ω hω => hω.1)
  have hn2 : 0 ≤ ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P := ind_nonneg P (hZb.mono fun ω hω => hω.1)
  rw [hP1] at hm1
  rw [hP2] at hm2
  refine ⟨?_, ?_⟩
  · dsimp only [Ut, V]
    exact max_le_max (by linarith) (by linarith)
  · dsimp only [InBox]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Market

section Lift

variable {Ω : Type*} [MeasurableSpace Ω]

lemma int_atoms (P : Measure Ω) [IsProbabilityMeasure P] {S1 S2 : Set Ω}
    (h1 : MeasurableSet S1) (h2 : MeasurableSet S2) (f : Ω → ℝ) (c1 c2 : ℝ)
    (hf : ∀ ω, f ω = S1.indicator (fun _ => c1) ω + S2.indicator (fun _ => c2) ω) :
    ∫ ω, f ω ∂P = c1 * P.real S1 + c2 * P.real S2 := by
  have hfun : f = fun ω => S1.indicator (fun _ => c1) ω + S2.indicator (fun _ => c2) ω :=
    funext hf
  rw [hfun, integral_add ((integrable_const c1).indicator h1) ((integrable_const c2).indicator h2),
    integral_indicator_const c1 h1, integral_indicator_const c2 h2, smul_eq_mul, smul_eq_mul]
  ring

lemma ind_mul_eq (A : Set Ω) (k : ℝ) (Z : Ω → ℝ) (ω : Ω) :
    A.indicator (fun _ => k) ω * Z ω = k * A.indicator Z ω := by
  by_cases h : ω ∈ A
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

lemma int_of_bdd (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : Measurable Z)
    {C : ℝ} (hb : ∀ᵐ ω ∂P, |Z ω| ≤ C) : Integrable Z P :=
  Integrable.of_bound hZm.aestronglyMeasurable C (by
    filter_upwards [hb] with ω hω; rwa [Real.norm_eq_abs])

/-- profile of the reduced allocation at atom value `x`, index `j` (zero for `j ≥ n`). -/
noncomputable def pr {n : ℕ} (p : Fin n → ℝ × ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  if h : j < n then (if x = 1 then (p ⟨j, h⟩).1 else (p ⟨j, h⟩).2) else 0

/-- `ω` lies in the `j`-th cumulative interval for `X ω`: `lo < U ≤ hi`. -/
def Bset {n : ℕ} (p : Fin n → ℝ × ℝ) (X U : Ω → ℝ) (j : ℕ) : Set Ω :=
  {ω | ∑ k ∈ range j, pr p (X ω) k < U ω ∧ U ω ≤ ∑ k ∈ range (j+1), pr p (X ω) k}

lemma pr_fin1 {n : ℕ} (p : Fin n → ℝ × ℝ) (i : Fin n) : pr p 1 i = (p i).1 := by
  simp [pr, i.isLt]

lemma pr_fin2 {n : ℕ} (p : Fin n → ℝ × ℝ) (i : Fin n) : pr p 2 i = (p i).2 := by
  norm_num [pr, i.isLt]

lemma pr_nonneg {n : ℕ} {p : Fin n → ℝ × ℝ} (hb : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2) (x : ℝ)
    (j : ℕ) : 0 ≤ pr p x j := by
  unfold pr
  split_ifs <;> first | exact (hb _).1 | exact (hb _).2 | exact le_refl _

lemma pr_sum1 {n : ℕ} (p : Fin n → ℝ × ℝ) (hs : ∑ i, (p i).1 = 1) :
    ∑ k ∈ range n, pr p 1 k = 1 := by
  have h := Fin.sum_univ_eq_sum_range (fun k => pr p 1 k) n
  simp only [pr_fin1] at h
  rw [← h]; exact hs

lemma pr_sum2 {n : ℕ} (p : Fin n → ℝ × ℝ) (hs : ∑ i, (p i).2 = 1) :
    ∑ k ∈ range n, pr p 2 k = 1 := by
  have h := Fin.sum_univ_eq_sum_range (fun k => pr p 2 k) n
  simp only [pr_fin2] at h
  rw [← h]; exact hs

/-- tiling: exactly one interval `(lo_i, hi_i]` contains `u ∈ (0,1]`, for `i < n`. -/
lemma tile_unique (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (ha : ∀ j, 0 ≤ a j)
    (hsum : ∑ k ∈ range n, a k = 1) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃! i, i < n ∧ ∑ k ∈ range i, a k < u ∧ u ≤ ∑ k ∈ range (i+1), a k := by
  classical
  have hmono : ∀ i i', i ≤ i' → ∑ k ∈ range i, a k ≤ ∑ k ∈ range i', a k := fun i i' h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun k _ _ => ha k)
  have hHL : ∀ i i', i < i' → ∑ k ∈ range (i+1), a k ≤ ∑ k ∈ range i', a k := fun i i' h =>
    hmono _ _ h
  have hpn : u ≤ ∑ k ∈ range (n-1+1), a k := by
    have e : n - 1 + 1 = n := by omega
    rw [e, hsum]; exact hu1
  have hex : ∃ i, u ≤ ∑ k ∈ range (i+1), a k := ⟨n-1, hpn⟩
  have key : ∃ m, m < n ∧ u ≤ ∑ k ∈ range (m+1), a k ∧
      ∀ k < m, ¬ u ≤ ∑ k' ∈ range (k+1), a k' := by
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have := Nat.find_min' hex hpn
    omega
  obtain ⟨m, hmn, hm, hmin⟩ := key
  have hlow : ∑ k ∈ range m, a k < u := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; simpa using hu0
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hnot := hmin k (by omega)
      rw [hk]
      exact not_le.mp hnot
  refine ⟨m, ⟨hmn, hlow, hm⟩, ?_⟩
  rintro i ⟨hin, hi1, hi2⟩
  rcases lt_trichotomy i m with h | h | h
  · exfalso; have := hHL i m h; linarith
  · exact h
  · exfalso; have := hHL m i h; linarith

/-- mass of the `j`-th cumulative interval on the atom `{X = x}`. -/
lemma mass_B (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    (a : ℕ → ℝ) (n : ℕ) (ha : ∀ j, 0 ≤ a j) (hsum : ∑ k ∈ range n, a k = 1)
    (x : ℝ) (i : ℕ) (hi : i < n) :
    P.real ({ω | ∑ k ∈ range i, a k < U ω ∧ U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x})
      = a i * P.real {ω | X ω = x} := by
  have hA : MeasurableSet {ω | X ω = x} := hS.Xmeas (measurableSet_singleton x)
  have hHa : ∑ k ∈ range (i+1), a k = ∑ k ∈ range i, a k + a i := Finset.sum_range_succ _ _
  have hL0 : 0 ≤ ∑ k ∈ range i, a k := Finset.sum_nonneg (fun k _ => ha k)
  have hH1 : ∑ k ∈ range (i+1), a k ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show i + 1 ≤ n from hi))
      (fun k _ _ => ha k)
  have hLH : ∑ k ∈ range i, a k ≤ ∑ k ∈ range (i+1), a k := by
    rw [hHa]; linarith [ha i]
  have hsub : {ω | U ω ≤ ∑ k ∈ range i, a k} ∩ {ω | X ω = x} ⊆
      {ω | U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x} := fun ω hω =>
    ⟨le_trans hω.1 hLH, hω.2⟩
  have hMeasL : MeasurableSet ({ω | U ω ≤ ∑ k ∈ range i, a k} ∩ {ω | X ω = x}) :=
    (measurableSet_le hS.Umeas measurable_const).inter hA
  have hT : {ω | ∑ k ∈ range i, a k < U ω ∧ U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x}
      = ({ω | U ω ≤ ∑ k ∈ range (i+1), a k} ∩ {ω | X ω = x}) \
        ({ω | U ω ≤ ∑ k ∈ range i, a k} ∩ {ω | X ω = x}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_diff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, fun h => absurd h.1 (not_le.mpr h1)⟩
    · rintro ⟨⟨h2, h3⟩, h⟩
      exact ⟨⟨not_le.mp (fun hh => h ⟨hh, h3⟩), h2⟩, h3⟩
  have e1 := hS.Uind _ ⟨le_trans hL0 hLH, hH1⟩ x
  have e0 := hS.Uind _ ⟨hL0, le_trans hLH hH1⟩ x
  rw [hT, measureReal_sdiff hsub hMeasL, e1, e0, hHa]
  ring

lemma Bset_inter {n : ℕ} (p : Fin n → ℝ × ℝ) (X U : Ω → ℝ) (j : ℕ) (x : ℝ) :
    Bset p X U j ∩ {ω | X ω = x}
      = {ω | ∑ k ∈ range j, pr p x k < U ω ∧ U ω ≤ ∑ k ∈ range (j+1), pr p x k}
        ∩ {ω | X ω = x} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Bset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [h3] at h1 h2
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, h3⟩
    · rw [h3]; exact h1
    · rw [h3]; exact h2

lemma meas_comp_X (P : Measure Ω) {X U : Ω → ℝ} (hS : Setup P X U) (g : ℝ → ℝ) :
    Measurable (fun ω => g (X ω)) := by
  have hA1 : MeasurableSet {ω | X ω = 1} := hS.Xmeas (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hS.Xmeas (measurableSet_singleton 2)
  have e : (fun ω => g (X ω)) = fun ω => {ω | X ω = 1}.indicator (fun _ => g 1) ω
      + {ω | X ω = 2}.indicator (fun _ => g 2) ω := by
    funext ω
    rcases hS.Xval ω with h | h <;> simp [Set.indicator_apply, h] <;> norm_num
  rw [e]
  exact (measurable_const.indicator hA1).add (measurable_const.indicator hA2)

lemma meas_Bset (P : Measure Ω) {X U : Ω → ℝ} (hS : Setup P X U) {n : ℕ}
    (p : Fin n → ℝ × ℝ) (j : ℕ) : MeasurableSet (Bset p X U j) :=
  (measurableSet_lt (meas_comp_X P hS (fun x => ∑ k ∈ range j, pr p x k)) hS.Umeas).inter
    (measurableSet_le hS.Umeas (meas_comp_X P hS (fun x => ∑ k ∈ range (j+1), pr p x k)))

lemma pw_atom (X : Ω → ℝ) (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (S : Set Ω) (f : ℝ → ℝ)
    (hf0 : f 0 = 0) (ω : Ω) :
    f (S.indicator X ω) = (S ∩ {ω | X ω = 1}).indicator (fun _ => f 1) ω
      + (S ∩ {ω | X ω = 2}).indicator (fun _ => f 2) ω := by
  by_cases hS : ω ∈ S <;> rcases hXv ω with h | h <;>
    simp [Set.indicator_apply, hS, h, hf0] <;> norm_num

lemma atom_gen (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (p : Fin n → ℝ × ℝ) (j : ℕ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∫ ω, f ((Bset p X U j).indicator X ω) ∂P
      = f 1 * P.real (Bset p X U j ∩ {ω | X ω = 1})
        + f 2 * P.real (Bset p X U j ∩ {ω | X ω = 2}) := by
  have hA1 : MeasurableSet {ω | X ω = 1} := hS.Xmeas (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hS.Xmeas (measurableSet_singleton 2)
  exact int_atoms P ((meas_Bset P hS p j).inter hA1) ((meas_Bset P hS p j).inter hA2)
    (fun ω => f ((Bset p X U j).indicator X ω)) (f 1) (f 2)
    (fun ω => pw_atom X hS.Xval (Bset p X U j) f hf0 ω)

lemma mass_Bset (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (p : Fin n → ℝ × ℝ) (hb : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2) (x : ℝ)
    (hsum : ∑ k ∈ range n, pr p x k = 1) (j : ℕ) (hj : j < n) :
    P.real (Bset p X U j ∩ {ω | X ω = x}) = pr p x j * P.real {ω | X ω = x} := by
  rw [Bset_inter]
  exact mass_B P hS (pr p x) n (pr_nonneg hb x) hsum x j hj

lemma U_pos_ae (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U) :
    ∀ᵐ ω ∂P, 0 < U ω := by
  have h0 : P.real {ω | U ω ≤ 0} = 0 := by
    have hsub : {ω | U ω ≤ 0} ⊆
        ({ω | U ω ≤ 0} ∩ {ω | X ω = 1}) ∪ ({ω | U ω ≤ 0} ∩ {ω | X ω = 2}) := by
      intro ω hω
      rcases hS.Xval ω with h | h
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr ⟨hω, h⟩
    have hle := le_trans (measureReal_mono hsub (measure_ne_top P _)) (measureReal_union_le _ _)
    rw [hS.Uind 0 ⟨le_refl _, zero_le_one⟩ 1, hS.Uind 0 ⟨le_refl _, zero_le_one⟩ 2] at hle
    have := measureReal_nonneg (μ := P) (s := {ω | U ω ≤ 0})
    linarith
  have hset : {a | ¬ 0 < U a} = {ω | U ω ≤ 0} := by
    ext ω; simp
  rw [ae_iff, hset]
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp h0

lemma choice_int (P : Measure Ω) [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : ∀ ω, X ω = 1 ∨ X ω = 2) (hZ : Measurable Z ∧ ∀ᵐ ω ∂P, 0 ≤ Z ω ∧ Z ω ≤ X ω) :
    Integrable Z P :=
  int_of_bdd P hZ.1 (C := 2) (by
    filter_upwards [hZ.2] with ω hω
    have hx : X ω ≤ 2 := by rcases hX ω with h | h <;> linarith
    rw [abs_le]; constructor <;> linarith [hω.1, hω.2])

end Lift

section Assemble

variable {Ω : Type*} [MeasurableSpace Ω]

/-- price density `ψ`: `k1` on `{X = 1}`, `k2` on `{X = 2}`. -/
noncomputable def psiK (X : Ω → ℝ) (k1 k2 : ℝ) : Ω → ℝ :=
  fun ω => {ω | X ω = 1}.indicator (fun _ => k1) ω + {ω | X ω = 2}.indicator (fun _ => k2) ω

/-- lifted allocation: agent `j` receives `X` on its cumulative interval `B_j`. -/
noncomputable def Yal {n : ℕ} (p : Fin n → ℝ × ℝ) (X U : Ω → ℝ) : Fin n → Ω → ℝ :=
  fun i => (Bset p X U i).indicator X

lemma psiK_mul_Z (X : Ω → ℝ) (k1 k2 : ℝ) (Z : Ω → ℝ) (ω : Ω) :
    psiK X k1 k2 ω * Z ω
      = k1 * {ω | X ω = 1}.indicator Z ω + k2 * {ω | X ω = 2}.indicator Z ω := by
  unfold psiK
  rw [add_mul, ind_mul_eq, ind_mul_eq]

lemma psiK_mul_div (X : Ω → ℝ) (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (k1 k2 m : ℝ) (ω : Ω) :
    psiK X k1 k2 ω * (X ω / m)
      = {ω | X ω = 1}.indicator (fun _ => k1 * (1/m)) ω
        + {ω | X ω = 2}.indicator (fun _ => k2 * (2/m)) ω := by
  unfold psiK
  rcases hXv ω with h | h <;> simp [Set.indicator_apply, h] <;> ring

lemma pw_psiY (X : Ω → ℝ) (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (S : Set Ω) (k1 k2 : ℝ) (ω : Ω) :
    psiK X k1 k2 ω * S.indicator X ω
      = (S ∩ {ω | X ω = 1}).indicator (fun _ => k1 * 1) ω
        + (S ∩ {ω | X ω = 2}).indicator (fun _ => k2 * 2) ω := by
  by_cases hS : ω ∈ S <;> rcases hXv ω with h | h <;>
    simp [psiK, Set.indicator_apply, hS, h] <;> norm_num

lemma alloc_sum (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ × ℝ} (hb : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2)
    (hs1 : ∑ i, (p i).1 = 1) (hs2 : ∑ i, (p i).2 = 1) :
    ∀ᵐ ω ∂P, ∑ i : Fin n, Yal p X U i ω = X ω := by
  filter_upwards [U_pos_ae P hS, hS.Uunif] with ω h0 hU
  have hu1 : U ω ≤ 1 := hU.2
  have hsum : ∑ k ∈ range n, pr p (X ω) k = 1 := by
    rcases hS.Xval ω with h | h
    · rw [h]; exact pr_sum1 p hs1
    · rw [h]; exact pr_sum2 p hs2
  obtain ⟨i0, ⟨hi0n, hi01, hi02⟩, huniq⟩ :=
    tile_unique (pr p (X ω)) n hn (pr_nonneg hb (X ω)) hsum (U ω) h0 hu1
  have hfin : ∑ i : Fin n, (Bset p X U (i:ℕ)).indicator X ω = ∑ j ∈ range n, (Bset p X U j).indicator X ω :=
    Fin.sum_univ_eq_sum_range (fun j => (Bset p X U j).indicator X ω) n
  rw [show (∑ i : Fin n, Yal p X U i ω) = ∑ i : Fin n, (Bset p X U (i:ℕ)).indicator X ω from rfl,
    hfin, Finset.sum_eq_single i0]
  · apply Set.indicator_of_mem
    simp only [Bset, Set.mem_setOf_eq]
    exact ⟨hi01, hi02⟩
  · intro j hj hne
    apply Set.indicator_of_notMem
    intro hmem
    simp only [Bset, Set.mem_setOf_eq] at hmem
    exact hne (huniq j ⟨Finset.mem_range.mp hj, hmem.1, hmem.2⟩)
  · intro hn'
    exact absurd (Finset.mem_range.mpr hi0n) hn'

lemma hX0_of (X : Ω → ℝ) (hXv : ∀ ω, X ω = 1 ∨ X ω = 2) (ω : Ω) : 0 ≤ X ω := by
  rcases hXv ω with h | h <;> rw [h] <;> norm_num

/-- Lifting lemma: a reduced equilibrium gives a competitive equilibrium of the market
with a jackpot allocation and a price `ψ·P`. -/
theorem lift (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (hn : 2 ≤ n) {π1 π2 : ℝ} {p : Fin n → ℝ × ℝ} (h : IsEqE n π1 π2 p) :
    ∃ (Y : Fin n → Ω → ℝ) (ψ : Ω → ℝ), IsCompEq P X n Y ψ := by
  obtain ⟨hπ1, hπ2, hπs, hi, hs1, hs2⟩ := h
  have hb : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2 := fun i => ⟨(hi i).1.1, (hi i).1.2.2.1⟩
  have hXv := hS.Xval
  have hA1 : MeasurableSet {ω | X ω = 1} := hS.Xmeas (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hS.Xmeas (measurableSet_singleton 2)
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 1 / (π1 + π2/2) := ⟨_, rfl⟩
  have hcpos : 0 < π1 + π2/2 := by linarith
  have hc : 0 < c := by rw [hc_def]; exact div_pos one_pos hcpos
  have hsumk : c * (π1 + π2/2) = 1 := by rw [hc_def, one_div, inv_mul_cancel₀ hcpos.ne']
  obtain ⟨k1, hk1⟩ : ∃ k : ℝ, k = 3/2 * c * π1 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : ℝ, k = 3/2 * c * π2 := ⟨_, rfl⟩
  have hk1n : 0 ≤ k1 := by rw [hk1]; exact mul_nonneg (mul_nonneg (by norm_num) hc.le) hπ1
  have hk2n : 0 ≤ k2 := by rw [hk2]; exact mul_nonneg (mul_nonneg (by norm_num) hc.le) hπ2
  -- density
  have hdens : IsDensity P (psiK X k1 k2) := by
    refine ⟨(measurable_const.indicator hA1).add (measurable_const.indicator hA2),
      ae_of_all _ (fun ω => ?_), ?_⟩
    · unfold psiK
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => hk1n) ω)
        (Set.indicator_nonneg (fun _ _ => hk2n) ω)
    · rw [int_atoms P hA1 hA2 (psiK X k1 k2) k1 k2 (fun ω => rfl), hS.Xlaw1, hS.Xlaw2, hk1, hk2]
      linear_combination hsumk
  -- measurability and allocation
  have hmeasY : ∀ j : Fin n, Measurable (Yal p X U j) := fun j =>
    hS.Xmeas.indicator (meas_Bset P hS p j)
  have halloc : ∀ᵐ ω ∂P, (∀ j : Fin n, 0 ≤ Yal p X U j ω) ∧ ∑ j : Fin n, Yal p X U j ω = X ω := by
    filter_upwards [alloc_sum P hS (by omega : 1 ≤ n) hb hs1 hs2] with ω hω
    refine ⟨fun j => Set.indicator_nonneg (fun a _ => hX0_of X hXv a) ω, hω⟩
  -- cost of the lifted allocation
  have hcostY : ∀ j : Fin n, ∫ ω, psiK X k1 k2 ω * Yal p X U j ω ∂P
      = c * (π1 * (p j).1 + π2 * (p j).2) := by
    intro j
    have m1 := mass_Bset P hS p hb 1 (pr_sum1 p hs1) j j.isLt
    have m2 := mass_Bset P hS p hb 2 (pr_sum2 p hs2) j j.isLt
    rw [pr_fin1, hS.Xlaw1] at m1
    rw [pr_fin2, hS.Xlaw2] at m2
    have e : ∀ ω, psiK X k1 k2 ω * Yal p X U j ω
        = (Bset p X U j ∩ {ω | X ω = 1}).indicator (fun _ => k1 * 1) ω
          + (Bset p X U j ∩ {ω | X ω = 2}).indicator (fun _ => k2 * 2) ω :=
      fun ω => pw_psiY X hXv (Bset p X U j) k1 k2 ω
    rw [integral_congr_ae (ae_of_all _ e),
      int_atoms P ((meas_Bset P hS p j).inter hA1) ((meas_Bset P hS p j).inter hA2) _
        (k1 * 1) (k2 * 2) (fun ω => rfl), m1, m2, hk1, hk2]
    ring
  have hcostX : ∫ ω, psiK X k1 k2 ω * (X ω / (n:ℝ)) ∂P = c * (π1 + π2) / n := by
    rw [integral_congr_ae (ae_of_all _ (fun ω => psiK_mul_div X hXv k1 k2 (n:ℝ) ω))]
    rw [int_atoms P hA1 hA2 _ (k1 * (1/(n:ℝ))) (k2 * (2/(n:ℝ))) (fun ω => rfl),
      hS.Xlaw1, hS.Xlaw2, hk1, hk2]
    ring
  refine ⟨Yal p X U, psiK X k1 k2, hdens, ⟨hmeasY, halloc⟩, fun j => ⟨?_, ?_⟩⟩
  · -- affordability
    rw [hcostY j, hcostX]
    have haff := (hi j).2.1
    have e2 : c * (π1 + π2) / (n:ℝ) = c * ((π1 + π2) / n) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left haff hc.le
  · -- optimality
    intro Z hZ hZle
    have hZi := choice_int P hXv hZ
    obtain ⟨hUZ, hbox⟩ := chord_bounds P hS.Xmeas hXv hS.Xlaw1 hS.Xlaw2 hZ
    have hcZ : ∫ ω, psiK X k1 k2 ω * Z ω ∂P
        = k1 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P
          + k2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P := by
      rw [integral_congr_ae (ae_of_all _ (fun ω => psiK_mul_Z X k1 k2 Z ω))]
      exact int_comb P hA1 hA2 hZi k1 k2
    rw [hcZ, hcostX] at hZle
    have key : c * (π1 * (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P)
        + π2 * (3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P))
        ≤ c * ((π1 + π2) / n) := by
      have e1 : c * (π1 * (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P)
          + π2 * (3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P))
          = k1 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P
            + k2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P := by
        rw [hk1, hk2]; ring
      have e2 : c * (π1 + π2) / (n:ℝ) = c * ((π1 + π2) / n) := by ring
      linarith
    have hq : π1 * (3/2 * ∫ ω, {ω | X ω = 1}.indicator Z ω ∂P)
        + π2 * (3/2 * ∫ ω, {ω | X ω = 2}.indicator Z ω ∂P) ≤ (π1 + π2) / n :=
      le_of_mul_le_mul_left key hc
    have hVq := (hi j).2.2 _ hbox hq
    have hUY : Ut P (Yal p X U j) = V (p j) := by
      have e1 : ∫ ω, Yal p X U j ω ^ 2 ∂P = 2/3 * (p j).1 + 4/3 * (p j).2 := by
        have m1 := mass_Bset P hS p hb 1 (pr_sum1 p hs1) j j.isLt
        have m2 := mass_Bset P hS p hb 2 (pr_sum2 p hs2) j j.isLt
        rw [pr_fin1, hS.Xlaw1] at m1
        rw [pr_fin2, hS.Xlaw2] at m2
        have := atom_gen P hS p j (fun y => y ^ 2) (by norm_num)
        show ∫ ω, ((Bset p X U j).indicator X ω) ^ 2 ∂P = _
        rw [this, m1, m2]
        ring
      have e2 : ∫ ω, (1/4 * Yal p X U j ω ^ 2 + 5/4 * Yal p X U j ω) ∂P
          = (p j).1 + 7/6 * (p j).2 := by
        have m1 := mass_Bset P hS p hb 1 (pr_sum1 p hs1) j j.isLt
        have m2 := mass_Bset P hS p hb 2 (pr_sum2 p hs2) j j.isLt
        rw [pr_fin1, hS.Xlaw1] at m1
        rw [pr_fin2, hS.Xlaw2] at m2
        have := atom_gen P hS p j (fun y => 1/4 * y ^ 2 + 5/4 * y) (by norm_num)
        show ∫ ω, (1/4 * ((Bset p X U j).indicator X ω) ^ 2 + 5/4 * (Bset p X U j).indicator X ω) ∂P = _
        rw [this, m1, m2]
        ring
      unfold Ut V
      rw [e1, e2]
    rw [hUY]
    exact hUZ.trans hVq

end Assemble

/-! ## Reduction lemma eqP:seek:R for this market -/

section Reduce

variable {Ω : Type*} [MeasurableSpace Ω]

/-- among the indices of `s` one can choose `m` with total at most the average share. -/
lemma cheap_subset (f : ℕ → ℝ) : ∀ (k : ℕ) (s : Finset ℕ), s.card = k → ∀ m ≤ k,
    ∃ S ⊆ s, S.card = m ∧ (k:ℝ) * ∑ j ∈ S, f j ≤ m * ∑ j ∈ s, f j := by
  intro k
  induction k with
  | zero =>
    intro s hs m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ k ih =>
    intro s hs m hm
    rcases Nat.lt_or_ge m (k+1) with hlt | hge
    · have hne : s.Nonempty := by rw [← Finset.card_pos, hs]; omega
      obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image s f hne
      have hcard : (s.erase a).card = k := by rw [Finset.card_erase_of_mem ha, hs]; rfl
      obtain ⟨S, hS, hSc, hSle⟩ := ih (s.erase a) hcard m (by omega)
      refine ⟨S, hS.trans (Finset.erase_subset a s), hSc, ?_⟩
      have hsum : ∑ j ∈ s, f j = f a + ∑ j ∈ s.erase a, f j := (Finset.add_sum_erase s f ha).symm
      have hSa : ∑ j ∈ S, f j ≤ S.card • f a :=
        Finset.sum_le_card_nsmul S f (f a) (fun j hj => hamax j (Finset.mem_of_mem_erase (hS hj)))
      rw [hSc, nsmul_eq_mul] at hSa
      rw [hsum]; push_cast
      nlinarith
    · have hm' : m = k+1 := by omega
      subst hm'
      exact ⟨s, subset_refl _, hs, le_refl _⟩

/-- cheap sets (part (a) of eqP:seek:R, discretised): on the atom `{X = x}` there is a set of
probability `(m/N)·P(X=x)` whose `ψ`-cost is at most `(m/N)` times the cost of the atom.
Built from `m` of the `N` bands `{j/N < U ≤ (j+1)/N}` (ER). -/
lemma cheap_set (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {ψ : Ω → ℝ} (hψi : Integrable ψ P) (hψ0 : ∀ᵐ ω ∂P, 0 ≤ ψ ω) (x : ℝ)
    (N m : ℕ) (hN : 1 ≤ N) (hm : m ≤ N) :
    ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ {ω | X ω = x} ∧
      P.real G = (m:ℝ) / N * P.real {ω | X ω = x} ∧
      ∫ ω in G, ψ ω ∂P ≤ (m:ℝ) / N * ∫ ω in {ω | X ω = x}, ψ ω ∂P := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  set a : ℕ → ℝ := fun _ => 1 / (N:ℝ) with ha_def
  have ha0 : ∀ j, 0 ≤ a j := fun j => by simp only [ha_def]; positivity
  have hsum : ∑ k ∈ range N, a k = 1 := by
    simp only [ha_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  set B : ℕ → Set Ω := fun j =>
    {ω | ∑ k ∈ range j, a k < U ω ∧ U ω ≤ ∑ k ∈ range (j+1), a k} ∩ {ω | X ω = x} with hB
  have hA : MeasurableSet {ω | X ω = x} := hS.Xmeas (measurableSet_singleton x)
  have hBm : ∀ j, MeasurableSet (B j) := fun j =>
    ((measurableSet_lt measurable_const hS.Umeas).inter
      (measurableSet_le hS.Umeas measurable_const)).inter hA
  have hBsub : ∀ j, B j ⊆ {ω | X ω = x} := fun j => Set.inter_subset_right
  have hBmass : ∀ j < N, P.real (B j) = 1 / (N:ℝ) * P.real {ω | X ω = x} := fun j hj =>
    mass_B P hS a N ha0 hsum x j hj
  have hdisj : Set.Pairwise (↑(range N) : Set ℕ) (Function.onFun Disjoint B) := by
    intro j hj j' hj' hne
    show Disjoint (B j) (B j')
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hjN : j < N := by simpa using hj
    have hj'N : j' < N := by simpa using hj'
    have h1' : ∑ k ∈ range j, a k < U ω ∧ U ω ≤ ∑ k ∈ range (j+1), a k := h1.1
    have h2' : ∑ k ∈ range j', a k < U ω ∧ U ω ≤ ∑ k ∈ range (j'+1), a k := h2.1
    have hlo : 0 ≤ ∑ k ∈ range j, a k := Finset.sum_nonneg (fun k _ => ha0 k)
    have hhi : ∑ k ∈ range (j+1), a k ≤ 1 := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun k _ _ => ha0 k)
    obtain ⟨i, _, hu⟩ := tile_unique a N hN ha0 hsum (U ω) (by linarith [h1'.1])
      (by linarith [h1'.2])
    exact hne ((hu j ⟨hjN, h1'.1, h1'.2⟩).trans (hu j' ⟨hj'N, h2'.1, h2'.2⟩).symm)
  have hIO : ∀ s, IntegrableOn ψ s P := fun s => hψi.integrableOn
  have htot : ∑ j ∈ range N, ∫ ω in B j, ψ ω ∂P ≤ ∫ ω in {ω | X ω = x}, ψ ω ∂P := by
    rw [← integral_biUnion_finset (range N) (fun j _ => hBm j) hdisj (fun j _ => hIO _)]
    apply setIntegral_mono_set (hIO _) (ae_restrict_of_ae hψ0)
    exact ae_of_all _ (fun ω hω => by
      simp only [Set.mem_iUnion] at hω
      obtain ⟨j, _, hj⟩ := hω
      exact hBsub j hj)
  obtain ⟨S, hSsub, hScard, hSle⟩ :=
    cheap_subset (fun j => ∫ ω in B j, ψ ω ∂P) N (range N) (Finset.card_range N) m hm
  have hdisjS : Set.Pairwise (↑S : Set ℕ) (Function.onFun Disjoint B) :=
    hdisj.mono (Finset.coe_subset.mpr hSsub)
  refine ⟨⋃ j ∈ S, B j, Finset.measurableSet_biUnion S (fun j _ => hBm j),
    Set.iUnion₂_subset (fun j _ => hBsub j), ?_, ?_⟩
  · rw [measureReal_biUnion_finset hdisjS (fun j _ => hBm j) (fun j _ => measure_ne_top P _)]
    rw [Finset.sum_congr rfl (fun j hj => hBmass j (Finset.mem_range.mp (hSsub hj))),
      Finset.sum_const, hScard, nsmul_eq_mul]
    ring
  · rw [integral_biUnion_finset S (fun j _ => hBm j) hdisjS (fun j _ => hIO _)]
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h2 := mul_le_mul_of_nonneg_left htot hm0
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    nlinarith

lemma two_ind (G1 G2 : Set Ω) (hd : ∀ ω, ω ∈ G1 → ω ∉ G2) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (ω : Ω) :
    f (G1.indicator (fun _ => (1:ℝ)) ω + G2.indicator (fun _ => (2:ℝ)) ω)
      = G1.indicator (fun _ => f 1) ω + G2.indicator (fun _ => f 2) ω := by
  by_cases h1 : ω ∈ G1
  · have h2 := hd ω h1
    simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
  · by_cases h2 : ω ∈ G2
    · simp [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, hf0]

lemma two_ind_psi (G1 G2 : Set Ω) (hd : ∀ ω, ω ∈ G1 → ω ∉ G2) (ψ : Ω → ℝ) (ω : Ω) :
    ψ ω * (G1.indicator (fun _ => (1:ℝ)) ω + G2.indicator (fun _ => (2:ℝ)) ω)
      = G1.indicator ψ ω + G2.indicator (fun ω => 2 * ψ ω) ω := by
  by_cases h1 : ω ∈ G1
  · have h2 := hd ω h1
    simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
  · by_cases h2 : ω ∈ G2
    · simp [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]; ring
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- Every affordable reduced bundle is reachable in the market up to `3/N`, hence (taking all
`N`) its value is at most the value `W` of the market optimum (eqP:seek:R (c), second half). -/
lemma reach (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {ψ : Ω → ℝ} (hψi : Integrable ψ P) (hψ0 : ∀ᵐ ω ∂P, 0 ≤ ψ ω) {b W : ℝ}
    (hW : ∀ Z : Ω → ℝ, Choice P X Z → ∫ ω, ψ ω * Z ω ∂P ≤ b → Ut P Z ≤ W)
    (q : ℝ × ℝ) (hq : InBox q)
    (hb : (∫ ω in {ω | X ω = 1}, ψ ω ∂P) * q.1
      + (2 * ∫ ω in {ω | X ω = 2}, ψ ω ∂P) * q.2 ≤ b) :
    V q ≤ W := by
  obtain ⟨hq1, hq1', hq2, hq2'⟩ := hq
  have hA1 : MeasurableSet {ω | X ω = 1} := hS.Xmeas (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hS.Xmeas (measurableSet_singleton 2)
  set I1 := ∫ ω in {ω | X ω = 1}, ψ ω ∂P with hI1
  set I2 := ∫ ω in {ω | X ω = 2}, ψ ω ∂P with hI2
  have hI1n : 0 ≤ I1 := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hI2n : 0 ≤ I2 := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  by_contra hcon
  push_neg at hcon
  set d := V q - W with hd
  have hdpos : 0 < d := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / d)
  have hNpos : (0:ℝ) < N := lt_trans (div_pos (by norm_num) hdpos) hN
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hNpos; simp at hNpos
    · exact h
  set e : ℝ := 1 / (N:ℝ) with he
  have he0 : 0 < e := by rw [he]; positivity
  have hNe : (N:ℝ) * e = 1 := by rw [he]; field_simp
  have h3 : 3 * e < d := by
    have : 3 < N * d := (div_lt_iff₀ hdpos).mp hN
    nlinarith
  set m1 := ⌊q.1 * N⌋₊ with hm1
  set m2 := ⌊q.2 * N⌋₊ with hm2
  have hf1 : (m1:ℝ) ≤ q.1 * N := Nat.floor_le (mul_nonneg hq1 hNpos.le)
  have hf2 : (m2:ℝ) ≤ q.2 * N := Nat.floor_le (mul_nonneg hq2 hNpos.le)
  have hg1 : q.1 * N < m1 + 1 := Nat.lt_floor_add_one _
  have hg2 : q.2 * N < m2 + 1 := Nat.lt_floor_add_one _
  have hm1N : m1 ≤ N := by
    have : (m1:ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hm2N : m2 ≤ N := by
    have : (m2:ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  set r1 : ℝ := (m1:ℝ) * e with hr1
  set r2 : ℝ := (m2:ℝ) * e with hr2
  have hr1d : (m1:ℝ) / N = r1 := by rw [hr1, he]; ring
  have hr2d : (m2:ℝ) / N = r2 := by rw [hr2, he]; ring
  have hq1r : q.1 * N * e = q.1 := by rw [mul_assoc, hNe, mul_one]
  have hq2r : q.2 * N * e = q.2 := by rw [mul_assoc, hNe, mul_one]
  have hr1le : r1 ≤ q.1 := by
    have := mul_le_mul_of_nonneg_right hf1 he0.le; rw [hq1r] at this; exact this
  have hr2le : r2 ≤ q.2 := by
    have := mul_le_mul_of_nonneg_right hf2 he0.le; rw [hq2r] at this; exact this
  have hr1lt : q.1 < r1 + e := by
    have := mul_lt_mul_of_pos_right hg1 he0; rw [hq1r] at this; linarith
  have hr2lt : q.2 < r2 + e := by
    have := mul_lt_mul_of_pos_right hg2 he0; rw [hq2r] at this; linarith
  obtain ⟨G1, hG1m, hG1s, hG1P, hG1c⟩ := cheap_set P hS hψi hψ0 1 N m1 hN1 hm1N
  obtain ⟨G2, hG2m, hG2s, hG2P, hG2c⟩ := cheap_set P hS hψi hψ0 2 N m2 hN1 hm2N
  rw [hr1d, hS.Xlaw1] at hG1P
  rw [hr2d, hS.Xlaw2] at hG2P
  rw [hr1d] at hG1c
  rw [hr2d] at hG2c
  have hdj : ∀ ω, ω ∈ G1 → ω ∉ G2 := by
    intro ω h1 h2
    have e1 : X ω = 1 := hG1s h1
    have e2 : X ω = 2 := hG2s h2
    rw [e1] at e2; norm_num at e2
  set Z : Ω → ℝ := fun ω => G1.indicator (fun _ => (1:ℝ)) ω + G2.indicator (fun _ => (2:ℝ)) ω
    with hZ
  have hZch : Choice P X Z := by
    refine ⟨(measurable_const.indicator hG1m).add (measurable_const.indicator hG2m),
      ae_of_all _ (fun ω => ?_)⟩
    simp only [hZ]
    by_cases h1 : ω ∈ G1
    · have h2 := hdj ω h1
      have e1 : X ω = 1 := hG1s h1
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, e1]
    · by_cases h2 : ω ∈ G2
      · have e2 : X ω = 2 := hG2s h2
        simp [Set.indicator_of_mem h2, Set.indicator_of_notMem h1, e2]
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        rcases hS.Xval ω with h | h <;> rw [h] <;> norm_num
  have hcost : ∫ ω, ψ ω * Z ω ∂P = ∫ ω in G1, ψ ω ∂P + 2 * ∫ ω in G2, ψ ω ∂P := by
    rw [integral_congr_ae (ae_of_all _ (fun ω => two_ind_psi G1 G2 hdj ψ ω)),
      integral_add (hψi.indicator hG1m) ((hψi.const_mul 2).indicator hG2m),
      integral_indicator hG1m, integral_indicator hG2m, integral_const_mul]
  have hc1n : 0 ≤ ∫ ω in G2, ψ ω ∂P := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hbudZ : ∫ ω, ψ ω * Z ω ∂P ≤ b := by
    rw [hcost]
    have k1 : r1 * I1 ≤ q.1 * I1 := mul_le_mul_of_nonneg_right hr1le hI1n
    have k2 : r2 * I2 ≤ q.2 * I2 := mul_le_mul_of_nonneg_right hr2le hI2n
    nlinarith
  have hUZ := hW Z hZch hbudZ
  have hint : ∀ f : ℝ → ℝ, f 0 = 0 → ∫ ω, f (Z ω) ∂P = f 1 * P.real G1 + f 2 * P.real G2 :=
    fun f hf0 => int_atoms P hG1m hG2m (fun ω => f (Z ω)) (f 1) (f 2)
      (fun ω => two_ind G1 G2 hdj f hf0 ω)
  have hZa : ∫ ω, Z ω ^ 2 ∂P = 2/3 * r1 + 4/3 * r2 := by
    rw [hint (fun y => y ^ 2) (by norm_num), hG1P, hG2P]; ring
  have hZb : ∫ ω, (1/4 * Z ω ^ 2 + 5/4 * Z ω) ∂P = r1 + 7/6 * r2 := by
    rw [hint (fun y => 1/4 * y ^ 2 + 5/4 * y) (by norm_num), hG1P, hG2P]; ring
  have hUt : Ut P Z = max (2/3 * r1 + 4/3 * r2) (r1 + 7/6 * r2) := by
    unfold Ut; rw [hZa, hZb]
  rw [hUt] at hUZ
  have ha := le_max_left (2/3 * r1 + 4/3 * r2) (r1 + 7/6 * r2)
  have hb' := le_max_right (2/3 * r1 + 4/3 * r2) (r1 + 7/6 * r2)
  have hVq : V q < W + d := by
    unfold V
    apply max_lt <;> linarith
  linarith

lemma max_lt_max2 {a b a' b' : ℝ} (h1 : a < a') (h2 : b < b') : max a b < max a' b' :=
  max_lt (lt_max_of_lt_left h1) (lt_max_of_lt_right h2)

/-- an optimal bundle with slack in the budget is the full bundle (V strictly increasing). -/
lemma full_of_slack {π1 π2 b : ℝ} (hπ1 : 0 ≤ π1) (hπ2 : 0 ≤ π2) {p : ℝ × ℝ} (hp : InBox p)
    (hs : π1 * p.1 + π2 * p.2 < b)
    (hopt : ∀ q, InBox q → π1 * q.1 + π2 * q.2 ≤ b → V q ≤ V p) : p.1 = 1 ∧ p.2 = 1 := by
  obtain ⟨h1, h1', h2, h2'⟩ := hp
  set s := b - (π1 * p.1 + π2 * p.2) with hsd
  have hs0 : 0 < s := by linarith
  constructor
  · by_contra hne
    have hlt : p.1 < 1 := lt_of_le_of_ne h1' hne
    set ε := min (1 - p.1) (s / (π1 + 1)) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (div_pos hs0 (by linarith))
    have hεa : ε ≤ 1 - p.1 := min_le_left _ _
    have hεb : (π1 + 1) * ε ≤ (π1 + 1) * (s / (π1 + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have hss : (π1 + 1) * (s / (π1 + 1)) = s := by field_simp
    have hq := hopt (p.1 + ε, p.2) ⟨by linarith, by linarith, h2, h2'⟩ (by
      simp only; nlinarith)
    have : V p < V (p.1 + ε, p.2) := by
      unfold V; simp only; apply max_lt_max2 <;> linarith
    linarith
  · by_contra hne
    have hlt : p.2 < 1 := lt_of_le_of_ne h2' hne
    set ε := min (1 - p.2) (s / (π2 + 1)) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (div_pos hs0 (by linarith))
    have hεa : ε ≤ 1 - p.2 := min_le_left _ _
    have hεb : (π2 + 1) * ε ≤ (π2 + 1) * (s / (π2 + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have hss : (π2 + 1) * (s / (π2 + 1)) = s := by field_simp
    have hq := hopt (p.1, p.2 + ε) ⟨h1, h1', by linarith, by linarith⟩ (by
      simp only; nlinarith)
    have : V p < V (p.1, p.2 + ε) := by
      unfold V; simp only; apply max_lt_max2 <;> linarith
    linarith

lemma sum_ind_eq {n : ℕ} (A : Set Ω) (Y : Fin n → Ω → ℝ) (X : Ω → ℝ) (ω : Ω)
    (h : ∑ i, Y i ω = X ω) : ∑ i, A.indicator (Y i) ω = A.indicator X ω := by
  by_cases hA : ω ∈ A
  · simp only [Set.indicator_of_mem hA]; exact h
  · simp [Set.indicator_of_notMem hA]

/-- **Reduction lemma** (eqP:seek:R) for the market of eq:seek:cex: every competitive equilibrium
of the market gives an equilibrium of the reduced economy, with prices
`π_k = x_k E[ψ 1{X=x_k}]` and bundles the profiles `p_i = p(Y_i)`. -/
theorem reduce (P : Measure Ω) [IsProbabilityMeasure P] {X U : Ω → ℝ} (hS : Setup P X U)
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℝ} {ψ : Ω → ℝ} (h : IsCompEq P X n Y ψ) :
    ∃ π1 π2 : ℝ, ∃ p : Fin n → ℝ × ℝ, IsEqE n π1 π2 p := by
  obtain ⟨⟨hψm, hψ0, hψ1⟩, ⟨hYm, hYae⟩, hopt⟩ := h
  have hψi : Integrable ψ P := Integrable.of_integral_ne_zero (by rw [hψ1]; norm_num)
  have hXv := hS.Xval
  have hA1 : MeasurableSet {ω | X ω = 1} := hS.Xmeas (measurableSet_singleton 1)
  have hA2 : MeasurableSet {ω | X ω = 2} := hS.Xmeas (measurableSet_singleton 2)
  set I1 := ∫ ω in {ω | X ω = 1}, ψ ω ∂P with hI1
  set I2 := ∫ ω in {ω | X ω = 2}, ψ ω ∂P with hI2
  have hI1n : 0 ≤ I1 := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hI2n : 0 ≤ I2 := integral_nonneg_of_ae (ae_restrict_of_ae hψ0)
  have hcompl : {ω | X ω = 1}ᶜ = {ω | X ω = 2} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rcases hXv ω with h | h <;> rw [h] <;> norm_num
  have hI12 : I1 + I2 = 1 := by
    have := integral_add_compl hA1 hψi
    rw [hcompl] at this
    rw [hI1, hI2, this, hψ1]
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  -- budget
  have hbud : ∫ ω, ψ ω * (X ω / (n:ℝ)) ∂P = (I1 + 2 * I2) / n := by
    have e : ∀ ω, ψ ω * (X ω / (n:ℝ))
        = 1 / (n:ℝ) * ({ω | X ω = 1}.indicator ψ ω
          + {ω | X ω = 2}.indicator (fun ω => 2 * ψ ω) ω) := by
      intro ω
      rcases hXv ω with hx | hx <;> simp [Set.indicator_apply, hx] <;> ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul,
      integral_add (hψi.indicator hA1) ((hψi.const_mul 2).indicator hA2),
      integral_indicator hA1, integral_indicator hA2, integral_const_mul]
    ring
  -- choices and profiles
  have hch : ∀ i, Choice P X (Y i) := by
    intro i
    refine ⟨hYm i, ?_⟩
    filter_upwards [hYae] with ω ⟨h0, hs⟩
    refine ⟨h0 i, ?_⟩
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  set p : Fin n → ℝ × ℝ := fun i =>
    (3/2 * ∫ ω, {ω | X ω = 1}.indicator (Y i) ω ∂P,
     3/2 * ∫ ω, {ω | X ω = 2}.indicator (Y i) ω ∂P) with hp
  have hcb : ∀ i, Ut P (Y i) ≤ V (p i) ∧ InBox (p i) := fun i =>
    chord_bounds P hS.Xmeas hXv hS.Xlaw1 hS.Xlaw2 (hch i)
  -- optimality in the reduced economy
  have hkey : ∀ i, ∀ q, InBox q → I1 * q.1 + (2 * I2) * q.2 ≤ (I1 + 2 * I2) / n →
      V q ≤ V (p i) := by
    intro i q hq hqb
    have hW : ∀ Z : Ω → ℝ, Choice P X Z →
        ∫ ω, ψ ω * Z ω ∂P ≤ (I1 + 2 * I2) / n → Ut P Z ≤ Ut P (Y i) := by
      intro Z hZ hZb
      rw [← hbud] at hZb
      exact (hopt i).2 Z hZ hZb
    exact (reach P hS hψi hψ0 hW q hq hqb).trans (hcb i).1
  -- clearing
  have hYi : ∀ i, Integrable (Y i) P := fun i => choice_int P hXv (hch i)
  have hclear : ∀ (A : Set Ω), MeasurableSet A →
      ∑ i, ∫ ω, A.indicator (Y i) ω ∂P = ∫ ω, A.indicator X ω ∂P := by
    intro A hA
    rw [← integral_finsetSum _ (fun i _ => (hYi i).indicator hA)]
    apply integral_congr_ae
    filter_upwards [hYae] with ω ⟨_, hs⟩
    exact sum_ind_eq A Y X ω hs
  have hXA1 : ∫ ω, {ω | X ω = 1}.indicator X ω ∂P = 2/3 := by
    have : ∀ ω, {ω | X ω = 1}.indicator X ω = {ω | X ω = 1}.indicator (fun _ => (1:ℝ)) ω := by
      intro ω; by_cases hω : ω ∈ {ω | X ω = 1}
      · simp only [Set.indicator_of_mem hω]; exact hω
      · simp only [Set.indicator_of_notMem hω]
    rw [integral_congr_ae (ae_of_all _ this), integral_indicator_const _ hA1, hS.Xlaw1]
    simp
  have hXA2 : ∫ ω, {ω | X ω = 2}.indicator X ω ∂P = 2/3 := by
    have : ∀ ω, {ω | X ω = 2}.indicator X ω = {ω | X ω = 2}.indicator (fun _ => (2:ℝ)) ω := by
      intro ω; by_cases hω : ω ∈ {ω | X ω = 2}
      · simp only [Set.indicator_of_mem hω]; exact hω
      · simp only [Set.indicator_of_notMem hω]
    rw [integral_congr_ae (ae_of_all _ this), integral_indicator_const _ hA2, hS.Xlaw2]
    norm_num
  have hs1 : ∑ i, (p i).1 = 1 := by
    simp only [hp]
    rw [← Finset.mul_sum, hclear _ hA1, hXA1]; norm_num
  have hs2 : ∑ i, (p i).2 = 1 := by
    simp only [hp]
    rw [← Finset.mul_sum, hclear _ hA2, hXA2]; norm_num
  clear_value p
  -- budgets bind
  have hlow : ∀ i, (I1 + 2 * I2) / n ≤ I1 * (p i).1 + (2 * I2) * (p i).2 := by
    intro i
    by_contra hlt
    push_neg at hlt
    obtain ⟨e1, e2⟩ := full_of_slack hI1n (by linarith) (hcb i).2 hlt (hkey i)
    rw [e1, e2] at hlt
    have : (I1 + 2 * I2) / n ≤ I1 + 2 * I2 := div_le_self (by linarith) (by exact_mod_cast hn)
    linarith
  have hsumcost : ∑ i, (I1 * (p i).1 + (2 * I2) * (p i).2) = I1 + 2 * I2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2]; ring
  have haff : ∀ i, I1 * (p i).1 + (2 * I2) * (p i).2 ≤ (I1 + 2 * I2) / n := by
    intro i
    by_contra hgt
    push_neg at hgt
    have hlt : ∑ j, (I1 + 2 * I2) / (n:ℝ) < ∑ j, (I1 * (p j).1 + (2 * I2) * (p j).2) :=
      Finset.sum_lt_sum (fun j _ => hlow j) ⟨i, Finset.mem_univ i, hgt⟩
    rw [hsumcost, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have : (n:ℝ) * ((I1 + 2 * I2) / n) = I1 + 2 * I2 := by field_simp
    linarith
  refine ⟨I1, 2 * I2, p, hI1n, by linarith, by linarith, fun i => ⟨(hcb i).2, ?_, ?_⟩, hs1, hs2⟩
  · have := haff i
    have e : I1 + 2 * I2 = I1 + 2 * I2 := rfl
    exact this
  · exact hkey i

end Reduce

end EqSeekMkt

#print axioms EqSeekMkt.reduce
