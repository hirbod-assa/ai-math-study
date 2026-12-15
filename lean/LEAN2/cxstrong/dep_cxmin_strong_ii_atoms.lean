/-
dep:cxmin:strong, part (ii), for EVERY law F (atoms allowed), on every atomless space
(cxstrong, 11 Dec 2026).

(a) Label dep:cxmin:strong (APPROACH/claims/dep.tex; proof depP:cxmin in APPROACH/proofs/dep.tex).
Statement in words: "Let D be uniform on {0,4,9,12,14,18}. (ii) Every law F with finite mean and
W_1(F,D) < 1/48 has no cx-minimum in S_3(F,F,F)", where S_3(F,F,F) is the set of sums X_1+X_2+X_3
with X_i ~ F on an atomless probability space and W_1(F,G) = ∫ |F(x) - G(x)| dx.

(b) Lean definitions against the document (all from wave5/B, imported unchanged):
* `DepStrongAtomless.D` = (1/6) Σ Dirac(A i), A = (0,4,9,12,14,18): the law D.
* `Fm : Measure ℝ` with `IsProbabilityMeasure Fm`: the law F; finite mean = `Integrable id Fm`.
* `DepStrongII.W1 Fm = ∫⁻ x, ofReal |cdf Fm x - cdf D x|`: W_1(F,D) in the document's
  distribution-function form (a lintegral, so `W1 Fm < 1/48` includes finiteness).
* `DepStrongII.CouplingF P Fm Y`: Y : Fin 3 → Ω → ℝ, each Y c measurable with law Fm; the sums
  Y 0 + Y 1 + Y 2 are the elements of S_3(F,F,F).
* atomless space: `EqAtomless.Atomless P` (every positive set has a subset of strictly smaller
  positive mass).
* cx-minimum: S* = Σ Y* with ∫ φ(S*) ≤ ∫ φ(S) for every convex φ : ℝ → ℝ and every S in S_3.
Main theorem `DepStrongIIAtoms.no_cx_minimum` : for every atomless probability space and every
probability law Fm on ℝ with finite mean and W1 Fm < 1/48, S_3(Fm,Fm,Fm) has no cx-minimum.
`DepStrongIIAtoms.no_stoploss_minimum` is the stronger form actually proved: no element of
S_3(Fm,Fm,Fm) minimises E(S-t)_+ at every t (stated with `DepStrongAtomless.stopLoss`, a Bochner
integral of an integrable function, so it does not depend on how non-integrable φ(S) are treated in
the cx-order).

What changed against wave5/B (`DepStrongII.no_cx_minimum_F`): the hypothesis that cdf Fm is
continuous is REMOVED. It was used only in the backward cost transfer (from an F-coupling Y to a
D-coupling X with E|X_c - Y_c| = W1), through the probability integral transform F(Y). Here the
backward step `backward_atoms` needs no PIT: with a uniform W on the space as tie-breaker inside atoms
of Y, the five sets L_k = {Y < y_k} ∪ {Y = y_k, W <= t_k}, y_k = Q_F(k/6), with t_k chosen by the
intermediate value theorem so that P(L_k) = k/6, are nested; X = A_{K} with K = first k with ω ∈ L_{k+1}
has law D and never crosses Y, so E|X - Y| = ∫|F_X - F_Y| = W1 (CxNested.W1_of_nested). Only the five
levels k/6 matter, so no randomisation over all (countably many) atoms is needed.

(c) Difference from the document: none for part (ii) in its general form. The explicit example is
instantiated in dep_cxmin_strong_example.lean. Part (i) is FULL in wave5/B
(DepStrongAtomless.no_cx_minimum, exact_gap_atomless).
-/
import dep_cxmin_strong_ii
import CxNested

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section
namespace DepStrongIIAtoms
open DepStrong DepStrongAtomless DepStrongII

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### lexicographic lower sets {(Y,W) ≤ (y,t)} -/

/-- `{Y < y} ∪ {Y = y, W ≤ t}` -/
def Lex (Y W : Ω → ℝ) (y t : ℝ) : Set Ω := {ω | Y ω < y ∨ (Y ω = y ∧ W ω ≤ t)}

theorem Lex_meas {Y W : Ω → ℝ} (hY : Measurable Y) (hW : Measurable W) (y t : ℝ) :
    MeasurableSet (Lex Y W y t) :=
  (measurableSet_lt hY measurable_const).union
    ((measurableSet_eq_fun hY measurable_const).inter (measurableSet_le hW measurable_const))

theorem Lex_mono (Y W : Ω → ℝ) (y : ℝ) {s t : ℝ} (h : s ≤ t) : Lex Y W y s ⊆ Lex Y W y t := by
  rintro ω (h1 | ⟨h1, h2⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2.trans h⟩

theorem W_Ioc {W : Ω → ℝ} (hW : Measurable W) (hmap : P.map W = volume.restrict (Ioo 0 1))
    {s t : ℝ} (hst : s ≤ t) : P.real {ω | s < W ω ∧ W ω ≤ t} ≤ t - s := by
  have e : {ω | s < W ω ∧ W ω ≤ t} = W ⁻¹' Ioc s t := rfl
  rw [e, measureReal_def, ← Measure.map_apply hW measurableSet_Ioc, hmap]
  have h1 : (volume.restrict (Ioo (0:ℝ) 1)) (Ioc s t) ≤ volume (Ioc s t) :=
    Measure.restrict_apply_le _ _
  rw [Real.volume_Ioc] at h1
  calc _ ≤ (ENNReal.ofReal (t - s)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = t - s := ENNReal.toReal_ofReal (by linarith)

theorem Lex_lip {Y W : Ω → ℝ} (hY : Measurable Y) (hW : Measurable W)
    (hmap : P.map W = volume.restrict (Ioo 0 1)) (y : ℝ) {s t : ℝ} (hst : s ≤ t) :
    P.real (Lex Y W y s) ≤ P.real (Lex Y W y t) ∧
      P.real (Lex Y W y t) - P.real (Lex Y W y s) ≤ t - s := by
  refine ⟨measureReal_mono (Lex_mono Y W y hst), ?_⟩
  rw [← measureReal_sdiff (Lex_mono Y W y hst) (Lex_meas hY hW y s)]
  refine (measureReal_mono ?_).trans (W_Ioc hW hmap hst)
  rintro ω ⟨h1 | ⟨h1, h2⟩, hn⟩
  · exact absurd (Or.inl h1) hn
  · exact ⟨lt_of_not_ge fun h3 => hn (Or.inr ⟨h1, h3⟩), h2⟩

/-- intermediate value: every level between P(Y < y) and P(Y ≤ y) is the mass of some `Lex` set -/
theorem exists_level {Y W : Ω → ℝ} (hY : Measurable Y) (hW : Measurable W)
    (hW01 : ∀ ω, W ω ∈ Ioo (0:ℝ) 1) (hmap : P.map W = volume.restrict (Ioo 0 1)) (y u : ℝ)
    (h0 : P.real {ω | Y ω < y} ≤ u) (h1 : u ≤ P.real {ω | Y ω ≤ y}) :
    ∃ t, P.real (Lex Y W y t) = u := by
  set m : ℝ → ℝ := fun t => P.real (Lex Y W y t)
  have hlip : LipschitzWith 1 m := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, m]
    rcases le_total a b with h | h
    · obtain ⟨l1, l2⟩ := Lex_lip (P := P) hY hW hmap y h
      rw [abs_le]; constructor <;> cases abs_le.mp (le_refl |a - b|) <;>
        linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    · obtain ⟨l1, l2⟩ := Lex_lip (P := P) hY hW hmap y h
      rw [abs_le]; constructor <;> cases abs_le.mp (le_refl |a - b|) <;>
        linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  have m0 : m 0 = P.real {ω | Y ω < y} := by
    simp only [m]; congr 1; ext ω
    simp only [Lex, mem_setOf_eq]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact absurd h (not_le.2 (hW01 ω).1)
    · exact Or.inl
  have m1 : m 1 = P.real {ω | Y ω ≤ y} := by
    simp only [m]; congr 1; ext ω
    simp only [Lex, mem_setOf_eq]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact h.le
      · exact h.le
    · intro h
      rcases lt_or_eq_of_le h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', (hW01 ω).2.le⟩
  have := intermediate_value_Icc (zero_le_one' ℝ) hlip.continuous.continuousOn
    (show u ∈ Icc (m 0) (m 1) by rw [m0, m1]; exact ⟨h0, h1⟩)
  obtain ⟨t, _, ht⟩ := this
  exact ⟨t, ht⟩

/-! ### quantile levels -/

theorem lt_quantile_le {Fm : Measure ℝ} [IsProbabilityMeasure Fm] {Y : Ω → ℝ} (hY : Measurable Y)
    (hmap : P.map Y = Fm) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    P.real {ω | Y ω < EqUniformLaw.quantile Fm u} ≤ u := by
  set y := EqUniformLaw.quantile Fm u
  have hlt : ∀ x, x < y → cdf Fm x < u := fun x hx =>
    lt_of_not_ge fun h => absurd ((EqUniformLaw.quantile_le Fm hu).2 h) (not_le.2 hx)
  let s : ℕ → Set Ω := fun n => {ω | Y ω ≤ y - 1/((n:ℝ)+1)}
  have hs : Monotone s := by
    intro m n hmn ω hω
    simp only [s, mem_setOf_eq] at hω ⊢
    have : 1/((n:ℝ)+1) ≤ 1/((m:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (m:ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    linarith
  have hU : {ω | Y ω < y} = ⋃ n, s n := by
    ext ω; simp only [mem_setOf_eq, mem_iUnion, s]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : 0 < 1/((n:ℝ)+1) := by positivity
      linarith
  have hb : ∀ n, P (s n) ≤ ENNReal.ofReal u := by
    intro n
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have h1 := real_le_eq_cdf (P := P) hY (y - 1/((n:ℝ)+1))
    rw [hmap] at h1
    change P.real {ω | Y ω ≤ _} ≤ u
    rw [h1]
    have : 0 < 1/((n:ℝ)+1) := by positivity
    exact (hlt _ (by linarith)).le
  have hP : P {ω | Y ω < y} ≤ ENNReal.ofReal u := by
    rw [hU, hs.measure_iUnion]
    exact iSup_le hb
  rw [measureReal_def]
  calc _ ≤ (ENNReal.ofReal u).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    _ = u := ENNReal.toReal_ofReal hu.1.le

theorem le_quantile_ge {Fm : Measure ℝ} [IsProbabilityMeasure Fm] {Y : Ω → ℝ} (hY : Measurable Y)
    (hmap : P.map Y = Fm) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    u ≤ P.real {ω | Y ω ≤ EqUniformLaw.quantile Fm u} := by
  have h1 := real_le_eq_cdf (P := P) hY (EqUniformLaw.quantile Fm u)
  rw [hmap] at h1
  rw [h1]
  exact (EqUniformLaw.quantile_le Fm hu).1 le_rfl

/-! ### the five nested sets and the D-valued coupling -/

/-- L 0 = ∅, L k = Lex (y k) (t k) for 1 ≤ k ≤ 5, L k = univ for k ≥ 6 -/
def LL (Y W : Ω → ℝ) (y t : ℕ → ℝ) (k : ℕ) : Set Ω :=
  if k = 0 then ∅ else if 6 ≤ k then univ else Lex Y W (y k) (t k)

theorem LL_of {Y W : Ω → ℝ} {y t : ℕ → ℝ} {k : ℕ} (h1 : 1 ≤ k) (h5 : k ≤ 5) :
    LL Y W y t k = Lex Y W (y k) (t k) := by
  unfold LL; rw [if_neg (by omega), if_neg (by omega)]

theorem LL_six {Y W : Ω → ℝ} {y t : ℕ → ℝ} : LL Y W y t 6 = univ := by
  unfold LL; simp

theorem LL_zero {Y W : Ω → ℝ} {y t : ℕ → ℝ} : LL Y W y t 0 = ∅ := by
  unfold LL; simp

theorem LL_meas {Y W : Ω → ℝ} (hY : Measurable Y) (hW : Measurable W) (y t : ℕ → ℝ) (k : ℕ) :
    MeasurableSet (LL Y W y t k) := by
  unfold LL; split_ifs
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ
  · exact Lex_meas hY hW _ _

section
variable {Y W : Ω → ℝ} {y t : ℕ → ℝ}
  (hY : Measurable Y) (hW : Measurable W)
  (Hy : ∀ j k, 1 ≤ j → j ≤ k → k ≤ 5 → y j ≤ y k)
  (Hm : ∀ k, 1 ≤ k → k ≤ 5 → P.real (Lex Y W (y k) (t k)) = k / 6)
include hY hW Hy Hm

theorem LL_real (k : ℕ) (hk : k ≤ 6) : P.real (LL Y W y t k) = k / 6 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [LL_zero]; simp
  rcases eq_or_lt_of_le hk with h6 | h6
  · subst h6; rw [LL_six]; simp
  rw [LL_of h (by omega)]; exact Hm k h (by omega)

theorem Lex_sub {y1 y2 t1 t2 : ℝ} (hy : y1 ≤ y2)
    (hP : P.real (Lex Y W y1 t1) < P.real (Lex Y W y2 t2)) : Lex Y W y1 t1 ⊆ Lex Y W y2 t2 := by
  rcases lt_or_eq_of_le hy with hlt | heq
  · intro ω hω
    left
    rcases hω with h | ⟨h, _⟩
    · linarith
    · rw [h]; exact hlt
  · subst heq
    rcases le_total t1 t2 with h | h
    · exact Lex_mono Y W y1 h
    · exfalso
      have := measureReal_mono (μ := P) (Lex_mono Y W y1 h)
      linarith

theorem LL_succ (k : ℕ) : LL Y W y t k ⊆ LL Y W y t (k+1) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [LL_zero]; exact empty_subset _
  by_cases h5 : 5 ≤ k
  · have : LL Y W y t (k+1) = univ := by
      unfold LL; rw [if_neg (show k + 1 ≠ 0 by omega), if_pos (show 6 ≤ k + 1 by omega)]
    rw [this]; exact subset_univ _
  rw [LL_of h (by omega), LL_of (by omega) (by omega)]
  apply Lex_sub hY hW Hy Hm (Hy k (k+1) h (by omega) (by omega))
  rw [Hm k h (by omega), Hm (k+1) (by omega) (by omega)]
  push_cast; linarith

theorem LL_mono : Monotone (LL Y W y t) := monotone_nat_of_le_succ (LL_succ hY hW Hy Hm)

end

theorem LL_exists (Y W : Ω → ℝ) (y t : ℕ → ℝ) (ω : Ω) : ∃ k, ω ∈ LL Y W y t (k+1) :=
  ⟨5, by rw [LL_six]; exact mem_univ _⟩

open Classical in
/-- K ω = the first k with ω ∈ L (k+1) -/
def K (Y W : Ω → ℝ) (y t : ℕ → ℝ) (ω : Ω) : ℕ := Nat.find (LL_exists Y W y t ω)

theorem K_le (Y W : Ω → ℝ) (y t : ℕ → ℝ) (ω : Ω) : K Y W y t ω ≤ 5 := by
  classical
  unfold K
  exact Nat.find_min' _ (by rw [LL_six]; exact mem_univ _)

theorem K_eq_iff {Y W : Ω → ℝ} {y t : ℕ → ℝ} (hmono : Monotone (LL Y W y t)) (ω : Ω) (i : ℕ) :
    K Y W y t ω = i ↔ ω ∈ LL Y W y t (i+1) ∧ ω ∉ LL Y W y t i := by
  classical
  unfold K
  rw [Nat.find_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; rw [LL_zero] at hi; exact hi
    · exact h2 (i - 1) (by omega) (by rw [show i - 1 + 1 = i by omega]; exact hi)
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun n hn hmem => h2 (hmono (show n + 1 ≤ i by omega) hmem)⟩

/-- the six atoms indexed by ℕ (clamped) -/
def aD (k : ℕ) : ℝ := A ⟨min k 5, by omega⟩

theorem aD_mono : Monotone aD := by
  intro a b h
  apply A_mono
  show min a 5 ≤ min b 5
  omega

theorem aD_bound (k : ℕ) : |aD k| ≤ 18 := by
  unfold aD
  generalize (⟨min k 5, by omega⟩ : Fin 6) = i
  fin_cases i <;> norm_num [A, abs_of_nonneg]

/-- **backward step without continuity**: from any F-distributed Y, a D-distributed X with
E|X - Y| = W1(F,D) (lintegral form). -/
theorem backward_atoms (ha : EqAtomless.Atomless P) {Fm : Measure ℝ} [IsProbabilityMeasure Fm]
    {Y : Ω → ℝ} (hY : Measurable Y) (hmap : P.map Y = Fm) :
    ∃ X : Ω → ℝ, Measurable X ∧ P.map X = D ∧ Integrable X P ∧
      ∫⁻ ω, ENNReal.ofReal |X ω - Y ω| ∂P = W1 Fm := by
  obtain ⟨W, hW, hW01, hWmap⟩ := CdfTransform.exists_uniform_everywhere ha
  set y : ℕ → ℝ := fun k => EqUniformLaw.quantile Fm ((k:ℝ) / 6)
  have hu : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → (k:ℝ) / 6 ∈ Ioo (0:ℝ) 1 := by
    intro k h1 h5
    have a1 : (1:ℝ) ≤ k := by exact_mod_cast h1
    have a5 : (k:ℝ) ≤ 5 := by exact_mod_cast h5
    constructor <;> linarith
  have Hy : ∀ j k, 1 ≤ j → j ≤ k → k ≤ 5 → y j ≤ y k := by
    intro j k h1 hjk h5
    apply CdfTransform.quantile_monotoneOn Fm (hu j h1 (by omega)) (hu k (by omega) h5)
    have : (j:ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  have hex : ∀ k : ℕ, ∃ s : ℝ, 1 ≤ k → k ≤ 5 → P.real (Lex Y W (y k) s) = k / 6 := by
    intro k
    by_cases hk : 1 ≤ k ∧ k ≤ 5
    · obtain ⟨s, hs⟩ := exists_level hY hW hW01 hWmap (y k) ((k:ℝ)/6)
        (lt_quantile_le hY hmap (hu k hk.1 hk.2)) (le_quantile_ge hY hmap (hu k hk.1 hk.2))
      exact ⟨s, fun _ _ => hs⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose t Hm using hex
  have hmono := LL_mono hY hW Hy Hm
  have hpre : ∀ i : ℕ, K Y W y t ⁻¹' {i} = LL Y W y t (i+1) \ LL Y W y t i := by
    intro i; ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_diff]
    exact K_eq_iff hmono ω i
  have hK : Measurable (K Y W y t) := measurable_to_countable' fun i => by
    rw [hpre i]; exact (LL_meas hY hW y t _).diff (LL_meas hY hW y t _)
  set X : Ω → ℝ := fun ω => aD (K Y W y t ω)
  have hX : Measurable X := (measurable_from_nat (f := aD)).comp hK
  have hlaw : P.map X = D := by
    apply law_of_masses hX
    intro i
    have e : X ⁻¹' {A i} = K Y W y t ⁻¹' {i.val} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, X, aD]
      rw [A_inj.eq_iff, Fin.ext_iff]
      have := K_le Y W y t ω
      simp only
      omega
    rw [e, hpre, measureReal_sdiff (LL_succ hY hW Hy Hm _) (LL_meas hY hW y t _),
      LL_real hY hW Hy Hm _ (by omega), LL_real hY hW Hy Hm _ (by omega)]
    push_cast; ring
  have hXi : Integrable X P :=
    Integrable.of_bound hX.aestronglyMeasurable 18
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact aD_bound _)
  refine ⟨X, hX, hlaw, hXi, ?_⟩
  -- no crossing
  have nocross : ∀ x ω1 ω2, X ω1 ≤ x → x < Y ω1 → Y ω2 ≤ x → x < X ω2 → False := by
    intro x ω1 ω2 h1 h2 h3 h4
    set i := K Y W y t ω1 with hi
    set j := K Y W y t ω2 with hj
    have hij : i < j := by
      by_contra hc
      push_neg at hc
      have := aD_mono hc
      simp only [X] at h1 h4
      linarith
    have hj5 : j ≤ 5 := K_le Y W y t ω2
    have m1 := ((K_eq_iff hmono ω1 i).1 hi.symm).1
    have m2 := ((K_eq_iff hmono ω2 j).1 hj.symm).2
    rw [LL_of (by omega) (by omega)] at m1
    rw [LL_of (by omega) hj5] at m2
    have b1 : Y ω1 ≤ y (i+1) := by
      rcases m1 with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have b2 : y j ≤ Y ω2 := by
      by_contra hc
      exact m2 (Or.inl (lt_of_not_ge hc))
    have b3 := Hy (i+1) j (by omega) (by omega) hj5
    linarith
  rw [CxNested.W1_of_nested hX hY (CxNested.nested_of_no_cross nocross), W1]
  congr 1; funext x
  have e1 : P.real {ω | X ω ≤ x} = cdf D x := by
    rw [← hlaw]; exact real_le_eq_cdf hX x
  have e2 : P.real {ω | Y ω ≤ x} = cdf Fm x := by
    rw [← hmap]; exact real_le_eq_cdf hY x
  rw [e1, e2, abs_sub_comm]

/-- backward step for a coupling -/
theorem backward' (ha : EqAtomless.Atomless P) {Fm : Measure ℝ} [IsProbabilityMeasure Fm]
    {Y : Fin 3 → Ω → ℝ} (hY : CouplingF P Fm Y) :
    ∃ X, Coupling P X ∧ (∀ c, Integrable (X c) P) ∧
      ∀ c, ∫⁻ ω, ENNReal.ofReal |X c ω - Y c ω| ∂P = W1 Fm := by
  choose X hXm hXl hXi hXd using fun c => backward_atoms ha (hY c).1 (hY c).2
  exact ⟨X, fun c => ⟨hXm c, hXl c⟩, hXi, hXd⟩

/-- **Part (ii), general F (atoms allowed), stop-loss form**: on every atomless probability space,
if F has finite mean and W1(F,D) < 1/48, no element of S_3(F,F,F) has simultaneously the smallest
stop-loss E(S-t)_+ at every level t (already at t = 28 and t = 30 together). This is stronger than
"no cx-minimum" under any convention for non-integrable φ(S), since each (s-t)_+ is convex and
E(S-t)_+ is finite here. -/
theorem no_stoploss_minimum (ha : EqAtomless.Atomless P) {Fm : Measure ℝ} [IsProbabilityMeasure Fm]
    (hmean : Integrable id Fm) (hW : W1 Fm < ENNReal.ofReal (1/48)) :
    ¬ ∃ Y, CouplingF P Fm Y ∧ ∀ Y', CouplingF P Fm Y' → ∀ t : ℝ,
      stopLoss P Y t ≤ stopLoss P Y' t := by
  rintro ⟨Y, hY, hmin⟩
  have hfin : W1 Fm ≠ ⊤ := ne_top_of_lt hW
  set w := (W1 Fm).toReal
  have hw : w < 1/48 := by
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 hW
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hYi : ∀ c, Integrable (Y c) P := fun c => integrable_of_law hmean (hY c).1 (hY c).2
  -- backward (no continuity needed)
  obtain ⟨X, hX, hXi, hXd⟩ := backward' ha hY
  have tb : ∀ t, |stopLoss P X t - stopLoss P Y t| ≤ 3 * w := by
    intro t
    have := transfer hXi hYi t
    simp only [hXd, Fin.sum_univ_three] at this
    linarith
  have low := (coupling_lower hX).1
  -- forward, two witnesses (wave5/B, unchanged)
  have hb28 : ∀ c (f : Fin 6 → ℝ), (∑ m, f (trip28 m c)) / ((11:ℕ) + 1 : ℝ) = (∑ i, f i) / 6 := by
    intro c f; fin_cases c <;> simp [Fin.sum_univ_succ, trip28] <;> ring
  have hb30 : ∀ c (f : Fin 6 → ℝ), (∑ m, f (trip30 m c)) / ((5:ℕ) + 1 : ℝ) = (∑ i, f i) / 6 := by
    intro c f; fin_cases c <;> simp [Fin.sum_univ_succ, trip30] <;> ring
  obtain ⟨X28, Y28, s28, hY28, hX28i, hY28i, d28⟩ := forward ha hmean trip28 hb28
  obtain ⟨X30, Y30, s30, hY30, hX30i, hY30i, d30⟩ := forward ha hmean trip30 hb30
  have v28 : stopLoss P X28 28 = 3/4 := by
    rw [s28]; simp [Fin.sum_univ_succ, trip28, cost, A, stop]; norm_num
  have v30 : stopLoss P X30 30 = 0 := by
    rw [s30]; simp [Fin.sum_univ_succ, trip30, cost, A, stop]; norm_num
  have t28 : |stopLoss P X28 28 - stopLoss P Y28 28| ≤ 3 * w := by
    have := transfer hX28i hY28i 28
    simp only [d28, Fin.sum_univ_three] at this; linarith
  have t30 : |stopLoss P X30 30 - stopLoss P Y30 30| ≤ 3 * w := by
    have := transfer hX30i hY30i 30
    simp only [d30, Fin.sum_univ_three] at this; linarith
  have m28 : stopLoss P Y 28 ≤ stopLoss P Y28 28 := hmin Y28 hY28 28
  have m30 : stopLoss P Y 30 ≤ stopLoss P Y30 30 := hmin Y30 hY30 30
  have a1 := abs_le.mp (tb 28)
  have a2 := abs_le.mp (tb 30)
  have a3 := abs_le.mp t28
  have a4 := abs_le.mp t30
  linarith

/-- **Part (ii), general F (atoms allowed)**: on every atomless probability space, if F has finite
mean and W1(F,D) < 1/48 then S_3(F,F,F) has no cx-minimum. -/
theorem no_cx_minimum (ha : EqAtomless.Atomless P) {Fm : Measure ℝ} [IsProbabilityMeasure Fm]
    (hmean : Integrable id Fm) (hW : W1 Fm < ENNReal.ofReal (1/48)) :
    ¬ ∃ Y, CouplingF P Fm Y ∧ ∀ Y', CouplingF P Fm Y' → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
      ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂P ≤ ∫ ω, φ (Y' 0 ω + Y' 1 ω + Y' 2 ω) ∂P := by
  rintro ⟨Y, hY, hmin⟩
  have hconv : ∀ t : ℝ, ConvexOn ℝ univ (fun s => stop t s) := by
    intro t; unfold stop
    exact ((convexOn_id convex_univ).sub (concaveOn_const _ convex_univ)).sup
      (convexOn_const 0 convex_univ)
  exact no_stoploss_minimum ha hmean hW ⟨Y, hY, fun Y' hY' t => hmin Y' hY' _ (hconv t)⟩

end DepStrongIIAtoms

#print axioms DepStrongIIAtoms.exists_level
#print axioms DepStrongIIAtoms.lt_quantile_le
#print axioms DepStrongIIAtoms.backward_atoms
#print axioms DepStrongIIAtoms.backward'
#print axioms DepStrongIIAtoms.no_stoploss_minimum
#print axioms DepStrongIIAtoms.no_cx_minimum
