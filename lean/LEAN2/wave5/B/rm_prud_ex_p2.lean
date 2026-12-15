/-
rm:prud:ex, parts (i) for p = 2 and (iii), on a general (for (iii): atomless) probability space
(wave 5, group B, 11 Dec 2026).

Claim (rm.tex, current text): "(i) If p >= 2 and 0 <= c <= 1, rho_{p,c} satisfies (S) and is <=_3-consistent;
if 1 <= p < 2 and c > 0, it is not <=_3-consistent. (ii) ... (iii) min{(E + ess sup)/2, rho_{2,1}} is
law-invariant, monotone, cash-additive and <=_3-consistent but has an empty subdifferential at some simple X."
rho_{p,c}(X) = E X + c ||(X - E X)_+||_p; (S) = law-invariant, convex, monotone, cash-additive on L^infty of an
atomless space; the subdifferential is {Z in L^1 : rho(Y) >= rho(X) + E[Z(Y-X)] for all Y in L^infty}.

Lean definitions against the document:
* L^infty: `Bdd P X` = X measurable and |X| <= K everywhere for some K (an everywhere bounded representative;
  every functional here is unchanged under a.e. modification, so this is no restriction).
* `rho2 P c X = ∫X + c * sqrt(∫ ((X - ∫X)_+)^2)` = rho_{2,c}. `rho1 P X = (∫X + essSup X P)/2`.
  `rhoMin P X = min (rho1 P X) (rho2 P 1 X)`.
* <=_3: `Le3 P X Y` = E X <= E Y and E(X-t)_+^2 <= E(Y-t)_+^2 for every t. This is the stop-loss form that the
  document states as equivalent, for bounded variables, to its utility definition (u''' etc. >= 0); the
  document notes the second part already implies the first. Difference: the utility definition itself and
  this equivalence are not formalised (the same convention as rm_prud_ex.lean).
Results:
* `rho2_S_consistent` (any probability space, 0 <= c <= 1): rho_{2,c} is law-invariant (equal laws => equal
  values), convex, monotone, cash-additive and <=_3-consistent: part (i) for p = 2 in full (stop-loss form).
* `rhoMin_props` (any probability space): the minimum in (iii) is law-invariant, monotone, cash-additive and
  <=_3-consistent (both pieces are; ess sup is <=_3-monotone because E(Y - ess sup Y)_+^2 = 0).
* `rhoMin_empty_subdifferential` (atomless space): there is a simple X (five equally likely values) with
  empty subdifferential, via `RmPrudEx.rhoM_strict` (rm_prud_ex.lean, copied unchanged) transferred to the
  atomless space by AtomlessFinite.exists_label.
Together: part (iii) in full (stop-loss form of <=_3). Not covered: (i) for p > 2, and the negative part of (i)
for 0 < c <= 1, 1 < p < 2.
-/
import rm_prud_ex
import AtomlessFinite
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Group.Bounded

open MeasureTheory Set Filter

noncomputable section
namespace RmPrudP2

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def Bdd (X : Ω → ℝ) : Prop := Measurable X ∧ ∃ K, ∀ ω, |X ω| ≤ K

def Le3 (X Y : Ω → ℝ) : Prop :=
  ∫ ω, X ω ∂P ≤ ∫ ω, Y ω ∂P ∧
    ∀ t : ℝ, ∫ ω, (max (X ω - t) 0) ^ 2 ∂P ≤ ∫ ω, (max (Y ω - t) 0) ^ 2 ∂P

def SD2 (X : Ω → ℝ) : ℝ := ∫ ω, (max (X ω - ∫ ω', X ω' ∂P) 0) ^ 2 ∂P

def rho2 (c : ℝ) (X : Ω → ℝ) : ℝ := ∫ ω, X ω ∂P + c * Real.sqrt (SD2 P X)

def rho1 (X : Ω → ℝ) : ℝ := (∫ ω, X ω ∂P + essSup X P) / 2

def rhoMin (X : Ω → ℝ) : ℝ := min (rho1 P X) (rho2 P 1 X)

variable {P}

/-- continuous functions of two bounded variables are integrable -/
theorem intg2 {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Integrable (fun ω => F (X ω) (Y ω)) P := by
  obtain ⟨hXm, K, hK⟩ := hX
  obtain ⟨hYm, L, hL⟩ := hY
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := -L) (b := L)) :
    IsCompact (Icc (-K) K ×ˢ Icc (-L) L)).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound ?_ C (Eventually.of_forall fun ω => ?_)
  · exact (hF.measurable.comp (hXm.prodMk hYm)).aestronglyMeasurable
  · apply hC (X ω, Y ω)
    exact ⟨abs_le.mp (hK ω), abs_le.mp (hL ω)⟩

theorem intg1 {X : Ω → ℝ} (hX : Bdd X) (F : ℝ → ℝ) (hF : Continuous F) :
    Integrable (fun ω => F (X ω)) P :=
  intg2 (Y := X) hX hX (fun a _ => F a) (hF.comp continuous_fst)

theorem bdd_const (m : ℝ) : Bdd (fun _ : Ω => m) := ⟨measurable_const, |m|, fun _ => le_rfl⟩

theorem bdd_add {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) : Bdd (fun ω => X ω + Y ω) := by
  obtain ⟨hXm, K, hK⟩ := hX
  obtain ⟨hYm, L, hL⟩ := hY
  exact ⟨hXm.add hYm, K + L, fun ω => (abs_add_le _ _).trans (add_le_add (hK ω) (hL ω))⟩

theorem bdd_smul {X : Ω → ℝ} (hX : Bdd X) (a : ℝ) : Bdd (fun ω => a * X ω) := by
  obtain ⟨hXm, K, hK⟩ := hX
  exact ⟨hXm.const_mul a, |a| * K, fun ω => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK ω) (abs_nonneg a)⟩

theorem bdd_pos {W : Ω → ℝ} (hW : Bdd W) (m : ℝ) : Bdd (fun ω => max (W ω - m) 0) := by
  obtain ⟨hWm, K, hK⟩ := hW
  refine ⟨(hWm.sub_const m).max measurable_const, K + |m|, fun ω => ?_⟩
  have h1 := hK ω
  rw [abs_le] at h1 ⊢
  constructor
  · linarith [le_max_right (W ω - m) 0, abs_nonneg m, abs_nonneg (W ω)]
  · apply max_le
    · linarith [neg_abs_le m]
    · linarith [abs_nonneg m, abs_nonneg (W ω)]

theorem int_lin2 {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (α β : ℝ) :
    ∫ ω, (α * f ω + β * g ω) ∂P = α * ∫ ω, f ω ∂P + β * ∫ ω, g ω ∂P := by
  have h1 : Integrable (fun ω => α * f ω) P := hf.const_mul α
  have h2 : Integrable (fun ω => β * g ω) P := hg.const_mul β
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

theorem int_lin3 {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P)
    (α β γ : ℝ) :
    ∫ ω, (α * f ω + β * g ω + γ * h ω) ∂P =
      α * ∫ ω, f ω ∂P + β * ∫ ω, g ω ∂P + γ * ∫ ω, h ω ∂P := by
  have h1 : Integrable (fun ω => α * f ω + β * g ω) P := (hf.const_mul α).add (hg.const_mul β)
  have h3 : Integrable (fun ω => γ * h ω) P := hh.const_mul γ
  rw [integral_add h1 h3, int_lin2 hf hg, integral_const_mul]

/-- Jensen: (E A)^2 <= E A^2 -/
theorem sq_integral_le {A : Ω → ℝ} (hA : Bdd A) : (∫ ω, A ω ∂P) ^ 2 ≤ ∫ ω, A ω ^ 2 ∂P := by
  set m := ∫ ω, A ω ∂P
  have h0 : 0 ≤ ∫ ω, (A ω - m) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have e : ∫ ω, (A ω - m) ^ 2 ∂P = ∫ ω, A ω ^ 2 ∂P - m ^ 2 := by
    have i1 : Integrable (fun ω => A ω ^ 2) P := intg1 hA (fun x => x ^ 2) (by fun_prop)
    have i2 : Integrable (fun ω => A ω) P := intg1 hA id continuous_id
    have i3 : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const 1
    have : (fun ω => (A ω - m) ^ 2) = fun ω => 1 * A ω ^ 2 + (-2 * m) * A ω + m ^ 2 * 1 := by
      funext ω; ring
    rw [this, int_lin3 i1 i2 i3]
    simp [m]; ring
  linarith

/-- the shift bound: sqrt E((Y - m + d)_+^2) <= sqrt E((Y - m)_+^2) + d for d >= 0 -/
theorem shift_bound {Y : Ω → ℝ} (hY : Bdd Y) (m d : ℝ) (hd : 0 ≤ d) :
    Real.sqrt (∫ ω, (max (Y ω - (m - d)) 0) ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, (max (Y ω - m) 0) ^ 2 ∂P) + d := by
  set A : Ω → ℝ := fun ω => max (Y ω - m) 0
  have hA : Bdd A := bdd_pos hY m
  set s := Real.sqrt (∫ ω, A ω ^ 2 ∂P)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hA2 : 0 ≤ ∫ ω, A ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hEA : ∫ ω, A ω ∂P ≤ s := by
    apply Real.le_sqrt_of_sq_le
    exact sq_integral_le hA
  have hpt : ∀ ω, (max (Y ω - (m - d)) 0) ^ 2 ≤ (A ω + d) ^ 2 := by
    intro ω
    have h1 : 0 ≤ max (Y ω - (m - d)) 0 := le_max_right _ _
    have h2 : max (Y ω - (m - d)) 0 ≤ A ω + d := by
      simp only [A]; apply max_le
      · linarith [le_max_left (Y ω - m) 0]
      · linarith [le_max_right (Y ω - m) 0]
    exact pow_le_pow_left₀ h1 h2 2
  have hint : ∫ ω, (max (Y ω - (m - d)) 0) ^ 2 ∂P ≤ ∫ ω, (A ω + d) ^ 2 ∂P :=
    integral_mono (intg1 hY (fun y => (max (y - (m - d)) 0) ^ 2) (by fun_prop))
      (intg1 hA (fun a => (a + d) ^ 2) (by fun_prop)) hpt
  have e : ∫ ω, (A ω + d) ^ 2 ∂P = ∫ ω, A ω ^ 2 ∂P + 2 * d * ∫ ω, A ω ∂P + d ^ 2 := by
    have i1 : Integrable (fun ω => A ω ^ 2) P := intg1 hA (fun x => x ^ 2) (by fun_prop)
    have i2 : Integrable (fun ω => A ω) P := intg1 hA id continuous_id
    have i3 : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const 1
    have : (fun ω => (A ω + d) ^ 2) = fun ω => 1 * A ω ^ 2 + (2 * d) * A ω + d ^ 2 * 1 := by
      funext ω; ring
    rw [this, int_lin3 i1 i2 i3]
    simp
  have hss : s ^ 2 = ∫ ω, A ω ^ 2 ∂P := Real.sq_sqrt hA2
  have hfin : ∫ ω, (max (Y ω - (m - d)) 0) ^ 2 ∂P ≤ (s + d) ^ 2 := by
    rw [e] at hint; nlinarith
  calc Real.sqrt _ ≤ Real.sqrt ((s + d) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = s + d := Real.sqrt_sq (by linarith)

theorem le3_of_le {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : ∀ ω, X ω ≤ Y ω) : Le3 P X Y := by
  refine ⟨integral_mono (intg1 hX id continuous_id) (intg1 hY id continuous_id) h, fun t => ?_⟩
  apply integral_mono (intg1 hX (fun x => (max (x - t) 0) ^ 2) (by fun_prop))
    (intg1 hY (fun x => (max (x - t) 0) ^ 2) (by fun_prop))
  intro ω
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith [h ω]) le_rfl) 2

/-- **rho_{2,c} is <=_3-consistent for 0 <= c <= 1.** -/
theorem rho2_consistent {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {X Y : Ω → ℝ} (hY : Bdd Y)
    (h : Le3 P X Y) : rho2 P c X ≤ rho2 P c Y := by
  set μ := ∫ ω, X ω ∂P
  set ν := ∫ ω, Y ω ∂P
  have hμν : μ ≤ ν := h.1
  have h1 : SD2 P X ≤ ∫ ω, (max (Y ω - μ) 0) ^ 2 ∂P := h.2 μ
  have h2 := shift_bound (P := P) hY ν (ν - μ) (by linarith)
  rw [show ν - (ν - μ) = μ by ring] at h2
  have h3 : Real.sqrt (SD2 P X) ≤ Real.sqrt (SD2 P Y) + (ν - μ) :=
    (Real.sqrt_le_sqrt h1).trans h2
  unfold rho2
  change μ + c * Real.sqrt (SD2 P X) ≤ ν + c * Real.sqrt (SD2 P Y)
  nlinarith [mul_le_mul_of_nonneg_left h3 hc0, Real.sqrt_nonneg (SD2 P Y)]

theorem rho2_monotone {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    (h : ∀ ω, X ω ≤ Y ω) : rho2 P c X ≤ rho2 P c Y :=
  rho2_consistent hc0 hc1 hY (le3_of_le hX hY h)

theorem rho2_cash {c : ℝ} {X : Ω → ℝ} (hX : Bdd X) (m : ℝ) :
    rho2 P c (fun ω => X ω + m) = rho2 P c X + m := by
  have hm : ∫ ω, (X ω + m) ∂P = ∫ ω, X ω ∂P + m := by
    have i1 : Integrable (fun ω => X ω) P := intg1 hX id continuous_id
    have i3 : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const 1
    have : (fun ω => X ω + m) = fun ω => 1 * X ω + m * 1 := by funext ω; ring
    rw [this, int_lin2 i1 i3]; simp
  unfold rho2 SD2
  rw [hm]
  have : (fun ω => (max (X ω + m - (∫ ω', X ω' ∂P + m)) 0) ^ 2) =
      fun ω => (max (X ω - ∫ ω', X ω' ∂P) 0) ^ 2 := by funext ω; ring_nf
  rw [this]; ring

theorem rho2_lawinv {c : ℝ} {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    (h : P.map X = P.map Y) : rho2 P c X = rho2 P c Y := by
  have key : ∀ g : ℝ → ℝ, Continuous g → ∫ ω, g (X ω) ∂P = ∫ ω, g (Y ω) ∂P := by
    intro g hg
    rw [← integral_map hX.1.aemeasurable hg.aestronglyMeasurable,
      ← integral_map hY.1.aemeasurable hg.aestronglyMeasurable, h]
  have hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P := key id continuous_id
  unfold rho2 SD2
  rw [hm, key (fun x => (max (x - ∫ ω', Y ω' ∂P) 0) ^ 2) (by fun_prop)]

/-- Cauchy-Schwarz via the discriminant -/
theorem cs_disc (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ s, 0 ≤ A - 2 * s * C + s ^ 2 * B) :
    C ≤ Real.sqrt A * Real.sqrt B := by
  have hC2 : C ^ 2 ≤ A * B := by
    rcases hB.lt_or_eq with hB | hB
    · have := h (C / B)
      have e : A - 2 * (C / B) * C + (C / B) ^ 2 * B = A - C ^ 2 / B := by field_simp; ring
      rw [e] at this
      have : C ^ 2 / B ≤ A := by linarith
      rwa [div_le_iff₀ hB] at this
    · subst hB
      by_contra hne
      have hC : C ≠ 0 := by intro h0; apply hne; simp [h0]
      have := h ((A + 1) / (2 * C))
      have e : A - 2 * ((A + 1) / (2 * C)) * C + ((A + 1) / (2 * C)) ^ 2 * 0 = -1 := by
        field_simp; ring
      linarith
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self C).trans (Real.abs_le_sqrt hC2)

/-- Minkowski for convex combinations of non-negative bounded variables -/
theorem minkowski {a b : Ω → ℝ} (ha : Bdd a) (hb : Bdd b) (ha0 : ∀ ω, 0 ≤ a ω) (hb0 : ∀ ω, 0 ≤ b ω)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Real.sqrt (∫ ω, (l * a ω + (1 - l) * b ω) ^ 2 ∂P) ≤
      l * Real.sqrt (∫ ω, a ω ^ 2 ∂P) + (1 - l) * Real.sqrt (∫ ω, b ω ^ 2 ∂P) := by
  set A := ∫ ω, a ω ^ 2 ∂P
  set B := ∫ ω, b ω ^ 2 ∂P
  set C := ∫ ω, a ω * b ω ∂P
  have iA : Integrable (fun ω => a ω ^ 2) P := intg1 ha (fun x => x ^ 2) (by fun_prop)
  have iB : Integrable (fun ω => b ω ^ 2) P := intg1 hb (fun x => x ^ 2) (by fun_prop)
  have iC : Integrable (fun ω => a ω * b ω) P := intg2 ha hb (fun x y => x * y) (by fun_prop)
  have hA : 0 ≤ A := integral_nonneg fun ω => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun ω => sq_nonneg _
  have hCS : C ≤ Real.sqrt A * Real.sqrt B := by
    apply cs_disc A B C hA hB
    intro s
    have h0 : 0 ≤ ∫ ω, (a ω - s * b ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have e : (fun ω => (a ω - s * b ω) ^ 2) =
        fun ω => a ω ^ 2 - 2 * s * (a ω * b ω) + s ^ 2 * b ω ^ 2 := by funext ω; ring
    have e' : (fun ω => a ω ^ 2 - 2 * s * (a ω * b ω) + s ^ 2 * b ω ^ 2) =
        fun ω => 1 * a ω ^ 2 + (-2 * s) * (a ω * b ω) + s ^ 2 * b ω ^ 2 := by funext ω; ring
    rw [e, e', int_lin3 iA iC iB] at h0
    linarith
  have e : ∫ ω, (l * a ω + (1 - l) * b ω) ^ 2 ∂P =
      l ^ 2 * A + 2 * l * (1 - l) * C + (1 - l) ^ 2 * B := by
    have : (fun ω => (l * a ω + (1 - l) * b ω) ^ 2) =
        fun ω => l ^ 2 * a ω ^ 2 + 2 * l * (1 - l) * (a ω * b ω) + (1 - l) ^ 2 * b ω ^ 2 := by
      funext ω; ring
    rw [this, int_lin3 iA iC iB]
  have sA := Real.sq_sqrt hA
  have sB := Real.sq_sqrt hB
  have hsA := Real.sqrt_nonneg A
  have hsB := Real.sqrt_nonneg B
  have hrhs : 0 ≤ l * Real.sqrt A + (1 - l) * Real.sqrt B := by
    have : 0 ≤ 1 - l := by linarith
    positivity
  rw [e]
  apply Real.sqrt_le_iff.mpr
  refine ⟨hrhs, ?_⟩
  have hl' : 0 ≤ 2 * l * (1 - l) := by
    have : 0 ≤ 1 - l := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_left hCS hl', sA, sB]

theorem rho2_convex {c : ℝ} (hc0 : 0 ≤ c) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    rho2 P c (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * rho2 P c X + (1 - l) * rho2 P c Y := by
  set μ := ∫ ω, X ω ∂P
  set ν := ∫ ω, Y ω ∂P
  have hZm : ∫ ω, (l * X ω + (1 - l) * Y ω) ∂P = l * μ + (1 - l) * ν := by
    have i1 : Integrable (fun ω => X ω) P := intg1 hX id continuous_id
    have i2 : Integrable (fun ω => Y ω) P := intg1 hY id continuous_id
    rw [int_lin2 i1 i2]
  set a : Ω → ℝ := fun ω => max (X ω - μ) 0
  set b : Ω → ℝ := fun ω => max (Y ω - ν) 0
  have ha : Bdd a := bdd_pos hX μ
  have hb : Bdd b := bdd_pos hY ν
  have hpt : ∀ ω, (max (l * X ω + (1 - l) * Y ω - (l * μ + (1 - l) * ν)) 0) ^ 2 ≤
      (l * a ω + (1 - l) * b ω) ^ 2 := by
    intro ω
    apply pow_le_pow_left₀ (le_max_right _ _)
    have h1l : 0 ≤ 1 - l := by linarith
    apply max_le
    · have := mul_le_mul_of_nonneg_left (le_max_left (X ω - μ) 0) hl0
      have := mul_le_mul_of_nonneg_left (le_max_left (Y ω - ν) 0) h1l
      simp only [a, b]; nlinarith
    · have := mul_nonneg hl0 (le_max_right (X ω - μ) 0)
      have := mul_nonneg h1l (le_max_right (Y ω - ν) 0)
      simp only [a, b]; linarith
  have hZb : Bdd (fun ω => l * X ω + (1 - l) * Y ω) := bdd_add (bdd_smul hX l) (bdd_smul hY (1 - l))
  have hsd : SD2 P (fun ω => l * X ω + (1 - l) * Y ω) ≤ ∫ ω, (l * a ω + (1 - l) * b ω) ^ 2 ∂P := by
    unfold SD2
    rw [hZm]
    exact integral_mono (intg1 hZb (fun z => (max (z - (l * μ + (1 - l) * ν)) 0) ^ 2) (by fun_prop))
      (intg2 ha hb (fun x y => (l * x + (1 - l) * y) ^ 2) (by fun_prop)) hpt
  have hmk := minkowski (P := P) ha hb (fun ω => le_max_right _ _) (fun ω => le_max_right _ _) hl0 hl1
  have hfin := (Real.sqrt_le_sqrt hsd).trans hmk
  unfold rho2
  rw [hZm]
  change l * μ + (1 - l) * ν + c * Real.sqrt (SD2 P _) ≤
    l * (μ + c * Real.sqrt (SD2 P X)) + (1 - l) * (ν + c * Real.sqrt (SD2 P Y))
  have e1 : SD2 P X = ∫ ω, a ω ^ 2 ∂P := rfl
  have e2 : SD2 P Y = ∫ ω, b ω ^ 2 ∂P := rfl
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hfin hc0]

/-- **Part (i) for p = 2: rho_{2,c}, 0 <= c <= 1, satisfies (S) and is <=_3-consistent.** -/
theorem rho2_S_consistent {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → rho2 P c X = rho2 P c Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      rho2 P c (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * rho2 P c X + (1 - l) * rho2 P c Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → rho2 P c X ≤ rho2 P c Y) ∧
    (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, rho2 P c (fun ω => X ω + m) = rho2 P c X + m) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3 P X Y → rho2 P c X ≤ rho2 P c Y) :=
  ⟨fun _ _ hX hY h => rho2_lawinv hX hY h,
   fun _ _ hX hY _ hl0 hl1 => rho2_convex hc0 hX hY hl0 hl1,
   fun _ _ hX hY h => rho2_monotone hc0 hc1 hX hY h,
   fun _ hX m => rho2_cash hX m,
   fun _ _ _ hY h => rho2_consistent hc0 hc1 hY h⟩

end RmPrudP2

#print axioms RmPrudP2.rho2_S_consistent

/-! ## Part (iii): the minimum `min{(E + ess sup)/2, rho_{2,1}}` -/
namespace RmPrudP2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem bu {X : Ω → ℝ} (hX : Bdd X) : IsBoundedUnder (· ≤ ·) (ae P) X := by
  obtain ⟨_, K, hK⟩ := hX
  exact isBoundedUnder_of ⟨K, fun ω => (abs_le.mp (hK ω)).2⟩

theorem cbu {X : Ω → ℝ} (hX : Bdd X) : IsCoboundedUnder (· ≤ ·) (ae P) X := by
  obtain ⟨_, K, hK⟩ := hX
  exact (isBoundedUnder_of ⟨-K, fun ω => (abs_le.mp (hK ω)).1⟩ :
    IsBoundedUnder (· ≥ ·) (ae P) X).isCoboundedUnder_le

theorem ess_le_iff {X : Ω → ℝ} (hX : Bdd X) (c : ℝ) : essSup X P ≤ c ↔ ∀ᵐ ω ∂P, X ω ≤ c := by
  constructor
  · intro h
    filter_upwards [ae_le_essSup (bu hX)] with ω hω
    exact hω.trans h
  · intro h
    exact essSup_le_of_ae_le c h (cbu hX)

theorem ess_mono_le3 {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : Le3 P X Y) :
    essSup X P ≤ essSup Y P := by
  set t := essSup Y P
  have hYt : ∀ᵐ ω ∂P, Y ω ≤ t := (ess_le_iff hY t).1 le_rfl
  have h0 : ∫ ω, (max (Y ω - t) 0) ^ 2 ∂P = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hYt] with ω hω
    simp [max_eq_right (show Y ω - t ≤ 0 by linarith)]
  have h1 : ∫ ω, (max (X ω - t) 0) ^ 2 ∂P = 0 := by
    have := h.2 t
    rw [h0] at this
    exact le_antisymm this (integral_nonneg fun ω => sq_nonneg _)
  have hi : Integrable (fun ω => (max (X ω - t) 0) ^ 2) P :=
    intg1 hX (fun x => (max (x - t) 0) ^ 2) (by fun_prop)
  rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hi] at h1
  apply (ess_le_iff hX t).2
  filter_upwards [h1] with ω hω
  simp only [Pi.zero_apply, pow_eq_zero_iff (two_ne_zero), max_eq_right_iff] at hω
  · linarith

theorem rho1_consistent {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : Le3 P X Y) :
    rho1 P X ≤ rho1 P Y := by
  unfold rho1
  have := ess_mono_le3 hX hY h
  linarith [h.1]

theorem ess_add_const {X : Ω → ℝ} (hX : Bdd X) (m : ℝ) :
    essSup (fun ω => X ω + m) P = essSup X P + m := by
  have hXm : Bdd (fun ω => X ω + m) := bdd_add hX (bdd_const m)
  apply le_antisymm
  · apply (ess_le_iff hXm _).2
    filter_upwards [(ess_le_iff hX _).1 le_rfl] with ω hω
    linarith
  · have : essSup X P ≤ essSup (fun ω => X ω + m) P - m := by
      apply (ess_le_iff hX _).2
      filter_upwards [(ess_le_iff hXm _).1 le_rfl] with ω hω
      linarith
    linarith

theorem rho1_cash {X : Ω → ℝ} (hX : Bdd X) (m : ℝ) :
    rho1 P (fun ω => X ω + m) = rho1 P X + m := by
  unfold rho1
  have hm : ∫ ω, (X ω + m) ∂P = ∫ ω, X ω ∂P + m := by
    have i1 : Integrable (fun ω => X ω) P := intg1 hX id continuous_id
    have i3 : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const 1
    have : (fun ω => X ω + m) = fun ω => 1 * X ω + m * 1 := by funext ω; ring
    rw [this, int_lin2 i1 i3]; simp
  rw [hm, ess_add_const hX]; ring

theorem rho1_lawinv {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y) (h : P.map X = P.map Y) :
    rho1 P X = rho1 P Y := by
  have hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P := by
    have a := integral_map (μ := P) hX.1.aemeasurable (f := fun x : ℝ => x)
      continuous_id.aestronglyMeasurable
    have b := integral_map (μ := P) hY.1.aemeasurable (f := fun x : ℝ => x)
      continuous_id.aestronglyMeasurable
    rw [h] at a
    exact a.symm.trans b
  have hnull : ∀ c : ℝ, (∀ᵐ ω ∂P, X ω ≤ c) ↔ (∀ᵐ ω ∂P, Y ω ≤ c) := by
    intro c
    have eX : (∀ᵐ ω ∂P, X ω ≤ c) ↔ (P.map X) (Ioi c) = 0 := by
      rw [Measure.map_apply hX.1 measurableSet_Ioi, ae_iff]
      simp only [not_le]; rfl
    have eY : (∀ᵐ ω ∂P, Y ω ≤ c) ↔ (P.map Y) (Ioi c) = 0 := by
      rw [Measure.map_apply hY.1 measurableSet_Ioi, ae_iff]
      simp only [not_le]; rfl
    rw [eX, eY, h]
  have he : essSup X P = essSup Y P := by
    apply le_antisymm
    · exact (ess_le_iff hX _).2 ((hnull _).2 ((ess_le_iff hY _).1 le_rfl))
    · exact (ess_le_iff hY _).2 ((hnull _).1 ((ess_le_iff hX _).1 le_rfl))
  unfold rho1; rw [hm, he]

/-- **(iii), first half: the minimum is law-invariant, monotone, cash-additive, <=_3-consistent.** -/
theorem rhoMin_props :
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → rhoMin P X = rhoMin P Y) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → rhoMin P X ≤ rhoMin P Y) ∧
    (∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, rhoMin P (fun ω => X ω + m) = rhoMin P X + m) ∧
    (∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3 P X Y → rhoMin P X ≤ rhoMin P Y) := by
  have cons : ∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3 P X Y → rhoMin P X ≤ rhoMin P Y :=
    fun X Y hX hY h => min_le_min (rho1_consistent hX hY h)
      (rho2_consistent zero_le_one le_rfl hY h)
  refine ⟨fun X Y hX hY h => ?_, fun X Y hX hY h => cons X Y hX hY (le3_of_le hX hY h),
    fun X hX m => ?_, cons⟩
  · unfold rhoMin; rw [rho1_lawinv hX hY h, rho2_lawinv hX hY h]
  · unfold rhoMin; rw [rho1_cash hX m, rho2_cash hX m, min_add_add_right]

/-! ### transfer of the five-state example to an atomless space -/

theorem label_facts {Z : Ω → Fin 5} (hZ : Measurable Z) (hZq : ∀ m, P.real (Z ⁻¹' {m}) = 1/5)
    (f : Fin 5 → ℝ) :
    Bdd (fun ω => f (Z ω)) ∧ rhoMin P (fun ω => f (Z ω)) = RmPrudEx.rhoM f := by
  have hb : Bdd (fun ω => f (Z ω)) := by
    refine ⟨(measurable_from_top (f := f)).comp hZ, ∑ m, |f m|, fun ω => ?_⟩
    exact Finset.single_le_sum (f := fun m => |f m|) (fun m _ => abs_nonneg _) (Finset.mem_univ _)
  have intF : ∀ F : Fin 5 → ℝ, ∫ ω, F (Z ω) ∂P = (∑ m, F m) / 5 := by
    intro F
    rw [AtomlessFinite.integral_label hZ, Finset.sum_div]
    congr 1; funext m; rw [hZq m]; ring
  have hE : ∫ ω, f (Z ω) ∂P = RmPrudEx.E5 f := intF f
  have hSD : SD2 P (fun ω => f (Z ω)) = RmPrudEx.sd2 f := by
    unfold SD2; rw [hE]
    exact intF (fun m => (max (f m - RmPrudEx.E5 f) 0) ^ 2)
  have hmax : ∀ k, f k ≤ RmPrudEx.max5 f := by
    intro k; fin_cases k <;> simp [RmPrudEx.max5]
  have hess : essSup (fun ω => f (Z ω)) P = RmPrudEx.max5 f := by
    apply le_antisymm
    · exact (ess_le_iff hb _).2 (Eventually.of_forall fun ω => hmax (Z ω))
    · have hk : ∀ k, f k ≤ essSup (fun ω => f (Z ω)) P := by
        intro k
        by_contra hlt
        push_neg at hlt
        have hae : ∀ᵐ ω ∂P, f (Z ω) ≤ essSup (fun ω => f (Z ω)) P := (ess_le_iff hb _).1 le_rfl
        have hnull : P (Z ⁻¹' {k}) = 0 := by
          apply measure_mono_null _ (ae_iff.mp hae)
          intro ω hω
          simp only [mem_preimage, mem_singleton_iff] at hω
          simp only [mem_setOf_eq, not_le, hω]
          exact hlt
        have := hZq k
        rw [measureReal_def, hnull] at this
        norm_num at this
      unfold RmPrudEx.max5
      exact max_le (max_le (max_le (max_le (hk 0) (hk 1)) (hk 2)) (hk 3)) (hk 4)
  refine ⟨hb, ?_⟩
  unfold rhoMin rho1 rho2 RmPrudEx.rhoM RmPrudEx.rho1 RmPrudEx.rho2
  rw [hE, hess, hSD, one_mul]

/-- **(iii), second half: on any atomless space some simple X has empty subdifferential.** -/
theorem rhoMin_empty_subdifferential (ha : EqAtomless.Atomless P) :
    ∃ X : Ω → ℝ, Bdd X ∧ (Set.range X).Finite ∧
      ¬ ∃ W : Ω → ℝ, Integrable W P ∧
        ∀ Y : Ω → ℝ, Bdd Y → rhoMin P X + ∫ ω, W ω * (Y ω - X ω) ∂P ≤ rhoMin P Y := by
  obtain ⟨Z, hZ, hZq⟩ := AtomlessFinite.exists_label (n := 4) ha (fun _ => 1/5)
    (fun _ => by norm_num) (by simp)
  obtain ⟨b0, r0⟩ := label_facts hZ hZq RmPrudEx.X0
  obtain ⟨b1, r1⟩ := label_facts hZ hZq RmPrudEx.X1
  obtain ⟨b2, r2⟩ := label_facts hZ hZq RmPrudEx.X2
  refine ⟨fun ω => RmPrudEx.X0 (Z ω), b0, (Set.finite_range RmPrudEx.X0).subset ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩
  rintro ⟨W, -, hW⟩
  have h1 := hW _ b1
  have h2 := hW _ b2
  have hneg : ∫ ω, W ω * (RmPrudEx.X2 (Z ω) - RmPrudEx.X0 (Z ω)) ∂P =
      -∫ ω, W ω * (RmPrudEx.X1 (Z ω) - RmPrudEx.X0 (Z ω)) ∂P := by
    rw [← integral_neg]
    congr 1; funext ω
    simp only [RmPrudEx.X0]; ring
  rw [r0, r1] at h1
  rw [r0, r2, hneg] at h2
  have := RmPrudEx.rhoM_strict
  linarith

end RmPrudP2

#print axioms RmPrudP2.rhoMin_props
#print axioms RmPrudP2.rhoMin_empty_subdifferential
