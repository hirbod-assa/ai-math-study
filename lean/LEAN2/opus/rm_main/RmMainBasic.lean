import RmPrudExFull2

/-!
# rm:prud:main / rm:prud:reform — definitions and basic lemmas (opus/rm_main, 11 Dec 2026)

Same setting as `RmPrudQ` (opus/rm_prudex/rm_prud_ex_full2.lean, imported unchanged):
* `Ω` a measurable space, `P` a probability measure; atomless = `EqAtomless.Atomless P`.
* `L^∞` = `Bdd X` : `X` measurable and `|X ω| ≤ K` for every `ω` (everywhere bounded representatives).
* `X ≤_3 Y` = `Le3U P X Y` (the claim's utility definition: `E u(X) ≤ E u(Y)` for every `u` with
  `u, u', u''` differentiable and `u', u'', u''' ≥ 0`); `le3U_iff` gives the stop-loss form `Le3`.
* `ρ : (Ω → ℝ) → ℝ`; its properties are asked only on `Bdd` variables.

Definitions of the claim (rm.tex lines 9-24):
* `CondS P ρ`: law-invariant (`P.map X = P.map Y`), convex, monotone (pointwise `X ≤ Y`;
  the a.s. version follows from law invariance), cash-additive.
* `Subgrad P ρ X W` : `W ∈ ∂ρ(X)`, i.e. `W ∈ L^1` and `ρ Y ≥ ρ X + E[W (Y - X)]` for every `Y ∈ L^∞`.
* simple `X` : `Bdd X` and finite range; `supp P X = {x : P(X = x) > 0}`.
* `ConvexOnSupp S φ` : for consecutive points `a < b < c` of `S` (no point of `S` strictly between
  `a, b` or `b, c`) the slopes satisfy `(φ b - φ a)/(b - a) ≤ (φ c - φ b)/(c - b)`.
* `CondH P ρ` : (H); `CondC P ρ` : (c) of the theorem.
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ

set_option linter.unusedSectionVars false

noncomputable section
namespace RmMain

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

def LawInv (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X Y : Ω → ℝ, Bdd X → Bdd Y → P.map X = P.map Y → ρ X = ρ Y

def ConvexRM (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X Y : Ω → ℝ, Bdd X → Bdd Y → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
    ρ (fun ω => l * X ω + (1 - l) * Y ω) ≤ l * ρ X + (1 - l) * ρ Y

def MonoRM (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X Y : Ω → ℝ, Bdd X → Bdd Y → (∀ ω, X ω ≤ Y ω) → ρ X ≤ ρ Y

def CashRM (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X : Ω → ℝ, Bdd X → ∀ m : ℝ, ρ (fun ω => X ω + m) = ρ X + m

/-- (S) -/
def CondS (ρ : (Ω → ℝ) → ℝ) : Prop := LawInv P ρ ∧ ConvexRM ρ ∧ MonoRM ρ ∧ CashRM ρ

/-- `ρ` is `≤_3`-consistent (utility definition of `≤_3`) -/
def Cons3 (ρ : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X Y : Ω → ℝ, Bdd X → Bdd Y → Le3U P X Y → ρ X ≤ ρ Y

/-- `W ∈ ∂ρ(X)` -/
def Subgrad (ρ : (Ω → ℝ) → ℝ) (X W : Ω → ℝ) : Prop :=
  Integrable W P ∧ ∀ Y : Ω → ℝ, Bdd Y → ρ X + ∫ ω, W ω * (Y ω - X ω) ∂P ≤ ρ Y

def IsSimple (X : Ω → ℝ) : Prop := Bdd X ∧ (Set.range X).Finite

/-- `supp X` = the atoms of a simple `X` -/
def supp (X : Ω → ℝ) : Set ℝ := {x | 0 < P.real (X ⁻¹' {x})}

/-- convexity of a profile on a finite set: slopes at consecutive points are non-decreasing -/
def ConvexOnSupp (S : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ a b c : ℝ, a ∈ S → b ∈ S → c ∈ S → a < b → b < c →
    (∀ x ∈ S, ¬ (a < x ∧ x < b)) → (∀ x ∈ S, ¬ (b < x ∧ x < c)) →
    (φ b - φ a) / (b - a) ≤ (φ c - φ b) / (c - b)

/-- (H) -/
def CondH (ρ : (Ω → ℝ) → ℝ) : Prop := ∀ X : Ω → ℝ, IsSimple X →
  ∃ φ : ℝ → ℝ, ConvexOnSupp (supp P X) φ ∧ Subgrad P ρ X (fun ω => φ (X ω))

/-- (c) -/
def CondC (ρ : (Ω → ℝ) → ℝ) : Prop := ∀ X : Ω → ℝ, IsSimple X →
  ∃ φ : ℝ → ℝ, (∀ x ∈ supp P X, 0 ≤ φ x) ∧
    (∀ x ∈ supp P X, ∀ y ∈ supp P X, x ≤ y → φ x ≤ φ y) ∧
    ConvexOnSupp (supp P X) φ ∧ Subgrad P ρ X (fun ω => φ (X ω))

variable {P}

/-! ### basic facts -/

theorem bdd_of_bound {X : Ω → ℝ} (hX : Measurable X) (K : ℝ) (h : ∀ ω, |X ω| ≤ K) : Bdd X :=
  ⟨hX, K, h⟩

theorem lip {ρ : (Ω → ℝ) → ℝ} (hm : MonoRM ρ) (hc : CashRM ρ) {X Y : Ω → ℝ} (hX : Bdd X)
    (hY : Bdd Y) (c : ℝ) (h : ∀ ω, X ω ≤ Y ω + c) : ρ X ≤ ρ Y + c := by
  rw [← hc Y hY c]; exact hm X _ hX (bdd_add hY (bdd_const c)) h

theorem int_fin {X : Ω → ℝ} (hX : Measurable X) {R : Finset ℝ} (hR : ∀ ω, X ω ∈ R)
    (h : ℝ → ℝ) : ∫ ω, h (X ω) ∂P = ∑ x ∈ R, P.real (X ⁻¹' {x}) * h x := by
  classical
  have he : (fun ω => h (X ω)) = fun ω => ∑ x ∈ R, h x * (X ⁻¹' {x}).indicator 1 ω := by
    funext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp [Set.indicator]
    · intro b _ hb
      simp [Set.indicator, Ne.symm hb]
    · intro hn; exact absurd (hR ω) hn
  rw [he, integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_indicator_one (hX (measurableSet_singleton x))]; ring
  · intro x _
    exact ((integrable_const (1:ℝ)).indicator (hX (measurableSet_singleton x))).const_mul _

theorem int_split {X : Ω → ℝ} (hX : Measurable X) {R : Finset ℝ} (hR : ∀ ω, X ω ∈ R)
    {g : Ω → ℝ} (hg : Integrable g P) :
    ∫ ω, g ω ∂P = ∑ x ∈ R, ∫ ω in X ⁻¹' {x}, g ω ∂P := by
  classical
  have he : g = fun ω => ∑ x ∈ R, (X ⁻¹' {x}).indicator g ω := by
    funext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp [Set.indicator]
    · intro b _ hb
      simp [Set.indicator, Ne.symm hb]
    · intro hn; exact absurd (hR ω) hn
  conv_lhs => rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun x _ => integral_indicator (hX (measurableSet_singleton x))
  · intro x _; exact hg.indicator (hX (measurableSet_singleton x))

theorem real_preimage_eq_int {X : Ω → ℝ} (hX : Measurable X) {S : Set ℝ} (hS : MeasurableSet S) :
    P.real (X ⁻¹' S) = ∫ ω, S.indicator 1 (X ω) ∂P := by
  rw [← integral_indicator_one (hX hS)]; rfl

theorem map_eq_of_masses {X X' : Ω → ℝ} (hX : Measurable X) (hX' : Measurable X')
    {R : Finset ℝ} (hR : ∀ ω, X ω ∈ R) (hR' : ∀ ω, X' ω ∈ R)
    (h : ∀ x ∈ R, P.real (X ⁻¹' {x}) = P.real (X' ⁻¹' {x})) : P.map X = P.map X' := by
  ext S hS
  rw [Measure.map_apply hX hS, Measure.map_apply hX' hS]
  have : P.real (X ⁻¹' S) = P.real (X' ⁻¹' S) := by
    rw [real_preimage_eq_int hX hS, real_preimage_eq_int hX' hS, int_fin hX hR, int_fin hX' hR']
    exact Finset.sum_congr rfl fun x hx => by rw [h x hx]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

/-- an a.e. modification does not change the law -/
theorem map_eq_of_ae {X X' : Ω → ℝ} (h : X =ᵐ[P] X') : P.map X = P.map X' :=
  Measure.map_congr h

/-! ### random labels for any finite index type -/

theorem exists_label_ft (ha : EqAtomless.Atomless P) {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) :
    ∃ Z : Ω → ι, (∀ f : ι → ℝ, Measurable (fun ω => f (Z ω))) ∧
      ∀ F : ι → ℝ, ∫ ω, F (Z ω) ∂P = ∑ i, q i * F i := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 :=
    ⟨Fintype.card ι - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let e : ι ≃ Fin (n+1) := Fintype.equivFinOfCardEq hn
  obtain ⟨Z', hZ', hq'⟩ := AtomlessFinite.exists_label ha (fun m => q (e.symm m))
    (fun m => hq _) (by rw [Equiv.sum_comp e.symm q]; exact hs)
  refine ⟨fun ω => e.symm (Z' ω), fun f => (measurable_from_top (f := fun m => f (e.symm m))).comp hZ',
    fun F => ?_⟩
  rw [AtomlessFinite.integral_label hZ' (fun m => F (e.symm m))]
  rw [← Equiv.sum_comp e.symm (fun i => q i * F i)]
  exact Finset.sum_congr rfl fun m _ => by rw [hq' m]; ring

theorem label_mass {ι : Type*} [Fintype ι] {Z : Ω → ι} {q : ι → ℝ}
    (hint : ∀ F : ι → ℝ, ∫ ω, F (Z ω) ∂P = ∑ i, q i * F i) {f : ι → ℝ}
    (hf : Measurable (fun ω => f (Z ω))) (x : ℝ) :
    P.real ((fun ω => f (Z ω)) ⁻¹' {x}) = ∑ i, q i * (if f i = x then 1 else 0) := by
  classical
  rw [real_preimage_eq_int hf (measurableSet_singleton x), ← hint]
  congr 1

theorem label_bdd {ι : Type*} [Fintype ι] {Z : Ω → ι} {f : ι → ℝ}
    (hf : Measurable (fun ω => f (Z ω))) : Bdd (fun ω => f (Z ω)) :=
  ⟨hf, ∑ i, |f i|, fun ω =>
    Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)⟩

/-! ### subgradients: first properties (convexity of ρ not used) -/

theorem subgrad_mean {ρ : (Ω → ℝ) → ℝ} (hc : CashRM ρ) {X W : Ω → ℝ} (hX : Bdd X)
    (hW : Subgrad P ρ X W) : ∫ ω, W ω ∂P = 1 := by
  have h1 := hW.2 _ (bdd_add hX (bdd_const 1))
  have h2 := hW.2 _ (bdd_add hX (bdd_const (-1)))
  rw [hc X hX] at h1 h2
  have e1 : (fun ω => W ω * (X ω + 1 - X ω)) = W := by funext ω; ring
  have e2 : (fun ω => W ω * (X ω + -1 - X ω)) = fun ω => -W ω := by funext ω; ring
  rw [e1] at h1
  rw [e2, integral_neg] at h2
  linarith

theorem bdd_sub_ind {X : Ω → ℝ} (hX : Bdd X) {A : Set Ω} (hA : MeasurableSet A) (c : ℝ) :
    Bdd (fun ω => X ω + A.indicator (fun _ => c) ω) := by
  obtain ⟨hm, K, hK⟩ := hX
  refine ⟨hm.add (measurable_const.indicator hA), K + |c|, fun ω => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (hK ω) ?_)
  by_cases h : ω ∈ A <;> simp [Set.indicator, h]

/-- a subgradient profile is non-negative at every atom -/
theorem prof_nonneg {ρ : (Ω → ℝ) → ℝ} (hm : MonoRM ρ) {X : Ω → ℝ} (hX : Bdd X) {φ : ℝ → ℝ}
    (hW : Subgrad P ρ X (fun ω => φ (X ω))) {x : ℝ} (hx : x ∈ supp P X) : 0 ≤ φ x := by
  have hA : MeasurableSet (X ⁻¹' {x}) := hX.1 (measurableSet_singleton x)
  have hY := bdd_sub_ind hX hA (-1)
  have h1 := hW.2 _ hY
  have h2 := hm _ _ hY hX (fun ω => by by_cases h : ω ∈ X ⁻¹' {x} <;> simp [Set.indicator, h])
  have e : (fun ω => φ (X ω) * (X ω + (X ⁻¹' {x}).indicator (fun _ => (-1:ℝ)) ω - X ω)) =
      (X ⁻¹' {x}).indicator (fun _ => -φ x) := by
    funext ω
    by_cases h : ω ∈ X ⁻¹' {x}
    · have : X ω = x := h
      simp [Set.indicator, h, this]
    · simp [Set.indicator, h]
  rw [e, integral_indicator_const _ hA] at h1
  have hp : 0 < P.real (X ⁻¹' {x}) := hx
  simp only [smul_eq_mul] at h1
  nlinarith

/-- on an atomless space, a subgradient profile is non-decreasing on the atoms -/
theorem prof_mono {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hl : LawInv P ρ) {X : Ω → ℝ}
    (hX : Bdd X) {φ : ℝ → ℝ} (hW : Subgrad P ρ X (fun ω => φ (X ω))) {x y : ℝ}
    (hx : x ∈ supp P X) (hy : y ∈ supp P X) (hxy : x ≤ y) : φ x ≤ φ y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have hAx : MeasurableSet (X ⁻¹' {x}) := hX.1 (measurableSet_singleton x)
  have hAy : MeasurableSet (X ⁻¹' {y}) := hX.1 (measurableSet_singleton y)
  set q := min (P.real (X ⁻¹' {x})) (P.real (X ⁻¹' {y}))
  have hq : 0 < q := lt_min hx hy
  obtain ⟨A, hAs, hAm, hAq⟩ := EqAtomless.divide P ha hAx hq.le (min_le_left _ _)
  obtain ⟨B, hBs, hBm, hBq⟩ := EqAtomless.divide P ha hAy hq.le (min_le_right _ _)
  have hAX : ∀ ω ∈ A, X ω = x := fun ω h => hAs h
  have hBX : ∀ ω ∈ B, X ω = y := fun ω h => hBs h
  have hne : x ≠ y := ne_of_lt hlt
  set X' : Ω → ℝ := fun ω => X ω + A.indicator (fun _ => y - x) ω + B.indicator (fun _ => x - y) ω
  have hX' : Bdd X' := bdd_sub_ind (bdd_sub_ind hX hAm (y - x)) hBm (x - y)
  -- same law
  have hlaw : P.map X' = P.map X := by
    ext S hS
    rw [Measure.map_apply hX'.1 hS, Measure.map_apply hX.1 hS]
    have : P.real (X' ⁻¹' S) = P.real (X ⁻¹' S) := by
      rw [real_preimage_eq_int hX'.1 hS, real_preimage_eq_int hX.1 hS]
      have hpt : (fun ω => S.indicator (1 : ℝ → ℝ) (X' ω)) = fun ω =>
          S.indicator 1 (X ω) + A.indicator (fun _ => S.indicator 1 y - S.indicator 1 x) ω +
            B.indicator (fun _ => S.indicator 1 x - S.indicator 1 y) ω := by
        funext ω
        by_cases hA : ω ∈ A
        · have hB : ω ∉ B := fun hB => hne ((hAX ω hA).symm.trans (hBX ω hB))
          simp only [X', Set.indicator_of_mem hA, Set.indicator_of_notMem hB, hAX ω hA]
          ring_nf
        · by_cases hB : ω ∈ B
          · simp only [X', Set.indicator_of_mem hB, Set.indicator_of_notMem hA, hBX ω hB]
            ring_nf
          · simp only [X', Set.indicator_of_notMem hA, Set.indicator_of_notMem hB]
            ring_nf
      have i0 : Integrable (fun ω => S.indicator (1 : ℝ → ℝ) (X ω)) P :=
        (integrable_const (1:ℝ)).indicator (hX.1 hS)
      rw [hpt, integral_add, integral_add, integral_indicator_const _ hAm,
        integral_indicator_const _ hBm, hAq, hBq]
      · simp only [smul_eq_mul]; ring
      · exact i0
      · exact (integrable_const _).indicator hAm
      · exact i0.add ((integrable_const _).indicator hAm)
      · exact (integrable_const _).indicator hBm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
  have hr : ρ X' = ρ X := hl _ _ hX' hX hlaw
  have h1 := hW.2 X' hX'
  have e : (fun ω => φ (X ω) * (X' ω - X ω)) = fun ω =>
      A.indicator (fun _ => φ x * (y - x)) ω + B.indicator (fun _ => φ y * (x - y)) ω := by
    funext ω
    by_cases hA : ω ∈ A
    · have hB : ω ∉ B := fun hB => hne ((hAX ω hA).symm.trans (hBX ω hB))
      simp only [X', Set.indicator_of_mem hA, Set.indicator_of_notMem hB, hAX ω hA]; ring
    · by_cases hB : ω ∈ B
      · simp only [X', Set.indicator_of_mem hB, Set.indicator_of_notMem hA, hBX ω hB]; ring
      · simp only [X', Set.indicator_of_notMem hA, Set.indicator_of_notMem hB]; ring
  rw [e, integral_add ((integrable_const _).indicator hAm) ((integrable_const _).indicator hBm),
    integral_indicator_const _ hAm, integral_indicator_const _ hBm, hAq, hBq, hr] at h1
  simp only [smul_eq_mul] at h1
  have : q * ((y - x) * (φ x - φ y)) ≤ 0 := by linarith
  have h3 : (y - x) * (φ x - φ y) ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  by_contra hc; push Not at hc
  nlinarith

end RmMain
end

#print axioms RmMain.int_fin
#print axioms RmMain.map_eq_of_masses
#print axioms RmMain.exists_label_ft
#print axioms RmMain.prof_nonneg
#print axioms RmMain.prof_mono
