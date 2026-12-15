/-
rdu:thmB — additivity on bounded measurable acts.

Acts are measurable bounded real-valued functions, with the sup norm
obtained from bounded continuous functions on the discrete topology of
the state space. Its sigma algebra is arbitrary and independent of that
topology. TAdd is the document's restricted additivity, allowing any
class containing the minimum or the maximum relatedness class.
Simple acts have finite range. A joint finite range serves as the common
partition; uniform rounding gives density in the sup norm.
Probability is a nonnegative finitely additive set function of mass
one on measurable events. Represents defines expectation as the
continuous linear extension of the event values. simple_expectation
identifies this extension on simple acts with the usual sum over the
level sets, and expectation_unique proves uniqueness among continuous
extensions of these simple-act sums.
-/
import RduFiniteAdd
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

noncomputable section

open Set Filter BoundedContinuousFunction
open scoped Topology Classical NNReal

namespace RduThmB

variable {Ω : Type*} [MeasurableSpace Ω]

local instance (priority := 1) stateTopology (α : Type*) : TopologicalSpace α := ⊥

abbrev BoundedAct (Ω : Type*) := @BoundedContinuousFunction Ω ℝ ⊥ inferInstance

def measurableActs (Ω : Type*) [MeasurableSpace Ω] : Submodule ℝ (BoundedAct Ω) where
  carrier := {f | Measurable f}
  zero_mem' := measurable_const
  add_mem' hf hg := hf.add hg
  smul_mem' _ _ hf := measurable_const.mul hf

abbrev Act (Ω : Type*) [MeasurableSpace Ω] := ↥(measurableActs Ω)

instance : NormedAddCommGroup (Act Ω) := (measurableActs Ω).normedAddCommGroup
instance : NormedSpace ℝ (Act Ω) := (measurableActs Ω).normedSpace

def actOf (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ w, ‖f w‖ ≤ C) : Act Ω :=
  ⟨@ofNormedAddCommGroupDiscrete Ω ℝ ⊥ (discreteTopology_bot Ω) _ f C hC, hf⟩

def constant (Ω : Type*) [MeasurableSpace Ω] (t : ℝ) : Act Ω :=
  ⟨const Ω t, measurable_const⟩

def TAdd (T : (Ω → ℝ) → (Ω → ℝ) → Prop) (I : Act Ω → ℝ) : Prop :=
  ∀ X Y : Act Ω, T X.val Y.val → I (X+Y) = I X + I Y

def ActMonotone (I : Act Ω → ℝ) : Prop :=
  ∀ ⦃X Y : Act Ω⦄, (∀ w, X.val w ≤ Y.val w) → I X ≤ I Y

def Simple (X : Act Ω) : Prop := (range (X.val : Ω → ℝ)).Finite

@[simp] lemma constant_value (t : ℝ) (w : Ω) : (constant Ω t).val w = t := rfl
@[simp] lemma add_value (X Y : Act Ω) (w : Ω) : (X+Y).val w = X.val w + Y.val w := rfl
@[simp] lemma simple_const (t : ℝ) : Simple (constant Ω t) :=
  (finite_singleton t).subset (by rintro _ ⟨w,rfl⟩; simp)

lemma simple_additive {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : LPDEA.D448.Tcl T)
    {I : Act Ω → ℝ} (hI : TAdd T I) (X Y : Act Ω) (hX : Simple X) (hY : Simple Y) :
    I (X+Y) = I X + I Y := by
  classical
  let f (w : Ω) := (X.val w,Y.val w)
  let A := range f
  have hA : A.Finite := (hX.prod hY).subset (by rintro _ ⟨w,rfl⟩; exact ⟨mem_range_self w,mem_range_self w⟩)
  let : Fintype A := hA.fintype
  let q (w : Ω) : A := ⟨f w,mem_range_self w⟩
  have hq : Function.Surjective q := by
    rintro ⟨z,w,rfl⟩
    exact ⟨w,rfl⟩
  have hf : Measurable f := X.property.prodMk Y.property
  have hqm : Measurable q := hf.subtype_mk
  let push (z : A → ℝ) : Act Ω :=
    actOf (z ∘ q) ((measurable_of_finite z).comp hqm)
      (∑ a : A, ‖z a‖) (fun w => Finset.single_le_sum (fun a _ => norm_nonneg (z a)) (Finset.mem_univ (q w)))
  let J (z : A → ℝ) : ℝ := I (push z)
  have he (z t : A → ℝ) : push (z+t) = push z + push t := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext; intro w
    rfl
  have hj : ∀ z t, J (z+t) = J z + J t := by
    rcases hT with hmin | hmax
    · apply LPDEA.D448.lemmaA_Tmin_additive J
      intro z t ht
      change I (push (z+t)) = _
      rw [he]
      apply hI _ _ (hmin _ _ ?_)
      intro w
      exact (ht (q w)).imp (fun h w' => h (q w')) (fun h w' => h (q w'))
    · apply LPDEA.D448.lemmaA_Tmax_additive J
      intro z t ht
      change I (push (z+t)) = _
      rw [he]
      apply hI _ _ (hmax _ _ ?_)
      intro w
      exact (ht (q w)).imp (fun h w' => h (q w')) (fun h w' => h (q w'))
  let x (a : A) := a.val.1
  let y (a : A) := a.val.2
  have ex : push x = X := by apply Subtype.ext; ext w; rfl
  have ey : push y = Y := by apply Subtype.ext; ext w; rfl
  have h := hj x y
  change I (push (x+y)) = I (push x) + I (push y) at h
  rwa [he,ex,ey] at h

theorem finite_additive [Finite Ω] {T : (Ω → ℝ) → (Ω → ℝ) → Prop}
    (hT : LPDEA.D448.Tcl T) {I : Act Ω → ℝ} (hI : TAdd T I) (X Y : Act Ω) :
    I (X+Y) = I X + I Y :=
  simple_additive hT hI X Y (finite_range _) (finite_range _)

lemma approximate_simple (X : Act Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Act Ω, dist Y X < ε ∧ Simple Y ∧
      ((∀ w, 0 ≤ X.val w) → ∀ w, 0 ≤ Y.val w) := by
  let d := ε/2
  have hd : 0 < d := by dsimp [d]; positivity
  let g (w : Ω) := ⌊X.val w / d⌋
  let f (w : Ω) := (g w : ℝ)*d
  have hgm : Measurable g := (X.property.div_const d).floor
  have hfm : Measurable f := ((measurable_of_countable (fun z : ℤ => (z:ℝ))).comp hgm).mul_const _
  have hb (w : Ω) : |X.val w| ≤ ‖X‖ := X.val.norm_coe_le_norm w
  have herr (w : Ω) : |f w - X.val w| ≤ d := by
    rw [abs_le]
    have hl := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (X.val w / d))
    have hu := (le_div_iff₀ hd).mp (Int.floor_le (X.val w / d))
    change (↑(g w) + 1) * d > X.val w at hl
    change (↑(g w) : ℝ) * d ≤ X.val w at hu
    dsimp only [f]
    constructor <;> nlinarith
  have hbound (w : Ω) : ‖f w‖ ≤ ‖X‖+d := by
    rw [Real.norm_eq_abs, show f w = (f w-X.val w)+X.val w by ring]
    exact (abs_add_le ..).trans (by linarith [hb w,herr w])
  let Y := actOf f hfm _ hbound
  have hgfin : (range g).Finite := by
    apply (finite_Icc (⌊-‖X‖ / d⌋ : ℤ) ⌊‖X‖ / d⌋).subset
    rintro _ ⟨w,rfl⟩
    have hh := abs_le.mp (hb w)
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hh.1 hd.le),
      Int.floor_mono (div_le_div_of_nonneg_right hh.2 hd.le)⟩
  refine ⟨Y, ?_, ?_, ?_⟩
  · have hynorm : ‖Y-X‖ ≤ d := (BoundedContinuousFunction.norm_le hd.le).mpr herr
    rw [dist_eq_norm]
    exact hynorm.trans_lt (by dsimp [d]; linarith)
  · change (range f).Finite
    apply (hgfin.image (fun z : ℤ => (z:ℝ)*d)).subset
    rintro _ ⟨w,rfl⟩
    exact ⟨g w,mem_range_self w,rfl⟩
  · intro hn w
    change 0 ≤ (g w : ℝ) * d
    have hg : 0 ≤ g w := Int.floor_nonneg.mpr (div_nonneg (hn w) hd.le)
    exact mul_nonneg (by exact_mod_cast hg) hd.le

lemma dense_simple : Dense {X : Act Ω | Simple X} :=
  Metric.dense_iff.mpr (fun X ε hε => by
    obtain ⟨Y,hY,hs,_⟩ := approximate_simple X hε
    exact ⟨Y,hY,hs⟩)

lemma const_add (s t : ℝ) : constant Ω (s+t) = constant Ω s + constant Ω t := by
  apply Subtype.ext
  ext w
  rfl

lemma continuous_of_monotone {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : LPDEA.D448.Tcl T)
    {I : Act Ω → ℝ} (hI : TAdd T I) (hm : ActMonotone I) : Continuous I := by
  let c : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => I (constant Ω t)) (fun s t => by
    rw [const_add]
    exact simple_additive hT hI _ _ (simple_const _) (simple_const _))
  have cm : Monotone c := fun s t hst => hm (fun _ => hst)
  have cc := MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable c cm.measurable
  have clim (t : ℝ) : c t = t * c 1 := by
    have he := map_real_smul c cc t (1:ℝ)
    simpa [smul_eq_mul] using he
  have hshift (X : Act Ω) (t : ℝ) : I (X+constant Ω t) = I X + c t := by
    apply hI
    rcases hT with h | h
    · exact h _ _ (fun _ => Or.inr fun _ => le_rfl)
    · exact h _ _ (fun _ => Or.inr fun _ => le_rfl)
  let C : ℝ≥0 := ⟨|c 1|,abs_nonneg _⟩
  have lip : LipschitzWith C I := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    let d := ‖X-Y‖
    have hp (w : Ω) : |X.val w-Y.val w| ≤ d := (X-Y).val.norm_coe_le_norm w
    have hXY := hm (X := X) (Y := Y+constant Ω d) (fun w => by
      rw [add_value,constant_value]
      have := (abs_le.mp (hp w)).2
      linarith)
    have hYX := hm (X := Y) (Y := X+constant Ω d) (fun w => by
      rw [add_value,constant_value]
      have := (abs_le.mp (hp w)).1
      linarith)
    rw [hshift,clim] at hXY hYX
    rw [Real.dist_eq, dist_eq_norm]
    change |I X-I Y| ≤ |c 1| * d
    rw [abs_le]
    have hb := mul_le_mul_of_nonneg_right (le_abs_self (c 1)) (norm_nonneg (X-Y))
    constructor <;> linarith
  exact lip.continuous

theorem linear_of_continuous_or_monotone {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : LPDEA.D448.Tcl T)
    {I : Act Ω → ℝ} (hI : TAdd T I) (h : Continuous I ∨ ActMonotone I) :
    ∃ L : Act Ω →L[ℝ] ℝ, (L : Act Ω → ℝ) = I := by
  have hc := h.elim id (continuous_of_monotone hT hI)
  have ha : ∀ X Y, I (X+Y) = I X+I Y := by
    have extend {F G : Act Ω → ℝ} (hf : Continuous F) (hg : Continuous G)
        (hs : ∀ X, Simple X → F X = G X) (Z : Act Ω) : F Z = G Z := by
      have hclosed := isClosed_eq hf hg
      exact hclosed.closure_subset_iff.mpr hs (dense_simple Z)
    intro X Y
    have hX (Z : Act Ω) (hz : Simple Z) : I (Z+Y) = I Z+I Y :=
      extend (F := fun W => I (Z+W)) (G := fun W => I Z+I W)
        (hc.comp (continuous_const.add continuous_id)) (continuous_const.add hc)
        (fun W hw => simple_additive hT hI Z W hz hw) Y
    exact extend (F := fun Z => I (Z+Y)) (G := fun Z => I Z+I Y)
      (hc.comp (continuous_id.add continuous_const)) (hc.add continuous_const) hX X
  let A := AddMonoidHom.mk' I ha
  exact ⟨A.toRealLinearMap hc, by ext X; rfl⟩

abbrev Event (Ω : Type*) [MeasurableSpace Ω] := {s : Set Ω // MeasurableSet s}

/-- A finitely additive real-valued probability on the given sigma algebra. -/
structure Probability (Ω : Type*) [MeasurableSpace Ω] where
  mass : Event Ω → ℝ
  nonnegative : ∀ s, 0 ≤ mass s
  normalized : mass ⟨univ,MeasurableSet.univ⟩ = 1
  additive : ∀ (s t : Event Ω), Disjoint s.val t.val →
    mass ⟨s.val ∪ t.val,s.property.union t.property⟩ = mass s + mass t

def indicatorAct (s : Event Ω) : Act Ω :=
  actOf (s.val.indicator (fun _ => 1)) (measurable_const.indicator s.property) 1
    (fun w => by classical by_cases hw : w ∈ s.val <;> simp [hw])

lemma indicator_union (s t : Event Ω) (h : Disjoint s.val t.val) :
    indicatorAct ⟨s.val ∪ t.val,s.property.union t.property⟩ =
      indicatorAct s + indicatorAct t := by
  classical
  apply Subtype.ext
  ext w
  change (s.val ∪ t.val).indicator (fun _ => (1:ℝ)) w =
    s.val.indicator (fun _ => (1:ℝ)) w + t.val.indicator (fun _ => (1:ℝ)) w
  by_cases hs : w ∈ s.val <;> by_cases ht : w ∈ t.val
  · exact (Set.disjoint_left.mp h hs ht).elim
  · simp [hs,ht]
  · simp [hs,ht]
  · simp [hs,ht]

lemma indicator_univ : indicatorAct (Ω := Ω) ⟨univ,MeasurableSet.univ⟩ = constant Ω 1 := by
  apply Subtype.ext
  ext w
  exact Set.indicator_of_mem (mem_univ w) (fun _ => (1:ℝ))

/-- Expected value as the continuous linear extension of event probabilities.
The simple-act sum and uniqueness of this extension are checked below.
-/
def Represents (P : Probability Ω) (I : Act Ω → ℝ) : Prop :=
  ∃ L : Act Ω →L[ℝ] ℝ, (L : Act Ω → ℝ) = I ∧
    ∀ s : Event Ω, L (indicatorAct s) = P.mass s

def fiber (X : Act Ω) (t : ℝ) : Event Ω :=
  ⟨{w | X.val w = t}, X.property (measurableSet_singleton t)⟩

lemma simple_decompose {X : Act Ω} (hX : Simple X) :
    X = ∑ t ∈ hX.toFinset, t • indicatorAct (fiber X t) := by
  classical
  apply Subtype.ext
  ext w
  have he (t : ℝ) : ((t • indicatorAct (fiber X t) : Act Ω).val w) =
      if X.val w = t then t else 0 := by
    change t * ({z | X.val z = t} : Set Ω).indicator (fun _ => (1:ℝ)) w = _
    by_cases hw : X.val w = t <;> simp [hw]
  rw [Submodule.coe_sum, BoundedContinuousFunction.sum_apply]
  simp only [he]
  rw [Finset.sum_eq_single (X.val w)]
  · simp
  · intro t _ hne
    simp [Ne.symm hne]
  · simp [hX.mem_toFinset]

theorem simple_expectation {P : Probability Ω} {I : Act Ω → ℝ} (h : Represents P I)
    {X : Act Ω} (hX : Simple X) :
    I X = ∑ t ∈ hX.toFinset, t * P.mass (fiber X t) := by
  obtain ⟨L,rfl,hL⟩ := h
  conv_lhs => rw [simple_decompose hX]
  simp [map_sum, map_smul, smul_eq_mul, hL]

theorem expectation_unique {P : Probability Ω} {I J : Act Ω → ℝ}
    (hi : Represents P I) (hj : Represents P J) : I = J := by
  have hc : IsClosed {X | I X = J X} := by
    obtain ⟨L,rfl,_⟩ := hi
    obtain ⟨M,rfl,_⟩ := hj
    exact isClosed_eq L.continuous M.continuous
  funext X
  apply hc.closure_subset_iff.mpr _ (dense_simple X)
  intro Y hY
  exact (simple_expectation hi hY).trans (simple_expectation hj hY).symm

lemma nonnegative_of_represents {P : Probability Ω} {I : Act Ω → ℝ}
    (h : Represents P I) {X : Act Ω} (hx : ∀ w, 0 ≤ X.val w) : 0 ≤ I X := by
  have hc : Continuous I := by
    obtain ⟨L,rfl,_⟩ := h
    exact L.continuous
  suffices hh : X ∈ closure {Y : Act Ω | Simple Y ∧ ∀ w, 0 ≤ Y.val w} by
    apply (isClosed_le continuous_const hc).closure_subset_iff.mpr _ hh
    rintro Y ⟨hs,hn⟩
    rw [Set.mem_ofPred_eq, simple_expectation h hs]
    apply Finset.sum_nonneg
    intro t ht
    obtain ⟨w,rfl⟩ := hs.mem_toFinset.mp ht
    exact mul_nonneg (hn w) (P.nonnegative _)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨Y,hY,hs,hn⟩ := approximate_simple X hε
  exact ⟨Y,⟨hs,hn hx⟩,by simpa [dist_comm] using hY⟩

theorem expectation_iff {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : LPDEA.D448.Tcl T)
    (I : Act Ω → ℝ) :
    (∃! P : Probability Ω, Represents P I) ↔
      I (constant Ω 1) = 1 ∧ ActMonotone I ∧ TAdd T I := by
  constructor
  · rintro ⟨P,hP,_⟩
    obtain ⟨L,rfl,hL⟩ := hP
    refine ⟨?_,?_,fun X Y _ => L.map_add X Y⟩
    · rw [← indicator_univ, hL]
      exact P.normalized
    · intro X Y hXY
      have hh := nonnegative_of_represents (I := L) ⟨L,rfl,hL⟩
        (X := Y-X) (fun w => sub_nonneg.mpr (hXY w))
      rwa [L.map_sub,sub_nonneg] at hh
  · rintro ⟨hn,hm,ha⟩
    obtain ⟨L,rfl⟩ := linear_of_continuous_or_monotone hT ha (Or.inr hm)
    let P : Probability Ω :=
      ⟨fun s => L (indicatorAct s), fun s => by
        rw [← L.map_zero]
        apply hm
        intro w
        change 0 ≤ s.val.indicator (fun _ => (1:ℝ)) w
        classical
        by_cases hw : w ∈ s.val <;> simp [hw],
      by rwa [indicator_univ], fun s t hd => by rw [indicator_union s t hd,map_add]⟩
    refine ⟨P,⟨L,rfl,fun _ => rfl⟩,?_⟩
    rintro Q ⟨M,hM,hQ⟩
    have he : Q.mass = P.mass := by
      funext s
      rw [← hQ, hM]
    cases Q
    dsimp [P] at he ⊢
    congr

end RduThmB

#print axioms RduThmB.finite_additive
#print axioms RduThmB.linear_of_continuous_or_monotone

#print axioms RduThmB.simple_expectation
#print axioms RduThmB.expectation_unique
#print axioms RduThmB.expectation_iff
