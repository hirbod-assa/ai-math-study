/-
# rm:pool:thm — realisation (Lemma rmP:pool:real(b)) and the test family: proof of `Rich`

Setting: `Scen2 μ S` = probability space, *atomless in the sense of the document*
(`EqAtomless.Atomless`: every event of positive probability has a measurable subset of strictly
smaller positive probability), scenarios `S j` measurable, pairwise disjoint, covering, of
positive probability.

(The structure `RMPoolProb.Scen` of `PoolProb.lean` uses Mathlib's `NoAtoms μ`, which only says
that singletons are null; that is weaker than atomless when the σ-algebra is small, and `Rich`
cannot be derived from it.  See the report.)

Construction.  Each `P_j = μ[·|S j]` is atomless, so by `AtomlessUniform.realise_atomless` it
carries a random element `V_j : Ω → Fin 4 × (ℕ → Bool)` with law `τ_j ⊗ β`, `β` the law of an
i.i.d. sequence of fair coins and `τ_j` a prescribed law of the type.  The `V_j` are glued along
the scenarios.  With `hv` the value table
  type 0 ↦ 0,  type 1 ↦ 1,  type 2 ↦ 1/2,  type 3 ↦ 3/4 (heads) or 1/4 (tails),
the sequence is `L_n = hv(type, n-th coin)`; given the type (the finite-valued `Z_j`), the `L_n`
are i.i.d. under every `P_j`.  The type laws are those of Definition rmP:pool:M and the survival
tables of Lemma rmP:pool:identity are computed exactly.
-/
import PoolProb
import AtomlessUniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace RMPoolRich

open RMPoolReal RMPoolProb

/-! ### The coin sequence -/

/-- the fair coin -/
def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance coin_prob : IsProbabilityMeasure coin := ⟨by
  rw [coin, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    one_add_one_eq_two, smul_eq_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

lemma coin_singleton (a : Bool) : coin.real {a} = 1 / 2 := by
  have h : coin {a} = 2⁻¹ := by
    cases a <;> simp [coin, Measure.dirac_apply]
  rw [measureReal_def, h]
  simp

/-- real measure on a finite type as a sum over points -/
lemma real_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] (A : Set α) [DecidablePred (· ∈ A)] :
    ν.real A = ∑ a, if a ∈ A then ν.real {a} else 0 := by
  rw [← Finset.sum_filter, sum_measureReal_singleton]
  congr 1
  ext a; simp

lemma coin_real (A : Set Bool) [DecidablePred (· ∈ A)] : coin.real A = ∑ a, if a ∈ A then (1/2 : ℝ) else 0 := by
  rw [real_eq_sum]
  simp_rw [coin_singleton]

lemma coin2_real (A : Set (Bool × Bool)) [DecidablePred (· ∈ A)] :
    (coin.prod coin).real A = ∑ q, if q ∈ A then (1/4 : ℝ) else 0 := by
  rw [real_eq_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a, c⟩ _
  have : (coin.prod coin).real {(a, c)} = 1 / 4 := by
    rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, coin_singleton, coin_singleton]
    norm_num
  rw [this]

/-- the law of an i.i.d. sequence of fair coins -/
def β : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => coin)

instance β_prob : IsProbabilityMeasure β := by unfold β; infer_instance

lemma β_one (A : Set Bool) : β.real {b | b 0 ∈ A} = coin.real A := by
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => coin) 0
  rw [measureReal_def, measureReal_def]
  congr 1
  conv_rhs => rw [← h]
  rw [Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.of_discrete)]
  rfl

lemma β_two (A : Set (Bool × Bool)) : β.real {b | (b 0, b 1) ∈ A} = (coin.prod coin).real A := by
  have h := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => coin) (i := 0) (j := 1)
    (by norm_num)
  rw [measureReal_def, measureReal_def]
  congr 1
  conv_rhs => rw [← h]
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.of_discrete)]
  rfl

/-! ### Laws of the type -/

/-- the law on the four types with weights `p` -/
def typeLaw (p : Fin 4 → ℝ) : Measure (Fin 4) := ∑ t, ENNReal.ofReal (p t) • Measure.dirac t

lemma typeLaw_singleton (p : Fin 4 → ℝ) (t : Fin 4) : typeLaw p {t} = ENNReal.ofReal (p t) := by
  simp [typeLaw, Measure.dirac_apply, Set.indicator_apply, Finset.sum_ite_eq]

lemma typeLaw_prob {p : Fin 4 → ℝ} (h0 : ∀ t, 0 ≤ p t) (h1 : ∑ t, p t = 1) :
    IsProbabilityMeasure (typeLaw p) := ⟨by
  simp only [typeLaw, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => h0 t), h1, ENNReal.ofReal_one]⟩

lemma typeLaw_real {p : Fin 4 → ℝ} (h0 : ∀ t, 0 ≤ p t) (t : Fin 4) :
    (typeLaw p).real {t} = p t := by
  rw [measureReal_def, typeLaw_singleton, ENNReal.toReal_ofReal (h0 t)]

/-! ### A sequence built from a type and coins -/

/-- value table -/
def hv (t : Fin 4) (b : Bool) : ℝ :=
  if t = 0 then 0 else if t = 1 then 1 else if t = 2 then 1 / 2 else if b then 3 / 4 else 1 / 4

lemma hv_mem (t : Fin 4) (b : Bool) : hv t b ∈ Icc (0:ℝ) 1 := by
  unfold hv
  split_ifs <;> constructor <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the sequence attached to a random element `V = (type, coins)` -/
def Lseq (V : Ω → Fin 4 × (ℕ → Bool)) (n : ℕ) : Ω → ℝ := fun ω => hv (V ω).1 ((V ω).2 n)

lemma Lseq_measurable {V : Ω → Fin 4 × (ℕ → Bool)} (hV : Measurable V) (n : ℕ) :
    Measurable (Lseq V n) := by
  have h1 : Measurable (fun ω => ((V ω).1, (V ω).2 n)) :=
    (measurable_fst.comp hV).prodMk ((measurable_pi_apply n).comp (measurable_snd.comp hV))
  exact (measurable_of_finite (fun q : Fin 4 × Bool => hv q.1 q.2)).comp h1

section generic

variable (ν : Measure Ω) [IsProbabilityMeasure ν] {V : Ω → Fin 4 × (ℕ → Bool)}
  (hV : Measurable V) {τ : Measure (Fin 4)} [IsProbabilityMeasure τ]
  (hmap : ν.map V = τ.prod β)

include hV hmap

lemma real_event {E : Set (Fin 4 × (ℕ → Bool))} (hE : MeasurableSet E) :
    ν.real {ω | V ω ∈ E} = ∑ t, τ.real {t} * β.real (Prod.mk t ⁻¹' E) := by
  have h1 : ν.real {ω | V ω ∈ E} = (τ.prod β).real E := by
    rw [measureReal_def, measureReal_def, ← hmap, Measure.map_apply hV hE]
    rfl
  have hU : E = ⋃ t ∈ (Finset.univ : Finset (Fin 4)), ({t} : Set (Fin 4)) ×ˢ (Prod.mk t ⁻¹' E) := by
    ext ⟨t, b⟩
    simp
  rw [h1]
  conv_lhs => rw [hU]
  rw [measureReal_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro t _
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  · intro t _ t' _ htt
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨h1, _⟩ ⟨h2, _⟩
    exact htt ((Set.mem_singleton_iff.1 h1).symm.trans (Set.mem_singleton_iff.1 h2))
  · intro t _
    exact (measurableSet_singleton t).prod (measurable_prodMk_left hE)

lemma surv_one (z : ℝ) :
    ν.real {ω | z < Lseq V 0 ω} =
      ∑ t, τ.real {t} * ∑ a, if z < hv t a then (1/2 : ℝ) else 0 := by
  have hE : MeasurableSet {q : Fin 4 × (ℕ → Bool) | z < hv q.1 (q.2 0)} := by
    have h1 : Measurable (fun q : Fin 4 × (ℕ → Bool) => (q.1, q.2 0)) := by fun_prop
    exact measurableSet_lt measurable_const
      ((measurable_of_finite (fun q : Fin 4 × Bool => hv q.1 q.2)).comp h1)
  have h := real_event ν hV hmap hE
  rw [show {ω | z < Lseq V 0 ω} = {ω | V ω ∈ {q : Fin 4 × (ℕ → Bool) | z < hv q.1 (q.2 0)}}
    from rfl, h]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  have h2 := β_one {a | z < hv t a}
  rw [coin_real] at h2
  exact h2

lemma surv_two (z : ℝ) :
    ν.real {ω | z < (Lseq V 0 ω + Lseq V 1 ω) / 2} =
      ∑ t, τ.real {t} * ∑ q : Bool × Bool, if z < (hv t q.1 + hv t q.2) / 2 then (1/4 : ℝ) else 0 := by
  have hE : MeasurableSet {q : Fin 4 × (ℕ → Bool) | z < (hv q.1 (q.2 0) + hv q.1 (q.2 1)) / 2} := by
    have h1 : Measurable (fun q : Fin 4 × (ℕ → Bool) => (q.1, q.2 0, q.2 1)) := by fun_prop
    exact measurableSet_lt measurable_const
      ((measurable_of_finite (fun q : Fin 4 × Bool × Bool =>
        (hv q.1 q.2.1 + hv q.1 q.2.2) / 2)).comp h1)
  have h := real_event ν hV hmap hE
  rw [show {ω | z < (Lseq V 0 ω + Lseq V 1 ω) / 2} =
    {ω | V ω ∈ {q : Fin 4 × (ℕ → Bool) | z < (hv q.1 (q.2 0) + hv q.1 (q.2 1)) / 2}} from rfl, h]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  have h2 := β_two {q | z < (hv t q.1 + hv t q.2) / 2}
  rw [coin2_real] at h2
  exact h2

/-- Given the type, the sequence is i.i.d. -/
lemma cond_iid (c : Fin 4) (h0 : ν ((fun ω => (V ω).1) ⁻¹' {c}) ≠ 0) :
    iIndepFun (Lseq V) (cond ν ((fun ω => (V ω).1) ⁻¹' {c})) ∧
    ∀ n, IdentDistrib (Lseq V n) (Lseq V 0) (cond ν ((fun ω => (V ω).1) ⁻¹' {c}))
      (cond ν ((fun ω => (V ω).1) ⁻¹' {c})) := by
  set Tc := (fun ω => (V ω).1) ⁻¹' {c} with hTc
  have hTm : MeasurableSet Tc := (measurable_fst.comp hV) (measurableSet_singleton c)
  have hQ : IsProbabilityMeasure (cond ν Tc) := cond_isProbabilityMeasure h0
  have hBm : Measurable (fun ω => (V ω).2) := measurable_snd.comp hV
  have hprod : ∀ F : Set (ℕ → Bool), MeasurableSet F →
      ν (Tc ∩ (fun ω => (V ω).2) ⁻¹' F) = τ {c} * β F := by
    intro F hF
    have : Tc ∩ (fun ω => (V ω).2) ⁻¹' F = V ⁻¹' (({c} : Set (Fin 4)) ×ˢ F) := by
      ext ω; simp [hTc]
    rw [this, ← Measure.map_apply hV ((measurableSet_singleton c).prod hF), hmap,
      Measure.prod_prod]
  have hτc : ν Tc = τ {c} := by
    have := hprod univ MeasurableSet.univ
    rw [preimage_univ, inter_univ, measure_univ, mul_one] at this
    exact this
  have hτ0 : τ {c} ≠ 0 := by rw [← hτc]; exact h0
  have hmapB : (cond ν Tc).map (fun ω => (V ω).2) = β := by
    ext F hF
    rw [Measure.map_apply hBm hF, cond_apply hTm, hprod F hF, hτc, ← mul_assoc,
      ENNReal.inv_mul_cancel hτ0 (measure_ne_top _ _), one_mul]
  have hcoord : ∀ n, (cond ν Tc).map (fun ω => (V ω).2 n) = coin := by
    intro n
    have : (fun ω => (V ω).2 n) = (fun b : ℕ → Bool => b n) ∘ (fun ω => (V ω).2) := rfl
    rw [this, ← Measure.map_map (measurable_pi_apply n) hBm, hmapB]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => coin) n
  have hindB : iIndepFun (fun (n : ℕ) (ω : Ω) => (V ω).2 n) (cond ν Tc) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun (n : ℕ) (ω : Ω) => (V ω).2 n)
      (fun n => (measurable_pi_apply n).comp hBm)]
    simp_rw [hcoord]
    exact hmapB
  have hae : ∀ n, Lseq V n =ᵐ[cond ν Tc] (hv c) ∘ (fun ω => (V ω).2 n) := by
    intro n
    filter_upwards [ae_cond_mem hTm] with ω hω
    have : (V ω).1 = c := hω
    simp [Lseq, this]
  have hind' : iIndepFun (fun n => (hv c) ∘ (fun ω => (V ω).2 n)) (cond ν Tc) :=
    hindB.comp (fun _ => hv c) (fun _ => measurable_of_finite _)
  refine ⟨(iIndepFun_congr hae).2 hind', fun n => ?_⟩
  have hmapL : ∀ n, (cond ν Tc).map (Lseq V n) = coin.map (hv c) := by
    intro n
    rw [Measure.map_congr (hae n), ← Measure.map_map (f := fun ω => (V ω).2 n) (g := hv c)
      (measurable_of_finite _) ((measurable_pi_apply n).comp hBm), hcoord]
  exact ⟨(Lseq_measurable hV n).aemeasurable, (Lseq_measurable hV 0).aemeasurable,
    (hmapL n).trans (hmapL 0).symm⟩

end generic

/-! ### Scenario spaces that are atomless in the document's sense -/

/-- Atomless probability space with `s` scenarios.  The field `atomless` is, verbatim, the
definition `EqAtomless.Atomless μ` (see `Scen2.atomless'`). -/
structure Scen2 (μ : Measure Ω) {s : ℕ} (S : Fin s → Set Ω) : Prop where
  prob : IsProbabilityMeasure μ
  atomless : ∀ A : Set Ω, MeasurableSet A → 0 < μ.real A →
    ∃ B ⊆ A, MeasurableSet B ∧ 0 < μ.real B ∧ μ.real B < μ.real A
  meas : ∀ j, MeasurableSet (S j)
  disj : Pairwise (fun a b => Disjoint (S a) (S b))
  cover : ⋃ j, S j = univ
  pos : ∀ j, μ (S j) ≠ 0

variable {s : ℕ} {μ : Measure Ω} {S : Fin s → Set Ω}

lemma Scen2.atomless' (h : Scen2 μ S) : haveI := h.prob; EqAtomless.Atomless μ := h.atomless

lemma Scen2.condProb (h : Scen2 μ S) (j : Fin s) : IsProbabilityMeasure (cond μ (S j)) := by
  have := h.prob
  exact cond_isProbabilityMeasure (h.pos j)

lemma cond_real (μ : Measure Ω) [IsFiniteMeasure μ] {B : Set Ω} (hB : MeasurableSet B)
    (A : Set Ω) : (cond μ B).real A = (μ.real B)⁻¹ * μ.real (B ∩ A) := by
  simp only [measureReal_def]
  rw [cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Each scenario law is atomless. -/
lemma Scen2.cond_atomless (h : Scen2 μ S) (j : Fin s) :
    haveI := h.condProb j; EqAtomless.Atomless (cond μ (S j)) := by
  have := h.prob
  have := h.condProb j
  intro A hA hpos
  have hSpos : 0 < μ.real (S j) := ENNReal.toReal_pos (h.pos j) (measure_ne_top _ _)
  rw [cond_real μ (h.meas j)] at hpos
  have hpos' : 0 < μ.real (S j ∩ A) := by
    by_contra hc
    push Not at hc
    have h0 : μ.real (S j ∩ A) = 0 := le_antisymm hc measureReal_nonneg
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨B, hBsub, hBm, hB0, hBlt⟩ := h.atomless (S j ∩ A) ((h.meas j).inter hA) hpos'
  refine ⟨B, fun ω hω => (hBsub hω).2, hBm, ?_, ?_⟩
  · rw [cond_real μ (h.meas j), inter_eq_right.2 (fun ω hω => (hBsub hω).1)]
    positivity
  · rw [cond_real μ (h.meas j), cond_real μ (h.meas j),
      inter_eq_right.2 (fun ω hω => (hBsub hω).1)]
    exact mul_lt_mul_of_pos_left hBlt (inv_pos.2 hSpos)

/-- Lemma rmP:pool:real: a random element with prescribed law under every scenario. -/
lemma exists_glue (h : Scen2 μ S) (τ : Fin s → Measure (Fin 4))
    (hτ : ∀ j, IsProbabilityMeasure (τ j)) :
    ∃ V : Ω → Fin 4 × (ℕ → Bool), Measurable V ∧ ∀ j, (cond μ (S j)).map V = (τ j).prod β := by
  have hex : ∀ j, ∃ Vj : Ω → Fin 4 × (ℕ → Bool), Measurable Vj ∧
      (cond μ (S j)).map Vj = (τ j).prod β := by
    intro j
    have := h.condProb j
    have := hτ j
    exact AtomlessUniform.realise_atomless (h.cond_atomless j) ((τ j).prod β)
  choose V' hV'm hV'map using hex
  have hidx : ∀ ω, ∃ j, ω ∈ S j := by
    intro ω
    have : ω ∈ ⋃ j, S j := by rw [h.cover]; trivial
    exact mem_iUnion.1 this
  choose idx hidx using hidx
  have hidx_eq : ∀ ω j, ω ∈ S j → idx ω = j := by
    intro ω j hj
    by_contra hne
    exact Set.disjoint_left.1 (h.disj hne) (hidx ω) hj
  refine ⟨fun ω => V' (idx ω) ω, ?_, ?_⟩
  · intro E hE
    have : (fun ω => V' (idx ω) ω) ⁻¹' E = ⋃ j, (S j ∩ V' j ⁻¹' E) := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      constructor
      · intro hω; exact ⟨idx ω, hidx ω, hω⟩
      · rintro ⟨j, hj, hω⟩; rw [hidx_eq ω j hj]; exact hω
    rw [this]
    exact MeasurableSet.iUnion (fun j => (h.meas j).inter (hV'm j hE))
  · intro j
    rw [← hV'map j]
    apply Measure.map_congr
    filter_upwards [ae_cond_mem (h.meas j)] with ω hω
    rw [hidx_eq ω j hω]

/-! ### The test family of Definition rmP:pool:M -/

/-- type weights of the test family `M(x,k,i,η,δ)` under scenario `j` -/
def pw (x : Fin s → ℝ) (k i : Fin s) (η δ : ℝ) (j : Fin s) (t : Fin 4) : ℝ :=
  if j = k then
    (if t = 0 then 1 - x k - 2 * η else if t = 1 then x k - 2 * η else if t = 2 then 0
      else 4 * η)
  else if j = i then
    (if t = 0 then 1 - x i - δ else if t = 1 then x i else if t = 2 then δ else 0)
  else (if t = 0 then 1 - x j else if t = 1 then x j else 0)

lemma pw_nonneg {x : Fin s → ℝ} (hx : InCube x) {k i : Fin s} {η δ : ℝ} (hη : 0 < η)
    (hb : 2 * η ≤ min (x k) (1 - x k)) (hδ : 0 ≤ δ) (hxi : x i + δ ≤ 1) (j : Fin s)
    (t : Fin 4) : 0 ≤ pw x k i η δ j t := by
  obtain ⟨b1, b2⟩ := le_min_iff.1 hb
  have := (hx i).1
  have := (hx j).1
  have := (hx j).2
  unfold pw
  split_ifs <;> linarith

lemma pw_sum (x : Fin s → ℝ) (k i : Fin s) (η δ : ℝ) (j : Fin s) :
    ∑ t, pw x k i η δ j t = 1 := by
  rw [Fin.sum_univ_four]
  unfold pw
  by_cases h1 : j = k
  · simp [h1]; ring
  · by_cases h2 : j = i
    · subst h2
      simp [h1]
      try ring
    · simp [h1, h2]

lemma hv_zero (b : Bool) : hv 0 b = 0 := by simp [hv]
lemma hv_one (b : Bool) : hv 1 b = 1 := by simp [hv]
lemma hv_two (b : Bool) : hv 2 b = 1 / 2 := by simp [hv]
lemma hv_three_true : hv 3 true = 3 / 4 := by simp [hv]
lemma hv_three_false : hv 3 false = 1 / 4 := by simp [hv]

lemma sum1 (q : Fin 4 → ℝ) (z : ℝ) :
    ∑ t, q t * ∑ a, (if z < hv t a then (1/2 : ℝ) else 0) =
      q 0 * (if z < 0 then 1 else 0) + q 1 * (if z < 1 then 1 else 0)
        + q 2 * (if z < 1 / 2 then 1 else 0)
        + q 3 * ((if z < 3 / 4 then 1 / 2 else 0) + (if z < 1 / 4 then 1 / 2 else 0)) := by
  rw [Fin.sum_univ_four]
  simp only [Fintype.sum_bool, hv_zero, hv_one, hv_two, hv_three_true, hv_three_false]
  split_ifs <;> ring

lemma sum2 (q : Fin 4 → ℝ) (z : ℝ) :
    ∑ t, q t * ∑ p : Bool × Bool, (if z < (hv t p.1 + hv t p.2) / 2 then (1/4 : ℝ) else 0) =
      q 0 * (if z < 0 then 1 else 0) + q 1 * (if z < 1 then 1 else 0)
        + q 2 * (if z < 1 / 2 then 1 else 0)
        + q 3 * ((if z < 3 / 4 then 1 / 4 else 0) + (if z < 1 / 2 then 1 / 2 else 0)
            + (if z < 1 / 4 then 1 / 4 else 0)) := by
  rw [Fin.sum_univ_four]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hv_zero, hv_one, hv_two, hv_three_true,
    hv_three_false]
  have e0 : ((0:ℝ) + 0) / 2 = 0 := by norm_num
  have e1 : ((1:ℝ) + 1) / 2 = 1 := by norm_num
  have e2 : ((1:ℝ) / 2 + 1 / 2) / 2 = 1 / 2 := by norm_num
  have e3 : ((3:ℝ) / 4 + 3 / 4) / 2 = 3 / 4 := by norm_num
  have e4 : ((3:ℝ) / 4 + 1 / 4) / 2 = 1 / 2 := by norm_num
  have e5 : ((1:ℝ) / 4 + 3 / 4) / 2 = 1 / 2 := by norm_num
  have e6 : ((1:ℝ) / 4 + 1 / 4) / 2 = 1 / 4 := by norm_num
  rw [e0, e1, e2, e3, e4, e5, e6]
  split_ifs <;> ring

lemma val_eq (x : Fin s → ℝ) {k i : Fin s} (η : ℝ) {δ : ℝ} (hik : i ≠ k ∨ δ = 0) (j : Fin s)
    (c2 c3 : ℝ) :
    pw x k i η δ j 1 + pw x k i η δ j 2 * c2 + pw x k i η δ j 3 * c3 =
      x j + (4 * η * c3 - 2 * η) * e k j + δ * c2 * e i j := by
  unfold pw e
  by_cases hjk : j = k
  · subst hjk
    rcases hik with hik | hδ0
    · simp [Ne.symm hik]
      try ring
    · subst hδ0
      simp
      try ring
  · by_cases hji : j = i
    · subst hji; simp [hjk]
    · simp [hjk, hji]

/-- **`Rich` holds on every scenario space that is atomless in the document's sense.** -/
theorem rich_of_scen2 (h : Scen2 μ S) : Rich μ S := by
  intro x hx k i η δ hη hb hδ hxi hik
  have hp0 := pw_nonneg hx hη hb hδ hxi
  have hp1 := pw_sum x k i η δ
  obtain ⟨V, hVm, hVmap⟩ := exists_glue h (fun j => typeLaw (pw x k i η δ j))
    (fun j => typeLaw_prob (hp0 j) (hp1 j))
  have hpool : pool (Lseq V) 2 = fun ω => (Lseq V 0 ω + Lseq V 1 ω) / 2 := by
    funext ω
    simp [pool, Finset.sum_range_succ]
  have s1 : ∀ j z, surv μ S (Lseq V 0) z j =
      ∑ t, pw x k i η δ j t * ∑ a, (if z < hv t a then (1/2 : ℝ) else 0) := by
    intro j z
    have := h.condProb j
    have := typeLaw_prob (hp0 j) (hp1 j)
    unfold surv
    rw [surv_one (cond μ (S j)) hVm (hVmap j)]
    simp_rw [typeLaw_real (hp0 j)]
  have s2 : ∀ j z, surv μ S (pool (Lseq V) 2) z j =
      ∑ t, pw x k i η δ j t *
        ∑ p : Bool × Bool, (if z < (hv t p.1 + hv t p.2) / 2 then (1/4 : ℝ) else 0) := by
    intro j z
    have := h.condProb j
    have := typeLaw_prob (hp0 j) (hp1 j)
    rw [hpool]
    unfold surv
    rw [surv_two (cond μ (S j)) hVm (hVmap j)]
    simp_rw [typeLaw_real (hp0 j)]
  refine ⟨Lseq V, ⟨fun n => ⟨Lseq_measurable hVm n, fun ω => hv_mem _ _⟩, fun j => ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · have := h.condProb j
    have := typeLaw_prob (hp0 j) (hp1 j)
    exact ⟨4, fun ω => (V ω).1, measurable_fst.comp hVm,
      fun c hc => cond_iid (cond μ (S j)) hVm (hVmap j) c hc⟩
  · intro z hz
    have h0 : ¬ z < 0 := not_lt.2 hz.1
    have h1 : z < 1 := by linarith [hz.2]
    have h2 : z < 1 / 2 := by linarith [hz.2]
    have h3 : z < 3 / 4 := by linarith [hz.2]
    have h4 : z < 1 / 4 := hz.2
    constructor
    · funext j
      rw [s1 j z, sum1]
      simp only [if_neg h0, if_pos h1, if_pos h2, if_pos h3, if_pos h4]
      have := val_eq x η hik j 1 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
    · funext j
      rw [s2 j z, sum2]
      simp only [if_neg h0, if_pos h1, if_pos h2, if_pos h3, if_pos h4]
      have := val_eq x η hik j 1 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
  · intro z hz
    have h0 : ¬ z < 0 := not_lt.2 (by linarith [hz.1])
    have h1 : z < 1 := by linarith [hz.2]
    have h2 : z < 1 / 2 := hz.2
    have h3 : z < 3 / 4 := by linarith [hz.2]
    have h4 : ¬ z < 1 / 4 := not_lt.2 hz.1
    constructor
    · funext j
      rw [s1 j z, sum1]
      simp only [if_neg h0, if_pos h1, if_pos h2, if_pos h3, if_neg h4]
      have := val_eq x η hik j 1 (1 / 2)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
    · funext j
      rw [s2 j z, sum2]
      simp only [if_neg h0, if_pos h1, if_pos h2, if_pos h3, if_neg h4]
      have := val_eq x η hik j 1 (3 / 4)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
  · intro z hz
    have h0 : ¬ z < 0 := not_lt.2 (by linarith [hz.1])
    have h1 : z < 1 := by linarith [hz.2]
    have h2 : ¬ z < 1 / 2 := not_lt.2 hz.1
    have h3 : z < 3 / 4 := hz.2
    have h4 : ¬ z < 1 / 4 := not_lt.2 (by linarith [hz.1])
    constructor
    · funext j
      rw [s1 j z, sum1]
      simp only [if_neg h0, if_pos h1, if_neg h2, if_pos h3, if_neg h4]
      have := val_eq x η hik j 0 (1 / 2)
      linear_combination this
    · funext j
      rw [s2 j z, sum2]
      simp only [if_neg h0, if_pos h1, if_neg h2, if_pos h3, if_neg h4]
      have := val_eq x η hik j 0 (1 / 4)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
  · intro z hz
    have h0 : ¬ z < 0 := not_lt.2 (by linarith [hz.1])
    have h1 : z < 1 := hz.2
    have h2 : ¬ z < 1 / 2 := not_lt.2 (by linarith [hz.1])
    have h3 : ¬ z < 3 / 4 := not_lt.2 hz.1
    have h4 : ¬ z < 1 / 4 := not_lt.2 (by linarith [hz.1])
    constructor
    · funext j
      rw [s1 j z, sum1]
      simp only [if_neg h0, if_pos h1, if_neg h2, if_neg h3, if_neg h4]
      have := val_eq x η hik j 0 0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
    · funext j
      rw [s2 j z, sum2]
      simp only [if_neg h0, if_pos h1, if_neg h2, if_neg h3, if_neg h4]
      have := val_eq x η hik j 0 0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this

end RMPoolRich
