/-
StackCore: definitions of the subsection "Convexity of the utility possibility set" (eq.tex l.211-220)
and the assembly of the stacking construction.

Definitions (checked against eq.tex, "Setting and notation for this subsection"):
* allocation of 1: `IsAlloc (fun _ => 1) Y` (EqBase: measurable, `Y_i ≥ 0`, `Σ Y_i = 1` pointwise);
* generalised weighting (bounded Borel `f : [0,1] → ℝ` with `f(0) = 0`): `IsGenW f`; `f : ℝ → ℝ`
  and only its values on `[0,1]` matter; Borel on `[0,1]` is encoded as measurability of
  `f ∘ clamp01`;
* `ρ_f(Y) = ∫_0^1 f(S_Y)`: EqBase `rho μ f Y = ∫_0^∞ f(S_Y)`, equal to `∫_0^1` as `f(0) = 0`;
* `Δ_n = simplex n`; `H(f_1..f_n) = sup_{p ∈ Δ_n} Σ f_i(p_i) = Hval u`;
  `V(f_1..f_n) = sup_Y Σ ρ_{f_i}(Y_i) = Vval μ u` (sSup over all allocations of 1);
* atomless `P`: `EqAtomless.Atomless μ` (every event of positive probability has a measurable subset
  of strictly intermediate probability); used only for jackpots with prescribed probabilities.

Coverage vectors (levels `s ∈ (0,1]`):
* `covT μ b t Y` (bottom agent `b`, top agent `t`, the others share the block `[Y_b, 1 - Y_t)`);
* `covN μ c Y` (bottom agent `c`, all others share the block `[Y_c, 1)`).
Both are in `Δ_n` (for `covN`: at every level `s < 1`).
-/
import EqBase
import EqAtomless
import StackBlock

open MeasureTheory Set Filter Topology EqBase StackMajor StackBlock

namespace StackCore

/-- the simplex `Δ_n` -/
def simplex (n : ℕ) : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

lemma simplex_mem {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ simplex n) (i : Fin n) :
    p i ∈ Icc (0:ℝ) 1 :=
  ⟨hp.1 i, by rw [← hp.2]; exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)⟩

/-- jackpot scores `Σ_i f_i(p_i)`, `p ∈ Δ_n` -/
def Hset {n : ℕ} (u : Fin n → ℝ → ℝ) : Set ℝ := (fun p => ∑ i, u i (p i)) '' simplex n

/-- `H(f_1,…,f_n) = sup_{p∈Δ_n} Σ_i f_i(p_i)` -/
noncomputable def Hval {n : ℕ} (u : Fin n → ℝ → ℝ) : ℝ := sSup (Hset u)

/-- generalised weighting: bounded Borel on `[0,1]`, `f(0) = 0` -/
structure IsGenW (f : ℝ → ℝ) : Prop where
  meas : Measurable (fun x => f (clamp01 x))
  bdd : ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C
  zero : f 0 = 0

lemma Hset_bdd {n : ℕ} {u : Fin n → ℝ → ℝ} (hu : ∀ i, ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |u i x| ≤ C) :
    BddAbove (Hset u) := by
  choose C hC using hu
  refine ⟨∑ i, C i, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hC i _ (simplex_mem hp i))

lemma simplex_nonempty {n : ℕ} (hn : 0 < n) : (simplex n).Nonempty := by
  refine ⟨fun i => if i = ⟨0, hn⟩ then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp

lemma le_Hval {n : ℕ} {u : Fin n → ℝ → ℝ} (hb : BddAbove (Hset u)) {p : Fin n → ℝ}
    (hp : p ∈ simplex n) : ∑ i, u i (p i) ≤ Hval u := le_csSup hb ⟨p, hp, rfl⟩

section prob
variable {Ω : Type*} [MeasurableSpace Ω]

/-- utility sums of allocations of 1 -/
def Vset (μ : Measure Ω) {n : ℕ} (u : Fin n → ℝ → ℝ) : Set ℝ :=
  (fun Y => ∑ i, rho μ (u i) (Y i)) '' {Y : Fin n → Ω → ℝ | IsAlloc (fun _ => (1:ℝ)) Y}

/-- `V(f_1,…,f_n) = sup_Y Σ_i ρ_{f_i}(Y_i)` over allocations of 1 -/
noncomputable def Vval (μ : Measure Ω) {n : ℕ} (u : Fin n → ℝ → ℝ) : ℝ := sSup (Vset μ u)

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! Allocation sums -/

lemma split1 {n : ℕ} (f : Fin n → ℝ) (b : Fin n) :
    ∑ i, f i = f b + ∑ i ∈ Finset.univ.erase b, f i :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm

lemma split2 {n : ℕ} (f : Fin n → ℝ) {b t : Fin n} (hbt : b ≠ t) :
    ∑ i, f i = f b + f t + ∑ i ∈ (Finset.univ.erase b).erase t, f i := by
  rw [split1 f b, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hbt.symm, Finset.mem_univ t⟩)]
  ring

lemma alloc_le_one {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y)
    (S : Finset (Fin n)) (ω : Ω) : ∑ i ∈ S, Y i ω ≤ 1 := by
  calc ∑ i ∈ S, Y i ω ≤ ∑ i, Y i ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hY.2.1 i ω
    _ = 1 := hY.2.2 ω

lemma alloc_one {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) (i : Fin n)
    (ω : Ω) : Y i ω ≤ 1 := by
  have := alloc_le_one hY {i} ω; simpa using this

lemma mem_lev_lt_one : ∀ᵐ s ∂lev, s ∈ Ioc (0:ℝ) 1 ∧ s < 1 := by
  have h1 : ∀ᵐ s ∂lev, s ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have h2 : ∀ᵐ s ∂lev, s ≠ 1 := by
    refine ae_restrict_of_ae ?_
    have : volume ({1} : Set ℝ) = 0 := Real.volume_singleton
    rw [ae_iff]; simpa using this
  filter_upwards [h1, h2] with s hs hs'
  exact ⟨hs, lt_of_le_of_ne hs.2 hs'⟩

/-- three-way partition of `Ω` by the position of a level relative to `A ≤ B` -/
lemma partition3 {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hAB : ∀ ω, A ω ≤ B ω) (s : ℝ) :
    μ.real {ω | s < A ω} + μ.real {ω | A ω ≤ s ∧ s < B ω} + μ.real {ω | B ω ≤ s} = 1 := by
  have hu : {ω | s < A ω} ∪ {ω | A ω ≤ s ∧ s < B ω} = {ω | s < B ω} := by
    ext ω; simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact lt_of_lt_of_le h (hAB ω)
      · exact h.2
    · intro h
      by_cases h' : s < A ω
      · exact Or.inl h'
      · exact Or.inr ⟨not_lt.1 h', h⟩
  have hd : Disjoint {ω | s < A ω} {ω | A ω ≤ s ∧ s < B ω} :=
    Set.disjoint_left.2 fun ω h1 h2 => by
      simp only [mem_ofPred_eq] at h1 h2; linarith [h2.1]
  have hm2 : MeasurableSet {ω | A ω ≤ s ∧ s < B ω} :=
    (measurableSet_le hA measurable_const).inter (measurableSet_lt measurable_const hB)
  have hc : {ω | B ω ≤ s} = {ω | s < B ω}ᶜ := by ext; simp [not_lt]
  rw [← measureReal_union hd hm2, hu, hc,
    probReal_compl_eq_one_sub (measurableSet_lt measurable_const hB)]
  ring

/-- the shares of a block add up to the probability that the level lies in the block -/
lemma bc_sum {ι : Type*} (Mid : Finset ι) {A B : Ω → ℝ} {W : ι → Ω → ℝ}
    (hh : ∀ j ∈ Mid, BlockHyp A B (W j)) (hA : Measurable A) (hB : Measurable B)
    (hsum : ∀ ω, ∑ j ∈ Mid, W j ω = B ω - A ω) (s : ℝ) :
    ∑ j ∈ Mid, bc μ A B (W j) s = μ.real {ω | A ω ≤ s ∧ s < B ω} := by
  unfold bc
  rw [← integral_finsetSum]
  · have e : (fun ω => ∑ j ∈ Mid, bcF A B (W j) s ω) =
        {ω | A ω ≤ s ∧ s < B ω}.indicator (fun _ => (1:ℝ)) := by
      ext ω
      simp only [bcF, Set.indicator, mem_ofPred_eq]
      by_cases h : A ω ≤ s ∧ s < B ω
      · simp only [h, and_self, if_true]
        rw [← Finset.sum_div, hsum, div_self (by linarith [h.1, h.2])]
      · simp [h]
    have hm : MeasurableSet {ω | A ω ≤ s ∧ s < B ω} :=
      (measurableSet_le hA measurable_const).inter (measurableSet_lt measurable_const hB)
    rw [e, integral_indicator_const _ hm, smul_eq_mul, mul_one]
  · intro j hj
    exact Integrable.of_bound (measurable_bcF (hh j hj) s).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bcF_mem (hh j hj) s ω).1]; exact (bcF_mem (hh j hj) s ω).2)

/-- integrating a pointwise simplex bound -/
lemma integrate_bound {n : ℕ} (u : Fin n → ℝ → ℝ) (φ : Fin n → ℝ → ℝ) (r : Fin n → ℝ) {H : ℝ}
    (hr : ∀ i, r i ≤ ∫ s, u i (φ i s) ∂lev) (hi : ∀ i, Integrable (fun s => u i (φ i s)) lev)
    (hH : ∀ᵐ s ∂lev, ∑ i, u i (φ i s) ≤ H) : ∑ i, r i ≤ H := by
  calc ∑ i, r i ≤ ∑ i, ∫ s, u i (φ i s) ∂lev := Finset.sum_le_sum fun i _ => hr i
    _ = ∫ s, ∑ i, u i (φ i s) ∂lev := (integral_finsetSum _ fun i _ => hi i).symm
    _ ≤ ∫ _ : ℝ, H ∂lev := integral_mono_ae (integrable_finsetSum _ fun i _ => hi i)
        (integrable_const _) hH
    _ = H := by simp [Measure.real]

lemma genW_integrable {f : ℝ → ℝ} (hf : IsGenW f) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h01 : ∀ s, φ s ∈ Icc (0:ℝ) 1) : Integrable (fun s => f (φ s)) lev := by
  obtain ⟨C, hC⟩ := hf.bdd
  have e : (fun s => f (φ s)) = fun s => f (clamp01 (φ s)) := by
    ext s; rw [clamp01_of_mem (h01 s)]
  rw [e]
  exact Integrable.of_bound (hf.meas.comp hφ).aestronglyMeasurable C
    (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, clamp01_of_mem (h01 s)]; exact hC _ (h01 s))

lemma measurable_top (T : Ω → ℝ) : Measurable fun s : ℝ => μ.real {ω | 1 - T ω ≤ s} := by
  refine Monotone.measurable fun s s' hss => measureReal_mono (fun ω (h : 1 - T ω ≤ s) =>
    (show 1 - T ω ≤ s' by linarith)) (measure_ne_top _ _)

lemma top_mem (T : Ω → ℝ) (s : ℝ) : μ.real {ω | 1 - T ω ≤ s} ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-! Coverage with a top agent -/

/-- coverage vector: bottom agent `b`, top agent `t`, the others in the block `[Y_b, 1 - Y_t)` -/
noncomputable def covT (μ : Measure Ω) {n : ℕ} (b t : Fin n) (Y : Fin n → Ω → ℝ) (i : Fin n)
    (s : ℝ) : ℝ :=
  if i = b then surv μ (Y b) s else if i = t then μ.real {ω | 1 - Y t ω ≤ s}
  else bc μ (Y b) (fun ω => 1 - Y t ω) (Y i) s

lemma blockT {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) {b t j : Fin n}
    (hbt : b ≠ t) (hjb : j ≠ b) (hjt : j ≠ t) :
    BlockHyp (Y b) (fun ω => 1 - Y t ω) (Y j) := by
  have h3 : ∀ ω, Y b ω + Y t ω + Y j ω ≤ 1 := fun ω => by
    have := alloc_le_one hY {b, t, j} ω
    rwa [Finset.sum_insert (by simp [hbt, Ne.symm hjb]), Finset.sum_pair (Ne.symm hjt), ← add_assoc]
      at this
  exact ⟨hY.1 b, measurable_const.sub (hY.1 t), hY.1 j, hY.2.1 b,
    fun ω => by linarith [h3 ω, hY.2.1 j ω], fun ω => by linarith [hY.2.1 t ω], hY.2.1 j,
    fun ω => by linarith [h3 ω]⟩

lemma covT_simplex {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) {b t : Fin n}
    (hbt : b ≠ t) (s : ℝ) : (fun i => covT μ b t Y i s) ∈ simplex n := by
  refine ⟨fun i => ?_, ?_⟩
  · show 0 ≤ covT μ b t Y i s
    unfold covT; split_ifs
    · exact surv_nonneg s
    · exact measureReal_nonneg
    · exact (bc_mem (blockT hY hbt (by assumption) (by assumption)) s).1
  · rw [split2 _ hbt]
    have hb : covT μ b t Y b s = μ.real {ω | s < Y b ω} := by simp [covT, surv]
    have ht : covT μ b t Y t s = μ.real {ω | 1 - Y t ω ≤ s} := by simp [covT, Ne.symm hbt]
    have hm : ∑ i ∈ (Finset.univ.erase b).erase t, covT μ b t Y i s =
        ∑ i ∈ (Finset.univ.erase b).erase t, bc μ (Y b) (fun ω => 1 - Y t ω) (Y i) s := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit := Finset.ne_of_mem_erase hi
      have hib := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [covT, hit, hib]
    have hsum : ∀ ω, ∑ j ∈ (Finset.univ.erase b).erase t, Y j ω = (1 - Y t ω) - Y b ω := by
      intro ω; have := split2 (fun i => Y i ω) hbt; rw [hY.2.2 ω] at this; linarith
    rw [hb, ht, hm, bc_sum _ (fun j hj => blockT hY hbt (Finset.ne_of_mem_erase
      (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)) (hY.1 b)
      (measurable_const.sub (hY.1 t)) hsum s]
    have hAB : ∀ ω, Y b ω ≤ 1 - Y t ω := fun ω => by
      have h2 := alloc_le_one hY {b, t} ω; rw [Finset.sum_pair hbt] at h2; linarith
    have := partition3 (μ := μ) (A := Y b) (B := fun ω => 1 - Y t ω) (hY.1 b)
      (measurable_const.sub (hY.1 t)) hAB s
    beta_reduce at this ⊢
    linarith

/-- **Stacking bound** (core): two arbitrary agents `b` (bottom) and `t` (top), concave middle
agents.  `H` is any upper bound of the jackpot scores. -/
theorem stack_bound {n : ℕ} (u : Fin n → ℝ → ℝ) {b t : Fin n} (hbt : b ≠ t)
    (hb : IsGenW (u b)) (ht : IsGenW (u t))
    (hmid : ∀ j, j ≠ b → j ≠ t → ConcaveOn ℝ (Icc 0 1) (u j) ∧ u j 0 = 0)
    {H : ℝ} (hH : ∀ p ∈ simplex n, ∑ i, u i (p i) ≤ H)
    {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    ∑ i, rho μ (u i) (Y i) ≤ H := by
  have key : ∀ i, rho μ (u i) (Y i) ≤ ∫ s, u i (covT μ b t Y i s) ∂lev ∧
      Integrable (fun s => u i (covT μ b t Y i s)) lev := by
    intro i
    by_cases hib : i = b
    · subst hib
      have e : (fun s => covT μ i t Y i s) = surv μ (Y i) := by ext s; simp [covT]
      simp only [e]
      exact ⟨(rho_eq_lev hb.zero (alloc_one hY i)).le,
        genW_integrable hb (surv_antitone _).measurable (fun s => surv_mem s)⟩
    by_cases hit : i = t
    · subst hit
      have e : (fun s => covT μ b i Y i s) = fun s => μ.real {ω | 1 - Y i ω ≤ s} := by
        ext s; simp [covT, hib]
      simp only [e]
      exact ⟨(top_exact ht.zero (hY.1 i) (alloc_one hY i)).symm.le,
        genW_integrable ht (measurable_top _) (top_mem _)⟩
    · have e : (fun s => covT μ b t Y i s) = bc μ (Y b) (fun ω => 1 - Y t ω) (Y i) := by
        ext s; simp [covT, hib, hit]
      simp only [e]
      obtain ⟨hc, h0⟩ := hmid i hib hit
      obtain ⟨i1, -, i3⟩ := block_major (μ := μ) (blockT hY hbt hib hit) hc
      exact ⟨(rho_eq_lev h0 (alloc_one hY i)).trans_le i3, i1⟩
  exact integrate_bound u (covT μ b t Y) _ (fun i => (key i).1) (fun i => (key i).2)
    (Eventually.of_forall fun s => hH _ (covT_simplex hY hbt s))

/-! Coverage without a top agent -/

/-- coverage vector: bottom agent `c`, all others share the block `[Y_c, 1)` -/
noncomputable def covN (μ : Measure Ω) {n : ℕ} (c : Fin n) (Y : Fin n → Ω → ℝ) (i : Fin n)
    (s : ℝ) : ℝ :=
  if i = c then surv μ (Y c) s else bc μ (Y c) (fun _ => 1) (Y i) s

lemma blockN {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) {c j : Fin n}
    (hjc : j ≠ c) : BlockHyp (Y c) (fun _ => 1) (Y j) := by
  have h2 : ∀ ω, Y c ω + Y j ω ≤ 1 := fun ω => by
    have := alloc_le_one hY {c, j} ω; rwa [Finset.sum_pair (Ne.symm hjc)] at this
  exact ⟨hY.1 c, measurable_const, hY.1 j, hY.2.1 c, fun ω => by linarith [h2 ω, hY.2.1 j ω],
    fun _ => le_rfl, hY.2.1 j, fun ω => by linarith [h2 ω]⟩

lemma covN_simplex {n : ℕ} {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) (c : Fin n)
    {s : ℝ} (hs : s < 1) : (fun i => covN μ c Y i s) ∈ simplex n := by
  refine ⟨fun i => ?_, ?_⟩
  · show 0 ≤ covN μ c Y i s
    unfold covN; split_ifs with h
    · exact surv_nonneg s
    · exact (bc_mem (blockN hY h) s).1
  · rw [split1 _ c]
    have hb : covN μ c Y c s = μ.real {ω | s < Y c ω} := by simp [covN, surv]
    have hm : ∑ i ∈ Finset.univ.erase c, covN μ c Y i s =
        ∑ i ∈ Finset.univ.erase c, bc μ (Y c) (fun _ => 1) (Y i) s := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [covN, Finset.ne_of_mem_erase hi]
    have hsum : ∀ ω, ∑ j ∈ Finset.univ.erase c, Y j ω = 1 - Y c ω := by
      intro ω; have := split1 (fun i => Y i ω) c; rw [hY.2.2 ω] at this; linarith
    rw [hb, hm, bc_sum _ (fun j hj => blockN hY (Finset.ne_of_mem_erase hj)) (hY.1 c)
      measurable_const hsum s]
    have := partition3 (μ := μ) (hY.1 c) measurable_const (fun ω => alloc_one hY c ω) s
    have h0 : μ.real {ω : Ω | (1:ℝ) ≤ s} = 0 := by
      have : {ω : Ω | (1:ℝ) ≤ s} = ∅ := by ext; simp [not_le.2 hs]
      simp [this]
    beta_reduce at this ⊢
    linarith

end prob

end StackCore

#print axioms StackCore.stack_bound
#print axioms StackCore.covN_simplex
