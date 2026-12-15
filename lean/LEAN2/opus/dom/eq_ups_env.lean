/-
eq:ups:env. The envelope utility frontier dominates the original; a utility
on its weak boundary is supported by nonnegative weights. A low-support
envelope-optimal jackpot is also optimal for the original weighting.
Here A is the allocation type, U and E are the two utility-vector maps,
and down is downward closure. Convexity of the envelope downward set is
an explicit input (the concave-weighting theorem). The facts that envelope
utility dominates and that low-tail profiles have equal utilities are
given directly as inequalities and an equality on the two maps; the
probability model and derivation of those input facts are outside the file.
-/
import Mathlib
open Set BigOperators
namespace EqUpsEnv

def down {ι : Type*} (U : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {z | ∃ v ∈ U, ∀ i, z i ≤ v i}

def weaklyUndominated {ι : Type*} (K : Set (ι → ℝ)) (u : ι → ℝ) : Prop :=
  ¬ ∃ v ∈ K, ∀ i, u i < v i

private theorem supporting_simplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hd : ∀ v ∈ K, ∀ z, z ≤ v → z ∈ K) {u : ι → ℝ} (hu : u ∈ K)
    (hmax : weaklyUndominated K u) :
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) = 1 ∧
      ∀ v ∈ K, ∑ i, l i * v i ≤ ∑ i, l i * u i := by
  have hopen : IsOpen {v : ι → ℝ | ∀ i, v i < u i} := by
    rw [show {v : ι → ℝ | ∀ i, v i < u i} = ⋂ i, {v : ι → ℝ | v i < u i} by ext; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hnonempty : (interior K).Nonempty := by
    refine ⟨fun i => u i - 1, interior_maximal ?_ hopen ?_⟩
    · exact fun v hv => hd u hu v (fun i => (hv i).le)
    · exact fun i => sub_lt_self _ zero_lt_one
  have hboundary : u ∉ interior K := by
    intro hint
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hint
    let v : ι → ℝ := fun i => u i + ε/2
    have hv : v ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      change dist (u i + ε/2) (u i) < ε
      rw [Real.dist_eq]
      rw [show u i + ε/2 - u i = ε/2 by ring, abs_of_pos (by positivity)]
      linarith
    exact hmax ⟨v,interior_subset (hball hv),fun i => by dsimp [v]; linarith⟩
  obtain ⟨F,hF,hbound⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hK hboundary hnonempty
  let e (i : ι) : ι → ℝ := Pi.single i 1
  let a (i : ι) := F (e i)
  have he (i j : ι) : 0 ≤ e i j := by
    by_cases h : j = i <;> simp [e,h,Pi.single_eq_of_ne]
  have ha (i : ι) : 0 ≤ a i := by
    have hv := hbound (u - e i) (hd u hu _ (fun j => sub_le_self _ (he i j)))
    rw [map_sub] at hv
    dsimp [a]
    linarith
  have hrepr (v : ι → ℝ) : F v = ∑ i, a i * v i := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [e,a,mul_comm]
  have hsum : 0 < ∑ i, a i := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => ha i)
    intro hzero
    have haz (i : ι) : a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).mp hzero.symm i (Finset.mem_univ _)
    apply hF
    ext v
    simp [hrepr,haz]
  refine ⟨fun i => a i / (∑ j, a j),fun i => div_nonneg (ha i) hsum.le,?_,?_⟩
  · rw [← Finset.sum_div, div_self hsum.ne']
  · intro v hv
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← hrepr, ← hrepr]
    exact div_le_div_of_nonneg_right (hbound v hv) hsum.le


theorem envelope_frontier {A ι : Type*} [Fintype ι] [DecidableEq ι]
    (U E : A → ι → ℝ) (hUE : ∀ a, U a ≤ E a)
    (hconv : Convex ℝ (down (range E))) (a : A)
    (hboundary : ¬ ∃ b, ∀ i, U a i < E b i) :
    down (range U) ⊆ down (range E) ∧
    ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) = 1 ∧
      ∀ b, ∑ i, l i * U b i ≤ ∑ i, l i * U a i := by
  have hd : ∀ v ∈ down (range E), ∀ z, z ≤ v → z ∈ down (range E) := by
    rintro v ⟨w,hw,hvw⟩ z hz
    exact ⟨w,hw,fun i => (hz i).trans (hvw i)⟩
  have inc : down (range U) ⊆ down (range E) := by
    rintro z ⟨v,⟨b,rfl⟩,hz⟩
    exact ⟨E b,mem_range_self b,fun i => (hz i).trans (hUE b i)⟩
  have hw : weaklyUndominated (down (range E)) (U a) := by
    rintro ⟨v,⟨w,⟨b,rfl⟩,hv⟩,hstrict⟩
    exact hboundary ⟨b,fun i => (hstrict i).trans_le (hv i)⟩
  have he (b : A) : U b ∈ down (range E) := ⟨E b, mem_range_self b,hUE b⟩
  obtain ⟨l,hl,hs,hb⟩ := supporting_simplex hconv hd (he a) hw
  exact ⟨inc,l,hl,hs,fun b => hb _ (he b)⟩

theorem transfer_envelope_optimality {A ι : Type*} [Fintype ι]
    (U E : A → ι → ℝ) (hUE : ∀ a, U a ≤ E a)
    (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (j : A)
    (hcontact : U j = E j)
    (hopt : ∀ a, ∑ i, l i * E a i ≤ ∑ i, l i * E j i) :
    (∀ a, ∑ i, l i * U a i ≤ ∑ i, l i * U j i) ∧
      (∑ i, l i * U j i) = ∑ i, l i * E j i := by
  refine ⟨?_,by rw [hcontact]⟩
  intro a
  rw [hcontact]
  apply le_trans _ (hopt a)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hUE a i) (hl i)

theorem interior_witness {A ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U E : A → ι → ℝ) (hUE : ∀ a, U a ≤ E a)
    (hconv : Convex ℝ (down (range E)))
    (low : A → Prop) (hcontact : ∀ b, low b → U b = E b)
    (a : A) (hpareto : ¬ ∃ b, U a ≤ U b ∧ ∃ i, U a i < U b i)
    (hnosupport : ¬ ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i) = 1 ∧
      ∀ b, ∑ i, l i * U b i ≤ ∑ i, l i * U a i) :
    U a ∈ interior (down (range E)) ∧ ∃ b, (∀ i, U a i < E b i) ∧ ¬ low b := by
  classical
  have hex : ∃ b, ∀ i, U a i < E b i := by
    by_contra h
    exact hnosupport (envelope_frontier U E hUE hconv a h).2
  obtain ⟨b,hb⟩ := hex
  have hopen : IsOpen {v : ι → ℝ | ∀ i, v i < E b i} := by
    rw [show {v : ι → ℝ | ∀ i, v i < E b i} = ⋂ i, {v : ι → ℝ | v i < E b i} by ext; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hsub : {v : ι → ℝ | ∀ i, v i < E b i} ⊆ down (range E) := by
    intro v hv
    exact ⟨E b,mem_range_self b,fun i => (hv i).le⟩
  refine ⟨interior_maximal hsub hopen hb,b,hb,?_⟩
  intro hlow
  rw [← hcontact b hlow] at hb
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hpareto ⟨b,fun j => (hb j).le,i,hb i⟩

#print axioms envelope_frontier
#print axioms transfer_envelope_optimality
#print axioms interior_witness
end EqUpsEnv
