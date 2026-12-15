/-
Subject agg, Lean wave 2: CEU instances.
 * agg:ex:nonsuff  (i) m=n=2 chain condition holds, full Pareto fails (witness x=(0,1), y=(1,0));
                   (ii) convex instance m=n=3 with I_{v0}(x)=15/56 < 13/48=I_{v0}(y), and a
                   non-convex instance m=3, n=2.    AggCEU.N1/N2/N3.nonsuff_*
 * agg:ex:D3       convex capacities v1,v2,v3 and a capacity v0 meeting all 36 conditions of
                   Theorem E, with v0 not in conv{v1,v2,v3}.        AggCEU.D3.exD3
Definitions against the document:
 * Part 1 is PROOF/LEAN/LP-C/ChoquetCEU_3_19_to_3_23.lean unchanged: Choquet integral `choquet`,
   comonotonic cones `Cone`, chains `chain`, `Delta`, `vmix`, `FP`, `CP`, `theoremE`, `corCP`.
 * `IsCap`: monotone, v(empty)=0, v(S)=1. `Supermod`: v(s)+v(t) <= v(s u t)+v(s n t) (convex).
 * `ChainCond`: for every permutation sigma some lambda in Delta_n with v0=v_lambda on C(sigma).
 * States 1,2,3 are Lean 0,1,2; `cap3 a b c d e f` has values on {1},{2},{3},{12},{13},{23}.
 * Acts take values in an abstract type L with utility u whose range has nonempty interior (as in
   Part 1).
Differences: none. In D3 the 36 certificates are those of the supplement's table (all verified).
-/
import Mathlib

namespace LPC.Choquet

open Finset

variable {m n : ℕ}

/-! ## Chains, cones and the Choquet integral on `S = Fin m` -/

/-- `A^σ_k = {σ(1),…,σ(k)}` (0-indexed: the images of the first `k` positions). -/
def A (σ : Equiv.Perm (Fin m)) (k : ℕ) : Finset (Fin m) :=
  univ.filter (fun s => (σ.symm s).val < k)

/-- the values of `x` read along `σ`: `ys σ x j = x (σ j)` for `j < m`. -/
def ys (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) (j : ℕ) : ℝ :=
  if h : j < m then x (σ ⟨j, h⟩) else 0

/-- comonotonic cone `C_σ = {x : x_{σ(1)} ≥ … ≥ x_{σ(m)}}`. -/
def Cone (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) := {x | Antitone (x ∘ σ)}

/-- Choquet formula along `σ` (first form of the CREDIT/note formula):
`x_{σ(m)} + ∑_{k=1}^{m-1} (x_{σ(k)} - x_{σ(k+1)}) v(A^σ_k)`. -/
def chq (v : Finset (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) : ℝ :=
  ys σ x (m - 1) + ∑ k ∈ range (m - 1), (ys σ x k - ys σ x (k + 1)) * v (A σ (k + 1))

/-- a decreasing ordering of `x` -/
noncomputable def dec (x : Fin m → ℝ) : Equiv.Perm (Fin m) := Fin.revPerm.trans (Tuple.sort x)

/-- The Choquet integral `I_v(x)`, computed along a decreasing ordering of `x`
(by `chq_indep` it equals `chq v σ x` for every `σ` with `x ∈ C_σ`). -/
noncomputable def choquet (v : Finset (Fin m) → ℝ) (x : Fin m → ℝ) : ℝ := chq v (dec x) x

/-- the simplex `Δ_n = {λ ∈ ℝ^n_{≥0} : ∑ λ_i = 1}` -/
def Delta (n : ℕ) : Set (Fin n → ℝ) := {lam | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1}

lemma convex_Delta (n : ℕ) : Convex ℝ (Delta n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 i; have := hy.1 i; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2, hab, mul_one]

lemma isCompact_Delta (n : ℕ) : IsCompact (Delta n) := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hc.of_isClosed_subset
  · have : Delta n = (⋂ i, {lam : Fin n → ℝ | 0 ≤ lam i}) ∩ {lam | ∑ i, lam i = 1} := by
      ext lam; simp [Delta]
    rw [this]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  · intro lam hlam i _
    refine ⟨hlam.1 i, ?_⟩
    rw [← hlam.2]
    exact Finset.single_le_sum (fun j _ => hlam.1 j) (Finset.mem_univ i)

/-- `v_λ = ∑ λ_i v_i` -/
def vmix (lam : Fin n → ℝ) (v : Fin n → Finset (Fin m) → ℝ) (B : Finset (Fin m)) : ℝ :=
  ∑ i, lam i * v i B

/-- the proper members `𝒞(σ) = {A^σ_1, …, A^σ_{m-1}}` of the maximal chain of `σ` -/
def chain (σ : Equiv.Perm (Fin m)) : Finset (Finset (Fin m)) := (Icc 1 (m - 1)).image (A σ)

lemma dec_mem (x : Fin m → ℝ) : x ∈ Cone (dec x) := by
  intro i j hij
  have := Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)
  simpa [dec, Function.comp] using this

lemma ys_fin (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) (j : Fin m) : ys σ x j.val = x (σ j) := by
  simp [ys, j.isLt]

lemma ys_anti {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ) {i j : ℕ}
    (hij : i ≤ j) (hj : j < m) : ys σ x j ≤ ys σ x i := by
  have hi : i < m := lt_of_le_of_lt hij hj
  simp only [ys, hi, hj, dite_true]
  exact hx (show (⟨i, hi⟩ : Fin m) ≤ ⟨j, hj⟩ from hij)

lemma A_eq_level {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ) {k : ℕ}
    (hk : k + 1 < m) (c : ℝ) (hc1 : c ≤ ys σ x k) (hc2 : ys σ x (k + 1) < c) :
    A σ (k + 1) = univ.filter (fun s => c ≤ x s) := by
  ext s
  simp only [A, mem_filter, mem_univ, true_and]
  obtain ⟨j, rfl⟩ := σ.surjective s
  rw [Equiv.symm_apply_apply, ← ys_fin σ x j]
  constructor
  · intro hj
    exact le_trans hc1 (ys_anti hx (i := j.val) (j := k) (by omega) (by omega))
  · intro h
    by_contra hj
    have := ys_anti hx (i := k + 1) (j := j.val) (by omega) j.isLt
    linarith

lemma comp_eq_of_cone {σ τ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hσ : x ∈ Cone σ)
    (hτ : x ∈ Cone τ) : x ∘ σ = x ∘ τ := by
  have h1 : Monotone ((OrderDual.toDual ∘ x) ∘ σ) := Antitone.dual_right hσ
  have h2 : Monotone ((OrderDual.toDual ∘ x) ∘ τ) := Antitone.dual_right hτ
  have := Tuple.unique_monotone h1 h2
  funext i
  have := congrFun this i
  simpa using this

lemma ys_eq_of_cone {σ τ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hσ : x ∈ Cone σ)
    (hτ : x ∈ Cone τ) (j : ℕ) : ys σ x j = ys τ x j := by
  unfold ys
  split_ifs with h
  · exact congrFun (comp_eq_of_cone hσ hτ) _
  · rfl

/-- CREDIT/note Lemma choq(i): the formula does not depend on the choice of `σ`. -/
theorem chq_indep {σ τ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hσ : x ∈ Cone σ)
    (hτ : x ∈ Cone τ) (v : Finset (Fin m) → ℝ) : chq v σ x = chq v τ x := by
  unfold chq
  rw [ys_eq_of_cone hσ hτ (m - 1)]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [ys_eq_of_cone hσ hτ k, ys_eq_of_cone hσ hτ (k + 1)]
  by_cases heq : ys τ x k = ys τ x (k + 1)
  · rw [heq]; ring
  · have hle : ys τ x (k + 1) ≤ ys τ x k := ys_anti hτ (i := k) (j := k + 1) (by omega) (by omega)
    have hlt : ys τ x (k + 1) < ys τ x k := lt_of_le_of_ne hle (Ne.symm heq)
    have e1 := A_eq_level hσ (k := k) (by omega) (ys τ x k)
      (by rw [ys_eq_of_cone hσ hτ k]) (by rw [ys_eq_of_cone hσ hτ (k + 1)]; exact hlt)
    have e2 := A_eq_level hτ (k := k) (by omega) (ys τ x k) le_rfl hlt
    rw [e1, e2]

lemma choquet_eq {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ)
    (v : Finset (Fin m) → ℝ) : choquet v x = chq v σ x :=
  chq_indep (dec_mem x) hx v

lemma cone_affine {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) : (fun s => a * x s + b) ∈ Cone σ := by
  intro i j hij
  have := hx hij
  simp only [Function.comp] at this ⊢
  nlinarith

lemma chq_affine (hm : 0 < m) (v : Finset (Fin m) → ℝ) (σ : Equiv.Perm (Fin m))
    (x : Fin m → ℝ) (a b : ℝ) : chq v σ (fun s => a * x s + b) = a * chq v σ x + b := by
  have hy : ∀ j, j < m → ys σ (fun s => a * x s + b) j = a * ys σ x j + b := by
    intro j hj; simp [ys, hj]
  unfold chq
  rw [hy (m - 1) (by omega), mul_add, mul_sum]
  have : ∑ k ∈ range (m - 1),
      (ys σ (fun s => a * x s + b) k - ys σ (fun s => a * x s + b) (k + 1)) * v (A σ (k + 1)) =
      ∑ k ∈ range (m - 1), a * ((ys σ x k - ys σ x (k + 1)) * v (A σ (k + 1))) := by
    apply sum_congr rfl
    intro k hk; rw [mem_range] at hk
    rw [hy k (by omega), hy (k + 1) (by omega)]; ring
  rw [this]; ring

/-- CREDIT/note Lemma choq(iii): `I_v(a x + b 1) = a I_v(x) + b` for `a ≥ 0`. -/
lemma choquet_affine (hm : 0 < m) (v : Finset (Fin m) → ℝ) (x : Fin m → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (b : ℝ) : choquet v (fun s => a * x s + b) = a * choquet v x + b := by
  rw [choquet_eq (cone_affine (dec_mem x) ha b), chq_affine hm, choquet]

lemma chq_vmix (lam : Fin n → ℝ) (hlam : ∑ i, lam i = 1) (v : Fin n → Finset (Fin m) → ℝ)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) :
    chq (vmix lam v) σ x = ∑ i, lam i * chq (v i) σ x := by
  unfold chq vmix
  simp only [mul_add, sum_add_distrib, ← sum_mul, hlam, one_mul, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl; intro k _; apply sum_congr rfl; intro i _; ring

lemma chq_mono {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ)
    {w v : Finset (Fin m) → ℝ} (h : ∀ k, 1 ≤ k → k ≤ m - 1 → w (A σ k) ≤ v (A σ k)) :
    chq w σ x ≤ chq v σ x := by
  unfold chq
  apply add_le_add_right
  apply sum_le_sum
  intro k hk; rw [mem_range] at hk
  apply mul_le_mul_of_nonneg_left (h (k + 1) (by omega) (by omega))
  have := ys_anti hx (show k ≤ k + 1 by omega) (show k + 1 < m by omega)
  linarith

/-! ## Acts with prescribed gaps -/

/-- `c 1 + ∑_k α_k 1_{A^σ_{k+1}}` -/
def gx (σ : Equiv.Perm (Fin m)) (c : ℝ) (α : ℕ → ℝ) : Fin m → ℝ :=
  fun s => c + ∑ k ∈ range (m - 1), if s ∈ A σ (k + 1) then α k else 0

lemma gx_sigma (σ : Equiv.Perm (Fin m)) (c : ℝ) (α : ℕ → ℝ) (j : Fin m) :
    gx σ c α (σ j) = c + ∑ k ∈ range (m - 1), if j.val ≤ k then α k else 0 := by
  simp only [gx, A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
  congr 1
  apply sum_congr rfl; intro k _
  simp only [Nat.lt_succ_iff]

lemma gx_cone (σ : Equiv.Perm (Fin m)) (c : ℝ) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) :
    gx σ c α ∈ Cone σ := by
  intro i j hij
  simp only [Function.comp, gx_sigma]
  apply add_le_add_right
  apply sum_le_sum
  intro k _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (le_trans (show i.val ≤ j.val from hij) h1) h2
  · exact hα k
  · exact le_rfl

lemma ys_gx (σ : Equiv.Perm (Fin m)) (c : ℝ) (α : ℕ → ℝ) {j : ℕ} (hj : j < m) :
    ys σ (gx σ c α) j = c + ∑ k ∈ range (m - 1), if j ≤ k then α k else 0 := by
  rw [show j = (⟨j, hj⟩ : Fin m).val from rfl, ys_fin, gx_sigma]

lemma chq_gx (hm : 0 < m) (v : Finset (Fin m) → ℝ) (σ : Equiv.Perm (Fin m)) (c : ℝ)
    (α : ℕ → ℝ) : chq v σ (gx σ c α) = c + ∑ k ∈ range (m - 1), α k * v (A σ (k + 1)) := by
  unfold chq
  rw [ys_gx σ c α (by omega : m - 1 < m)]
  have h0 : ∑ k ∈ range (m - 1), (if m - 1 ≤ k then α k else 0) = 0 := by
    apply sum_eq_zero; intro k hk; rw [mem_range] at hk; simp; omega
  rw [h0, add_zero]
  congr 1
  apply sum_congr rfl
  intro k hk; rw [mem_range] at hk
  rw [ys_gx σ c α (by omega : k < m), ys_gx σ c α (by omega : k + 1 < m)]
  congr 1
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  rw [sum_eq_single k]
  · simp
  · intro b _ hb
    split_ifs with h1 h2 <;> first | (exfalso; omega) | ring
  · intro hk'; exact absurd (mem_range.mpr hk) hk'

/-! ## The pair criterion (core of Theorem E) -/

/-- condition (E) for the ordered pair `(σ, τ)` and weights `lam` -/
def condE (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ)
    (σ τ : Equiv.Perm (Fin m)) (lam : Fin n → ℝ) : Prop :=
  (∀ B ∈ chain σ, vmix lam v B ≤ v0 B) ∧ (∀ B ∈ chain τ, v0 B ≤ vmix lam v B)

lemma mem_chain {σ : Equiv.Perm (Fin m)} {B : Finset (Fin m)} :
    B ∈ chain σ ↔ ∃ k, 1 ≤ k ∧ k ≤ m - 1 ∧ A σ k = B := by
  simp [chain, and_assoc]

/-- the Pareto implication restricted to `x ∈ C_σ`, `y ∈ C_τ` -/
def PairPareto (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ)
    (σ τ : Equiv.Perm (Fin m)) : Prop :=
  ∀ x ∈ Cone σ, ∀ y ∈ Cone τ, (∀ i, choquet (v i) y ≤ choquet (v i) x) →
    choquet v0 y ≤ choquet v0 x

theorem pair_suff (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ)
    (σ τ : Equiv.Perm (Fin m)) (lam : Fin n → ℝ) (hlam : lam ∈ Delta n)
    (hE : condE v0 v σ τ lam) : PairPareto v0 v σ τ := by
  intro x hx y hy hi
  rw [choquet_eq hx, choquet_eq hy]
  have h1 : chq (vmix lam v) σ x ≤ chq v0 σ x :=
    chq_mono hx (fun k hk1 hk2 => hE.1 _ (mem_chain.mpr ⟨k, hk1, hk2, rfl⟩))
  have h2 : chq v0 τ y ≤ chq (vmix lam v) τ y :=
    chq_mono hy (fun k hk1 hk2 => hE.2 _ (mem_chain.mpr ⟨k, hk1, hk2, rfl⟩))
  rw [chq_vmix lam hlam.2] at h1 h2
  have h3 : ∑ i, lam i * chq (v i) τ y ≤ ∑ i, lam i * chq (v i) σ x := by
    apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hlam.1 i)
    have := hi i; rwa [choquet_eq hx, choquet_eq hy] at this
  linarith

lemma sum_range_dite (d : ℕ) (z : Fin d → ℝ) (g : ℕ → ℝ) :
    ∑ k ∈ range d, (if h : k < d then z ⟨k, h⟩ else 0) * g k = ∑ k : Fin d, z k * g k.val := by
  rw [sum_range]
  apply sum_congr rfl; intro k _; simp [k.isLt]

theorem pair_nec (hm : 2 ≤ m) (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ)
    (σ τ : Equiv.Perm (Fin m)) (H : PairPareto v0 v σ τ) :
    ∃ lam ∈ Delta n, condE v0 v σ τ lam := by
  by_contra hne
  -- the points a_i, a_0 in ℝ^(ι)
  let ι := Fin (m - 1) ⊕ Fin (m - 1)
  let bv : (Finset (Fin m) → ℝ) → ι → ℝ := fun w =>
    Sum.elim (fun k => w (A σ (k.val + 1))) (fun k => -w (A τ (k.val + 1)))
  let a : Fin n → ι → ℝ := fun i => bv (v i)
  let a0 : ι → ℝ := bv v0
  let T : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ) := Fintype.linearCombination ℝ a
  let K := T '' Delta n
  let D : Set (ι → ℝ) := {w | ∀ j, w j ≤ a0 j}
  have hK1 : Convex ℝ K := (convex_Delta n).linear_image T
  have hK2 : IsCompact K :=
    (isCompact_Delta n).image T.continuous_of_finiteDimensional
  have hD1 : Convex ℝ D := by
    intro w hw w' hw' s t hs ht hst j
    have h1 := mul_le_mul_of_nonneg_left (hw j) hs
    have h2 := mul_le_mul_of_nonneg_left (hw' j) ht
    have h3 : s * a0 j + t * a0 j = a0 j := by rw [← add_mul, hst, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hD2 : IsClosed D := by
    have : D = ⋂ j, {w : ι → ℝ | w j ≤ a0 j} := by ext w; simp [D]
    rw [this]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const
  have hTapply : ∀ lam : Fin n → ℝ, ∀ B : Finset (Fin m),
      ∑ i, lam i * v i B = vmix lam v B := fun _ _ => rfl
  have hdisj : Disjoint K D := by
    rw [Set.disjoint_left]
    rintro w ⟨lam, hlam, rfl⟩ hw
    apply hne
    refine ⟨lam, hlam, ?_, ?_⟩
    · intro B hB
      obtain ⟨k, hk1, hk2, rfl⟩ := mem_chain.mp hB
      have := hw (Sum.inl ⟨k - 1, by omega⟩)
      simp only [T, Fintype.linearCombination_apply, a, a0, bv, Finset.sum_apply,
        Pi.smul_apply, Sum.elim_inl, smul_eq_mul, Nat.sub_add_cancel hk1] at this
      exact this
    · intro B hB
      obtain ⟨k, hk1, hk2, rfl⟩ := mem_chain.mp hB
      have := hw (Sum.inr ⟨k - 1, by omega⟩)
      simp only [T, Fintype.linearCombination_apply, a, a0, bv, Finset.sum_apply,
        Pi.smul_apply, Sum.elim_inr, smul_eq_mul, Nat.sub_add_cancel hk1, mul_neg,
        sum_neg_distrib, neg_le_neg_iff] at this
      exact this
  obtain ⟨f, c1, c2, hfK, hc12, hfD⟩ := geometric_hahn_banach_compact_closed hK1 hK2 hD1 hD2 hdisj
  let e : ι → ι → ℝ := fun j j' => if j = j' then 1 else 0
  have ha0D : a0 ∈ D := fun j => le_rfl
  have hfe : ∀ j, f (e j) ≤ 0 := by
    intro j
    by_contra hpos; push Not at hpos
    have hf0 := hfD a0 ha0D
    set t := (f a0 - c2) / f (e j) with ht
    have htn : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have hmem : a0 - t • e j ∈ D := by
      intro j'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]
      split_ifs <;> nlinarith
    have := hfD _ hmem
    rw [map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    linarith
  let z : ι → ℝ := fun j => -f (e j)
  have hz : ∀ j, 0 ≤ z j := fun j => by simp only [z]; linarith [hfe j]
  have hfw : ∀ w : ι → ℝ, f w = -∑ j, w j * z j := by
    intro w
    have := LinearMap.pi_apply_eq_sum_univ (f : (ι → ℝ) →ₗ[ℝ] ℝ) w
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [this, ← sum_neg_distrib]
    apply sum_congr rfl; intro j _; simp [z, e]
  -- the two acts
  let α : ℕ → ℝ := fun k => if h : k < m - 1 then z (Sum.inl ⟨k, h⟩) else 0
  let β : ℕ → ℝ := fun k => if h : k < m - 1 then z (Sum.inr ⟨k, h⟩) else 0
  have hα : ∀ k, 0 ≤ α k := fun k => by simp only [α]; split_ifs <;> simp [hz]
  have hβ : ∀ k, 0 ≤ β k := fun k => by simp only [β]; split_ifs <;> simp [hz]
  let x := gx σ c1 α
  let y := gx τ 0 β
  have hm0 : 0 < m := by omega
  have diff : ∀ w : Finset (Fin m) → ℝ, choquet w x - choquet w y = c1 - f (bv w) := by
    intro w
    rw [choquet_eq (gx_cone σ c1 hα), choquet_eq (gx_cone τ 0 hβ), chq_gx hm0, chq_gx hm0,
      hfw, Fintype.sum_sum_type]
    simp only [bv, Sum.elim_inl, Sum.elim_inr, α, β]
    have s1 : ∑ k ∈ range (m - 1), (if h : k < m - 1 then z (Sum.inl ⟨k, h⟩) else 0) *
        w (A σ (k + 1)) = ∑ k : Fin (m - 1), w (A σ (k.val + 1)) * z (Sum.inl k) := by
      rw [sum_range]; apply sum_congr rfl; intro k _; simp [k.isLt, mul_comm]
    have s2 : ∑ k ∈ range (m - 1), (if h : k < m - 1 then z (Sum.inr ⟨k, h⟩) else 0) *
        w (A τ (k + 1)) = ∑ k : Fin (m - 1), w (A τ (k.val + 1)) * z (Sum.inr k) := by
      rw [sum_range]; apply sum_congr rfl; intro k _; simp [k.isLt, mul_comm]
    rw [s1, s2]
    simp only [neg_mul, sum_neg_distrib]
    ring
  have hi : ∀ i, choquet (v i) y ≤ choquet (v i) x := by
    intro i
    have hai : a i ∈ K := by
      refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
      · refine ⟨fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
        simp
      · simp [T, Fintype.linearCombination_apply]
    have := hfK _ hai
    have := diff (v i)
    simp only [a] at *
    linarith
  have h0 := H x (gx_cone σ c1 hα) y (gx_cone τ 0 hβ) hi
  have := diff v0
  have := hfD a0 ha0D
  simp only [a0] at *
  linarith

/-- **Pair criterion** (note, Theorem E, "more precisely"): for fixed `(σ,τ)` the Pareto implication
holds for all `x ∈ C_σ`, `y ∈ C_τ` iff (E) holds for some `λ ∈ Δ_n`. -/
theorem pair_iff (hm : 2 ≤ m) (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ)
    (σ τ : Equiv.Perm (Fin m)) :
    PairPareto v0 v σ τ ↔ ∃ lam ∈ Delta n, condE v0 v σ τ lam :=
  ⟨pair_nec hm v0 v σ τ, fun ⟨lam, hlam, hE⟩ => pair_suff v0 v σ τ lam hlam hE⟩

/-! ## Acts, full and comonotonic Pareto -/

section Acts

variable {L : Type*}

/-- Full Pareto (FP) on acts `f : S → L` with common utility `u : L → ℝ`, `V_j(f) = I_{v_j}(u ∘ f)`. -/
def FP (u : L → ℝ) (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) : Prop :=
  ∀ f g : Fin m → L, (∀ i, choquet (v i) (u ∘ g) ≤ choquet (v i) (u ∘ f)) →
    choquet v0 (u ∘ g) ≤ choquet v0 (u ∘ f)

/-- Comonotonic Pareto (CP): FP restricted to acts with `u ∘ f`, `u ∘ g` in one cone `C_σ`. -/
def CP (u : L → ℝ) (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) : Prop :=
  ∀ f g : Fin m → L, (∃ σ, u ∘ f ∈ Cone σ ∧ u ∘ g ∈ Cone σ) →
    (∀ i, choquet (v i) (u ∘ g) ≤ choquet (v i) (u ∘ f)) →
    choquet v0 (u ∘ g) ≤ choquet v0 (u ∘ f)

/-- reduction to `ℝ^m` (note Lemma red): given `x, y`, produce acts whose utility vectors are
`c 1 + ε x`, `c 1 + ε y` with `ε > 0`. -/
lemma realize (u : L → ℝ) (hU : (interior (Set.range u)).Nonempty) (x y : Fin m → ℝ) :
    ∃ c ε : ℝ, 0 < ε ∧ ∃ f g : Fin m → L,
      u ∘ f = (fun s => ε * x s + c) ∧ u ∘ g = (fun s => ε * y s + c) := by
  obtain ⟨c, hc⟩ := hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  set M : ℝ := 1 + ∑ s, (|x s| + |y s|) with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ s, (|x s| + |y s|) := sum_nonneg (fun s _ => by positivity)
    linarith
  have hxM : ∀ s, |x s| ≤ M := by
    intro s
    have := single_le_sum (f := fun s => |x s| + |y s|) (fun s _ => by positivity) (mem_univ s)
    linarith [abs_nonneg (y s)]
  have hyM : ∀ s, |y s| ≤ M := by
    intro s
    have := single_le_sum (f := fun s => |x s| + |y s|) (fun s _ => by positivity) (mem_univ s)
    linarith [abs_nonneg (x s)]
  set ε := r / (2 * M) with hε
  have hεpos : 0 < ε := div_pos hr (by linarith)
  have inr : ∀ t : ℝ, |t| ≤ M → ε * t + c ∈ Set.range u := by
    intro t ht
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_mul, abs_of_pos hεpos]
    calc ε * |t| ≤ ε * M := mul_le_mul_of_nonneg_left ht hεpos.le
      _ = r / 2 := by rw [hε]; field_simp
      _ < r := by linarith
  refine ⟨c, ε, hεpos, fun s => Classical.choose (inr (x s) (hxM s)),
    fun s => Classical.choose (inr (y s) (hyM s)), ?_, ?_⟩
  · funext s; exact Classical.choose_spec (inr (x s) (hxM s))
  · funext s; exact Classical.choose_spec (inr (y s) (hyM s))

/-- FP on acts is FP on `ℝ^m`. -/
theorem FP_iff_real (hm : 2 ≤ m) (u : L → ℝ) (hU : (interior (Set.range u)).Nonempty)
    (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) :
    FP u v0 v ↔ ∀ x y : Fin m → ℝ, (∀ i, choquet (v i) y ≤ choquet (v i) x) →
      choquet v0 y ≤ choquet v0 x := by
  have hm0 : 0 < m := by omega
  constructor
  · intro H x y hxy
    obtain ⟨c, ε, hε, f, g, hf, hg⟩ := realize u hU x y
    have := H f g (fun i => by
      rw [hf, hg, choquet_affine hm0 _ _ hε.le, choquet_affine hm0 _ _ hε.le]
      nlinarith [hxy i])
    rw [hf, hg, choquet_affine hm0 _ _ hε.le, choquet_affine hm0 _ _ hε.le] at this
    nlinarith
  · intro H f g; exact H (u ∘ f) (u ∘ g)

/-- CP on acts is CP on `ℝ^m`. -/
theorem CP_iff_real (hm : 2 ≤ m) (u : L → ℝ) (hU : (interior (Set.range u)).Nonempty)
    (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) :
    CP u v0 v ↔ ∀ σ, PairPareto v0 v σ σ := by
  have hm0 : 0 < m := by omega
  constructor
  · intro H σ x hx y hy hxy
    obtain ⟨c, ε, hε, f, g, hf, hg⟩ := realize u hU x y
    have := H f g ⟨σ, by rw [hf]; exact cone_affine hx hε.le c,
      by rw [hg]; exact cone_affine hy hε.le c⟩ (fun i => by
      rw [hf, hg, choquet_affine hm0 _ _ hε.le, choquet_affine hm0 _ _ hε.le]
      nlinarith [hxy i])
    rw [hf, hg, choquet_affine hm0 _ _ hε.le, choquet_affine hm0 _ _ hε.le] at this
    nlinarith
  · intro H f g ⟨σ, hf, hg⟩ hfg; exact H σ _ hf _ hg hfg

/-- **Theorem E (CREDIT Part C, Theorem 3.19).** FP holds iff for every ordered pair `(σ,τ)`
there is `λ ∈ Δ_n` with `v_0 ≥ v_λ` on `𝒞(σ)` and `v_0 ≤ v_λ` on `𝒞(τ)`. -/
theorem theoremE (hm : 2 ≤ m) (u : L → ℝ) (hU : (interior (Set.range u)).Nonempty)
    (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) :
    FP u v0 v ↔ ∀ σ τ : Equiv.Perm (Fin m), ∃ lam ∈ Delta n,
      (∀ B ∈ chain σ, vmix lam v B ≤ v0 B) ∧ (∀ B ∈ chain τ, v0 B ≤ vmix lam v B) := by
  rw [FP_iff_real hm u hU]
  constructor
  · intro H σ τ
    exact pair_nec hm v0 v σ τ (fun x _ y _ hxy => H x y hxy)
  · intro H x y hxy
    obtain ⟨lam, hlam, hE⟩ := H (dec x) (dec y)
    exact pair_suff v0 v _ _ lam hlam hE x (dec_mem x) y (dec_mem y) hxy

/-- **Corollary (CREDIT Part C, Corollary 3.20).** CP holds iff for every `σ` there is
`λ^σ ∈ Δ_n` with `v_0 = v_{λ^σ}` on `𝒞(σ)`. -/
theorem corCP (hm : 2 ≤ m) (u : L → ℝ) (hU : (interior (Set.range u)).Nonempty)
    (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) :
    CP u v0 v ↔ ∀ σ : Equiv.Perm (Fin m), ∃ lam ∈ Delta n,
      ∀ B ∈ chain σ, v0 B = vmix lam v B := by
  rw [CP_iff_real hm u hU]
  apply forall_congr'; intro σ
  rw [pair_iff hm]
  constructor
  · rintro ⟨lam, hlam, h1, h2⟩
    exact ⟨lam, hlam, fun B hB => le_antisymm (h2 B hB) (h1 B hB)⟩
  · rintro ⟨lam, hlam, h⟩
    exact ⟨lam, hlam, fun B hB => (h B hB).ge, fun B hB => (h B hB).le⟩

end Acts

/-! ## Chain lemmas -/

lemma A_mono (σ : Equiv.Perm (Fin m)) {j k : ℕ} (h : j ≤ k) : A σ j ⊆ A σ k := by
  intro s hs; simp only [A, mem_filter, mem_univ, true_and] at hs ⊢; omega

lemma chain_nested {σ : Equiv.Perm (Fin m)} {B C : Finset (Fin m)} (hB : B ∈ chain σ)
    (hC : C ∈ chain σ) : B ⊆ C ∨ C ⊆ B := by
  obtain ⟨j, -, -, rfl⟩ := mem_chain.mp hB
  obtain ⟨k, -, -, rfl⟩ := mem_chain.mp hC
  rcases le_total j k with h | h
  · exact Or.inl (A_mono σ h)
  · exact Or.inr (A_mono σ h)

/-- proper event: nonempty and not the whole state space -/
def Proper (B : Finset (Fin m)) : Prop := B.Nonempty ∧ B ≠ univ

lemma chain_proper {σ : Equiv.Perm (Fin m)} {B : Finset (Fin m)} (hB : B ∈ chain σ) :
    Proper B := by
  obtain ⟨k, hk1, hk2, rfl⟩ := mem_chain.mp hB
  constructor
  · refine ⟨σ ⟨0, by omega⟩, ?_⟩
    simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]; omega
  · intro h
    have : σ ⟨m - 1, by omega⟩ ∈ A σ k := by rw [h]; exact mem_univ _
    simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at this; omega

/-- upper level sets of `x` that are neither empty nor everything lie on the chain of any `σ`
with `x ∈ C_σ`. -/
lemma level_mem_chain {σ : Equiv.Perm (Fin m)} {x : Fin m → ℝ} (hx : x ∈ Cone σ) (c : ℝ)
    (h1 : ∃ s, c ≤ x s) (h2 : ∃ s, x s < c) : univ.filter (fun s => c ≤ x s) ∈ chain σ := by
  classical
  obtain ⟨s1, hs1⟩ := h1
  obtain ⟨s2, hs2⟩ := h2
  have hex : ∃ j, j < m ∧ ys σ x j < c :=
    ⟨(σ.symm s2).val, (σ.symm s2).isLt, by rw [ys_fin, Equiv.apply_symm_apply]; exact hs2⟩
  set j0 := Nat.find hex with hj0
  obtain ⟨hj0m, hj0c⟩ := Nat.find_spec hex
  have hj0pos : j0 ≠ 0 := by
    intro h0
    rw [← hj0, h0] at hj0c
    have := ys_anti hx (i := 0) (j := (σ.symm s1).val) (Nat.zero_le _) (σ.symm s1).isLt
    rw [ys_fin, Equiv.apply_symm_apply] at this
    linarith
  have hk : ¬ (j0 - 1 < m ∧ ys σ x (j0 - 1) < c) := Nat.find_min hex (by omega)
  have hkc : c ≤ ys σ x (j0 - 1) := by
    by_contra h; exact hk ⟨by omega, lt_of_not_ge h⟩
  have e := A_eq_level hx (k := j0 - 1) (by omega) c hkc (by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0pos)]; exact hj0c)
  rw [← e]
  exact mem_chain.mpr ⟨j0 - 1 + 1, by omega, by omega, rfl⟩

lemma exists_chain_mem {B : Finset (Fin m)} (hB : Proper B) : ∃ σ, B ∈ chain σ := by
  classical
  let x : Fin m → ℝ := fun s => if s ∈ B then 1 else 0
  refine ⟨dec x, ?_⟩
  have e : univ.filter (fun s => (1 : ℝ) ≤ x s) = B := by
    ext s; by_cases h : s ∈ B <;> simp [x, h]
  rw [← e]
  apply level_mem_chain (dec_mem x)
  · obtain ⟨s, hs⟩ := hB.1; exact ⟨s, by simp [x, hs]⟩
  · obtain ⟨s, hs⟩ : ∃ s, s ∉ B := by
      by_contra h; push Not at h; exact hB.2 (eq_univ_iff_forall.mpr h)
    exact ⟨s, by simp [x, hs]⟩

lemma exists_chain_mem₂ {B C : Finset (Fin m)} (hB : Proper B) (hC : Proper C) (hBC : B ⊂ C) :
    ∃ σ, B ∈ chain σ ∧ C ∈ chain σ := by
  classical
  let x : Fin m → ℝ := fun s => (if s ∈ B then 1 else 0) + (if s ∈ C then 1 else 0)
  have hsub := hBC.1
  refine ⟨dec x, ?_, ?_⟩
  · have e : univ.filter (fun s => (2 : ℝ) ≤ x s) = B := by
      ext s
      by_cases h : s ∈ B
      · simp [x, h, hsub h]; norm_num
      · by_cases h' : s ∈ C <;> simp [x, h, h']
    rw [← e]
    apply level_mem_chain (dec_mem x)
    · obtain ⟨s, hs⟩ := hB.1; exact ⟨s, by simp [x, hs, hsub hs]; norm_num⟩
    · obtain ⟨s, hsC, hsB⟩ := exists_of_ssubset hBC
      exact ⟨s, by simp [x, hsB, hsC]⟩
  · have e : univ.filter (fun s => (1 : ℝ) ≤ x s) = C := by
      ext s
      by_cases h : s ∈ B
      · simp [x, h, hsub h]
      · by_cases h' : s ∈ C <;> simp [x, h, h']
    rw [← e]
    apply level_mem_chain (dec_mem x)
    · obtain ⟨s, hs⟩ := hC.1; exact ⟨s, by by_cases h : s ∈ B <;> simp [x, h, hs]⟩
    · obtain ⟨s, hs⟩ : ∃ s, s ∉ C := by
        by_contra h; push Not at h; exact hC.2 (eq_univ_iff_forall.mpr h)
      have hsB : s ∉ B := fun h => hs (hsub h)
      exact ⟨s, by simp [x, hs, hsB]⟩

/-- Faithfulness check: for a set function with `v ∅ = 0`, `v S = 1` the first form equals the
second (marginal-vector) form `∑_k x_{σ(k)} (v(A^σ_k) - v(A^σ_{k-1}))` of the CREDIT formula. -/
lemma chq_eq_marginal (hm : 0 < m) (v : Finset (Fin m) → ℝ) (h0 : v ∅ = 0) (h1 : v univ = 1)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ) :
    chq v σ x = ∑ j : Fin m, x (σ j) * (v (A σ (j.val + 1)) - v (A σ j.val)) := by
  have abel : ∀ N : ℕ, 1 ≤ N → ∀ (y V : ℕ → ℝ),
      ∑ j ∈ range N, y j * (V (j + 1) - V j) =
        y (N - 1) * V N - y 0 * V 0 + ∑ k ∈ range (N - 1), (y k - y (k + 1)) * V (k + 1) := by
    intro N hN y V
    induction N, hN using Nat.le_induction with
    | base => simp; ring
    | succ N hN ih =>
      rw [sum_range_succ, ih]
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel, sum_range_succ]
      ring
  have hA0 : A σ 0 = ∅ := by ext s; simp [A]
  have hAm : A σ m = univ := by ext s; simp [A]
  have := abel m hm (ys σ x) (fun k => v (A σ k))
  simp only [hA0, hAm, h0, h1, mul_zero, sub_zero, mul_one] at this
  rw [chq, ← this, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl; intro j _; rw [ys_fin]

/-! ## Rigidity (Theorem 3.21) -/

/-- Hypothesis (H): for adjacent `σ, τ = σ ∘ (a b)` with `b = a + 1`, the vectors
`(v_i(A))_{A ∈ 𝒞(σ) ∩ 𝒞(τ)}`, `i ∈ N`, are affinely independent. -/
def HypH (v : Fin n → Finset (Fin m) → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), ∀ a b : Fin m, b.val = a.val + 1 →
    AffineIndependent ℝ (fun i : Fin n =>
      fun B : {B // B ∈ chain σ ∩ chain (σ * Equiv.swap a b)} => v i B.1)

lemma hypH_apply {v : Fin n → Finset (Fin m) → ℝ} (hH : HypH v) (σ : Equiv.Perm (Fin m))
    (a b : Fin m) (hab : b.val = a.val + 1) (c : Fin n → ℝ) (hc : ∑ i, c i = 0)
    (hz : ∀ B ∈ chain σ ∩ chain (σ * Equiv.swap a b), ∑ i, c i * v i B = 0) : c = 0 := by
  have h := (affineIndependent_iff_of_fintype ℝ _).mp (hH σ a b hab) c hc (by
    rw [Finset.weightedVSub_eq_linear_combination _ hc]
    funext B
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hz B.1 B.2)
  funext i; exact h i

section Acts2

variable {L : Type*}

lemma vmix_sub (lam mu : Fin n → ℝ) (v : Fin n → Finset (Fin m) → ℝ) (B : Finset (Fin m)) :
    ∑ i, (lam - mu) i * v i B = vmix lam v B - vmix mu v B := by
  simp only [vmix, Pi.sub_apply, sub_mul, sum_sub_distrib]

/-- **Rigidity (CREDIT Part C, Theorem 3.21).** Under (H): CP ⇔ FP ⇔ `v_0 = v_λ` on `2^S` for
some `λ ∈ Δ_n`, and this `λ` is unique. -/
theorem rigidity (hm : 2 ≤ m) (u : L → ℝ) (hU : (interior (Set.range u)).Nonempty)
    (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ)
    (hv0e : v0 ∅ = 0) (hv0u : v0 univ = 1) (hve : ∀ i, v i ∅ = 0) (hvu : ∀ i, v i univ = 1)
    (hH : HypH v) :
    (CP u v0 v ↔ FP u v0 v) ∧
    (FP u v0 v ↔ ∃ lam ∈ Delta n, ∀ B, v0 B = vmix lam v B) ∧
    (∀ lam ∈ Delta n, ∀ lam' ∈ Delta n, (∀ B, v0 B = vmix lam v B) →
      (∀ B, v0 B = vmix lam' v B) → lam = lam') := by
  have glob_FP : (∃ lam ∈ Delta n, ∀ B, v0 B = vmix lam v B) → FP u v0 v := by
    rintro ⟨lam, hlam, h⟩
    rw [theoremE hm u hU]
    intro σ τ
    exact ⟨lam, hlam, fun B _ => (h B).ge, fun B _ => (h B).le⟩
  have CP_glob : CP u v0 v → ∃ lam ∈ Delta n, ∀ B, v0 B = vmix lam v B := by
    intro hCP
    have hch := (corCP hm u hU v0 v).mp hCP
    obtain ⟨lam1, hlam1, h1⟩ := hch 1
    have all : ∀ σ : Equiv.Perm (Fin m), ∀ B ∈ chain σ, v0 B = vmix lam1 v B := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      intro σ
      induction σ using Submonoid.induction_of_closure_eq_top_right
        (Equiv.Perm.mclosure_swap_castSucc_succ m') with
      | one => exact h1
      | mul_right σ y hy ih =>
        obtain ⟨i, rfl⟩ := hy
        obtain ⟨mu, hmu, hmuE⟩ := hch (σ * Equiv.swap i.castSucc i.succ)
        have hc := hypH_apply hH σ i.castSucc i.succ (by simp) (lam1 - mu)
          (by simp [sum_sub_distrib, hlam1.2, hmu.2]) (by
            intro B hB
            rw [mem_inter] at hB
            rw [vmix_sub, ← ih B hB.1, ← hmuE B hB.2, sub_self])
        have : mu = lam1 := by
          funext j; have := congrFun hc j; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
        intro B hB; rw [hmuE B hB, this]
    refine ⟨lam1, hlam1, fun B => ?_⟩
    by_cases hBe : B = ∅
    · subst hBe; simp [vmix, hv0e, hve]
    by_cases hBu : B = univ
    · subst hBu; simp [vmix, hv0u, hvu, hlam1.2]
    obtain ⟨σ, hσ⟩ := exists_chain_mem ⟨nonempty_iff_ne_empty.mpr hBe, hBu⟩
    exact all σ B hσ
  have FP_CP : FP u v0 v → CP u v0 v := fun h f g _ hfg => h f g hfg
  refine ⟨⟨fun h => glob_FP (CP_glob h), FP_CP⟩, ⟨fun h => CP_glob (FP_CP h), glob_FP⟩, ?_⟩
  intro lam hlam lam' hlam' h h'
  have hc := hypH_apply hH 1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl (lam - lam')
    (by simp [sum_sub_distrib, hlam.2, hlam'.2])
    (fun B _ => by rw [vmix_sub, ← h B, ← h' B, sub_self])
  funext j; have := congrFun hc j; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith

/-! ## Two individuals (Theorem 3.22) and two states (Corollary 3.23) -/

lemma vmix_two (lam : Fin 2 → ℝ) (v1 v2 : Finset (Fin m) → ℝ) (B : Finset (Fin m)) :
    vmix lam ![v1, v2] B = lam 0 * v1 B + lam 1 * v2 B := by
  simp [vmix, Fin.sum_univ_two]

lemma condE_two (v0 v1 v2 : Finset (Fin m) → ℝ) (σ τ : Equiv.Perm (Fin m)) :
    (∃ lam ∈ Delta 2, condE v0 ![v1, v2] σ τ lam) ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ B ∈ chain σ, v2 B + t * (v1 B - v2 B) ≤ v0 B) ∧
      (∀ B ∈ chain τ, v0 B ≤ v2 B + t * (v1 B - v2 B)) := by
  constructor
  · rintro ⟨lam, ⟨hpos, hsum⟩, h1, h2⟩
    rw [Fin.sum_univ_two] at hsum
    have e : ∀ B, vmix lam ![v1, v2] B = v2 B + lam 0 * (v1 B - v2 B) := by
      intro B; rw [vmix_two]; have : lam 1 = 1 - lam 0 := by linarith
      rw [this]; ring
    refine ⟨lam 0, hpos 0, by linarith [hpos 1], fun B hB => ?_, fun B hB => ?_⟩
    · rw [← e]; exact h1 B hB
    · rw [← e]; exact h2 B hB
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    have e : ∀ B, vmix ![t, 1 - t] ![v1, v2] B = v2 B + t * (v1 B - v2 B) := by
      intro B; rw [vmix_two]; simp; ring
    refine ⟨![t, 1 - t], ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩, fun B hB => ?_,
      fun B hB => ?_⟩
    · fin_cases i <;> simp <;> linarith
    · rw [e]; exact h1 B hB
    · rw [e]; exact h2 B hB

/-- `d = v_1 - v_2` -/
def dd (v1 v2 : Finset (Fin m) → ℝ) (B : Finset (Fin m)) : ℝ := v1 B - v2 B

/-- `ℓ = (v_0 - v_2)/d` -/
noncomputable def ell (v0 v1 v2 : Finset (Fin m) → ℝ) (B : Finset (Fin m)) : ℝ :=
  (v0 B - v2 B) / (v1 B - v2 B)

/-- **Two individuals (CREDIT Part C, Theorem 3.22).** -/
theorem twoIndividuals (hm : 2 ≤ m) (u : L → ℝ) (hU : (interior (Set.range u)).Nonempty)
    (v0 v1 v2 : Finset (Fin m) → ℝ) :
    FP u v0 ![v1, v2] ↔
      (∀ B, Proper B → dd v1 v2 B = 0 → v0 B = v1 B) ∧
      (∀ B, Proper B → dd v1 v2 B ≠ 0 → 0 ≤ ell v0 v1 v2 B ∧ ell v0 v1 v2 B ≤ 1) ∧
      ∃ lp lm : ℝ, (∀ B, Proper B → 0 < dd v1 v2 B → ell v0 v1 v2 B = lp) ∧
        (∀ B, Proper B → dd v1 v2 B < 0 → ell v0 v1 v2 B = lm) ∧
        ((∃ B C, Proper B ∧ Proper C ∧ B ⊂ C ∧ dd v1 v2 B * dd v1 v2 C < 0) → lp = lm) := by
  classical
  rw [theoremE hm u hU]
  have key := fun σ τ => condE_two v0 v1 v2 σ τ
  simp only [condE] at key
  simp only [key]
  -- elementary equivalences
  have up_pos : ∀ B t, 0 < dd v1 v2 B →
      (v2 B + t * (v1 B - v2 B) ≤ v0 B ↔ t ≤ ell v0 v1 v2 B) := by
    intro B t h; unfold dd at h; unfold ell
    rw [le_div_iff₀ h]; constructor <;> intro <;> linarith
  have lo_pos : ∀ B t, 0 < dd v1 v2 B →
      (v0 B ≤ v2 B + t * (v1 B - v2 B) ↔ ell v0 v1 v2 B ≤ t) := by
    intro B t h; unfold dd at h; unfold ell
    rw [div_le_iff₀ h]; constructor <;> intro <;> linarith
  have up_neg : ∀ B t, dd v1 v2 B < 0 →
      (v2 B + t * (v1 B - v2 B) ≤ v0 B ↔ ell v0 v1 v2 B ≤ t) := by
    intro B t h; unfold dd at h; unfold ell
    rw [div_le_iff_of_neg h]; constructor <;> intro <;> linarith
  have lo_neg : ∀ B t, dd v1 v2 B < 0 →
      (v0 B ≤ v2 B + t * (v1 B - v2 B) ↔ t ≤ ell v0 v1 v2 B) := by
    intro B t h; unfold dd at h; unfold ell
    rw [le_div_iff_of_neg h]; constructor <;> intro <;> linarith
  constructor
  · intro HE
    -- diagonal consequences
    have diag : ∀ B, Proper B → ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ v0 B = v2 B + t * (v1 B - v2 B) := by
      intro B hB
      obtain ⟨σ, hσ⟩ := exists_chain_mem hB
      obtain ⟨t, ht0, ht1, h1, h2⟩ := HE σ σ
      exact ⟨t, ht0, ht1, le_antisymm (h2 B hσ) (h1 B hσ)⟩
    have ell_eq : ∀ B t, dd v1 v2 B ≠ 0 → v0 B = v2 B + t * (v1 B - v2 B) →
        ell v0 v1 v2 B = t := by
      intro B t hd he; unfold dd at hd; unfold ell; rw [he, div_eq_iff hd]; ring
    have hpos : ∀ B C, Proper B → Proper C → 0 < dd v1 v2 B → 0 < dd v1 v2 C →
        ell v0 v1 v2 C ≤ ell v0 v1 v2 B := by
      intro B C hB hC hdB hdC
      obtain ⟨σ, hσ⟩ := exists_chain_mem hB
      obtain ⟨τ, hτ⟩ := exists_chain_mem hC
      obtain ⟨t, -, -, h1, h2⟩ := HE σ τ
      exact le_trans ((lo_pos C t hdC).mp (h2 C hτ)) ((up_pos B t hdB).mp (h1 B hσ))
    have hneg : ∀ B C, Proper B → Proper C → dd v1 v2 B < 0 → dd v1 v2 C < 0 →
        ell v0 v1 v2 B ≤ ell v0 v1 v2 C := by
      intro B C hB hC hdB hdC
      obtain ⟨σ, hσ⟩ := exists_chain_mem hB
      obtain ⟨τ, hτ⟩ := exists_chain_mem hC
      obtain ⟨t, -, -, h1, h2⟩ := HE σ τ
      exact le_trans ((up_neg B t hdB).mp (h1 B hσ)) ((lo_neg C t hdC).mp (h2 C hτ))
    refine ⟨?_, ?_, ?_⟩
    · intro B hB hd
      obtain ⟨t, -, -, he⟩ := diag B hB
      unfold dd at hd
      rw [he]; have : v1 B - v2 B = 0 := hd
      rw [this]; linarith
    · intro B hB hd
      obtain ⟨t, ht0, ht1, he⟩ := diag B hB
      rw [ell_eq B t hd he]; exact ⟨ht0, ht1⟩
    · let lp : ℝ := if h : ∃ B, Proper B ∧ 0 < dd v1 v2 B then ell v0 v1 v2 h.choose else 0
      let lm : ℝ := if h : ∃ B, Proper B ∧ dd v1 v2 B < 0 then ell v0 v1 v2 h.choose else 0
      have hlp : ∀ B, Proper B → 0 < dd v1 v2 B → ell v0 v1 v2 B = lp := by
        intro B hB hd
        have h : ∃ B, Proper B ∧ 0 < dd v1 v2 B := ⟨B, hB, hd⟩
        simp only [lp, dif_pos h]
        exact le_antisymm (hpos _ _ h.choose_spec.1 hB h.choose_spec.2 hd)
          (hpos _ _ hB h.choose_spec.1 hd h.choose_spec.2)
      have hlm : ∀ B, Proper B → dd v1 v2 B < 0 → ell v0 v1 v2 B = lm := by
        intro B hB hd
        have h : ∃ B, Proper B ∧ dd v1 v2 B < 0 := ⟨B, hB, hd⟩
        simp only [lm, dif_pos h]
        exact le_antisymm (hneg _ _ hB h.choose_spec.1 hd h.choose_spec.2)
          (hneg _ _ h.choose_spec.1 hB h.choose_spec.2 hd)
      refine ⟨lp, lm, hlp, hlm, ?_⟩
      rintro ⟨B, C, hB, hC, hBC, hprod⟩
      obtain ⟨σ, hσB, hσC⟩ := exists_chain_mem₂ hB hC hBC
      obtain ⟨t, -, -, h1, h2⟩ := HE σ σ
      have eB : ell v0 v1 v2 B = t := ell_eq B t (by intro h; rw [h, zero_mul] at hprod; linarith)
        (le_antisymm (h2 B hσB) (h1 B hσB))
      have eC : ell v0 v1 v2 C = t := ell_eq C t (by intro h; rw [h, mul_zero] at hprod; linarith)
        (le_antisymm (h2 C hσC) (h1 C hσC))
      rcases lt_or_gt_of_ne (show dd v1 v2 B ≠ 0 by intro h; rw [h, zero_mul] at hprod; linarith)
        with hdB | hdB
      · have hdC : 0 < dd v1 v2 C := by
          by_contra h; push Not at h; nlinarith
        rw [← hlp C hC hdC, ← hlm B hB hdB, eB, eC]
      · have hdC : dd v1 v2 C < 0 := by
          by_contra h; push Not at h; nlinarith
        rw [← hlp B hB hdB, ← hlm C hC hdC, eB, eC]
  · rintro ⟨hi, hii, lp, lm, hlp, hlm, hiv⟩ σ τ
    -- opposite signs on one chain force lp = lm
    have same : ∀ ρ : Equiv.Perm (Fin m), ∀ B ∈ chain ρ, ∀ C ∈ chain ρ, 0 < dd v1 v2 B →
        dd v1 v2 C < 0 → lp = lm := by
      intro ρ B hB C hC hdB hdC
      have hne : B ≠ C := by intro h; rw [h] at hdB; linarith
      apply hiv
      rcases chain_nested hB hC with h | h
      · exact ⟨B, C, chain_proper hB, chain_proper hC, ssubset_of_subset_of_ne h hne,
          by nlinarith⟩
      · exact ⟨C, B, chain_proper hC, chain_proper hB, ssubset_of_subset_of_ne h (Ne.symm hne),
          by nlinarith⟩
    have lp01 : (∃ B, Proper B ∧ 0 < dd v1 v2 B) → 0 ≤ lp ∧ lp ≤ 1 := by
      rintro ⟨B, hB, hd⟩; rw [← hlp B hB hd]; exact hii B hB (ne_of_gt hd)
    have lm01 : (∃ B, Proper B ∧ dd v1 v2 B < 0) → 0 ≤ lm ∧ lm ≤ 1 := by
      rintro ⟨B, hB, hd⟩; rw [← hlm B hB hd]; exact hii B hB (ne_of_lt hd)
    let L1 : ℝ := if ∃ B ∈ chain σ, dd v1 v2 B < 0 then lm else 0
    let L2 : ℝ := if ∃ C ∈ chain τ, 0 < dd v1 v2 C then lp else 0
    refine ⟨max 0 (max L1 L2), le_max_left _ _, ?_, ?_, ?_⟩
    · apply max_le zero_le_one (max_le ?_ ?_)
      · simp only [L1]; split_ifs with h
        · obtain ⟨B, hB, hd⟩ := h; exact (lm01 ⟨B, chain_proper hB, hd⟩).2
        · exact zero_le_one
      · simp only [L2]; split_ifs with h
        · obtain ⟨B, hB, hd⟩ := h; exact (lp01 ⟨B, chain_proper hB, hd⟩).2
        · exact zero_le_one
    · intro B hB
      have hBp := chain_proper hB
      rcases lt_trichotomy (dd v1 v2 B) 0 with hd | hd | hd
      · rw [up_neg B _ hd, hlm B hBp hd]
        apply le_trans _ (le_max_right _ _); apply le_trans _ (le_max_left _ _)
        simp only [L1]; rw [if_pos ⟨B, hB, hd⟩]
      · have h1 := hi B hBp hd; unfold dd at hd; rw [hd, mul_zero, add_zero, h1]
        linarith
      · rw [up_pos B _ hd, hlp B hBp hd]
        apply max_le (lp01 ⟨B, hBp, hd⟩).1 (max_le ?_ ?_)
        · simp only [L1]; split_ifs with h
          · obtain ⟨C, hC, hdC⟩ := h; rw [same σ B hB C hC hd hdC]
          · exact (lp01 ⟨B, hBp, hd⟩).1
        · simp only [L2]; split_ifs with h
          · exact le_rfl
          · exact (lp01 ⟨B, hBp, hd⟩).1
    · intro C hC
      have hCp := chain_proper hC
      rcases lt_trichotomy (dd v1 v2 C) 0 with hd | hd | hd
      · rw [lo_neg C _ hd, hlm C hCp hd]
        apply max_le (lm01 ⟨C, hCp, hd⟩).1 (max_le ?_ ?_)
        · simp only [L1]; split_ifs with h
          · exact le_rfl
          · exact (lm01 ⟨C, hCp, hd⟩).1
        · simp only [L2]; split_ifs with h
          · obtain ⟨B, hB, hdB⟩ := h; rw [same τ B hB C hC hdB hd]
          · exact (lm01 ⟨C, hCp, hd⟩).1
      · have h1 := hi C hCp hd; unfold dd at hd; rw [hd, mul_zero, add_zero, h1]
        linarith
      · rw [lo_pos C _ hd, hlp C hCp hd]
        apply le_trans _ (le_max_right _ _); apply le_trans _ (le_max_right _ _)
        simp only [L2]; rw [if_pos ⟨C, hC, hd⟩]

/-- **Two states, two individuals (CREDIT Part C, Corollary 3.23).** -/
theorem twoStatesTwoIndividuals (u : L → ℝ) (hU : (interior (Set.range u)).Nonempty)
    (v0 v1 v2 : Finset (Fin 2) → ℝ) (lam1 lam2 : ℝ)
    (h1 : v1 {0} ≠ v2 {0}) (h2 : v1 {1} ≠ v2 {1})
    (e1 : v0 {0} = lam1 * v1 {0} + (1 - lam1) * v2 {0})
    (e2 : v0 {1} = lam2 * v1 {1} + (1 - lam2) * v2 {1}) :
    FP u v0 ![v1, v2] ↔
      (0 ≤ lam1 ∧ lam1 ≤ 1 ∧ 0 ≤ lam2 ∧ lam2 ≤ 1) ∧
      (0 < (v1 {0} - v2 {0}) * (v1 {1} - v2 {1}) → lam1 = lam2) := by
  classical
  have hprop : ∀ B : Finset (Fin 2), Proper B → B = {0} ∨ B = {1} := by
    unfold Proper; decide
  have hnest : ∀ B C : Finset (Fin 2), Proper B → Proper C → ¬ B ⊂ C := by
    unfold Proper; decide
  have p0 : Proper ({0} : Finset (Fin 2)) := by unfold Proper; decide
  have p1 : Proper ({1} : Finset (Fin 2)) := by unfold Proper; decide
  have d0 : v1 {0} - v2 {0} ≠ 0 := sub_ne_zero.mpr h1
  have d1 : v1 {1} - v2 {1} ≠ 0 := sub_ne_zero.mpr h2
  have l0 : ell v0 v1 v2 {0} = lam1 := by
    unfold ell; rw [e1, div_eq_iff d0]; ring
  have l1 : ell v0 v1 v2 {1} = lam2 := by
    unfold ell; rw [e2, div_eq_iff d1]; ring
  rw [twoIndividuals le_rfl u hU]
  unfold dd
  constructor
  · rintro ⟨-, hii, lp, lm, hlp, hlm, -⟩
    have a0 := hii {0} p0 d0
    have a1 := hii {1} p1 d1
    rw [l0] at a0; rw [l1] at a1
    refine ⟨⟨a0.1, a0.2, a1.1, a1.2⟩, fun hprod => ?_⟩
    rcases lt_or_gt_of_ne d0 with hd0 | hd0
    · have hd1 : v1 {1} - v2 {1} < 0 := by
        by_contra h; push Not at h; nlinarith [lt_of_le_of_ne h (Ne.symm d1)]
      rw [← l0, ← l1, hlm _ p0 hd0, hlm _ p1 hd1]
    · have hd1 : 0 < v1 {1} - v2 {1} := by
        by_contra h; push Not at h; nlinarith [lt_of_le_of_ne h d1]
      rw [← l0, ← l1, hlp _ p0 hd0, hlp _ p1 hd1]
  · rintro ⟨⟨a, b, c, d⟩, heq⟩
    refine ⟨fun B hB hd => ?_, fun B hB _ => ?_, if 0 < v1 {0} - v2 {0} then lam1 else lam2,
      if v1 {0} - v2 {0} < 0 then lam1 else lam2, fun B hB hd => ?_, fun B hB hd => ?_,
      fun ⟨B, C, hB, hC, hBC, _⟩ => absurd hBC (hnest B C hB hC)⟩
    · rcases hprop B hB with rfl | rfl
      · exact absurd hd d0
      · exact absurd hd d1
    · rcases hprop B hB with rfl | rfl
      · rw [l0]; exact ⟨a, b⟩
      · rw [l1]; exact ⟨c, d⟩
    · rcases hprop B hB with rfl | rfl
      · rw [l0, if_pos hd]
      · rw [l1]; split_ifs with h
        · exact (heq (mul_pos h hd)).symm
        · rfl
    · rcases hprop B hB with rfl | rfl
      · rw [l0, if_pos hd]
      · rw [l1]; split_ifs with h
        · exact (heq (mul_pos_of_neg_of_neg h hd)).symm
        · rfl

end Acts2

end LPC.Choquet


namespace AggCEU
open LPC.Choquet Finset

/-! ## capacities on 2 and 3 states -/

/-- capacity (document): monotone, `v ∅ = 0`, `v S = 1`, values in `[0,1]` follow -/
def IsCap {m : ℕ} (v : Finset (Fin m) → ℝ) : Prop :=
  (∀ s t, s ⊆ t → v s ≤ v t) ∧ v ∅ = 0 ∧ v univ = 1

/-- convex = supermodular -/
def Supermod {m : ℕ} (v : Finset (Fin m) → ℝ) : Prop :=
  ∀ s t, v s + v t ≤ v (s ∪ t) + v (s ∩ t)

/-- values on `{1},{2},{3},{12},{13},{23}` -/
noncomputable def cap3 (a b c d e f : ℝ) (s : Finset (Fin 3)) : ℝ :=
  if 0 ∈ s then (if 1 ∈ s then (if 2 ∈ s then 1 else d) else (if 2 ∈ s then e else a))
  else (if 1 ∈ s then (if 2 ∈ s then f else b) else (if 2 ∈ s then c else 0))

noncomputable def cap2 (a b : ℝ) (s : Finset (Fin 2)) : ℝ :=
  if 0 ∈ s then (if 1 ∈ s then 1 else a) else (if 1 ∈ s then b else 0)

lemma cap3_isCap (a b c d e f : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ d ∧ b ≤ d ∧ a ≤ e ∧ c ≤ e ∧
    b ≤ f ∧ c ≤ f ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) : IsCap (cap3 a b c d e f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨fun s t hst => ?_, by simp [cap3], by simp [cap3]⟩
  have i0 : (0 : Fin 3) ∈ s → (0 : Fin 3) ∈ t := fun h => hst h
  have i1 : (1 : Fin 3) ∈ s → (1 : Fin 3) ∈ t := fun h => hst h
  have i2 : (2 : Fin 3) ∈ s → (2 : Fin 3) ∈ t := fun h => hst h
  unfold cap3
  by_cases a0 : (0 : Fin 3) ∈ s <;> by_cases a1 : (1 : Fin 3) ∈ s <;>
    by_cases a2 : (2 : Fin 3) ∈ s <;> by_cases b0 : (0 : Fin 3) ∈ t <;>
    by_cases b1 : (1 : Fin 3) ∈ t <;> by_cases b2 : (2 : Fin 3) ∈ t <;>
    simp only [a0, a1, a2, b0, b1, b2, if_true, if_false, not_true, not_false_iff,
      imp_false, imp_true_iff, forall_const] at i0 i1 i2 ⊢ <;>
    linarith

lemma cap3_supermod (a b c d e f : ℝ) (h : a + b ≤ d ∧ a + c ≤ e ∧ b + c ≤ f ∧
    d + e ≤ 1 + a ∧ d + f ≤ 1 + b ∧ e + f ≤ 1 + c ∧
    d + c ≤ 1 ∧ e + b ≤ 1 ∧ f + a ≤ 1 ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ d ∧ b ≤ d ∧ a ≤ e ∧ c ≤ e ∧
    b ≤ f ∧ c ≤ f ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) : Supermod (cap3 a b c d e f) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  intro s t
  unfold cap3
  simp only [mem_union, mem_inter]
  by_cases a0 : (0 : Fin 3) ∈ s <;> by_cases a1 : (1 : Fin 3) ∈ s <;>
    by_cases a2 : (2 : Fin 3) ∈ s <;> by_cases b0 : (0 : Fin 3) ∈ t <;>
    by_cases b1 : (1 : Fin 3) ∈ t <;> by_cases b2 : (2 : Fin 3) ∈ t <;>
    simp only [a0, a1, a2, b0, b1, b2, if_true, if_false, or_true, true_or, or_false,
      and_true, and_false, true_and, false_and, or_self, and_self] <;>
    linarith

lemma A3_one (σ : Equiv.Perm (Fin 3)) : A σ 1 = {σ 0} := by
  ext s
  obtain ⟨j, rfl⟩ := σ.surjective s
  simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, mem_singleton,
    σ.injective.eq_iff]
  fin_cases j <;> simp

lemma A3_two (σ : Equiv.Perm (Fin 3)) : A σ 2 = {σ 0, σ 1} := by
  ext s
  obtain ⟨j, rfl⟩ := σ.surjective s
  simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, mem_insert,
    mem_singleton, σ.injective.eq_iff]
  fin_cases j <;> simp

lemma chain3 (σ : Equiv.Perm (Fin 3)) (B : Finset (Fin 3)) :
    B ∈ chain σ ↔ B = {σ 0} ∨ B = {σ 0, σ 1} := by
  rw [mem_chain]
  constructor
  · rintro ⟨k, h1, h2, rfl⟩
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · exact Or.inl (A3_one σ)
    · exact Or.inr (A3_two σ)
  · rintro (rfl | rfl)
    · exact ⟨1, le_rfl, by omega, A3_one σ⟩
    · exact ⟨2, by omega, le_rfl, A3_two σ⟩

lemma chq3 (v : Finset (Fin 3) → ℝ) (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    chq v σ x = x (σ 2) + (x (σ 0) - x (σ 1)) * v {σ 0} + (x (σ 1) - x (σ 2)) * v {σ 0, σ 1} := by
  unfold chq
  rw [show (3 - 1 : ℕ) = 2 from rfl, sum_range_succ, sum_range_one, A3_one, A3_two]
  simp [ys]
  ring

/-- the chain condition of Corollary CP -/
def ChainCond {m n : ℕ} (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), ∃ lam ∈ Delta n, ∀ B ∈ chain σ, v0 B = vmix lam v B

lemma delta3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    ![a, b, c] ∈ Delta 3 :=
  ⟨fun i => by fin_cases i <;> simpa, by rw [Fin.sum_univ_three]; exact h⟩

lemma delta2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) : ![a, b] ∈ Delta 2 :=
  ⟨fun i => by fin_cases i <;> simpa, by rw [Fin.sum_univ_two]; exact h⟩

lemma chain3_cond {n : ℕ} (v0 : Finset (Fin 3) → ℝ) (v : Fin n → Finset (Fin 3) → ℝ)
    (h : ∀ a b : Fin 3, a ≠ b → ∃ lam ∈ Delta n, v0 {a} = vmix lam v {a} ∧
      v0 {a, b} = vmix lam v {a, b}) : ChainCond v0 v := by
  intro σ
  have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  obtain ⟨lam, hl, h1, h2⟩ := h (σ 0) (σ 1) hne
  refine ⟨lam, hl, fun B hB => ?_⟩
  rcases (chain3 σ B).mp hB with rfl | rfl
  · exact h1
  · exact h2

/-! ## agg:ex:nonsuff (i): m = n = 2 -/
namespace N1
noncomputable def v1 := cap2 (1/2) (1/2)
noncomputable def v2 := cap2 (1/4) (1/4)
noncomputable def v0 := cap2 (1/2) (1/4)
noncomputable def vv : Fin 2 → Finset (Fin 2) → ℝ := ![v1, v2]

lemma cap2_isCap (a b : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ a ≤ 1 ∧ b ≤ 1) : IsCap (cap2 a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun s t hst => ?_, by simp [cap2], by simp [cap2]⟩
  have i0 : (0 : Fin 2) ∈ s → (0 : Fin 2) ∈ t := fun h => hst h
  have i1 : (1 : Fin 2) ∈ s → (1 : Fin 2) ∈ t := fun h => hst h
  unfold cap2
  by_cases a0 : (0 : Fin 2) ∈ s <;> by_cases a1 : (1 : Fin 2) ∈ s <;>
    by_cases b0 : (0 : Fin 2) ∈ t <;> by_cases b1 : (1 : Fin 2) ∈ t <;>
    simp only [a0, a1, b0, b1, if_true, if_false, not_true, not_false_iff,
      imp_false, imp_true_iff, forall_const] at i0 i1 ⊢ <;>
    linarith

lemma A2_one (σ : Equiv.Perm (Fin 2)) : A σ 1 = {σ 0} := by
  ext s
  obtain ⟨j, rfl⟩ := σ.surjective s
  simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, mem_singleton,
    σ.injective.eq_iff]
  fin_cases j <;> simp

lemma chq2 (v : Finset (Fin 2) → ℝ) (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℝ) :
    chq v σ x = x (σ 1) + (x (σ 0) - x (σ 1)) * v {σ 0} := by
  unfold chq
  rw [show (2 - 1 : ℕ) = 1 from rfl, sum_range_one, A2_one]
  simp [ys]

theorem nonsuff_i :
    IsCap v0 ∧ IsCap v1 ∧ IsCap v2 ∧ ChainCond v0 vv ∧
    (∀ i, choquet (vv i) ![0, 1] = choquet (vv i) ![1, 0]) ∧
    choquet v0 ![0, 1] = 1/4 ∧ choquet v0 ![1, 0] = 1/2 ∧
    ∀ {L : Type} (u : L → ℝ), (interior (Set.range u)).Nonempty → CP u v0 vv ∧ ¬ FP u v0 vv := by
  have cc : ChainCond v0 vv := by
    intro σ
    have h : ∀ a : Fin 2, ∃ lam ∈ Delta 2, v0 {a} = vmix lam vv {a} := by
      intro a
      fin_cases a
      · exact ⟨![1, 0], delta2 _ _ (by norm_num) le_rfl (by norm_num), by
          norm_num [vmix, vv, v0, v1, v2, cap2, Fin.sum_univ_two, Fin.ext_iff]⟩
      · exact ⟨![0, 1], delta2 _ _ le_rfl (by norm_num) (by norm_num), by
          norm_num [vmix, vv, v0, v1, v2, cap2, Fin.sum_univ_two, Fin.ext_iff]⟩
    obtain ⟨lam, hl, h1⟩ := h (σ 0)
    refine ⟨lam, hl, fun B hB => ?_⟩
    obtain ⟨k, k1, k2, rfl⟩ := mem_chain.mp hB
    have : k = 1 := by omega
    subst this; rw [A2_one]; exact h1
  have c1 : (![0, 1] : Fin 2 → ℝ) ∈ Cone (Equiv.swap 0 1) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have c2 : (![1, 0] : Fin 2 → ℝ) ∈ Cone (Equiv.refl _) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have e1 : ∀ v : Finset (Fin 2) → ℝ, choquet v ![0, 1] = v {1} := by
    intro v; rw [choquet_eq c1, chq2]; simp
  have e2 : ∀ v : Finset (Fin 2) → ℝ, choquet v ![1, 0] = v {0} := by
    intro v; rw [choquet_eq c2, chq2]; simp
  have ind : ∀ i, choquet (vv i) ![0, 1] = choquet (vv i) ![1, 0] := by
    intro i; rw [e1, e2]; fin_cases i <;> norm_num [vv, v1, v2, cap2, Fin.ext_iff]
  have x1 : choquet v0 ![0, 1] = 1/4 := by rw [e1]; norm_num [v0, cap2, Fin.ext_iff]
  have x2 : choquet v0 ![1, 0] = 1/2 := by rw [e2]; norm_num [v0, cap2, Fin.ext_iff]
  refine ⟨cap2_isCap _ _ (by norm_num), cap2_isCap _ _ (by norm_num),
    cap2_isCap _ _ (by norm_num), cc, ind, x1, x2, fun u hU => ⟨?_, ?_⟩⟩
  · exact (corCP le_rfl u hU v0 vv).mpr cc
  · rw [FP_iff_real le_rfl u hU]
    intro h
    have := h ![0, 1] ![1, 0] (fun i => (ind i).ge)
    rw [x1, x2] at this; norm_num at this
end N1

/-! ## agg:ex:nonsuff (ii): convex, m = n = 3 -/
namespace N2
noncomputable def v1 := cap3 (7/24) (1/24) (1/12) (1/3) (13/24) (1/6)
noncomputable def v2 := cap3 (1/24) (1/3) (1/24) (2/3) (1/3) (11/24)
noncomputable def v3 := cap3 (1/6) (1/3) (1/8) (13/24) (11/24) (1/2)
noncomputable def v0 := cap3 (31/168) (13/48) (17/168) (1/2) (13/28) (67/168)
noncomputable def vv : Fin 3 → Finset (Fin 3) → ℝ := ![v1, v2, v3]
noncomputable def xx : Fin 3 → ℝ := ![25/12, 13/12, -11/12]
def yy : Fin 3 → ℝ := ![0, 1, 0]

theorem nonsuff_ii_convex :
    (IsCap v0 ∧ IsCap v1 ∧ IsCap v2 ∧ IsCap v3) ∧
    (Supermod v0 ∧ Supermod v1 ∧ Supermod v2 ∧ Supermod v3) ∧
    ChainCond v0 vv ∧
    (∀ i, choquet (vv i) yy ≤ choquet (vv i) xx) ∧
    choquet v0 xx = 15/56 ∧ choquet v0 yy = 13/48 ∧
    ∀ {L : Type} (u : L → ℝ), (interior (Set.range u)).Nonempty → CP u v0 vv ∧ ¬ FP u v0 vv := by
  have cc : ChainCond v0 vv := by
    apply chain3_cond
    have w1 : ![(2/7:ℝ), 1/7, 4/7] ∈ Delta 3 :=
      delta3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have w2 : ![(3/14:ℝ), 1/42, 16/21] ∈ Delta 3 :=
      delta3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have w3 : ![(3/14:ℝ), 5/7, 1/14] ∈ Delta 3 :=
      delta3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | (refine ⟨_, w1, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, v3, cap3, Fin.sum_univ_three, Fin.ext_iff]; done)
      | (refine ⟨_, w2, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, v3, cap3, Fin.sum_univ_three, Fin.ext_iff]; done)
      | (refine ⟨_, w3, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, v3, cap3, Fin.sum_univ_three, Fin.ext_iff]; done)
  have cx : xx ∈ Cone (Equiv.refl _) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [xx] at hij ⊢ <;> norm_num
  have cy : yy ∈ Cone (Equiv.swap 0 1) := by
    intro i j hij
    have a : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    fin_cases i <;> fin_cases j <;> simp [yy, a] at hij ⊢
  have ex : ∀ v : Finset (Fin 3) → ℝ, choquet v xx = -11/12 + v {0} + 2 * v {0, 1} := by
    intro v; rw [choquet_eq cx, chq3]; simp [xx]; ring
  have ey : ∀ v : Finset (Fin 3) → ℝ, choquet v yy = v {1} := by
    intro v
    have a : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    rw [choquet_eq cy, chq3]; simp [yy, a]
  have ind : ∀ i, choquet (vv i) yy ≤ choquet (vv i) xx := by
    intro i; rw [ex, ey]; fin_cases i <;> norm_num [vv, v1, v2, v3, cap3, Fin.ext_iff]
  have x1 : choquet v0 xx = 15/56 := by rw [ex]; norm_num [v0, cap3, Fin.ext_iff]
  have x2 : choquet v0 yy = 13/48 := by rw [ey]; norm_num [v0, cap3, Fin.ext_iff]
  refine ⟨⟨cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num),
      cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num)⟩,
    ⟨cap3_supermod _ _ _ _ _ _ (by norm_num), cap3_supermod _ _ _ _ _ _ (by norm_num),
      cap3_supermod _ _ _ _ _ _ (by norm_num), cap3_supermod _ _ _ _ _ _ (by norm_num)⟩,
    cc, ind, x1, x2, fun u hU => ⟨?_, ?_⟩⟩
  · exact (corCP (by norm_num) u hU v0 vv).mpr cc
  · rw [FP_iff_real (by norm_num) u hU]
    intro h
    have := h xx yy ind
    rw [x1, x2] at this; norm_num at this
end N2

/-! ## agg:ex:nonsuff, non-convex instance: m = 3, n = 2 -/
namespace N3
noncomputable def v1 := cap3 (1/3) (1/3) (1/3) (2/3) (2/3) (2/3)
noncomputable def v2 := cap3 (1/6) (1/6) (1/6) (2/3) (2/3) (2/3)
noncomputable def v0 := cap3 (1/3) (1/6) (1/4) (2/3) (2/3) (2/3)
noncomputable def vv : Fin 2 → Finset (Fin 3) → ℝ := ![v1, v2]
def xx : Fin 3 → ℝ := ![0, 1, 0]
def yy : Fin 3 → ℝ := ![1, 0, 0]

theorem nonsuff_ii_nonconvex :
    (IsCap v0 ∧ IsCap v1 ∧ IsCap v2) ∧ ¬ Supermod v2 ∧ ChainCond v0 vv ∧
    (∀ i, choquet (vv i) xx = choquet (vv i) yy) ∧
    choquet v0 xx = 1/6 ∧ choquet v0 yy = 1/3 ∧
    ∀ {L : Type} (u : L → ℝ), (interior (Set.range u)).Nonempty → CP u v0 vv ∧ ¬ FP u v0 vv := by
  have cc : ChainCond v0 vv := by
    apply chain3_cond
    have w1 : ![(1:ℝ), 0] ∈ Delta 2 := delta2 _ _ (by norm_num) le_rfl (by norm_num)
    have w2 : ![(0:ℝ), 1] ∈ Delta 2 := delta2 _ _ le_rfl (by norm_num) (by norm_num)
    have w3 : ![(1/2:ℝ), 1/2] ∈ Delta 2 := delta2 _ _ (by norm_num) (by norm_num) (by norm_num)
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | (refine ⟨_, w1, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, cap3, Fin.sum_univ_two, Fin.ext_iff]; done)
      | (refine ⟨_, w2, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, cap3, Fin.sum_univ_two, Fin.ext_iff]; done)
      | (refine ⟨_, w3, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, cap3, Fin.sum_univ_two, Fin.ext_iff]; done)
  have a2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have cx : xx ∈ Cone (Equiv.swap 0 1) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [xx, a2] at hij ⊢
  have cy : yy ∈ Cone (Equiv.refl _) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [yy] at hij ⊢
  have ex : ∀ v : Finset (Fin 3) → ℝ, choquet v xx = v {1} := by
    intro v; rw [choquet_eq cx, chq3]; simp [xx, a2]
  have ey : ∀ v : Finset (Fin 3) → ℝ, choquet v yy = v {0} := by
    intro v; rw [choquet_eq cy, chq3]; simp [yy]
  have ind : ∀ i, choquet (vv i) xx = choquet (vv i) yy := by
    intro i; rw [ex, ey]; fin_cases i <;> norm_num [vv, v1, v2, cap3, Fin.ext_iff]
  have x1 : choquet v0 xx = 1/6 := by rw [ex]; norm_num [v0, cap3, Fin.ext_iff]
  have x2 : choquet v0 yy = 1/3 := by rw [ey]; norm_num [v0, cap3, Fin.ext_iff]
  refine ⟨⟨cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num),
      cap3_isCap _ _ _ _ _ _ (by norm_num)⟩, ?_, cc, ind, x1, x2, fun u hU => ⟨?_, ?_⟩⟩
  · intro h
    have := h {0, 1} {0, 2}
    have e1 : ({0, 1} : Finset (Fin 3)) ∪ {0, 2} = univ := by decide
    have e2 : ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = {0} := by decide
    rw [e1, e2] at this
    norm_num [v2, cap3, Fin.ext_iff] at this
  · exact (corCP (by norm_num) u hU v0 vv).mpr cc
  · rw [FP_iff_real (by norm_num) u hU]
    intro h
    have := h xx yy (fun i => (ind i).ge)
    rw [x1, x2] at this; norm_num at this
end N3

/-! ## agg:ex:D3 -/
namespace D3
noncomputable def v1 := cap3 (5/24) (1/24) (1/24) (3/4) (7/24) (5/24)
noncomputable def v2 := cap3 (1/8) (1/24) (1/6) (1/6) (7/12) (1/2)
noncomputable def v3 := cap3 (1/8) (1/4) (1/12) (5/12) (1/4) (3/4)
noncomputable def v0 := cap3 (35/216) (19/216) (49/432) (235/432) (41/108) (83/216)
noncomputable def vv : Fin 3 → Finset (Fin 3) → ℝ := ![v1, v2, v3]

/-- a certificate for the ordered pair of chains `({a},{a,b})`, `({c},{c,d})` -/
def Cert (a b c d : Fin 3) : Prop :=
  ∃ lam, lam ∈ Delta 3 ∧ vmix lam vv {a} ≤ v0 {a} ∧ vmix lam vv {a, b} ≤ v0 {a, b} ∧
    v0 {c} ≤ vmix lam vv {c} ∧ v0 {c, d} ≤ vmix lam vv {c, d}

set_option maxHeartbeats 1000000
lemma cert_123_123 : Cert 0 1 0 1 := by
  refine ⟨![(4/9), (1/12), (17/36)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_132 : Cert 0 1 0 2 := by
  refine ⟨![(4/9), (1/3), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_213 : Cert 0 1 1 0 := by
  refine ⟨![(4/9), (1/12), (17/36)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_231 : Cert 0 1 1 2 := by
  refine ⟨![(0/1), (0/1), (1/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_312 : Cert 0 1 2 0 := by
  refine ⟨![(0/1), (1/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_321 : Cert 0 1 2 1 := by
  refine ⟨![(0/1), (1/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_123 : Cert 0 2 0 1 := by
  refine ⟨![(4/9), (0/1), (5/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_132 : Cert 0 2 0 2 := by
  refine ⟨![(4/9), (1/3), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_213 : Cert 0 2 1 0 := by
  refine ⟨![(4/9), (0/1), (5/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_231 : Cert 0 2 1 2 := by
  refine ⟨![(0/1), (0/1), (1/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_312 : Cert 0 2 2 0 := by
  refine ⟨![(0/1), (7/18), (11/18)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_321 : Cert 0 2 2 1 := by
  refine ⟨![(0/1), (7/18), (11/18)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_123 : Cert 1 0 0 1 := by
  refine ⟨![(139/252), (19/84), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_132 : Cert 1 0 0 2 := by
  refine ⟨![(4/9), (1/3), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_213 : Cert 1 0 1 0 := by
  refine ⟨![(139/252), (19/84), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_231 : Cert 1 0 1 2 := by
  refine ⟨![(0/1), (7/9), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_312 : Cert 1 0 2 0 := by
  refine ⟨![(0/1), (1/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_321 : Cert 1 0 2 1 := by
  refine ⟨![(0/1), (1/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_123 : Cert 1 2 0 1 := by
  refine ⟨![(1/1), (0/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_132 : Cert 1 2 0 2 := by
  refine ⟨![(4/9), (5/9), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_213 : Cert 1 2 1 0 := by
  refine ⟨![(7/9), (0/1), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_231 : Cert 1 2 1 2 := by
  refine ⟨![(37/63), (4/21), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_312 : Cert 1 2 2 0 := by
  refine ⟨![(23/54), (31/54), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_321 : Cert 1 2 2 1 := by
  refine ⟨![(25/63), (38/63), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_123 : Cert 2 0 0 1 := by
  refine ⟨![(1/1), (0/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_132 : Cert 2 0 0 2 := by
  refine ⟨![(4/9), (1/3), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_213 : Cert 2 0 1 0 := by
  refine ⟨![(7/9), (0/1), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_231 : Cert 2 0 1 2 := by
  refine ⟨![(0/1), (0/1), (1/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_312 : Cert 2 0 2 0 := by
  refine ⟨![(2/45), (23/60), (103/180)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_321 : Cert 2 0 2 1 := by
  refine ⟨![(0/1), (13/36), (23/36)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_123 : Cert 2 1 0 1 := by
  refine ⟨![(1/1), (0/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_132 : Cert 2 1 0 2 := by
  refine ⟨![(4/9), (5/9), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_213 : Cert 2 1 1 0 := by
  refine ⟨![(7/9), (0/1), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_231 : Cert 2 1 1 2 := by
  refine ⟨![(37/63), (4/21), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_312 : Cert 2 1 2 0 := by
  refine ⟨![(23/54), (31/54), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_321 : Cert 2 1 2 1 := by
  refine ⟨![(119/288), (109/192), (11/576)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma all_cert (a b c d : Fin 3) (h1 : a ≠ b) (h2 : c ≠ d) : Cert a b c d := by
  fin_cases a <;> fin_cases b <;> (try exact absurd rfl h1) <;>
    fin_cases c <;> fin_cases d <;> (try exact absurd rfl h2) <;>
    first
    | exact cert_123_123
    | exact cert_123_132
    | exact cert_123_213
    | exact cert_123_231
    | exact cert_123_312
    | exact cert_123_321
    | exact cert_132_123
    | exact cert_132_132
    | exact cert_132_213
    | exact cert_132_231
    | exact cert_132_312
    | exact cert_132_321
    | exact cert_213_123
    | exact cert_213_132
    | exact cert_213_213
    | exact cert_213_231
    | exact cert_213_312
    | exact cert_213_321
    | exact cert_231_123
    | exact cert_231_132
    | exact cert_231_213
    | exact cert_231_231
    | exact cert_231_312
    | exact cert_231_321
    | exact cert_312_123
    | exact cert_312_132
    | exact cert_312_213
    | exact cert_312_231
    | exact cert_312_312
    | exact cert_312_321
    | exact cert_321_123
    | exact cert_321_132
    | exact cert_321_213
    | exact cert_321_231
    | exact cert_321_312
    | exact cert_321_321

theorem exD3 :
    (IsCap v0 ∧ IsCap v1 ∧ IsCap v2 ∧ IsCap v3) ∧
    (Supermod v0 ∧ Supermod v1 ∧ Supermod v2 ∧ Supermod v3) ∧
    (∀ σ τ : Equiv.Perm (Fin 3), ∃ lam ∈ Delta 3,
      (∀ B ∈ chain σ, vmix lam vv B ≤ v0 B) ∧ (∀ B ∈ chain τ, v0 B ≤ vmix lam vv B)) ∧
    (∀ {L : Type} (u : L → ℝ), (interior (Set.range u)).Nonempty → FP u v0 vv) ∧
    ¬ ∃ lam ∈ Delta 3, ∀ B, v0 B = vmix lam vv B := by
  have cond : ∀ σ τ : Equiv.Perm (Fin 3), ∃ lam ∈ Delta 3,
      (∀ B ∈ chain σ, vmix lam vv B ≤ v0 B) ∧ (∀ B ∈ chain τ, v0 B ≤ vmix lam vv B) := by
    intro σ τ
    have hne : ∀ π : Equiv.Perm (Fin 3), π 0 ≠ π 1 := fun π h => absurd (π.injective h) (by decide)
    obtain ⟨lam, hl, a, b, c, d⟩ := all_cert (σ 0) (σ 1) (τ 0) (τ 1) (hne σ) (hne τ)
    refine ⟨lam, hl, fun B hB => ?_, fun B hB => ?_⟩
    · rcases (chain3 σ B).mp hB with rfl | rfl
      exacts [a, b]
    · rcases (chain3 τ B).mp hB with rfl | rfl
      exacts [c, d]
  refine ⟨⟨cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num),
      cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num)⟩,
    ⟨cap3_supermod _ _ _ _ _ _ (by norm_num), cap3_supermod _ _ _ _ _ _ (by norm_num),
      cap3_supermod _ _ _ _ _ _ (by norm_num), cap3_supermod _ _ _ _ _ _ (by norm_num)⟩,
    cond, fun u hU => (theoremE (by norm_num) u hU v0 vv).mpr cond, ?_⟩
  rintro ⟨lam, hl, h⟩
  have a := h {0}
  have b := h {1}
  have c := h {2}
  have s := hl.2
  rw [Fin.sum_univ_three] at s
  norm_num [vmix, vv, v0, v1, v2, v3, cap3, Fin.sum_univ_three, Fin.ext_iff] at a b c
  linarith
end D3

end AggCEU

#print axioms AggCEU.N1.nonsuff_i
#print axioms AggCEU.N2.nonsuff_ii_convex
#print axioms AggCEU.N3.nonsuff_ii_nonconvex
#print axioms AggCEU.D3.exD3
