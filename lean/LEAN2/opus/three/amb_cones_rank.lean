/-
amb:thm:cones (i), second sentence: the n! state-ranking cones.

(a) Claim.  Let C (the revealed set of priors of an invariant biseparable I) have dimension ≥ 2.  If the
attitude index a_C is constant on (int K_σ) \ Cr for each of the n! state-ranking cones
K_σ = {φ : φ_{σ(1)} ≥ … ≥ φ_{σ(n)}}, then I = min_C or I = max_C.  (The document: "for dim C ≥ 2 this
applies to the n! state-ranking cones", i.e. they form a covering family with connected adjacency graph.)

(b) Lean objects: `IB`, `Cset`, `supp`, `Imm`, `Cr`, `cones_i` from amb_thm_band / amb_thm_cones (modules,
PROOF/LEAN2/amb, compiled unchanged into lib/).  An ordering of the n states is `σ : Fin (m+1) ≃ S`
(so n = m+1; a witness `e` is passed only to know that orderings exist); `rk σ = {φ | k ↦ φ (σ k) antitone}`
is the ranking cone.  "a_C constant on (int K_σ) \ Cr" is stated as in `cones_i`:
I φ = Imm (a σ) C φ = (1 - a σ) max_C φ + a σ min_C φ there (equivalent off Cr).  "dim C ≥ 2" is: there are
p, q, r ∈ C with p - q, r - q linearly independent (three affinely independent points).

(c) Proved here: the ranking cones are closed, each lies in the closure of its interior, they cover ℝ^S,
and two cones whose orderings differ by an adjacent transposition meet outside Cr when dim C ≥ 2
(the face {φ_{σ(i)} = φ_{σ(i+1)}} contains the indicators of the top-k sets, k ≠ i, and if all were in
Cr every p - q, p,q ∈ C, would be a multiple of e_{σ(i)} - e_{σ(i+1)}); adjacent transpositions generate
the symmetric group (Mathlib `mclosure_swap_castSucc_succ`), so the adjacency graph is connected.
Then `cones_i` applies.  No difference from the document for (i); part (ii) (Choquet case) is not here.
-/
import amb_thm_cones

set_option linter.all false
open Finset
namespace AmbCones
open Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {I : (S → ℝ) → ℝ}

/-- The state-ranking cone of the ordering `σ`: `φ (σ 0) ≥ φ (σ 1) ≥ …`. -/
def rk {m : ℕ} (σ : Fin (m+1) ≃ S) : Set (S → ℝ) := {φ | Antitone (fun k => φ (σ k))}

/-- Its strict version (an open set inside the cone). -/
def rkS {m : ℕ} (σ : Fin (m+1) ≃ S) : Set (S → ℝ) := {φ | StrictAnti (fun k => φ (σ k))}

lemma rk_closed {m : ℕ} (σ : Fin (m+1) ≃ S) : IsClosed (rk σ) := by
  have : rk σ = ⋂ i : Fin (m+1), ⋂ j : Fin (m+1), ⋂ (_ : i ≤ j), {φ : S → ℝ | φ (σ j) ≤ φ (σ i)} := by
    ext φ; simp [rk, Antitone]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply _) (continuous_apply _)

lemma rkS_open {m : ℕ} (σ : Fin (m+1) ≃ S) : IsOpen (rkS σ) := by
  have : rkS σ = ⋂ i : Fin (m+1), ⋂ j : Fin (m+1), ⋂ (_ : i < j), {φ : S → ℝ | φ (σ j) < φ (σ i)} := by
    ext φ; simp [rkS, StrictAnti]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite
    fun _ => isOpen_lt (continuous_apply _) (continuous_apply _)

lemma rkS_sub_interior {m : ℕ} (σ : Fin (m+1) ≃ S) : rkS σ ⊆ interior (rk σ) :=
  interior_maximal (fun φ hφ => StrictAnti.antitone hφ) (rkS_open σ)

lemma rk_sub_closure {m : ℕ} (σ : Fin (m+1) ≃ S) : rk σ ⊆ closure (interior (rk σ)) := by
  intro φ hφ
  let r : S → ℝ := fun s => -((σ.symm s : ℕ) : ℝ)
  have hin : ∀ t : ℝ, 0 < t → φ + t • r ∈ rkS σ := by
    intro t ht i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r, Equiv.symm_apply_apply]
    have h1 : φ (σ j) ≤ φ (σ i) := hφ hij.le
    have h2 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    nlinarith
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hn : 0 ≤ ‖r‖ := norm_nonneg r
  set t := ε / (2 * (‖r‖ + 1)) with ht
  have htpos : 0 < t := div_pos hε (by positivity)
  refine ⟨φ + t • r, rkS_sub_interior σ (hin t htpos), ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have : t * (‖r‖ + 1) = ε / 2 := by rw [ht]; field_simp
  nlinarith

lemma rk_cover {m : ℕ} (e : Fin (m+1) ≃ S) (φ : S → ℝ) : ∃ σ : Fin (m+1) ≃ S, φ ∈ rk σ := by
  let f : Fin (m+1) → ℝ := fun k => φ (e k)
  refine ⟨(Fin.revPerm.trans (Tuple.sort f)).trans e, ?_⟩
  intro k l hkl
  have hm := Tuple.monotone_sort f
  have : Fin.rev l ≤ Fin.rev k := Fin.rev_le_rev.2 hkl
  exact hm this

/-! ## partial sums -/

lemma partial_sums {m : ℕ} (D : Fin (m+1) → ℝ) (i : Fin m)
    (h : ∀ k : Fin (m+1), k ≠ i.castSucc → ∑ j, (if j ≤ k then D j else 0) = 0) :
    (∀ j : Fin (m+1), j ≠ i.castSucc → j ≠ i.succ → D j = 0) ∧ D i.succ = - D i.castSucc := by
  let P : Fin (m+1) → ℝ := fun k => ∑ j, (if j ≤ k then D j else 0)
  let Q : Fin (m+1) → ℝ := fun k => ∑ j : Fin (m+1), (if (j : ℕ) < (k : ℕ) then D j else 0)
  have hP : ∀ k : Fin (m+1), k ≠ i.castSucc → P k = 0 := h
  have F1 : ∀ k, P k - Q k = D k := by
    intro k
    simp only [P, Q, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · simp [Fin.lt_iff_val_lt_val]
    · intro j _ hjk
      by_cases a : j ≤ k
      · have : (j : ℕ) < (k : ℕ) := lt_of_le_of_ne (Fin.le_iff_val_le_val.1 a) (fun e => hjk (Fin.ext e))
        simp [a, this]
      · have : ¬ (j : ℕ) < (k : ℕ) := fun hh => a (Fin.le_iff_val_le_val.2 hh.le)
        simp [a, this]
    · simp
  have F2 : ∀ k : Fin (m+1), (k : ℕ) = 0 → Q k = 0 := by
    intro k hk
    simp only [Q, hk]
    simp
  have F3 : ∀ k : Fin (m+1), ∀ hk : 0 < (k : ℕ),
      Q k = P ⟨(k : ℕ) - 1, by omega⟩ := by
    intro k hk
    simp only [P, Q]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : ((j : ℕ) < (k : ℕ)) ↔ j ≤ ⟨(k : ℕ) - 1, by omega⟩ := by
      rw [Fin.le_iff_val_le_val]; simp only; omega
    simp only [this]
  have hPcs : Q i.castSucc = 0 := by
    by_cases hi : (i : ℕ) = 0
    · exact F2 _ (by simp [hi])
    · rw [F3 _ (by simp; omega)]
      apply hP
      intro e; apply hi; have := congrArg Fin.val e; simp at this; omega
  have hQs : Q i.succ = P i.castSucc := by
    rw [F3 _ (by simp)]
    congr 1
  constructor
  · intro j h1 h2
    rw [← F1 j, hP j h1]
    by_cases hj : (j : ℕ) = 0
    · rw [F2 j hj]; ring
    · rw [F3 j (by omega), hP]
      · ring
      · intro e
        apply h2
        have := congrArg Fin.val e
        simp at this
        ext; simp; omega
  · rw [← F1 i.succ, ← F1 i.castSucc, hP i.succ (fun e => by
      have := congrArg Fin.val e; simp at this), hQs, hPcs]
    ring

/-! ## adjacent orderings meet outside `Cr` -/

/-- the indicator of the top `k+1` states of the ordering `σ` -/
noncomputable def topInd {m : ℕ} (σ : Fin (m+1) ≃ S) (k : Fin (m+1)) : S → ℝ :=
  fun s => if σ.symm s ≤ k then 1 else 0

lemma topInd_rk {m : ℕ} (σ : Fin (m+1) ≃ S) (k : Fin (m+1)) : topInd σ k ∈ rk σ := by
  intro j l hjl
  simp only [topInd, Equiv.symm_apply_apply]
  split_ifs with a b <;> first | exact absurd (le_trans hjl a) b | norm_num

lemma topInd_swap {m : ℕ} (σ : Fin (m+1) ≃ S) (i : Fin m) (k : Fin (m+1)) (hk : k ≠ i.castSucc) :
    topInd σ k ∈ rk ((Equiv.swap i.castSucc i.succ).trans σ) := by
  have key : ∀ j : Fin (m+1), (Equiv.swap i.castSucc i.succ j ≤ k) ↔ j ≤ k := by
    intro j
    have hk' : (k : ℕ) ≠ (i : ℕ) := fun e => hk (Fin.ext (by simpa using e))
    rcases eq_or_ne j i.castSucc with rfl | h1
    · rw [Equiv.swap_apply_left, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]; simp; omega
    rcases eq_or_ne j i.succ with rfl | h2
    · rw [Equiv.swap_apply_right, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]; simp; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  intro j l hjl
  simp only [topInd, Equiv.trans_apply, Equiv.symm_apply_apply, key]
  split_ifs with a b <;> first | exact absurd (le_trans hjl a) b | norm_num

lemma dot_topInd {m : ℕ} (σ : Fin (m+1) ≃ S) (k : Fin (m+1)) (d : S → ℝ) :
    d ⬝ᵥ topInd σ k = ∑ j, (if j ≤ k then d (σ j) else 0) := by
  rw [dotProduct, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [topInd, Equiv.symm_apply_apply]
  split_ifs <;> ring

lemma adjacent_meet (h : IB I) {m : ℕ} (σ : Fin (m+1) ≃ S) (i : Fin m)
    (hdim : ∃ p ∈ Cset I, ∃ q ∈ Cset I, ∃ r ∈ Cset I, LinearIndependent ℝ ![p - q, r - q]) :
    ∃ x ∈ rk σ ∩ rk ((Equiv.swap i.castSucc i.succ).trans σ), x ∉ Cr (Cset I) := by
  have hC : IsCompact (Cset I) := h.C_compact
  by_contra hno
  push Not at hno
  have hall : ∀ k : Fin (m+1), k ≠ i.castSucc → topInd σ k ∈ Cr (Cset I) := fun k hk =>
    hno _ ⟨topInd_rk σ k, topInd_swap σ i k hk⟩
  -- every difference of two points of C is a multiple of e_{σ i} - e_{σ (i+1)}
  have line : ∀ p ∈ Cset I, ∀ q ∈ Cset I, ∀ j : Fin (m+1),
      (p - q) (σ j) = if j = i.castSucc then (p - q) (σ i.castSucc)
        else if j = i.succ then -(p - q) (σ i.castSucc) else 0 := by
    intro p hp q hq
    have hz : ∀ k : Fin (m+1), k ≠ i.castSucc → ∑ j, (if j ≤ k then (p - q) (σ j) else 0) = 0 := by
      intro k hk
      rw [← dot_topInd, sub_dotProduct, Cr_dot hC (hall k hk) hp hq, sub_self]
    obtain ⟨h1, h2⟩ := partial_sums (fun j => (p - q) (σ j)) i hz
    intro j
    by_cases a : j = i.castSucc
    · simp [a]
    · by_cases b : j = i.succ
      · subst b; simp [a, h2]
      · simp [a, b, h1 j a b]
  obtain ⟨p, hp, q, hq, r, hr, hli⟩ := hdim
  have l1 := line p hp q hq
  have l2 := line r hr q hq
  set t1 := (p - q) (σ i.castSucc)
  set t2 := (r - q) (σ i.castSucc)
  have hcomb : t2 • (p - q) + (-t1) • (r - q) = 0 := by
    funext s
    obtain ⟨j, rfl⟩ := σ.surjective s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [l1 j, l2 j]
    split_ifs <;> ring
  obtain ⟨e2, e1⟩ := LinearIndependent.pair_iff.1 hli t2 (-t1) hcomb
  have hpq : p - q = 0 := by
    funext s
    obtain ⟨j, rfl⟩ := σ.surjective s
    rw [l1 j]
    have : t1 = 0 := by linarith
    simp only [Pi.zero_apply]
    split_ifs <;> simp [this]
  have := LinearIndependent.pair_iff.1 hli 1 0 (by rw [hpq]; simp)
  norm_num at this

/-! ## connectivity and the theorem -/

theorem cones_rank (h : IB I) {m : ℕ} (e : Fin (m+1) ≃ S)
    (hdim : ∃ p ∈ Cset I, ∃ q ∈ Cset I, ∃ r ∈ Cset I, LinearIndependent ℝ ![p - q, r - q])
    (a : (Fin (m+1) ≃ S) → ℝ)
    (ha : ∀ σ, ∀ φ ∈ interior (rk σ), φ ∉ Cr (Cset I) → I φ = Imm (a σ) (Cset I) φ) :
    (∀ φ, I φ = supp (Cset I) φ) ∨ (∀ φ, I φ = -supp (Cset I) (-φ)) := by
  haveI : Nonempty (Fin (m+1) ≃ S) := ⟨e⟩
  have nt : (Cset I).Nontrivial := by
    obtain ⟨p, hp, q, hq, r, hr, hli⟩ := hdim
    refine ⟨p, hp, q, hq, fun hpq => ?_⟩
    have := LinearIndependent.pair_iff.1 hli 1 0 (by rw [hpq, sub_self]; simp)
    norm_num at this
  let R : (Fin (m+1) ≃ S) → (Fin (m+1) ≃ S) → Prop :=
    fun σ τ => ∃ x ∈ rk σ ∩ rk τ, x ∉ Cr (Cset I)
  have reach : ∀ σ : Fin (m+1) ≃ S, ∀ π : Equiv.Perm (Fin (m+1)),
      Relation.ReflTransGen R σ (π.trans σ) := by
    intro σ π
    induction π using Submonoid.induction_of_closure_eq_top_right
      (Equiv.Perm.mclosure_swap_castSucc_succ m) with
    | one =>
      have e0 : (1 : Equiv.Perm (Fin (m+1))).trans σ = σ := by ext k; simp
      rw [e0]
    | mul_right π s hs ih =>
      obtain ⟨i, rfl⟩ := hs
      refine ih.tail ?_
      have e1 : (π * Equiv.swap i.castSucc i.succ).trans σ
          = (Equiv.swap i.castSucc i.succ).trans (π.trans σ) := by
        ext k; simp [Equiv.Perm.mul_apply]
      rw [e1]
      exact adjacent_meet h (π.trans σ) i hdim
  have hconn : ∀ σ τ : Fin (m+1) ≃ S, Relation.ReflTransGen R σ τ := by
    intro σ τ
    have := reach σ (τ.trans σ.symm)
    have e2 : (τ.trans σ.symm).trans σ = τ := by ext k; simp
    rwa [e2] at this
  exact cones_i h nt rk rk_sub_closure (rk_cover e) a ha hconn

end AmbCones

#print axioms AmbCones.cones_rank
