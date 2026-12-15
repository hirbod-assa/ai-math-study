import Mathlib

/-!
Claim amb:prop:source (APPROACH/claims/amb.tex): equal-probability designs do not see the middle of the
source function.

Statement in words: a rich source is a finitely additive probability P such that for every k ≥ 3 there is
a partition into k events of probability 1/k; a source function is a nondecreasing w : [0,1] → [0,1] with
w 0 = 0, w 1 = 1; m = w ∘ P; D = {1/k, 1 - 1/k : k ≥ 3}. (i) For an equal-probability k-partition
s(π) = s_k = k(w(1-1/k) - w(1/k))/(k-2), c(π) = c_k = w(1/k) - s_k/k; they depend on w only through D, and
equal (c,s) for all k ≥ 3 iff w p = c + s p on D. (ii) D ∩ (1/3,2/3) = ∅, so constancy puts no condition on
w inside (1/3,2/3) beyond monotonicity. (iii) the piecewise linear w1 is strictly increasing, has
(c_k,s_k) = (1/10,4/5) for all k ≥ 3 and crosses the diagonal exactly three times in (1/3,2/3).
(iv) w2 = p + sin(12π(p-1/3))/40 on [1/3,2/3], p elsewhere, is continuous strictly increasing, has
(c_k,s_k) = (0,1), three crossings. Partitions with unequal cells detect w1.

Lean statements: `indices_of_equal_partition` (i, formulas), `const_iff` (i), `D_gap` and
`only_D_matters` (ii), `w1_*` (iii), `w2_*` (iv), `unequal_cells`.

Definitions: a source is `P : Set Ω → ℝ` with `FinProb P` (nonnegative, P univ = 1, additive on disjoint
sets, all subsets are events: this is no restriction on the statements, which only use the given cells).
An equal k-partition is `E : Fin k → Set Ω`, pairwise disjoint, covering, P (E i) = 1/k.
`sIdx`, `cIdx` are the document's s(π), c(π) computed from the cells and their complements.
"Crosses the diagonal exactly three times" is stated as: on (1/3,2/3), w p = p exactly at the three points
and w p - p alternates in sign +,-,+,- on the four intervals between them. No other difference.
-/

set_option linter.all false

open Finset Real

namespace AmbSource

structure FinProb {Ω : Type*} (P : Set Ω → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ P A
  univ : P Set.univ = 1
  add : ∀ A B, Disjoint A B → P (A ∪ B) = P A + P B

structure SourceFn (w : ℝ → ℝ) : Prop where
  zero : w 0 = 0
  one : w 1 = 1
  mono : MonotoneOn w (Set.Icc 0 1)
  range : ∀ p ∈ Set.Icc (0:ℝ) 1, w p ∈ Set.Icc (0:ℝ) 1

structure EqPart {Ω : Type*} (P : Set Ω → ℝ) (k : ℕ) (E : Fin k → Set Ω) : Prop where
  disj : Pairwise (fun i j => Disjoint (E i) (E j))
  cover : (⋃ i, E i) = Set.univ
  prob : ∀ i, P (E i) = 1 / k

noncomputable def sIdx {Ω : Type*} (m : Set Ω → ℝ) (k : ℕ) (E : Fin k → Set Ω) : ℝ :=
  k * ((∑ i, m (E i)ᶜ) / k - (∑ i, m (E i)) / k) / (k - 2)
noncomputable def cIdx {Ω : Type*} (m : Set Ω → ℝ) (k : ℕ) (E : Fin k → Set Ω) : ℝ :=
  (∑ i, m (E i)) / k - sIdx m k E / k

noncomputable def sk (w : ℝ → ℝ) (k : ℕ) : ℝ := k * (w (1 - 1/k) - w (1/k)) / (k - 2)
noncomputable def ck (w : ℝ → ℝ) (k : ℕ) : ℝ := w (1/k) - sk w k / k

def D : Set ℝ := {p | ∃ k : ℕ, 3 ≤ k ∧ (p = 1/k ∨ p = 1 - 1/k)}

lemma compl_prob {Ω : Type*} {P : Set Ω → ℝ} (hP : FinProb P) (A : Set Ω) : P Aᶜ = 1 - P A := by
  have := hP.add A Aᶜ disjoint_compl_right
  rw [Set.union_compl_self, hP.univ] at this; linarith

theorem indices_of_equal_partition {Ω : Type*} {P : Set Ω → ℝ} (hP : FinProb P) (w : ℝ → ℝ) (k : ℕ)
    (hk : 3 ≤ k) (E : Fin k → Set Ω) (hE : EqPart P k E) :
    sIdx (fun A => w (P A)) k E = sk w k ∧ cIdx (fun A => w (P A)) k E = ck w k := by
  have k0 : (k:ℝ) ≠ 0 := by positivity
  have s : sIdx (fun A => w (P A)) k E = sk w k := by
    unfold sIdx sk
    simp only [compl_prob hP, hE.prob, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2; field_simp
  refine ⟨s, ?_⟩
  unfold cIdx ck
  rw [s]
  simp only [hE.prob, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem const_iff (w : ℝ → ℝ) (c s : ℝ) :
    (∀ k : ℕ, 3 ≤ k → ck w k = c ∧ sk w k = s) ↔ ∀ p ∈ D, w p = c + s * p := by
  have key : ∀ k : ℕ, 3 ≤ k → ((ck w k = c ∧ sk w k = s) ↔
      (w (1/k) = c + s * (1/k) ∧ w (1 - 1/k) = c + s * (1 - 1/k))) := by
    intro k hk
    have k3 : (3:ℝ) ≤ k := by exact_mod_cast hk
    have k0 : (k:ℝ) ≠ 0 := by linarith
    have k2 : (k:ℝ) - 2 ≠ 0 := by linarith
    constructor
    · rintro ⟨h1, h2⟩
      have a : w (1/k) = c + s * (1/k) := by
        unfold ck at h1; rw [h2] at h1; rw [← h1]; ring
      refine ⟨a, ?_⟩
      unfold sk at h2
      rw [div_eq_iff k2, a] at h2
      apply mul_left_cancel₀ k0
      have e : (k:ℝ) * (c + s * (1 - 1/k)) = k * (c + s * (1/k)) + s * (k - 2) := by
        field_simp; ring
      rw [e]; linear_combination h2
    · rintro ⟨a, b⟩
      have h2 : sk w k = s := by
        unfold sk; rw [a, b, div_eq_iff k2]; field_simp; ring
      refine ⟨?_, h2⟩
      unfold ck; rw [h2, a]; ring
  constructor
  · intro h p ⟨k, hk, hp⟩
    have := (key k hk).mp (h k hk)
    rcases hp with rfl | rfl
    · exact this.1
    · exact this.2
  · intro h k hk
    exact (key k hk).mpr ⟨h _ ⟨k, hk, Or.inl rfl⟩, h _ ⟨k, hk, Or.inr rfl⟩⟩

theorem D_sub (p : ℝ) (hp : p ∈ D) : (0 < p ∧ p ≤ 1/3) ∨ (2/3 ≤ p ∧ p < 1) := by
  obtain ⟨k, hk, h⟩ := hp
  have k3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have a : (1:ℝ)/k ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) k3
  have b : (0:ℝ) < 1/k := by positivity
  rcases h with rfl | rfl
  · exact Or.inl ⟨b, a⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem D_gap : D ∩ Set.Ioo (1/3 : ℝ) (2/3) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨h, a, b⟩
  rcases D_sub p h with ⟨_, c⟩ | ⟨c, _⟩ <;> linarith

/-- constancy depends only on the values of `w` outside `(1/3, 2/3)` -/
theorem only_D_matters (w w' : ℝ → ℝ) (h : ∀ p, p ∉ Set.Ioo (1/3 : ℝ) (2/3) → w p = w' p) (c s : ℝ) :
    (∀ k : ℕ, 3 ≤ k → ck w k = c ∧ sk w k = s) ↔ (∀ k : ℕ, 3 ≤ k → ck w' k = c ∧ sk w' k = s) := by
  have : ∀ p ∈ D, w p = w' p := by
    intro p hp
    apply h
    intro hc
    have : p ∈ D ∩ Set.Ioo (1/3 : ℝ) (2/3) := ⟨hp, hc⟩
    rw [D_gap] at this; exact this
  rw [const_iff, const_iff]
  exact forall₂_congr (fun p hp => by rw [this p hp])

/-! ### (iii) -/
noncomputable def w1 (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else if 1 ≤ p then 1 else if p ≤ 1/3 then 1/10 + 4/5 * p
  else if p ≤ 5/12 then 11/30 + 2/5 * (p - 1/3) else if p ≤ 7/12 then 2/5 + 6/5 * (p - 5/12)
  else if p ≤ 2/3 then 3/5 + 2/5 * (p - 7/12) else 1/10 + 4/5 * p

theorem w1_strictMono : StrictMonoOn w1 (Set.Icc 0 1) := by
  intro p ⟨p0, p1⟩ q ⟨q0, q1⟩ h
  unfold w1
  split_ifs <;> linarith

theorem w1_source : SourceFn w1 := by
  refine ⟨by norm_num [w1], by norm_num [w1], w1_strictMono.monotoneOn, fun p ⟨p0, p1⟩ => ?_⟩
  unfold w1
  split_ifs <;> constructor <;> linarith

lemma w1_D (p : ℝ) (hp : p ∈ D) : w1 p = 1/10 + 4/5 * p := by
  rcases D_sub p hp with ⟨a, b⟩ | ⟨a, b⟩
  · unfold w1
    rw [if_neg (by linarith), if_neg (by linarith), if_pos b]
  · unfold w1
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by linarith)]
    split_ifs with c
    · have : p = 2/3 := le_antisymm c a
      rw [this]; norm_num
    · rfl

theorem w1_indices (k : ℕ) (hk : 3 ≤ k) : ck w1 k = 1/10 ∧ sk w1 k = 4/5 :=
  (const_iff w1 (1/10) (4/5)).mpr w1_D k hk

theorem w1_crossings :
    (∀ p ∈ Set.Ioo (1/3 : ℝ) (2/3), (w1 p = p ↔ p = 7/18 ∨ p = 1/2 ∨ p = 11/18)) ∧
    (∀ p ∈ Set.Ioo (1/3 : ℝ) (7/18), p < w1 p) ∧ (∀ p ∈ Set.Ioo (7/18 : ℝ) (1/2), w1 p < p) ∧
    (∀ p ∈ Set.Ioo (1/2 : ℝ) (11/18), p < w1 p) ∧ (∀ p ∈ Set.Ioo (11/18 : ℝ) (2/3), w1 p < p) := by
  refine ⟨fun p ⟨a, b⟩ => ?_, fun p ⟨a, b⟩ => ?_, fun p ⟨a, b⟩ => ?_, fun p ⟨a, b⟩ => ?_,
    fun p ⟨a, b⟩ => ?_⟩
  · unfold w1
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    constructor
    · intro h
      split_ifs at h
      · left; linarith
      · right; left; linarith
      · right; right; linarith
      · linarith
    · rintro (rfl | rfl | rfl) <;> norm_num
  all_goals
    unfold w1
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    split_ifs <;> linarith

/-! ### (iv) -/
noncomputable def w2 (p : ℝ) : ℝ :=
  if 1/3 ≤ p ∧ p ≤ 2/3 then p + 1/40 * sin (12 * π * (p - 1/3)) else p

noncomputable def clamp (p : ℝ) : ℝ := max (1/3) (min p (2/3))

lemma w2_eq (p : ℝ) : w2 p = p + 1/40 * sin (12 * π * (clamp p - 1/3)) := by
  unfold w2 clamp
  split_ifs with h
  · rw [min_eq_left h.2, max_eq_right h.1]
  · rcases not_and_or.mp h with c | c
    · push Not at c
      rw [min_eq_left (by linarith), max_eq_left c.le]; simp
    · push Not at c
      rw [min_eq_right c.le, max_eq_right (by norm_num : (1:ℝ)/3 ≤ 2/3)]
      have : 12 * π * (2/3 - 1/3) = (4:ℕ) * π := by push_cast; ring
      rw [this, sin_nat_mul_pi]; ring

theorem w2_continuous : Continuous w2 := by
  have : w2 = fun p => p + 1/40 * sin (12 * π * (clamp p - 1/3)) := funext w2_eq
  rw [this]; unfold clamp; fun_prop

theorem w2_strictMono : StrictMono w2 := by
  intro p q h
  have hc : clamp p ≤ clamp q := max_le_max le_rfl (min_le_min h.le le_rfl)
  have hd : clamp q - clamp p ≤ q - p := by
    have m1 : min q (2/3) ≤ min p (2/3) + (q - p) := by
      rcases min_cases p (2/3 : ℝ) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · linarith [min_le_left q (2/3 : ℝ)]
      · linarith [min_le_right q (2/3 : ℝ)]
    have : clamp q ≤ clamp p + (q - p) := by
      unfold clamp
      apply max_le
      · linarith [le_max_left (1/3 : ℝ) (min p (2/3))]
      · linarith [le_max_right (1/3 : ℝ) (min p (2/3))]
    linarith
  have hs := lipschitzWith_sin.dist_le_mul (12 * π * (clamp q - 1/3)) (12 * π * (clamp p - 1/3))
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hs
  have e : 12 * π * (clamp q - 1/3) - 12 * π * (clamp p - 1/3) = 12 * π * (clamp q - clamp p) := by
    ring
  rw [e, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc))] at hs
  have := (abs_le.mp hs).1
  rw [w2_eq, w2_eq]
  have pi3 := pi_lt_d2
  have : 12 * π * (clamp q - clamp p) ≤ 12 * π * (q - p) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  nlinarith [mul_pos (sub_pos.mpr h) (show (0:ℝ) < 40 - 12 * π by linarith)]

lemma w2_D (p : ℝ) (hp : p ∈ D) : w2 p = p := by
  rcases D_sub p hp with ⟨a, b⟩ | ⟨a, b⟩
  · have c : clamp p = 1/3 := by
      unfold clamp; rw [min_eq_left (by linarith), max_eq_left b]
    rw [w2_eq, c]; simp
  · have c : clamp p = 2/3 := by
      unfold clamp; rw [min_eq_right a, max_eq_right (by norm_num : (1:ℝ)/3 ≤ 2/3)]
    rw [w2_eq, c]
    have : 12 * π * (2/3 - 1/3) = (4:ℕ) * π := by push_cast; ring
    rw [this, sin_nat_mul_pi]; ring

theorem w2_source : SourceFn w2 := by
  have z : w2 0 = 0 := by unfold w2; rw [if_neg]; rintro ⟨a, _⟩; linarith
  have o : w2 1 = 1 := by unfold w2; rw [if_neg]; rintro ⟨_, a⟩; linarith
  refine ⟨z, o, w2_strictMono.monotone.monotoneOn _, fun p ⟨a, b⟩ => ⟨?_, ?_⟩⟩
  · rw [← z]; exact w2_strictMono.monotone a
  · rw [← o]; exact w2_strictMono.monotone b

theorem w2_indices (k : ℕ) (hk : 3 ≤ k) : ck w2 k = 0 ∧ sk w2 k = 1 :=
  (const_iff w2 0 1).mpr (fun p hp => by rw [w2_D p hp]; ring) k hk

lemma w2_mid (p : ℝ) (a : 1/3 ≤ p) (b : p ≤ 2/3) : w2 p - p = 1/40 * sin (12 * π * (p - 1/3)) := by
  unfold w2; rw [if_pos ⟨a, b⟩]; ring

/-- sign of `sin` on `(kπ, (k+1)π)` -/
lemma sin_sign (k : ℕ) (x : ℝ) (a : k * π < x) (b : x < (k+1) * π) : 0 < (-1)^k * sin x := by
  have h := sin_pos_of_pos_of_lt_pi (x := x - k * π) (by linarith) (by linarith)
  rw [sin_sub_nat_mul_pi] at h
  exact h

theorem w2_crossings :
    (∀ p ∈ Set.Ioo (1/3 : ℝ) (2/3), (w2 p = p ↔ p = 5/12 ∨ p = 1/2 ∨ p = 7/12)) ∧
    (∀ p ∈ Set.Ioo (1/3 : ℝ) (5/12), p < w2 p) ∧ (∀ p ∈ Set.Ioo (5/12 : ℝ) (1/2), w2 p < p) ∧
    (∀ p ∈ Set.Ioo (1/2 : ℝ) (7/12), p < w2 p) ∧ (∀ p ∈ Set.Ioo (7/12 : ℝ) (2/3), w2 p < p) := by
  have hpi := pi_pos
  have sgn : ∀ (k : ℕ) (p : ℝ), 1/3 + k/12 < p → p < 1/3 + (k+1)/12 → p ∈ Set.Ioo (1/3 : ℝ) (2/3) →
      0 < (-1)^k * (w2 p - p) := by
    intro k p a b ⟨c, d⟩
    rw [w2_mid p c.le d.le]
    have x1 : (k:ℝ) * π < 12 * π * (p - 1/3) := by nlinarith
    have x2 : 12 * π * (p - 1/3) < (k+1) * π := by nlinarith
    have := sin_sign k _ x1 x2
    nlinarith
  have s0 : ∀ p ∈ Set.Ioo (1/3 : ℝ) (5/12), p < w2 p := by
    intro p ⟨a, b⟩
    have := sgn 0 p (by norm_num; linarith) (by norm_num; linarith) ⟨a, by linarith⟩
    norm_num at this; linarith
  have s1 : ∀ p ∈ Set.Ioo (5/12 : ℝ) (1/2), w2 p < p := by
    intro p ⟨a, b⟩
    have := sgn 1 p (by norm_num; linarith) (by norm_num; linarith) ⟨by linarith, by linarith⟩
    norm_num at this; linarith
  have s2 : ∀ p ∈ Set.Ioo (1/2 : ℝ) (7/12), p < w2 p := by
    intro p ⟨a, b⟩
    have := sgn 2 p (by norm_num; linarith) (by norm_num; linarith) ⟨by linarith, by linarith⟩
    norm_num at this; linarith
  have s3 : ∀ p ∈ Set.Ioo (7/12 : ℝ) (2/3), w2 p < p := by
    intro p ⟨a, b⟩
    have := sgn 3 p (by norm_num; linarith) (by norm_num; linarith) ⟨by linarith, by linarith⟩
    have e : ((-1:ℝ))^3 = -1 := by norm_num
    rw [e] at this; linarith
  refine ⟨fun p ⟨a, b⟩ => ?_, s0, s1, s2, s3⟩
  constructor
  · intro h
    rcases lt_trichotomy p (5/12) with c | c | c
    · have := s0 p ⟨a, c⟩; linarith
    · exact Or.inl c
    rcases lt_trichotomy p (1/2) with d | d | d
    · have := s1 p ⟨c, d⟩; linarith
    · exact Or.inr (Or.inl d)
    rcases lt_trichotomy p (7/12) with e | e | e
    · have := s2 p ⟨d, e⟩; linarith
    · exact Or.inr (Or.inr e)
    · have := s3 p ⟨e, b⟩; linarith
  · intro h
    have key : ∀ k : ℕ, p = 1/3 + k/12 → w2 p = p := by
      intro k hk
      have m := w2_mid p a.le b.le
      have : 12 * π * (p - 1/3) = k * π := by rw [hk]; ring
      rw [this, sin_nat_mul_pi] at m; linarith
    rcases h with h | h | h
    · exact key 1 (by rw [h]; norm_num)
    · exact key 2 (by rw [h]; norm_num)
    · exact key 3 (by rw [h]; norm_num)

/-! ### unequal cells detect `w1` -/
theorem unequal_cells {Ω : Type*} (P : Set Ω → ℝ) (hP : FinProb P) (E : Fin 12 → Set Ω)
    (hE : EqPart P 12 E) :
    ∃ F : Fin 3 → Set Ω, Pairwise (fun i j => Disjoint (F i) (F j)) ∧ (⋃ i, F i) = Set.univ ∧
      P (F 0) = 5/12 ∧ P (F 1) = 1/3 ∧ P (F 2) = 1/4 ∧
      sIdx (fun A => w1 (P A)) 3 F = 13/15 ∧ cIdx (fun A => w1 (P A)) 3 F = 1/15 ∧
      (cIdx (fun A => w1 (P A)) 3 F, sIdx (fun A => w1 (P A)) 3 F) ≠ (1/10, 4/5) := by
  have un : ∀ T : Finset (Fin 12), P (⋃ i ∈ T, E i) = T.card / 12 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have := hP.add ∅ ∅ (Set.disjoint_empty _)
      rw [Set.empty_union] at this
      simp; linarith
    | insert a T ha ih =>
      rw [Finset.set_biUnion_insert, hP.add, ih, hE.prob, card_insert_of_notMem ha]
      · push_cast; ring
      · rw [Set.disjoint_iUnion₂_right]
        intro i hi
        exact hE.disj (fun h => ha (h ▸ hi))
  set G : Fin 3 → Finset (Fin 12) := ![{0,1,2,3,4}, {5,6,7,8}, {9,10,11}] with hG
  have gd : ∀ i j : Fin 3, i ≠ j → Disjoint (G i) (G j) := by decide
  have gc : ∀ x : Fin 12, ∃ i : Fin 3, x ∈ G i := by decide
  refine ⟨fun i => ⋃ x ∈ G i, E x, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
    intro x hx y hy
    exact hE.disj (fun h => by
      subst h
      first
        | exact Finset.disjoint_left.mp (gd i j hij) hx hy
        | exact Finset.disjoint_left.mp (gd i j hij) hy hx)
  · rw [Set.eq_univ_iff_forall]
    intro ω
    have : ω ∈ ⋃ i, E i := by rw [hE.cover]; trivial
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp this
    obtain ⟨i, hi⟩ := gc x
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_biUnion hi hx⟩
  have p0 : P (⋃ x ∈ G 0, E x) = 5/12 := by
    rw [un, show (G 0).card = 5 by decide]; norm_num
  have p1 : P (⋃ x ∈ G 1, E x) = 1/3 := by
    rw [un, show (G 1).card = 4 by decide]; norm_num
  have p2 : P (⋃ x ∈ G 2, E x) = 1/4 := by
    rw [un, show (G 2).card = 3 by decide]; norm_num
  have v : w1 (5/12) = 2/5 ∧ w1 (1/3) = 11/30 ∧ w1 (1/4) = 3/10 ∧ w1 (1 - 5/12) = 3/5
      ∧ w1 (1 - 1/3) = 19/30 ∧ w1 (1 - 1/4) = 7/10 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [w1]
  obtain ⟨v0, v1, v2, u0, u1, u2⟩ := v
  have s : sIdx (fun A => w1 (P A)) 3 (fun i => ⋃ x ∈ G i, E x) = 13/15 := by
    unfold sIdx
    simp only [Fin.sum_univ_three, compl_prob hP, p0, p1, p2, v0, v1, v2, u0, u1, u2]
    norm_num
  have c : cIdx (fun A => w1 (P A)) 3 (fun i => ⋃ x ∈ G i, E x) = 1/15 := by
    unfold cIdx
    rw [s]
    simp only [Fin.sum_univ_three, p0, p1, p2, v0, v1, v2]
    norm_num
  refine ⟨p0, p1, p2, s, c, ?_⟩
  rw [s, c]
  intro h
  have := (Prod.mk.inj h).1
  norm_num at this

end AmbSource

#print axioms AmbSource.indices_of_equal_partition
#print axioms AmbSource.const_iff
#print axioms AmbSource.D_gap
#print axioms AmbSource.only_D_matters
#print axioms AmbSource.w1_source
#print axioms AmbSource.w1_strictMono
#print axioms AmbSource.w1_indices
#print axioms AmbSource.w1_crossings
#print axioms AmbSource.w2_continuous
#print axioms AmbSource.w2_strictMono
#print axioms AmbSource.w2_source
#print axioms AmbSource.w2_indices
#print axioms AmbSource.w2_crossings
#print axioms AmbSource.unequal_cells
