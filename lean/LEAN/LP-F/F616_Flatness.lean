import Mathlib

/-!
CREDIT result: Part F, Proposition 6.16 (pF:prop:T2e), robust version: flatness.

Statement in words: S is partitioned into k ≥ 1 blocks E_1..E_k, Π = {P : P(E_i) = 1/k for all i},
p* ∈ (0,1); f(A) = number of blocks inside A, q(A) = number of blocks meeting both A and S \ A.
(i) {P(A) : P ∈ Π} = [f(A)/k, (f(A)+q(A))/k], both endpoints attained.
(ii) If m is a capacity such that for every P ∈ Π and interior A: P(A) ≤ p* ⇒ m(A) ≥ P(A) and
P(A) ≥ p* ⇒ m(A) ≤ P(A), then m(A) = p* for every A with f(A)/k ≤ p* ≤ (f(A)+q(A))/k.
(iii) The hypothesis of (ii) holds iff, for every interior A: m(A) = p* when f/k ≤ p* ≤ (f+q)/k,
m(A) ≥ (f+q)/k when (f+q)/k < p*, m(A) ≤ f/k when f/k > p*.
Example: three blocks of two states, p* = 1/3: 53 of the 62 interior events are forced to 1/3.

Lean statement: `LPF.Flat.item_i` (set equality), `LPF.Flat.item_i_attained` (endpoints),
  `LPF.Flat.item_ii`, `LPF.Flat.item_iii`, `LPF.Flat.example_count`, `LPF.Flat.example_forced`.

Definitions and fidelity (CREDIT partF.tex l.122-124; capacity l.12):
* The blocks are a finset `bl` of events with `Blocks bl`: every block nonempty, distinct blocks disjoint,
  every state in some block (a partition of S into k = |bl| blocks); hypothesis `bl.Nonempty` is k ≥ 1.
  CREDIT does not require blocks of size ≥ 2 (status line), neither do we.
* `InPi bl P`: P is a probability vector (P ≥ 0, Σ P = 1) with P(E) = 1/k for every block E.
* `fB bl A` = #{E ∈ bl : E ⊆ A}; `qB bl A` = #{E ∈ bl : E ∩ A ≠ ∅ and E ∩ (S \ A) ≠ ∅}.
* `Hyp bl m p` is the hypothesis of (ii) verbatim (interior = nonempty and ≠ S). `m` is any real set
  function in (i)-(iii) (capacity axioms are not needed for these implications).
* The example uses `Fin 6` with blocks {0,1}, {2,3}, {4,5}; "forced to 1/3" is read as: (ii) applies,
  i.e. f/k ≤ p* ≤ (f+q)/k; we prove that exactly 53 interior events satisfy this, and that every m
  satisfying the hypothesis has m(A) = 1/3 on them.

Proof route: as in the note (H11-note.tex l.824-857, Robust version: flatness): P(A) = Σ_E P(E ∩ A) with P(E ∩ A) = 1/k, 0 or in (the note puts the masses on single states; we spread them
  uniformly, which changes nothing)
[0, 1/k] according to the type of E; the endpoints and every intermediate value are attained by the
probability that, in each straddling block, puts mass θ/k uniformly on E ∩ A and (1-θ)/k uniformly on
E \ A, and 1/k uniformly on every other block. (ii) and (iii) then follow by taking P with P(A) = p* or
P(A) at an endpoint. The example count is by `decide`.

Not covered: that the 9 remaining interior events of the example are not forced (they are not needed for
"53 are forced"; by (iii) they can take other values) is not formalised.
-/

open Finset

namespace LPF.Flat

variable {S : Type*} [Fintype S] [DecidableEq S]

def pr (P : S → ℝ) (A : Finset S) : ℝ := ∑ x ∈ A, P x

/-- `bl` is a partition of `S` into nonempty blocks -/
def Blocks (bl : Finset (Finset S)) : Prop :=
  (∀ E ∈ bl, E.Nonempty) ∧ (∀ E ∈ bl, ∀ E' ∈ bl, E ≠ E' → Disjoint E E') ∧ (∀ x, ∃ E ∈ bl, x ∈ E)

/-- `P ∈ Π` -/
def InPi (bl : Finset (Finset S)) (P : S → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ ∀ E ∈ bl, pr P E = 1 / bl.card

/-- straddling block -/
def strad (A E : Finset S) : Prop := (E ∩ A).Nonempty ∧ (E ∩ (univ \ A)).Nonempty

instance (A E : Finset S) : Decidable (strad A E) := by unfold strad; infer_instance

/-- `f(A)` -/
def fB (bl : Finset (Finset S)) (A : Finset S) : ℕ := (bl.filter (fun E => E ⊆ A)).card

/-- `q(A)` -/
def qB (bl : Finset (Finset S)) (A : Finset S) : ℕ := (bl.filter (fun E => strad A E)).card

/-- hypothesis of (ii) -/
def Hyp (bl : Finset (Finset S)) (m : Finset S → ℝ) (p : ℝ) : Prop :=
  ∀ P, InPi bl P → ∀ A : Finset S, A.Nonempty → A ≠ univ →
    (pr P A ≤ p → pr P A ≤ m A) ∧ (p ≤ pr P A → m A ≤ pr P A)

variable {bl : Finset (Finset S)}

lemma univ_eq_biUnion (hb : Blocks bl) : (univ : Finset S) = bl.biUnion id := by
  ext x; simp only [mem_univ, mem_biUnion, id, true_iff]; exact hb.2.2 x

lemma pr_decomp (hb : Blocks bl) (P : S → ℝ) (A : Finset S) :
    pr P A = ∑ E ∈ bl, pr P (E ∩ A) := by
  have hA : A = bl.biUnion (fun E => E ∩ A) := by
    ext x; simp only [mem_biUnion, mem_inter]
    constructor
    · intro hx; obtain ⟨E, hE, hxE⟩ := hb.2.2 x; exact ⟨E, hE, hxE, hx⟩
    · rintro ⟨E, _, _, hx⟩; exact hx
  unfold pr
  conv_lhs => rw [hA]
  rw [Finset.sum_biUnion]
  intro E hE E' hE' hne
  exact Disjoint.mono inter_subset_left inter_subset_left (hb.2.1 E hE E' hE' hne)

lemma not_sub_not_strad (A E : Finset S) (h1 : ¬ E ⊆ A) (h2 : ¬ strad A E) : E ∩ A = ∅ := by
  by_contra hne
  apply h2
  refine ⟨nonempty_iff_ne_empty.mpr hne, ?_⟩
  obtain ⟨x, hxE, hxA⟩ := not_subset.mp h1
  exact ⟨x, by simp [hxE, hxA]⟩

lemma sub_not_strad (A E : Finset S) (h1 : E ⊆ A) : ¬ strad A E := by
  rintro ⟨_, x, hx⟩
  simp only [mem_inter, mem_sdiff, mem_univ, true_and] at hx
  exact hx.2 (h1 hx.1)

lemma sum_ind_sub (A : Finset S) (c : ℝ) :
    ∑ E ∈ bl, (if E ⊆ A then c else 0) = (fB bl A) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

lemma sum_ind_strad (A : Finset S) (c : ℝ) :
    ∑ E ∈ bl, (if strad A E then c else 0) = (qB bl A) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

/-- the range bounds in (i) -/
theorem bounds (hb : Blocks bl) (P : S → ℝ) (hP : InPi bl P) (A : Finset S) :
    (fB bl A : ℝ) / bl.card ≤ pr P A ∧ pr P A ≤ ((fB bl A : ℝ) + qB bl A) / bl.card := by
  rw [pr_decomp hb]
  have hk : (0:ℝ) ≤ 1 / bl.card := by positivity
  have hnn : ∀ T, 0 ≤ pr P T := fun T => Finset.sum_nonneg (fun x _ => hP.1 x)
  have hmono : ∀ T U, T ⊆ U → pr P T ≤ pr P U := fun T U h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hP.1 x)
  constructor
  · rw [div_eq_mul_one_div, ← sum_ind_sub]
    apply Finset.sum_le_sum; intro E hE
    split_ifs with h
    · rw [inter_eq_left.mpr h, hP.2.2 E hE]
    · exact hnn _
  · rw [div_eq_mul_one_div, add_mul, ← sum_ind_sub, ← sum_ind_strad, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro E hE
    by_cases h1 : E ⊆ A
    · rw [if_pos h1, if_neg (sub_not_strad A E h1), inter_eq_left.mpr h1, hP.2.2 E hE]; simp
    · rw [if_neg h1, zero_add]
      by_cases h2 : strad A E
      · rw [if_pos h2, ← hP.2.2 E hE]; exact hmono _ _ inter_subset_left
      · rw [if_neg h2, not_sub_not_strad A E h1 h2]; simp [pr]

/-- uniform weights on a finset -/
noncomputable def unif (T : Finset S) (x : S) : ℝ := if x ∈ T then 1 / T.card else 0

lemma sum_unif (T U : Finset S) : ∑ x ∈ U, unif T x = (T ∩ U).card / T.card := by
  unfold unif
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : U.filter (fun x => x ∈ T) = T ∩ U := by ext x; simp [and_comm]
  rw [this]; ring

lemma sum_unif_self (T U : Finset S) (hT : T.Nonempty) (hTU : T ⊆ U) : ∑ x ∈ U, unif T x = 1 := by
  rw [sum_unif, inter_eq_left.mpr hTU]
  have : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hT).ne'
  field_simp

lemma sum_unif_disj (T U : Finset S) (h : Disjoint T U) : ∑ x ∈ U, unif T x = 0 := by
  rw [sum_unif, disjoint_iff_inter_eq_empty.mp h]; simp

lemma unif_nonneg (T : Finset S) (x : S) : 0 ≤ unif T x := by
  unfold unif; split_ifs <;> positivity

/-- the block measure used for attainment -/
noncomputable def mu (A : Finset S) (θ : ℝ) (E : Finset S) (x : S) : ℝ :=
  if strad A E then θ * unif (E ∩ A) x + (1 - θ) * unif (E ∩ (univ \ A)) x else unif E x

noncomputable def Pθ (bl : Finset (Finset S)) (A : Finset S) (θ : ℝ) (x : S) : ℝ :=
  ∑ E ∈ bl, (1 / (bl.card : ℝ)) * mu A θ E x

lemma pr_Pθ (A : Finset S) (θ : ℝ) (U : Finset S) :
    pr (Pθ bl A θ) U = ∑ E ∈ bl, (1 / (bl.card : ℝ)) * ∑ x ∈ U, mu A θ E x := by
  unfold pr Pθ; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

lemma mu_sum (A : Finset S) (θ : ℝ) (E U : Finset S) :
    ∑ x ∈ U, mu A θ E x = if strad A E then θ * ∑ x ∈ U, unif (E ∩ A) x +
      (1 - θ) * ∑ x ∈ U, unif (E ∩ (univ \ A)) x else ∑ x ∈ U, unif E x := by
  unfold mu; split_ifs
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · rfl

theorem Pθ_mem (hb : Blocks bl) (hk : bl.Nonempty) (A : Finset S) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    InPi bl (Pθ bl A θ) := by
  have hkpos : (0:ℝ) < bl.card := by exact_mod_cast card_pos.mpr hk
  -- the block measure of a block `E'` under `μ_E`
  have hblock : ∀ E ∈ bl, ∀ E' ∈ bl, ∑ x ∈ E', mu A θ E x = if E = E' then 1 else 0 := by
    intro E hE E' hE'
    rw [mu_sum]
    split_ifs with hs heq heq
    · subst heq
      rw [sum_unif_self _ _ hs.1 inter_subset_left, sum_unif_self _ _ hs.2 inter_subset_left]; ring
    · have hd := hb.2.1 E hE E' hE' heq
      rw [sum_unif_disj _ _ (hd.mono_left inter_subset_left),
        sum_unif_disj _ _ (hd.mono_left inter_subset_left)]; ring
    · subst heq; exact sum_unif_self _ _ (hb.1 E hE) subset_rfl
    · exact sum_unif_disj _ _ (hb.2.1 E hE E' hE' heq)
  refine ⟨fun x => ?_, ?_, fun E' hE' => ?_⟩
  · apply Finset.sum_nonneg; intro E _
    apply mul_nonneg (by positivity)
    unfold mu; split_ifs
    · have := unif_nonneg (E ∩ A) x; have := unif_nonneg (E ∩ (univ \ A)) x
      have : 0 ≤ 1 - θ := by linarith
      positivity
    · exact unif_nonneg E x
  · have := pr_Pθ (bl := bl) A θ univ
    unfold pr at this; rw [this]
    have hall : ∀ E ∈ bl, ∑ x, mu A θ E x = 1 := by
      intro E hE; rw [mu_sum]
      split_ifs with hs
      · rw [sum_unif_self _ _ hs.1 (subset_univ _), sum_unif_self _ _ hs.2 (subset_univ _)]; ring
      · exact sum_unif_self _ _ (hb.1 E hE) (subset_univ _)
    rw [Finset.sum_congr rfl (fun E hE => by rw [hall E hE]), Finset.sum_const, nsmul_eq_mul]
    field_simp
  · rw [pr_Pθ, Finset.sum_congr rfl (fun E hE => by rw [hblock E hE E' hE']),
      Finset.sum_eq_single E' (fun E _ hne => by rw [if_neg hne]; ring)
        (fun h => absurd hE' h)]
    simp

theorem pr_Pθ_A (hb : Blocks bl) (A : Finset S) (θ : ℝ) :
    pr (Pθ bl A θ) A = ((fB bl A : ℝ) + θ * qB bl A) / bl.card := by
  rw [pr_Pθ]
  have hEs : ∀ E ∈ bl, ∑ x ∈ A, mu A θ E x = (if E ⊆ A then 1 else 0) + (if strad A E then θ else 0) := by
    intro E hE
    rw [mu_sum]
    split_ifs with hs h1 h1
    · exact absurd hs (sub_not_strad A E h1)
    · rw [sum_unif_self _ _ hs.1 inter_subset_right, sum_unif_disj]
      · ring
      · rw [disjoint_left]; intro x hx hxA; simp only [mem_inter, mem_sdiff] at hx; exact hx.2.2 hxA
    · exact sum_unif_self _ _ (hb.1 E hE) h1 |>.trans (by ring)
    · rw [sum_unif, not_sub_not_strad A E h1 hs]; simp
  rw [Finset.sum_congr rfl (fun E hE => by rw [hEs E hE])]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have e1 : ∑ E ∈ bl, 1 / (bl.card : ℝ) * (if E ⊆ A then 1 else 0)
      = ∑ E ∈ bl, (if E ⊆ A then 1 / (bl.card : ℝ) else 0) :=
    Finset.sum_congr rfl (fun E _ => by split_ifs <;> ring)
  have e2 : ∑ E ∈ bl, 1 / (bl.card : ℝ) * (if strad A E then θ else 0)
      = ∑ E ∈ bl, (if strad A E then θ / bl.card else 0) :=
    Finset.sum_congr rfl (fun E _ => by split_ifs <;> ring)
  rw [e1, e2, sum_ind_sub, sum_ind_strad]
  ring

/-- **Proposition 6.16(i)**: `{P(A) : P ∈ Π} = [f/k, (f+q)/k]`. -/
theorem item_i (hb : Blocks bl) (hk : bl.Nonempty) (A : Finset S) :
    {v : ℝ | ∃ P, InPi bl P ∧ pr P A = v} =
      Set.Icc ((fB bl A : ℝ) / bl.card) (((fB bl A : ℝ) + qB bl A) / bl.card) := by
  have hkpos : (0:ℝ) < bl.card := by exact_mod_cast card_pos.mpr hk
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨P, hP, rfl⟩; exact bounds hb P hP A
  · rintro ⟨h1, h2⟩
    rcases (Nat.zero_le (qB bl A)).lt_or_eq with hq | hq
    · have hqr : (0:ℝ) < qB bl A := by exact_mod_cast hq
      set θ := (v * bl.card - fB bl A) / qB bl A
      have hθ0 : 0 ≤ θ := by
        apply div_nonneg _ hqr.le
        have := (div_le_iff₀ hkpos).mp h1; linarith
      have hθ1 : θ ≤ 1 := by
        rw [div_le_one hqr]
        have := (le_div_iff₀ hkpos).mp h2; linarith
      refine ⟨Pθ bl A θ, Pθ_mem hb hk A θ hθ0 hθ1, ?_⟩
      rw [pr_Pθ_A hb]
      simp only [θ]
      field_simp
      ring
    · refine ⟨Pθ bl A 0, Pθ_mem hb hk A 0 le_rfl zero_le_one, ?_⟩
      rw [pr_Pθ_A hb]
      rw [← hq] at h2
      simp only [Nat.cast_zero, add_zero, zero_mul] at h2 ⊢
      linarith

/-- **Proposition 6.16(i)**, endpoints attained. -/
theorem item_i_attained (hb : Blocks bl) (hk : bl.Nonempty) (A : Finset S) :
    (∃ P, InPi bl P ∧ pr P A = (fB bl A : ℝ) / bl.card) ∧
    (∃ P, InPi bl P ∧ pr P A = ((fB bl A : ℝ) + qB bl A) / bl.card) :=
  ⟨⟨Pθ bl A 0, Pθ_mem hb hk A 0 le_rfl zero_le_one, by rw [pr_Pθ_A hb]; ring⟩,
   ⟨Pθ bl A 1, Pθ_mem hb hk A 1 zero_le_one le_rfl, by rw [pr_Pθ_A hb]; ring⟩⟩

/-- an event in the flat range for `0 < p* < 1` is interior -/
lemma interior_of_range (hb : Blocks bl) (hk : bl.Nonempty) (A : Finset S) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (h1 : (fB bl A : ℝ) / bl.card ≤ p) (h2 : p ≤ ((fB bl A : ℝ) + qB bl A) / bl.card) :
    A.Nonempty ∧ A ≠ univ := by
  obtain ⟨P, hP, hPA⟩ : ∃ P, InPi bl P ∧ pr P A = p := by
    have := (item_i hb hk A).symm ▸ (show p ∈ Set.Icc _ _ from ⟨h1, h2⟩)
    exact this
  constructor
  · rw [nonempty_iff_ne_empty]; rintro rfl; simp [pr] at hPA; linarith
  · rintro rfl; rw [show pr P univ = 1 from hP.2.1] at hPA; linarith

/-- **Proposition 6.16(ii)**. -/
theorem item_ii (hb : Blocks bl) (hk : bl.Nonempty) (m : Finset S → ℝ) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (hH : Hyp bl m p) (A : Finset S)
    (h1 : (fB bl A : ℝ) / bl.card ≤ p) (h2 : p ≤ ((fB bl A : ℝ) + qB bl A) / bl.card) : m A = p := by
  obtain ⟨hne, hnu⟩ := interior_of_range hb hk A p hp0 hp1 h1 h2
  obtain ⟨P, hP, hPA⟩ : ∃ P, InPi bl P ∧ pr P A = p := by
    have := (item_i hb hk A).symm ▸ (show p ∈ Set.Icc _ _ from ⟨h1, h2⟩)
    exact this
  have := hH P hP A hne hnu
  rw [hPA] at this
  exact le_antisymm (this.2 le_rfl) (this.1 le_rfl)

/-- **Proposition 6.16(iii)**. -/
theorem item_iii (hb : Blocks bl) (hk : bl.Nonempty) (m : Finset S → ℝ) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    Hyp bl m p ↔ ∀ A : Finset S, A.Nonempty → A ≠ univ →
      (((fB bl A : ℝ) / bl.card ≤ p ∧ p ≤ ((fB bl A : ℝ) + qB bl A) / bl.card) → m A = p) ∧
      (((fB bl A : ℝ) + qB bl A) / bl.card < p → ((fB bl A : ℝ) + qB bl A) / bl.card ≤ m A) ∧
      (p < (fB bl A : ℝ) / bl.card → m A ≤ (fB bl A : ℝ) / bl.card) := by
  constructor
  · intro hH A hne hnu
    obtain ⟨⟨P0, hP0, hP0A⟩, ⟨P1, hP1, hP1A⟩⟩ := item_i_attained hb hk A
    refine ⟨fun h => item_ii hb hk m p hp0 hp1 hH A h.1 h.2, fun h => ?_, fun h => ?_⟩
    · have := (hH P1 hP1 A hne hnu).1 (by rw [hP1A]; exact h.le)
      rwa [hP1A] at this
    · have := (hH P0 hP0 A hne hnu).2 (by rw [hP0A]; exact h.le)
      rwa [hP0A] at this
  · intro hc P hP A hne hnu
    obtain ⟨b1, b2⟩ := bounds hb P hP A
    obtain ⟨c1, c2, c3⟩ := hc A hne hnu
    constructor
    · intro hle
      by_cases hlo : (fB bl A : ℝ) / bl.card ≤ p
      · by_cases hhi : p ≤ ((fB bl A : ℝ) + qB bl A) / bl.card
        · rw [c1 ⟨hlo, hhi⟩]; exact hle
        · push Not at hhi; exact le_trans b2 (c2 hhi)
      · push Not at hlo; linarith
    · intro hge
      by_cases hhi : p ≤ ((fB bl A : ℝ) + qB bl A) / bl.card
      · by_cases hlo : (fB bl A : ℝ) / bl.card ≤ p
        · rw [c1 ⟨hlo, hhi⟩]; exact hge
        · push Not at hlo; exact le_trans (c3 hlo) b1
      · push Not at hhi; linarith

/-! ### The example: three blocks of two states, `p* = 1/3` -/

def blEx : Finset (Finset (Fin 6)) := {{0,1},{2,3},{4,5}}

lemma blEx_blocks : Blocks blEx := by unfold Blocks blEx; decide

lemma blEx_card : blEx.card = 3 := by decide

/-- the interior events to which (ii) applies, in natural-number form -/
def forcedEx : Finset (Finset (Fin 6)) :=
  univ.filter (fun A => A.Nonempty ∧ A ≠ univ ∧ fB blEx A ≤ 1 ∧ 1 ≤ fB blEx A + qB blEx A)

lemma interior_count : (univ.filter (fun A : Finset (Fin 6) => A.Nonempty ∧ A ≠ univ)).card = 62 := by
  decide

/-- **Example**: exactly 53 of the 62 interior events satisfy `f/k ≤ 1/3 ≤ (f+q)/k`. -/
theorem example_count :
    (univ.filter (fun A : Finset (Fin 6) => A.Nonempty ∧ A ≠ univ)).card = 62 ∧
    forcedEx.card = 53 ∧
    ∀ A : Finset (Fin 6), A ∈ forcedEx ↔ (A.Nonempty ∧ A ≠ univ ∧
      (fB blEx A : ℝ) / blEx.card ≤ 1/3 ∧ (1:ℝ)/3 ≤ ((fB blEx A : ℝ) + qB blEx A) / blEx.card) := by
  refine ⟨interior_count, by decide, fun A => ?_⟩
  simp only [forcedEx, mem_filter, mem_univ, true_and, blEx_card]
  have e1 : (fB blEx A : ℝ) / ((3 : ℕ) : ℝ) ≤ 1/3 ↔ fB blEx A ≤ 1 := by
    rw [Nat.cast_ofNat, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 3)]
    exact_mod_cast Iff.rfl
  have e2 : (1:ℝ)/3 ≤ ((fB blEx A : ℝ) + qB blEx A) / ((3 : ℕ) : ℝ) ↔ 1 ≤ fB blEx A + qB blEx A := by
    rw [Nat.cast_ofNat, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 3)]
    exact_mod_cast Iff.rfl
  rw [e1, e2]

/-- **Example**: every `m` satisfying the hypothesis of (ii) with `p* = 1/3` equals `1/3` on these 53
events. -/
theorem example_forced (m : Finset (Fin 6) → ℝ) (hH : Hyp blEx m (1/3)) :
    ∀ A ∈ forcedEx, m A = 1/3 := by
  intro A hA
  obtain ⟨-, -, h1, h2⟩ := (example_count.2.2 A).mp hA
  exact item_ii blEx_blocks (by decide) m (1/3) (by norm_num) (by norm_num) hH A h1 h2

end LPF.Flat

#print axioms LPF.Flat.item_i
#print axioms LPF.Flat.item_i_attained
#print axioms LPF.Flat.item_ii
#print axioms LPF.Flat.item_iii
#print axioms LPF.Flat.example_count
#print axioms LPF.Flat.example_forced
