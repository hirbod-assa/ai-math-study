import Mathlib

/-!
CREDIT result: Part F, Lemma 6.30 (pF:lem:T5a), mirror identity, with consequences (1)-(4).

Statement in words: Under the mirror-lemma hypotheses (one set function rho for gains and losses on binary
acts, rho = w o P on a complement-closed family of risk events, w strictly increasing, u(x) > u(0) > u(-x)),
the loss matching probability m^-(A) exists iff the gain matching probability m^+(S \ A) exists, both are
unique, and m^-(A) = 1 - m^+(S \ A). Consequences for three cells E_1,E_2,E_3: (1) m_s^- = 1 - m_c^+,
m_c^- = 1 - m_s^+; (2) the insensitivity index 3(1/3 - (m_c - m_s)) is the same for gains and losses;
(3) 1 - m_c^- - m_s^- = -(1 - m_c^+ - m_s^+); (4) m^+(A) + m^+(S\A) < 1 iff m^-(A) + m^-(S\A) > 1, hence
fifty-fifty gain aversion (m^+(A) = m^+(S\A) < 1/2) forces fifty-fifty loss aversion (m^- > 1/2 on both),
and gain aversion with loss seeking for fifty-fifty events is impossible.

Lean statement: `LPF.Mirror.loss_exists_iff_gain_exists`, `gain_unique`, `loss_unique`,
  `mirror_identity`, `cons1_s`, `cons1_c`, `cons2_insensitivity`, `cons3_aversion_flips`,
  `cons4_iff`, `cons4_fifty_fifty`, `cons4_no_gain_aversion_with_loss_seeking`.

Definitions and fidelity (CREDIT partF.tex l.233-238; note H11-note.tex l.1439-1483):
* States: an arbitrary type `S` (no finiteness needed); events are `Set S`; acts are `S → ℝ`;
  `bin x A y` is the binary act x_A y.
* `V : (S → ℝ) → ℝ` represents the preference, so indifference `f ∼ g` is `V f = V g`.
* `MirrorHyp`: the hypotheses of the lemma. `binary`: V(x_A y) = u(x) rho(A) + u(y)(1 - rho(A)) for x ≥ y,
  one rho for both signs. The risk family `ℛ` is closed under complements and carries `P`; of "P is a
  probability on ℛ" we use only 0 ≤ P(R) ≤ 1 and P(Rᶜ) = 1 - P(R) (consequences of being a probability, so
  our hypothesis is weaker). `w` strictly increasing on [0,1] (`StrictMonoOn w (Icc 0 1)`; CREDIT's
  w : [0,1] → [0,1] strictly increasing; the codomain restriction is not needed). rho(R) = w(P(R)) on ℛ.
  Fixed x with u(x) > u(0) > u(-x) (this forces x > 0 only through the order used in `binary`; we assume
  0 ≤ x explicitly, CREDIT says x > 0).
* `gainMP A p` : p is a gain matching probability of A (∃ R ∈ ℛ, P R = p, x_A 0 ∼ x_R 0);
  `lossMP A q` : q is a loss matching probability of A (∃ R ∈ ℛ, P R = q, (-x)_A 0 ∼ (-x)_R 0).
* Consequences: stated for any three events E 0, E 1, E 2 (the partition property is not needed) and
  numbers mp, mm that are the gain/loss matching probabilities of the cells and their complements.

Proof route: H11-note.tex l.1462-1467 (proof of Lemma T5(a)) and l.1472-1483 (consequences).

Not covered: nothing in the CREDIT statement is omitted. (The sentence "this covers CEU, maxmin, ..." is a
comment on models, not part of the lemma, and is not formalised.)
-/

namespace LPF.Mirror

open Classical

variable {S : Type*}

/-- The binary act `x_A y`: `x` on `A`, `y` on the complement. -/
noncomputable def bin (x : ℝ) (A : Set S) (y : ℝ) : S → ℝ := fun s => if s ∈ A then x else y

/-- Hypotheses of the mirror lemma (CREDIT partF l.233-235). -/
structure MirrorHyp (V : (S → ℝ) → ℝ) (u : ℝ → ℝ) (ρ : Set S → ℝ) (w : ℝ → ℝ)
    (ℛ : Set (Set S)) (P : Set S → ℝ) (x : ℝ) : Prop where
  binary : ∀ (A : Set S) (a b : ℝ), b ≤ a → V (bin a A b) = u a * ρ A + u b * (1 - ρ A)
  risk_compl : ∀ R ∈ ℛ, Rᶜ ∈ ℛ
  prob_range : ∀ R ∈ ℛ, 0 ≤ P R ∧ P R ≤ 1
  prob_compl : ∀ R ∈ ℛ, P Rᶜ = 1 - P R
  w_strict : StrictMonoOn w (Set.Icc 0 1)
  rho_risk : ∀ R ∈ ℛ, ρ R = w (P R)
  x_nonneg : 0 ≤ x
  u_gain : u 0 < u x
  u_loss : u (-x) < u 0

variable {V : (S → ℝ) → ℝ} {u : ℝ → ℝ} {ρ : Set S → ℝ} {w : ℝ → ℝ} {ℛ : Set (Set S)}
  {P : Set S → ℝ} {x : ℝ}

/-- `p` is a gain matching probability of `A`. -/
def gainMP (V : (S → ℝ) → ℝ) (ℛ : Set (Set S)) (P : Set S → ℝ) (x : ℝ) (A : Set S) (p : ℝ) : Prop :=
  ∃ R ∈ ℛ, P R = p ∧ V (bin x A 0) = V (bin x R 0)

/-- `q` is a loss matching probability of `A`. -/
def lossMP (V : (S → ℝ) → ℝ) (ℛ : Set (Set S)) (P : Set S → ℝ) (x : ℝ) (A : Set S) (q : ℝ) : Prop :=
  ∃ R ∈ ℛ, P R = q ∧ V (bin (-x) A 0) = V (bin (-x) R 0)

lemma bin_neg_eq (x : ℝ) (A : Set S) : bin (-x) A 0 = bin 0 Aᶜ (-x) := by
  funext s; by_cases h : s ∈ A <;> simp [bin, h]

lemma V_gain (H : MirrorHyp V u ρ w ℛ P x) (A : Set S) :
    V (bin x A 0) = u 0 + (u x - u 0) * ρ A := by
  rw [H.binary A x 0 H.x_nonneg]; ring

lemma V_loss (H : MirrorHyp V u ρ w ℛ P x) (A : Set S) :
    V (bin (-x) A 0) = u (-x) + (u 0 - u (-x)) * ρ Aᶜ := by
  rw [bin_neg_eq, H.binary Aᶜ 0 (-x) (by linarith [H.x_nonneg])]; ring

lemma gain_indiff_iff (H : MirrorHyp V u ρ w ℛ P x) (A B : Set S) :
    V (bin x A 0) = V (bin x B 0) ↔ ρ A = ρ B := by
  rw [V_gain H, V_gain H]
  have := H.u_gain
  constructor
  · intro h
    have h2 : (u x - u 0) * (ρ A - ρ B) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · intro h; rw [h]

lemma loss_indiff_iff (H : MirrorHyp V u ρ w ℛ P x) (A B : Set S) :
    V (bin (-x) A 0) = V (bin (-x) B 0) ↔ ρ Aᶜ = ρ Bᶜ := by
  rw [V_loss H, V_loss H]
  have := H.u_loss
  constructor
  · intro h
    have h2 : (u 0 - u (-x)) * (ρ Aᶜ - ρ Bᶜ) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · intro h; rw [h]

/-- Note's conclusion: `w(m^+(A)) = ρ(A)`. -/
lemma gainMP_iff (H : MirrorHyp V u ρ w ℛ P x) (A : Set S) (p : ℝ) :
    gainMP V ℛ P x A p ↔ ∃ R ∈ ℛ, P R = p ∧ ρ A = w p := by
  unfold gainMP
  constructor
  · rintro ⟨R, hR, hp, hV⟩
    refine ⟨R, hR, hp, ?_⟩
    rw [(gain_indiff_iff H A R).mp hV, H.rho_risk R hR, hp]
  · rintro ⟨R, hR, hp, hρ⟩
    refine ⟨R, hR, hp, (gain_indiff_iff H A R).mpr ?_⟩
    rw [hρ, H.rho_risk R hR, hp]

/-- Note's conclusion: `w(1 - m^-(A)) = ρ(S \ A)`. -/
lemma lossMP_iff (H : MirrorHyp V u ρ w ℛ P x) (A : Set S) (q : ℝ) :
    lossMP V ℛ P x A q ↔ ∃ R ∈ ℛ, P R = q ∧ ρ Aᶜ = w (1 - q) := by
  unfold lossMP
  constructor
  · rintro ⟨R, hR, hq, hV⟩
    refine ⟨R, hR, hq, ?_⟩
    rw [(loss_indiff_iff H A R).mp hV, H.rho_risk Rᶜ (H.risk_compl R hR), H.prob_compl R hR, hq]
  · rintro ⟨R, hR, hq, hρ⟩
    refine ⟨R, hR, hq, (loss_indiff_iff H A R).mpr ?_⟩
    rw [hρ, H.rho_risk Rᶜ (H.risk_compl R hR), H.prob_compl R hR, hq]

/-- **Mirror lemma, existence**: `m^-(A)` exists iff `m^+(S \ A)` exists. -/
theorem loss_exists_iff_gain_exists (H : MirrorHyp V u ρ w ℛ P x) (A : Set S) :
    (∃ q, lossMP V ℛ P x A q) ↔ (∃ p, gainMP V ℛ P x Aᶜ p) := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨R, hR, hPq, hρ⟩ := (lossMP_iff H A q).mp hq
    refine ⟨1 - q, (gainMP_iff H Aᶜ (1 - q)).mpr ⟨Rᶜ, H.risk_compl R hR, ?_, hρ⟩⟩
    rw [H.prob_compl R hR, hPq]
  · rintro ⟨p, hp⟩
    obtain ⟨R, hR, hPp, hρ⟩ := (gainMP_iff H Aᶜ p).mp hp
    refine ⟨1 - p, (lossMP_iff H A (1 - p)).mpr ⟨Rᶜ, H.risk_compl R hR, ?_, ?_⟩⟩
    · rw [H.prob_compl R hR, hPp]
    · rw [hρ]; congr 1; ring

/-- **Mirror lemma, uniqueness of the gain matching probability.** -/
theorem gain_unique (H : MirrorHyp V u ρ w ℛ P x) (A : Set S) (p p' : ℝ)
    (hp : gainMP V ℛ P x A p) (hp' : gainMP V ℛ P x A p') : p = p' := by
  obtain ⟨R, hR, hPR, h1⟩ := (gainMP_iff H A p).mp hp
  obtain ⟨R', hR', hPR', h2⟩ := (gainMP_iff H A p').mp hp'
  have m1 : p ∈ Set.Icc (0:ℝ) 1 := hPR ▸ ⟨(H.prob_range R hR).1, (H.prob_range R hR).2⟩
  have m2 : p' ∈ Set.Icc (0:ℝ) 1 := hPR' ▸ ⟨(H.prob_range R' hR').1, (H.prob_range R' hR').2⟩
  exact H.w_strict.injOn m1 m2 (h1.symm.trans h2)

/-- **Mirror lemma, uniqueness of the loss matching probability.** -/
theorem loss_unique (H : MirrorHyp V u ρ w ℛ P x) (A : Set S) (q q' : ℝ)
    (hq : lossMP V ℛ P x A q) (hq' : lossMP V ℛ P x A q') : q = q' := by
  obtain ⟨R, hR, hPR, h1⟩ := (lossMP_iff H A q).mp hq
  obtain ⟨R', hR', hPR', h2⟩ := (lossMP_iff H A q').mp hq'
  have m1 : 1 - q ∈ Set.Icc (0:ℝ) 1 := by
    have := H.prob_range R hR; rw [hPR] at this; constructor <;> linarith
  have m2 : 1 - q' ∈ Set.Icc (0:ℝ) 1 := by
    have := H.prob_range R' hR'; rw [hPR'] at this; constructor <;> linarith
  have := H.w_strict.injOn m1 m2 (h1.symm.trans h2)
  linarith

/-- **Mirror identity** `m^-(A) = 1 - m^+(S \ A)`. -/
theorem mirror_identity (H : MirrorHyp V u ρ w ℛ P x) (A : Set S) (q p : ℝ)
    (hq : lossMP V ℛ P x A q) (hp : gainMP V ℛ P x Aᶜ p) : q = 1 - p := by
  obtain ⟨R, hR, hPR, h1⟩ := (lossMP_iff H A q).mp hq
  obtain ⟨R', hR', hPR', h2⟩ := (gainMP_iff H Aᶜ p).mp hp
  have m1 : 1 - q ∈ Set.Icc (0:ℝ) 1 := by
    have := H.prob_range R hR; rw [hPR] at this; constructor <;> linarith
  have m2 : p ∈ Set.Icc (0:ℝ) 1 := hPR' ▸ ⟨(H.prob_range R' hR').1, (H.prob_range R' hR').2⟩
  have := H.w_strict.injOn m1 m2 (h1.symm.trans h2)
  linarith

/-! ### Consequences -/

section Consequences

variable (H : MirrorHyp V u ρ w ℛ P x) (E : Fin 3 → Set S) (mp mm : Set S → ℝ)
  (hgE : ∀ i, gainMP V ℛ P x (E i) (mp (E i))) (hgEc : ∀ i, gainMP V ℛ P x (E i)ᶜ (mp (E i)ᶜ))
  (hlE : ∀ i, lossMP V ℛ P x (E i) (mm (E i))) (hlEc : ∀ i, lossMP V ℛ P x (E i)ᶜ (mm (E i)ᶜ))

/-- averages over single cells and over complements -/
noncomputable def ms (m : Set S → ℝ) (E : Fin 3 → Set S) : ℝ := (m (E 0) + m (E 1) + m (E 2)) / 3
noncomputable def mc (m : Set S → ℝ) (E : Fin 3 → Set S) : ℝ :=
  (m (E 0)ᶜ + m (E 1)ᶜ + m (E 2)ᶜ) / 3

include H hgE hgEc hlE hlEc

lemma mm_cell (i : Fin 3) : mm (E i) = 1 - mp (E i)ᶜ :=
  mirror_identity H (E i) _ _ (hlE i) (hgEc i)

lemma mm_compl (i : Fin 3) : mm (E i)ᶜ = 1 - mp (E i) :=
  mirror_identity H (E i)ᶜ _ _ (hlEc i) (by simpa using hgE i)

/-- Consequence (1), first half: `m_s^- = 1 - m_c^+`. -/
theorem cons1_s : ms mm E = 1 - mc mp E := by
  unfold ms mc
  rw [mm_cell H E mp mm hgE hgEc hlE hlEc 0, mm_cell H E mp mm hgE hgEc hlE hlEc 1,
    mm_cell H E mp mm hgE hgEc hlE hlEc 2]; ring

/-- Consequence (1), second half: `m_c^- = 1 - m_s^+`. -/
theorem cons1_c : mc mm E = 1 - ms mp E := by
  unfold ms mc
  rw [mm_compl H E mp mm hgE hgEc hlE hlEc 0, mm_compl H E mp mm hgE hgEc hlE hlEc 1,
    mm_compl H E mp mm hgE hgEc hlE hlEc 2]; ring

/-- Consequence (2): the BHSW insensitivity index `3(1/3 - (m_c - m_s))` agrees for gains and losses. -/
theorem cons2_insensitivity :
    3 * (1/3 - (mc mm E - ms mm E)) = 3 * (1/3 - (mc mp E - ms mp E)) := by
  rw [cons1_s H E mp mm hgE hgEc hlE hlEc, cons1_c H E mp mm hgE hgEc hlE hlEc]; ring

/-- Consequence (3): the raw aversion formula changes sign. -/
theorem cons3_aversion_flips :
    1 - mc mm E - ms mm E = -(1 - mc mp E - ms mp E) := by
  rw [cons1_s H E mp mm hgE hgEc hlE hlEc, cons1_c H E mp mm hgE hgEc hlE hlEc]; ring

end Consequences

section Cons4

variable (H : MirrorHyp V u ρ w ℛ P x) (A : Set S) (gA gAc lA lAc : ℝ)
  (h1 : gainMP V ℛ P x A gA) (h2 : gainMP V ℛ P x Aᶜ gAc)
  (h3 : lossMP V ℛ P x A lA) (h4 : lossMP V ℛ P x Aᶜ lAc)
include H h1 h2 h3 h4

/-- Consequence (4): `m^+(A) + m^+(S\A) < 1` iff `m^-(A) + m^-(S\A) > 1`. -/
theorem cons4_iff : gA + gAc < 1 ↔ lA + lAc > 1 := by
  have e1 := mirror_identity H A lA gAc h3 h2
  have e2 := mirror_identity H Aᶜ lAc gA h4 (by simpa using h1)
  constructor <;> intro h <;> linarith

/-- Consequence (4), fifty-fifty form: gain aversion `m^+(A) = m^+(S\A) < 1/2` forces
`m^-(A) = m^-(S\A) > 1/2`. -/
theorem cons4_fifty_fifty (heq : gA = gAc) (hlt : gA < 1/2) : lA = lAc ∧ lA > 1/2 := by
  have e1 := mirror_identity H A lA gAc h3 h2
  have e2 := mirror_identity H Aᶜ lAc gA h4 (by simpa using h1)
  constructor <;> linarith

/-- Consequence (4), impossibility: aversion for the fifty-fifty gain (`m^+(A) = m^+(S\A) < 1/2`)
together with seeking for the fifty-fifty loss (`m^-(A) = m^-(S\A) < 1/2`) is impossible. -/
theorem cons4_no_gain_aversion_with_loss_seeking :
    ¬ (gA = gAc ∧ gA < 1/2 ∧ lA = lAc ∧ lA < 1/2) := by
  rintro ⟨heq, hlt, _, hl⟩
  have := (cons4_fifty_fifty H A gA gAc lA lAc h1 h2 h3 h4 heq hlt).2
  linarith

end Cons4

end LPF.Mirror

#print axioms LPF.Mirror.loss_exists_iff_gain_exists
#print axioms LPF.Mirror.gain_unique
#print axioms LPF.Mirror.loss_unique
#print axioms LPF.Mirror.mirror_identity
#print axioms LPF.Mirror.cons1_s
#print axioms LPF.Mirror.cons1_c
#print axioms LPF.Mirror.cons2_insensitivity
#print axioms LPF.Mirror.cons3_aversion_flips
#print axioms LPF.Mirror.cons4_iff
#print axioms LPF.Mirror.cons4_fifty_fifty
#print axioms LPF.Mirror.cons4_no_gain_aversion_with_loss_seeking
