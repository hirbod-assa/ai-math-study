import Mathlib

/-!
CREDIT result: Part F, Theorem 6.10 (pF:thm:T2a), duality for the fourfold benchmark.

Statement in words: for a capacity m and thresholds 0 < l ≤ h ≤ 1, with L = {interior A : m(A) < l},
M = {interior B : l ≤ m(B) ≤ h}, F = M ∪ {S \ A : A ∈ L} and β(E) = max({m(E) : E ∈ M} ∪
{1 - m(S \ E) : S \ E ∈ L}): FB(l,h) (a probability P with P(A) ≤ m(A) on L and P(B) ≥ m(B) on M) holds iff
(bal) Σ_E δ_E β(E) ≤ 1 for every δ ∈ ℝ^F_+ with Σ_E δ_E 1_E ≤ 1. Equivalent forms: (hom) Σ_E δ_E β(E) ≤
max_x Σ_E δ_E 1_E(x) for all δ ≥ 0; (farkas) Σ_B μ_B m(B) - Σ_A λ_A m(A) ≤ max_x [Σ_B μ_B 1_B(x) -
Σ_A λ_A 1_A(x)] for all λ, μ ≥ 0.

Lean statement: `LPF.FB.FB_iff_bal` (main equivalence, both directions), `bal_iff_hom`, `FB_iff_farkas`,
  `FB_iff_hom`; parts: `FB_to_bal` (weak duality), `hom_to_FB` (the separation direction),
  `FB_to_farkas`, `farkas_to_hom`.

Definitions and fidelity (CREDIT partF.tex l.84-88; note H11-note.tex l.655-701):
* `S` a finite type; `IsCapacity` as in CREDIT l.12; `pr P A` = P(A); `IsProb` = P ≥ 0, Σ P = 1.
* `Lset`, `Mset` = L, M (interior = nonempty and ≠ S); `Fset` = M ∪ {S \ A : A ∈ L}; `β` as in CREDIT,
  written by cases (if E is in both families, the max of the two values; otherwise the one available value).
* `FB m l h` exactly as CREDIT l.84.
* (bal), (hom), (farkas) with δ, λ, μ : Finset S → ℝ, nonnegative on the index families F, L, M (values
  off the families are irrelevant); max_x is `Finset.sup'` over all states.
* The thresholds' hypotheses 0 < l ≤ h ≤ 1 and the capacity axioms other than m(∅) = 0, m(S) = 1 are not
  needed for the duality; the theorems take `IsCapacity m` only to know that S is nonempty.

Proof route: H11-note.tex l.683-701. The note invokes LP strong duality; we instead prove the hard
direction (hom ⇒ FB) directly by Hahn-Banach separation (Mathlib `geometric_hahn_banach_compact_closed`)
of the compact convex set {(P(E) - β(E))_E : P ∈ Δ} from the closed convex cone ℝ^F_+; the separating
functional's coefficients are the δ that violates (hom). The other implications follow the note.
Both directions of every equivalence are proved.

Not covered: nothing.
-/

open Finset

namespace LPF.FB

variable {S : Type*} [Fintype S] [DecidableEq S]

structure IsCapacity (m : Finset S → ℝ) : Prop where
  empty : m ∅ = 0
  univ : m univ = 1
  range : ∀ A, 0 ≤ m A ∧ m A ≤ 1
  mono : ∀ A B, A ⊆ B → m A ≤ m B

def IsProb (P : S → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

def pr (P : S → ℝ) (A : Finset S) : ℝ := ∑ x ∈ A, P x

/-- unlikely events `L` -/
noncomputable def Lset (m : Finset S → ℝ) (l : ℝ) : Finset (Finset S) :=
  univ.filter (fun A => A.Nonempty ∧ A ≠ univ ∧ m A < l)

/-- middle band `M` -/
noncomputable def Mset (m : Finset S → ℝ) (l h : ℝ) : Finset (Finset S) :=
  univ.filter (fun B => B.Nonempty ∧ B ≠ univ ∧ l ≤ m B ∧ m B ≤ h)

/-- `F = M ∪ {S \ A : A ∈ L}` -/
noncomputable def Fset (m : Finset S → ℝ) (l h : ℝ) : Finset (Finset S) :=
  Mset m l h ∪ (Lset m l).image (fun A => univ \ A)

/-- `β(E)` -/
noncomputable def β (m : Finset S → ℝ) (l h : ℝ) (E : Finset S) : ℝ :=
  if E ∈ Mset m l h ∧ univ \ E ∈ Lset m l then max (m E) (1 - m (univ \ E))
  else if E ∈ Mset m l h then m E else 1 - m (univ \ E)

/-- the fourfold benchmark `FB(l,h)` -/
def FB (m : Finset S → ℝ) (l h : ℝ) : Prop :=
  ∃ P : S → ℝ, IsProb P ∧ (∀ A ∈ Lset m l, pr P A ≤ m A) ∧ (∀ B ∈ Mset m l h, m B ≤ pr P B)

/-- coverage `Σ_E δ_E 1_E(x)` -/
noncomputable def cov (m : Finset S → ℝ) (l h : ℝ) (δ : Finset S → ℝ) (x : S) : ℝ :=
  ∑ E ∈ Fset m l h, δ E * (if x ∈ E then 1 else 0)

/-- (bal) -/
def Bal (m : Finset S → ℝ) (l h : ℝ) : Prop :=
  ∀ δ : Finset S → ℝ, (∀ E ∈ Fset m l h, 0 ≤ δ E) → (∀ x, cov m l h δ x ≤ 1) →
    ∑ E ∈ Fset m l h, δ E * β m l h E ≤ 1

variable [Nonempty S]

/-- (hom) -/
def Hom (m : Finset S → ℝ) (l h : ℝ) : Prop :=
  ∀ δ : Finset S → ℝ, (∀ E ∈ Fset m l h, 0 ≤ δ E) →
    ∑ E ∈ Fset m l h, δ E * β m l h E ≤ univ.sup' univ_nonempty (cov m l h δ)

/-- (farkas) -/
def Farkas (m : Finset S → ℝ) (l h : ℝ) : Prop :=
  ∀ lam μ : Finset S → ℝ, (∀ A ∈ Lset m l, 0 ≤ lam A) → (∀ B ∈ Mset m l h, 0 ≤ μ B) →
    (∑ B ∈ Mset m l h, μ B * m B) - (∑ A ∈ Lset m l, lam A * m A) ≤
      univ.sup' univ_nonempty (fun x => (∑ B ∈ Mset m l h, μ B * (if x ∈ B then 1 else 0))
        - ∑ A ∈ Lset m l, lam A * (if x ∈ A then 1 else 0))

variable (m : Finset S → ℝ) (l h : ℝ)

lemma pr_compl (P : S → ℝ) (hP : IsProb P) (A : Finset S) : pr P (univ \ A) = 1 - pr P A := by
  have := Finset.sum_sdiff (f := P) (subset_univ A); unfold pr; linarith [hP.2]

lemma mem_F (E : Finset S) : E ∈ Fset m l h ↔ E ∈ Mset m l h ∨ univ \ E ∈ Lset m l := by
  unfold Fset; rw [mem_union, mem_image]
  constructor
  · rintro (h1 | ⟨A, hA, rfl⟩)
    · exact Or.inl h1
    · right; rwa [sdiff_sdiff_right_self, inf_eq_inter, univ_inter]
  · rintro (h1 | h1)
    · exact Or.inl h1
    · right; exact ⟨univ \ E, h1, by rw [sdiff_sdiff_right_self, inf_eq_inter, univ_inter]⟩

/-- reduction: `P` is a benchmark iff `P(E) ≥ β(E)` on `F` -/
lemma FB_iff_beta (P : S → ℝ) (hP : IsProb P) :
    ((∀ A ∈ Lset m l, pr P A ≤ m A) ∧ (∀ B ∈ Mset m l h, m B ≤ pr P B)) ↔
      ∀ E ∈ Fset m l h, β m l h E ≤ pr P E := by
  constructor
  · rintro ⟨hL, hM⟩ E hE
    have hcL : univ \ E ∈ Lset m l → 1 - m (univ \ E) ≤ pr P E := by
      intro h1; have := hL _ h1; rw [pr_compl P hP] at this; linarith
    unfold β
    split_ifs with h1 h2
    · exact max_le (hM E h1.1) (hcL h1.2)
    · exact hM E h2
    · rcases (mem_F m l h E).mp hE with h3 | h3
      · exact absurd h3 h2
      · exact hcL h3
  · intro hb
    constructor
    · intro A hA
      have hE : univ \ A ∈ Fset m l h := by
        rw [mem_F]; right; rwa [sdiff_sdiff_right_self, inf_eq_inter, univ_inter]
      have h1 := hb _ hE
      have hAA : univ \ (univ \ A) = A := by rw [sdiff_sdiff_right_self, inf_eq_inter, univ_inter]
      have : 1 - m A ≤ β m l h (univ \ A) := by
        unfold β; rw [hAA]
        split_ifs with h2 h3
        · exact le_max_right _ _
        · exact absurd ⟨h3, hA⟩ h2
        · exact le_refl _
      rw [pr_compl P hP] at h1; linarith
    · intro B hB
      have hE : B ∈ Fset m l h := (mem_F m l h B).mpr (Or.inl hB)
      have h1 := hb B hE
      have : m B ≤ β m l h B := by
        unfold β
        split_ifs with h2
        · exact le_max_left _ _
        · exact le_refl _
      linarith

lemma sum_swap (P : S → ℝ) (T : Finset (Finset S)) (w : Finset S → ℝ) :
    ∑ E ∈ T, w E * pr P E = ∑ x, P x * ∑ E ∈ T, w E * (if x ∈ E then 1 else 0) := by
  have e : ∀ E : Finset S, w E * pr P E = ∑ x, P x * (w E * if x ∈ E then 1 else 0) := by
    intro E
    unfold pr
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, univ_inter, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  simp_rw [e, Finset.mul_sum]
  exact Finset.sum_comm

lemma sum_cov (P : S → ℝ) (δ : Finset S → ℝ) :
    ∑ E ∈ Fset m l h, δ E * pr P E = ∑ x, P x * cov m l h δ x :=
  sum_swap P _ δ

/-- **(FB) ⇒ (bal)** (weak duality). -/
theorem FB_to_bal (hFB : FB m l h) : Bal m l h := by
  obtain ⟨P, hP, hb⟩ := hFB
  have hβ := (FB_iff_beta m l h P hP).mp hb
  intro δ hδ hcov
  calc ∑ E ∈ Fset m l h, δ E * β m l h E ≤ ∑ E ∈ Fset m l h, δ E * pr P E :=
        Finset.sum_le_sum (fun E hE => mul_le_mul_of_nonneg_left (hβ E hE) (hδ E hE))
    _ = ∑ x, P x * cov m l h δ x := sum_cov m l h P δ
    _ ≤ ∑ x, P x * 1 := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hcov x) (hP.1 x))
    _ = 1 := by simp [hP.2]

lemma cov_nonneg (δ : Finset S → ℝ) (hδ : ∀ E ∈ Fset m l h, 0 ≤ δ E) (x : S) :
    0 ≤ cov m l h δ x :=
  Finset.sum_nonneg (fun E hE => mul_nonneg (hδ E hE) (by split_ifs <;> norm_num))

lemma cov_smul (t : ℝ) (δ : Finset S → ℝ) (x : S) :
    cov m l h (fun E => t * δ E) x = t * cov m l h δ x := by
  unfold cov; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro E _; ring

/-- **(bal) ⇔ (hom)**. -/
theorem bal_iff_hom : Bal m l h ↔ Hom m l h := by
  constructor
  · intro hbal δ hδ
    set M0 := univ.sup' univ_nonempty (cov m l h δ) with hM0
    have hle : ∀ x, cov m l h δ x ≤ M0 := fun x => Finset.le_sup' _ (mem_univ x)
    obtain ⟨x0⟩ := (inferInstance : Nonempty S)
    have hM0nn : 0 ≤ M0 := le_trans (cov_nonneg m l h δ hδ x0) (hle x0)
    rcases hM0nn.lt_or_eq with hpos | hzero
    · have := hbal (fun E => M0⁻¹ * δ E) (fun E hE => mul_nonneg (inv_nonneg.mpr hpos.le) (hδ E hE))
        (fun x => by
          rw [cov_smul]
          calc M0⁻¹ * cov m l h δ x ≤ M0⁻¹ * M0 := mul_le_mul_of_nonneg_left (hle x)
                (inv_nonneg.mpr hpos.le)
            _ = 1 := inv_mul_cancel₀ hpos.ne')
      simp_rw [mul_assoc] at this
      rw [← Finset.mul_sum] at this
      have := (inv_mul_le_iff₀ hpos).mp this
      linarith
    · by_contra hcon
      push Not at hcon
      set D := ∑ E ∈ Fset m l h, δ E * β m l h E
      have hD : 0 < D := by rw [← hzero] at hcon; exact hcon
      have := hbal (fun E => (2 / D) * δ E)
        (fun E hE => mul_nonneg (by positivity) (hδ E hE))
        (fun x => by
          rw [cov_smul]
          have h0 : cov m l h δ x = 0 := le_antisymm (hzero ▸ hle x) (cov_nonneg m l h δ hδ x)
          rw [h0]; norm_num)
      simp_rw [mul_assoc] at this
      rw [← Finset.mul_sum] at this
      have e : 2 / D * D = 2 := by field_simp
      linarith
  · intro hhom δ hδ hcov
    have := hhom δ hδ
    have : univ.sup' univ_nonempty (cov m l h δ) ≤ 1 := Finset.sup'_le _ _ (fun x _ => hcov x)
    linarith

/-- the probability simplex is compact -/
lemma simplex_compact : IsCompact {P : S → ℝ | IsProb P} := by
  have : {P : S → ℝ | IsProb P} = stdSimplex ℝ S := rfl
  rw [this]; exact isCompact_stdSimplex ℝ S

lemma simplex_convex : Convex ℝ {P : S → ℝ | IsProb P} := by
  rintro p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ a b ha hb hab
  refine ⟨fun s => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hp0 s; have := hq0 s; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp1, hq1]; linarith

/-- **(hom) ⇒ (FB)**, by separation of a compact convex set from the nonnegative orthant. -/
theorem hom_to_FB (hhom : Hom m l h) : FB m l h := by
  by_contra hno
  let ι := {E // E ∈ Fset m l h}
  let φ : (S → ℝ) → (ι → ℝ) := fun P E => pr P E.1 - β m l h E.1
  let K : Set (ι → ℝ) := φ '' {P | IsProb P}
  let Cone : Set (ι → ℝ) := {v | ∀ E, 0 ≤ v E}
  have hφc : Continuous φ := by
    apply continuous_pi; intro E
    exact (continuous_finsetSum _ (fun x _ => continuous_apply x)).sub continuous_const
  have hKc : IsCompact K := simplex_compact.image hφc
  have hKconv : Convex ℝ K := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    refine ⟨a • p + b • q, simplex_convex hp hq ha hb hab, ?_⟩
    funext E
    simp only [φ, pr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have : b = 1 - a := by linarith
    subst this; ring
  have hCconv : Convex ℝ Cone := by
    intro v hv w hw a b ha hb _ E
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hv E; have := hw E; positivity
  have hCclosed : IsClosed Cone := by
    have : Cone = ⋂ E, {v : ι → ℝ | 0 ≤ v E} := by ext v; simp [Cone]
    rw [this]; exact isClosed_iInter (fun E => isClosed_le continuous_const (continuous_apply E))
  have hdisj : Disjoint K Cone := by
    rw [Set.disjoint_left]
    rintro _ ⟨P, hP, rfl⟩ hC
    apply hno
    refine ⟨P, hP, (FB_iff_beta m l h P hP).mpr ?_⟩
    intro E hE
    have := hC ⟨E, hE⟩
    simp only [φ] at this; linarith
  obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
    geometric_hahn_banach_compact_closed hKconv hKc hCconv hCclosed hdisj
  have hv0 : v < 0 := by
    have := hfv 0 (fun E => le_refl 0); simpa using this
  have hfpos : ∀ w ∈ Cone, 0 ≤ f w := by
    intro w hw
    by_contra hneg; push Not at hneg
    have ht : 0 < v / f w := div_pos_of_neg_of_neg hv0 hneg
    have hmem : (v / f w) • w ∈ Cone := by
      intro E; simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg ht.le (hw E)
    have := hfv _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
    exact lt_irrefl _ this
  -- coefficients
  let δι : ι → ℝ := fun E => f (Pi.single E 1)
  have hfrep : ∀ w : ι → ℝ, f w = ∑ E, w E * δι E := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro E _
    have : Pi.single E (w E) = w E • (Pi.single E (1:ℝ) : ι → ℝ) := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul]
  have hδnn : ∀ E, 0 ≤ δι E := by
    intro E; apply hfpos; intro E'
    by_cases h : E' = E
    · subst h; simp
    · simp [Pi.single_apply, h]
  let δ : Finset S → ℝ := fun E => if hE : E ∈ Fset m l h then δι ⟨E, hE⟩ else 0
  have hsumι : ∀ g : Finset S → ℝ, ∑ E : ι, g E.1 * δι E = ∑ E ∈ Fset m l h, δ E * g E := by
    intro g
    rw [← Finset.sum_attach (Fset m l h)]
    apply Fintype.sum_equiv (Equiv.refl _)
    intro E; simp [δ, E.2, mul_comm]
  have hδ : ∀ E ∈ Fset m l h, 0 ≤ δ E := by
    intro E hE; simp only [δ, hE, dite_true]; exact hδnn _
  -- evaluate at point masses
  have hpt : ∀ x : S, cov m l h δ x < ∑ E ∈ Fset m l h, δ E * β m l h E := by
    intro x
    let Px : S → ℝ := fun y => if y = x then 1 else 0
    have hPx : IsProb Px := ⟨fun y => by simp only [Px]; split_ifs <;> norm_num, by simp [Px]⟩
    have hmem : φ Px ∈ K := ⟨Px, hPx, rfl⟩
    have h1 := hfu _ hmem
    have hu0 : u < 0 := lt_trans huv hv0
    rw [hfrep] at h1
    have h2 : ∑ E : ι, φ Px E * δι E =
        cov m l h δ x - ∑ E ∈ Fset m l h, δ E * β m l h E := by
      have e : ∀ E : ι, φ Px E * δι E = (if x ∈ E.1 then 1 else 0) * δι E - β m l h E.1 * δι E := by
        intro E; simp only [φ, pr, Px, Finset.sum_ite_eq', ite_mul]; split_ifs <;> ring
      simp_rw [e]
      rw [Finset.sum_sub_distrib, hsumι (fun E => if x ∈ E then 1 else 0), hsumι (β m l h)]
      rfl
    linarith
  have := hhom δ hδ
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := S)) (cov m l h δ)
  rw [hx] at this
  linarith [hpt x]

/-- **Theorem 6.10, main equivalence**: `FB(l,h)` iff (bal). -/
theorem FB_iff_bal : FB m l h ↔ Bal m l h :=
  ⟨FB_to_bal m l h, fun hb => hom_to_FB m l h ((bal_iff_hom m l h).mp hb)⟩

/-- `FB(l,h)` iff (hom). -/
theorem FB_iff_hom : FB m l h ↔ Hom m l h :=
  (FB_iff_bal m l h).trans (bal_iff_hom m l h)

/-- **(FB) ⇒ (farkas)**. -/
theorem FB_to_farkas (hFB : FB m l h) : Farkas m l h := by
  obtain ⟨P, hP, hL, hM⟩ := hFB
  intro lam μ hlam hμ
  set g : S → ℝ := fun x => (∑ B ∈ Mset m l h, μ B * (if x ∈ B then 1 else 0))
    - ∑ A ∈ Lset m l, lam A * (if x ∈ A then 1 else 0) with hg
  have hsw := sum_swap P
  calc (∑ B ∈ Mset m l h, μ B * m B) - (∑ A ∈ Lset m l, lam A * m A)
      ≤ (∑ B ∈ Mset m l h, μ B * pr P B) - (∑ A ∈ Lset m l, lam A * pr P A) := by
        have h1 := Finset.sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (hM B hB) (hμ B hB))
        have h2 := Finset.sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hL A hA) (hlam A hA))
        linarith
    _ = ∑ x, P x * g x := by
        rw [hsw, hsw, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _; simp only [hg]; ring
    _ ≤ ∑ x, P x * univ.sup' univ_nonempty g :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (Finset.le_sup' g (mem_univ x)) (hP.1 x))
    _ = univ.sup' univ_nonempty g := by rw [← Finset.sum_mul, hP.2, one_mul]

lemma sup'_sub_const (g : S → ℝ) (K : ℝ) :
    univ.sup' univ_nonempty (fun x => g x - K) = univ.sup' univ_nonempty g - K := by
  apply le_antisymm
  · apply Finset.sup'_le; intro x _; have := Finset.le_sup' g (mem_univ x); linarith
  · obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := S)) g
    rw [hx]; exact Finset.le_sup' (fun x => g x - K) (mem_univ x)

/-- **(farkas) ⇒ (hom)**. -/
theorem farkas_to_hom (hfar : Farkas m l h) : Hom m l h := by
  intro δ hδ
  -- choice of the representing family for each E ∈ F
  let c : Finset S → Prop := fun E => E ∈ Mset m l h ∧ β m l h E = m E
  have hnc : ∀ E ∈ Fset m l h, ¬ c E → univ \ E ∈ Lset m l ∧ β m l h E = 1 - m (univ \ E) := by
    intro E hE hcE
    rcases (mem_F m l h E).mp hE with h1 | h1
    · by_cases h2 : univ \ E ∈ Lset m l
      · refine ⟨h2, ?_⟩
        unfold β; rw [if_pos ⟨h1, h2⟩]
        rcases le_total (m E) (1 - m (univ \ E)) with h3 | h3
        · exact max_eq_right h3
        · exfalso; apply hcE; refine ⟨h1, ?_⟩; unfold β; rw [if_pos ⟨h1, h2⟩]; exact max_eq_left h3
      · exfalso; apply hcE; refine ⟨h1, ?_⟩; unfold β; rw [if_neg (by tauto), if_pos h1]
    · refine ⟨h1, ?_⟩
      unfold β
      by_cases h2 : E ∈ Mset m l h
      · rw [if_pos ⟨h2, h1⟩]
        rcases le_total (m E) (1 - m (univ \ E)) with h3 | h3
        · exact max_eq_right h3
        · exfalso; apply hcE; refine ⟨h2, ?_⟩; unfold β; rw [if_pos ⟨h2, h1⟩]; exact max_eq_left h3
      · rw [if_neg (by tauto), if_neg h2]
  let μ : Finset S → ℝ := fun B => if c B then δ B else 0
  let lam : Finset S → ℝ := fun A => if c (univ \ A) then 0 else δ (univ \ A)
  have hMF : Mset m l h ⊆ Fset m l h := fun B hB => (mem_F m l h B).mpr (Or.inl hB)
  have hcompl : ∀ A : Finset S, univ \ (univ \ A) = A := fun A => by
    rw [sdiff_sdiff_right_self, inf_eq_inter, univ_inter]
  -- reindexing the two sums over `F`
  have sumM : ∀ g : Finset S → ℝ, ∑ B ∈ Mset m l h, μ B * g B
      = ∑ E ∈ Fset m l h, (if c E then δ E else 0) * g E := by
    intro g
    apply Finset.sum_subset hMF
    intro E _ hE
    have : ¬ c E := fun h1 => hE h1.1
    simp [μ, this]
  have sumL : ∀ g : Finset S → ℝ, ∑ A ∈ Lset m l, lam A * g A
      = ∑ E ∈ Fset m l h, (if c E then 0 else δ E) * g (univ \ E) := by
    intro g
    have hinj : Set.InjOn (fun A : Finset S => univ \ A) (Lset m l : Set (Finset S)) := by
      intro A _ B _ hAB; simpa [hcompl] using congrArg (fun X => univ \ X) hAB
    have e1 : ∑ A ∈ Lset m l, lam A * g A
        = ∑ E ∈ (Lset m l).image (fun A => univ \ A), (if c E then 0 else δ E) * g (univ \ E) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl; intro A _; simp only [lam, hcompl]
    rw [e1]
    apply Finset.sum_subset
    · intro E hE; unfold Fset; exact mem_union_right _ hE
    · intro E hEF hE
      have : c E := by
        by_contra hcE
        apply hE; rw [mem_image]
        exact ⟨univ \ E, (hnc E hEF hcE).1, hcompl E⟩
      simp [this]
  have hlam : ∀ A ∈ Lset m l, 0 ≤ lam A := by
    intro A hA; simp only [lam]
    split_ifs
    · exact le_refl 0
    · apply hδ; rw [mem_F]; right; rw [hcompl]; exact hA
  have hμ : ∀ B ∈ Mset m l h, 0 ≤ μ B := by
    intro B hB; simp only [μ]; split_ifs
    · exact hδ B (hMF hB)
    · exact le_refl 0
  have hf := hfar lam μ hlam hμ
  set K := ∑ E ∈ Fset m l h, (if c E then 0 else δ E) with hK
  have lhs : (∑ B ∈ Mset m l h, μ B * m B) - (∑ A ∈ Lset m l, lam A * m A)
      = (∑ E ∈ Fset m l h, δ E * β m l h E) - K := by
    rw [sumM, sumL, hK, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro E hE
    by_cases hcE : c E
    · simp only [hcE, if_true]; rw [hcE.2]; ring
    · simp only [hcE, if_false]; rw [(hnc E hE hcE).2]; ring
  have rhs : (fun x => (∑ B ∈ Mset m l h, μ B * (if x ∈ B then 1 else 0))
        - ∑ A ∈ Lset m l, lam A * (if x ∈ A then 1 else 0))
      = fun x => cov m l h δ x - K := by
    funext x
    rw [sumM (fun B => if x ∈ B then 1 else 0), sumL (fun A => if x ∈ A then 1 else 0), hK]
    unfold cov
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro E _
    by_cases hcE : c E
    · simp [hcE]
    · simp only [hcE, if_false]
      by_cases hx : x ∈ E <;> simp [hx]
  rw [lhs, rhs, sup'_sub_const] at hf
  linarith

/-- **(FB) ⇔ (farkas)**. -/
theorem FB_iff_farkas : FB m l h ↔ Farkas m l h :=
  ⟨FB_to_farkas m l h, fun hf => (FB_iff_hom m l h).mpr (farkas_to_hom m l h hf)⟩

end LPF.FB

#print axioms LPF.FB.FB_iff_bal
#print axioms LPF.FB.bal_iff_hom
#print axioms LPF.FB.FB_iff_hom
#print axioms LPF.FB.FB_iff_farkas
#print axioms LPF.FB.hom_to_FB
#print axioms LPF.FB.FB_to_bal
