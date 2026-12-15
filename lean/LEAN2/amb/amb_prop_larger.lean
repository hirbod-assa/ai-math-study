import Mathlib

/-!
Claim amb:prop:larger (APPROACH/claims/amb.tex): the fourfold class is larger than the affine class.

Statement in words: n ≥ 3, 0 < l < 1, l ≤ h ≤ 1. (i) m = l(1-s) + sP on interior events with 0 < s ≤ 1
gives FB(l,h) with benchmark P; if s < 1 and no interior A has P(A) = l, then SFB(l,h). (ii) The capacities
satisfying SFB(l,h) contain a nonempty open subset of ℝ^{2^n-2} (coordinates: interior events), while
those affine in a probability lie in a linear subspace of dimension n+1 < 2^n-2. (iii) l = 3/(2n), h = 1,
m(A) = (3+2|A|)/(4n) for interior A ≠ {x1}, m{x1} = 11/(8n): a non-affine member with uniform benchmark.
(iv) n = 4, m = 1/4 + |A|/8 satisfies SFB(l,1) for no l; n = 3, the uniform probability satisfies
FB(1/2,1) but not SFB(1/2,1).

Lean statements: `Larger.item_i_FB`, `Larger.item_i_SFB`, `Larger.item_ii_open`, `Larger.item_ii_subspace`,
`Larger.item_ii_nonaffine`, `Larger.item_iii`, `Larger.item_iv_four`, `Larger.item_iv_three`.

Definitions: `IsCapacity`, `IsProb`, `pr`, `Lset`, `Mset`, `FB` from LP-F F610_Duality.lean. `SFB`: the same
with strict inequalities. `AffineInProb` as in the document (m = c + sP on interior events, s ≥ 0).
Coordinates: the type `Int S` of interior events; `ext x` is the set function with these values, 0 at ∅,
1 at S. Differences: in (iv) "for no l" is proved for every real l (stronger). In (ii) the subspace is
shown to have dimension at most n+1 (the claim's "n+1" as an upper bound), which is all that is used.
-/

set_option linter.all false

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


namespace LPF.FB.Larger

variable {S : Type*} [Fintype S] [DecidableEq S]

def SFB (m : Finset S → ℝ) (l h : ℝ) : Prop :=
  ∃ P : S → ℝ, IsProb P ∧ (∀ A ∈ Lset m l, pr P A < m A) ∧ (∀ B ∈ Mset m l h, m B < pr P B)

def AffineInProb (m : Finset S → ℝ) : Prop :=
  ∃ c s : ℝ, ∃ P : S → ℝ, 0 ≤ s ∧ IsProb P ∧
    ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + s * pr P A

section I
variable (m : Finset S → ℝ) (l h s : ℝ) (P : S → ℝ) (hP : IsProb P) (hs0 : 0 < s) (hs1 : s ≤ 1)
  (hm : ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = l * (1 - s) + s * pr P A)
include hP hs0 hs1 hm

theorem item_i_FB : FB m l h := by
  refine ⟨P, hP, fun A hA => ?_, fun B hB => ?_⟩
  · obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hA
    rw [hm A h1 h2] at h3 ⊢
    have : pr P A < l := by
      by_contra c; push Not at c
      nlinarith [mul_le_mul_of_nonneg_left c hs0.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr this.le)]
  · obtain ⟨_, h1, h2, h3, _⟩ := mem_filter.mp hB
    rw [hm B h1 h2] at h3 ⊢
    have : l ≤ pr P B := by
      by_contra c; push Not at c
      nlinarith [mul_lt_mul_of_pos_left c hs0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr this)]

theorem item_i_SFB (hs : s < 1) (hne : ∀ A : Finset S, A.Nonempty → A ≠ univ → pr P A ≠ l) :
    SFB m l h := by
  refine ⟨P, hP, fun A hA => ?_, fun B hB => ?_⟩
  · obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hA
    rw [hm A h1 h2] at h3 ⊢
    have : pr P A < l := by
      by_contra c; push Not at c
      nlinarith [mul_le_mul_of_nonneg_left c hs0.le]
    nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr this)]
  · obtain ⟨_, h1, h2, h3, _⟩ := mem_filter.mp hB
    rw [hm B h1 h2] at h3 ⊢
    have : l < pr P B := by
      refine lt_of_le_of_ne ?_ (hne B h1 h2).symm
      by_contra c; push Not at c
      nlinarith [mul_lt_mul_of_pos_left c hs0]
    nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr this)]
end I

/-! ### (ii) -/
abbrev Int' (S : Type*) [Fintype S] [DecidableEq S] := {A : Finset S // A.Nonempty ∧ A ≠ univ}

noncomputable def ext' (x : Int' S → ℝ) (A : Finset S) : ℝ :=
  if h : A.Nonempty ∧ A ≠ univ then x ⟨A, h⟩ else if A = ∅ then 0 else 1

lemma exists_generic [Nonempty S] (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ P : S → ℝ, IsProb P ∧ (∀ x, 0 < P x) ∧ ∀ A : Finset S, pr P A ≠ l := by
  set e := Fintype.equivFin S
  set Q : Finset S → Polynomial ℝ := fun A =>
    ∑ x, Polynomial.C ((if x ∈ A then 1 else 0) - l) * Polynomial.X ^ (e x : ℕ) with hQ
  have hQ0 : ∀ A, Q A ≠ 0 := by
    intro A h
    obtain ⟨x0⟩ := ‹Nonempty S›
    have := congrArg (fun p => Polynomial.coeff p (e x0 : ℕ)) h
    simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [sum_eq_single x0] at this
    · rw [if_pos rfl] at this
      split_ifs at this <;> linarith
    · intro y _ hy
      rw [if_neg]
      intro h'
      exact hy (e.injective (Fin.ext h'.symm))
    · simp
  set R : Finset ℝ := univ.biUnion (fun A : Finset S => (Q A).roots.toFinset)
  obtain ⟨t, ht, htR⟩ := (Set.Ioi_infinite (0:ℝ)).exists_notMem_finset R
  have ht0 : (0:ℝ) < t := ht
  set Z : ℝ := ∑ x : S, t ^ (e x : ℕ) with hZ
  have hZ0 : 0 < Z := sum_pos (fun x _ => pow_pos ht0 _) univ_nonempty
  refine ⟨fun x => t ^ (e x : ℕ) / Z, ⟨fun x => (div_pos (pow_pos ht0 _) hZ0).le, ?_⟩,
    fun x => div_pos (pow_pos ht0 _) hZ0, fun A h => ?_⟩
  · rw [← sum_div, ← hZ]; exact div_self hZ0.ne'
  · apply htR
    refine mem_biUnion.mpr ⟨A, mem_univ _, Multiset.mem_toFinset.mpr ?_⟩
    rw [Polynomial.mem_roots (hQ0 A), Polynomial.IsRoot.def]
    unfold pr at h
    rw [← sum_div, div_eq_iff hZ0.ne'] at h
    simp only [hQ, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter,
      ← mul_sum]
    rw [← hZ, h]; ring

theorem item_ii_open (hn : 3 ≤ Fintype.card S) (l h : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ U : Set (Int' S → ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, IsCapacity (ext' x) ∧ SFB (ext' x) l h := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P, hP, hpos, hne⟩ := exists_generic (S := S) l hl0 hl1
  obtain ⟨x0, _, hx0⟩ := exists_min_image univ P univ_nonempty
  set r := P x0 with hr
  have hr0 : 0 < r := hpos x0
  have : Nonempty (Int' S) := by
    refine ⟨⟨{x0}, singleton_nonempty _, fun h => ?_⟩⟩
    have := congrArg Finset.card h; rw [card_singleton, card_univ] at this; omega
  obtain ⟨A0, _, hA0⟩ := exists_min_image univ (fun A : Int' S => |pr P A.1 - l|) univ_nonempty
  set η := |pr P A0.1 - l| with hη
  have hη0 : 0 < η := abs_pos.mpr (sub_ne_zero.mpr (hne _))
  set ε := min η r / 3 with hε
  have hε0 : 0 < ε := by have := lt_min hη0 hr0; positivity
  have hεr : 2 * ε < r := by have := min_le_right η r; rw [hε]; linarith
  have hεη : ε < η := by have := min_le_left η r; rw [hε]; linarith
  have prmono : ∀ A B : Finset S, A ⊆ B → A ≠ B → pr P A + r ≤ pr P B := by
    intro A B h hne'
    obtain ⟨y, hyB, hyA⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne h hne')
    have : pr P (insert y A) ≤ pr P B :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hyB h) (fun x _ _ => hP.1 x)
    unfold pr at this ⊢
    rw [sum_insert hyA] at this
    linarith [hx0 y (mem_univ y)]
  have prlo : ∀ A : Finset S, A.Nonempty → r ≤ pr P A := by
    intro A hA
    have := prmono ∅ A (empty_subset _) hA.ne_empty.symm
    simpa [pr] using this
  have prhi : ∀ A : Finset S, A ≠ univ → pr P A ≤ 1 - r := by
    intro A hA
    have := prmono A univ (subset_univ _) hA
    have h1 : pr P univ = 1 := hP.2
    linarith
  let lo : Int' S → ℝ := fun A => if pr P A.1 < l then pr P A.1 else pr P A.1 - ε
  refine ⟨Set.pi Set.univ (fun A => Set.Ioo (lo A) (lo A + ε)), ?_, ?_, ?_⟩
  · exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  · exact ⟨fun A => lo A + ε/2, fun A _ => ⟨by linarith, by linarith⟩⟩
  intro x hx
  have box : ∀ A : Int' S, lo A < x A ∧ x A < lo A + ε := fun A => hx A (Set.mem_univ _)
  have near : ∀ A : Int' S, pr P A.1 - ε < x A ∧ x A < pr P A.1 + ε := by
    intro A
    have := box A
    simp only [lo] at this
    split_ifs at this <;> constructor <;> linarith [this.1, this.2]
  have val : ∀ A : Finset S, ∀ h : A.Nonempty ∧ A ≠ univ, ext' x A = x ⟨A, h⟩ := fun A h => dif_pos h
  have range : ∀ A : Finset S, ∀ h : A.Nonempty ∧ A ≠ univ, 0 < ext' x A ∧ ext' x A < 1 := by
    intro A h
    rw [val A h]
    have := near ⟨A, h⟩
    have := prlo A h.1
    have := prhi A h.2
    constructor <;> linarith
  have uni : (univ : Finset S) ≠ ∅ := univ_nonempty.ne_empty
  have e0 : ext' x ∅ = 0 := by simp [ext']
  have e1 : ext' x univ = 1 := by
    unfold ext'; rw [dif_neg (fun h => h.2 rfl), if_neg uni]
  have all : ∀ A : Finset S, 0 ≤ ext' x A ∧ ext' x A ≤ 1 := by
    intro A
    by_cases h : A.Nonempty ∧ A ≠ univ
    · exact ⟨(range A h).1.le, (range A h).2.le⟩
    · unfold ext'; rw [dif_neg h]; split_ifs <;> norm_num
  refine ⟨⟨e0, e1, all, fun A B hAB => ?_⟩, P, hP, ?_, ?_⟩
  · by_cases hA : A = ∅
    · rw [hA, e0]; exact (all B).1
    by_cases hB : B = univ
    · rw [hB, e1]; exact (all A).2
    by_cases hAB' : A = B
    · rw [hAB']
    have iA : A.Nonempty ∧ A ≠ univ :=
      ⟨nonempty_iff_ne_empty.mpr hA, fun h => hB (univ_subset_iff.mp (h ▸ hAB))⟩
    have iB : B.Nonempty ∧ B ≠ univ := ⟨iA.1.mono hAB, hB⟩
    rw [val A iA, val B iB]
    have := near ⟨A, iA⟩
    have := near ⟨B, iB⟩
    have := prmono A B hAB hAB'
    linarith
  · intro A hA
    obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hA
    rw [val A ⟨h1, h2⟩] at h3 ⊢
    have b := box ⟨A, h1, h2⟩
    have : pr P A < l := by
      by_contra c
      push Not at c
      have c' : l < pr P A := lt_of_le_of_ne c (hne A).symm
      have g := hA0 ⟨A, h1, h2⟩ (mem_univ _)
      rw [abs_of_pos (sub_pos.mpr c')] at g
      simp only [lo, if_neg (not_lt.mpr c)] at b
      linarith [b.1]
    simp only [lo, if_pos this] at b
    exact b.1
  · intro A hA
    obtain ⟨_, h1, h2, h3, _⟩ := mem_filter.mp hA
    rw [val A ⟨h1, h2⟩] at h3 ⊢
    have b := box ⟨A, h1, h2⟩
    have : ¬ pr P A < l := by
      intro c
      have g := hA0 ⟨A, h1, h2⟩ (mem_univ _)
      rw [abs_of_neg (sub_neg.mpr c)] at g
      simp only [lo, if_pos c] at b
      linarith [b.2]
    simp only [lo, if_neg this] at b
    linarith [b.2]

/-- the linear span of the constant and the `n` membership indicators, on interior events -/
noncomputable def gen : Option S → (Int' S → ℝ)
  | none => fun _ => 1
  | some y => fun A => if y ∈ A.1 then 1 else 0

lemma card_int [Nonempty S] : Fintype.card (Int' S) = 2 ^ Fintype.card S - 2 := by
  have : (univ.filter (fun A : Finset S => A.Nonempty ∧ A ≠ univ)) = (univ.erase ∅).erase univ := by
    ext A; simp [nonempty_iff_ne_empty, and_comm]
  rw [Fintype.card_subtype, this, card_erase_of_mem, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_finset]
  · omega
  · exact mem_erase.mpr ⟨univ_nonempty.ne_empty, mem_univ _⟩

theorem item_ii_subspace (hn : 3 ≤ Fintype.card S) :
    (∀ x : Int' S → ℝ, AffineInProb (ext' x) → x ∈ Submodule.span ℝ (Set.range (gen (S := S)))) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (gen (S := S)))) ≤ Fintype.card S + 1 ∧
    Fintype.card S + 1 < Fintype.card (Int' S) := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨c, s, P, _, _, h⟩
    have : x = c • gen none + ∑ y, (s * P y) • gen (some y) := by
      funext A
      have := h A.1 A.2.1 A.2.2
      rw [ext', dif_pos A.2] at this
      rw [Pi.add_apply, Finset.sum_apply]
      simp only [gen, Pi.smul_apply, smul_eq_mul, mul_one, mul_ite, mul_zero]
      rw [sum_ite_mem, univ_inter, ← mul_sum]
      exact this
    rw [this]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) ?_
    exact sum_mem (fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · have := finrank_range_le_card (R := ℝ) (gen (S := S))
    rw [Fintype.card_option] at this
    exact this
  · rw [card_int]
    have key : ∀ k, 3 ≤ k → k + 1 < 2 ^ k - 2 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    exact key _ hn

/-- hence SFB contains capacities which are not affine in a probability -/
theorem item_ii_nonaffine (hn : 3 ≤ Fintype.card S) (l h : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ m : Finset S → ℝ, IsCapacity m ∧ SFB m l h ∧ ¬ AffineInProb m := by
  obtain ⟨U, hU, hne, hcap⟩ := item_ii_open (S := S) hn l h hl0 hl1
  obtain ⟨hsub, hdim, hlt⟩ := item_ii_subspace (S := S) hn
  by_contra c
  push Not at c
  have : U ⊆ (Submodule.span ℝ (Set.range (gen (S := S))) : Set (Int' S → ℝ)) := fun x hx =>
    hsub x (c _ (hcap x hx).1 (hcap x hx).2)
  have htop : Submodule.span ℝ (Set.range (gen (S := S))) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    exact hne.mono (interior_maximal this hU)
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hdim
  omega

/-! ### (iii) -/
theorem item_iii (hn : 3 ≤ Fintype.card S) (x1 : S) :
    ∃ m : Finset S → ℝ, (∀ A : Finset S, A.Nonempty → A ≠ univ → A ≠ {x1} →
        m A = (3 + 2 * (A.card : ℝ)) / (4 * Fintype.card S)) ∧
      m {x1} = 11 / (8 * Fintype.card S) ∧ IsCapacity m ∧
      SFB m (3 / (2 * Fintype.card S)) 1 ∧ ¬ AffineInProb m ∧ IsProb (fun _ : S => 1 / (Fintype.card S : ℝ)) := by
  have : Nonempty S := ⟨x1⟩
  set n : ℝ := (Fintype.card S : ℝ) with hn'
  have n3 : (3:ℝ) ≤ n := by rw [hn']; exact_mod_cast hn
  have n0 : 0 < n := by linarith
  set m : Finset S → ℝ := fun A => if A = ∅ then 0 else if A = univ then 1
    else if A = {x1} then 11 / (8 * n) else (3 + 2 * (A.card : ℝ)) / (4 * n) with hm
  have hint : ∀ A : Finset S, A.Nonempty → A ≠ univ → A ≠ {x1} → m A = (3 + 2 * (A.card : ℝ)) / (4 * n) := by
    intro A a b c; simp only [hm, if_neg a.ne_empty, if_neg b, if_neg c]
  have s1 : ({x1} : Finset S) ≠ univ := by
    intro h; have := congrArg Finset.card h; rw [card_singleton, card_univ] at this; omega
  have h1 : m {x1} = 11 / (8 * n) := by
    simp only [hm, if_neg (singleton_nonempty x1).ne_empty, if_neg s1, if_true]
  have cardlt : ∀ A : Finset S, A ≠ univ → (A.card : ℝ) ≤ n - 1 := by
    intro A hA
    have : A.card < Fintype.card S := by
      rw [← card_univ]; exact card_lt_card (lt_of_le_of_ne (subset_univ _) hA)
    have : ((A.card + 1 : ℕ) : ℝ) ≤ n := by rw [hn']; exact_mod_cast this
    push_cast at this; linarith
  have cardpos : ∀ A : Finset S, A.Nonempty → (1:ℝ) ≤ A.card := fun A hA => by
    exact_mod_cast hA.card_pos
  have bounds : ∀ A : Finset S, A.Nonempty → A ≠ univ → 0 ≤ m A ∧ m A ≤ 1 := by
    intro A a b
    by_cases c : A = {x1}
    · rw [c, h1]; exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    · rw [hint A a b c]
      have := cardlt A b
      exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have m0 : m ∅ = 0 := by simp [hm]
  have mu : m univ = 1 := by simp only [hm, if_neg univ_nonempty.ne_empty, if_true]
  have range : ∀ A, 0 ≤ m A ∧ m A ≤ 1 := by
    intro A
    by_cases a : A = ∅
    · rw [a, m0]; norm_num
    by_cases b : A = univ
    · rw [b, mu]; norm_num
    exact bounds A (nonempty_iff_ne_empty.mpr a) b
  have cap : IsCapacity m := by
    refine ⟨m0, mu, range, fun A B hAB => ?_⟩
    by_cases a : A = ∅
    · rw [a, m0]; exact (range B).1
    by_cases b : B = univ
    · rw [b, mu]; exact (range A).2
    by_cases e : A = B
    · rw [e]
    have An := nonempty_iff_ne_empty.mpr a
    have Au : A ≠ univ := fun h => b (univ_subset_iff.mp (h ▸ hAB))
    have lt : (A.card : ℝ) + 1 ≤ B.card := by
      have := card_lt_card (lt_of_le_of_ne hAB e)
      exact_mod_cast this
    have Bne : B ≠ {x1} := by
      intro h
      have := cardpos A An
      rw [h, card_singleton] at lt; push_cast at lt; linarith
    rw [hint B (An.mono hAB) b Bne]
    by_cases c : A = {x1}
    · rw [c, h1]
      rw [c, card_singleton] at lt; push_cast at lt
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [hint A An Au c]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hU : IsProb (fun _ : S => 1 / n) := by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul, ← hn']; field_simp
  have prU : ∀ A : Finset S, pr (fun _ : S => 1 / n) A = A.card / n := by
    intro A; unfold pr; rw [sum_const, nsmul_eq_mul]; ring
  have single : ∀ A : Finset S, A.Nonempty → A ≠ univ → A.card = 1 →
      1 / n < m A ∧ m A < 3 / (2 * n) := by
    intro A a b c
    have e1 : 1 / n = 8 / (8 * n) := by field_simp
    have e2 : 3 / (2 * n) = 12 / (8 * n) := by field_simp; ring
    rw [e1, e2]
    by_cases d : A = {x1}
    · rw [d, h1]
      exact ⟨div_lt_div_of_pos_right (by norm_num) (by positivity),
        div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
    · rw [hint A a b d, c]
      have : (3 + 2 * ((1:ℕ):ℝ)) / (4 * n) = 10 / (8 * n) := by push_cast; field_simp; ring
      rw [this]
      exact ⟨div_lt_div_of_pos_right (by norm_num) (by positivity),
        div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
  have big : ∀ A : Finset S, A.Nonempty → A ≠ univ → 2 ≤ A.card →
      3 / (2 * n) < m A ∧ m A < A.card / n := by
    intro A a b c
    have d : A ≠ {x1} := fun h => by rw [h, card_singleton] at c; omega
    have c' : (2:ℝ) ≤ A.card := by exact_mod_cast c
    rw [hint A a b d]
    have e1 : 3 / (2 * n) = 6 / (4 * n) := by field_simp; ring
    have e2 : (A.card : ℝ) / n = (4 * A.card) / (4 * n) := by field_simp
    rw [e1, e2]
    exact ⟨div_lt_div_of_pos_right (by linarith) (by positivity),
      div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  refine ⟨m, hint, h1, cap, ⟨_, hU, ?_, ?_⟩, ?_, hU⟩
  · intro A hA
    obtain ⟨_, a, b, c⟩ := mem_filter.mp hA
    have : A.card = 1 := by
      by_contra d
      have := a.card_pos
      linarith [(big A a b (by omega)).1]
    rw [prU, this]; push_cast; exact (single A a b this).1
  · intro A hA
    obtain ⟨_, a, b, c, _⟩ := mem_filter.mp hA
    have : 2 ≤ A.card := by
      by_contra d
      have := a.card_pos
      linarith [(single A a b (by omega)).2]
    rw [prU]; exact (big A a b this).2
  · rintro ⟨c, s, P, _, hP, h⟩
    obtain ⟨x2, hx2⟩ : ∃ x2 : S, x2 ≠ x1 := Fintype.exists_ne_of_one_lt_card (by omega) x1
    have sumc : ∀ y : S, m {y} + m (univ \ {y}) = 2 * c + s := by
      intro y
      have a : ({y} : Finset S) ≠ univ := by
        intro h'; have := congrArg Finset.card h'; rw [card_singleton, card_univ] at this; omega
      have cc : (univ \ {y} : Finset S).card = Fintype.card S - 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_singleton, card_univ]
      have b : (univ \ {y} : Finset S).Nonempty := card_pos.mp (by omega)
      have d : (univ \ {y} : Finset S) ≠ univ := by
        intro h'; have := congrArg Finset.card h'; rw [card_univ] at this; omega
      rw [h _ (singleton_nonempty y) a, h _ b d]
      have := Finset.sum_sdiff (f := P) (subset_univ ({y} : Finset S))
      rw [sum_singleton, hP.2] at this
      unfold pr; rw [sum_singleton]
      linear_combination s * this
    have comp : ∀ y : S, m (univ \ {y}) = (3 + 2 * (n - 1)) / (4 * n) := by
      intro y
      have cc : (univ \ {y} : Finset S).card = Fintype.card S - 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_singleton, card_univ]
      have b : (univ \ {y} : Finset S).Nonempty := card_pos.mp (by omega)
      have d : (univ \ {y} : Finset S) ≠ univ := by
        intro h'; have := congrArg Finset.card h'; rw [card_univ] at this; omega
      have e : (univ \ {y} : Finset S) ≠ {x1} := by
        intro h'; have := congrArg Finset.card h'; rw [card_singleton] at this; omega
      rw [hint _ b d e, cc, Nat.cast_sub (by omega), ← hn']; norm_num
    have a1 := sumc x1
    have a2 := sumc x2
    have s2 : ({x2} : Finset S) ≠ univ := by
      intro h'; have := congrArg Finset.card h'; rw [card_singleton, card_univ] at this; omega
    have s3 : ({x2} : Finset S) ≠ {x1} := by simpa using hx2
    rw [h1, comp] at a1
    rw [hint _ (singleton_nonempty _) s2 s3, comp, card_singleton] at a2
    have : 11 / (8 * n) = (3 + 2 * ((1:ℕ):ℝ)) / (4 * n) := by linarith
    push_cast at this
    rw [div_eq_div_iff (by positivity) (by positivity)] at this
    nlinarith

/-! ### (iv) -/
theorem item_iv_four (l : ℝ) :
    ¬ SFB (fun A : Finset (Fin 4) => if A = ∅ then 0 else if A = univ then 1
      else 1/4 + (A.card : ℝ)/8) l 1 := by
  rintro ⟨P, hP, hL, hM⟩
  set m : Finset (Fin 4) → ℝ := fun A => if A = ∅ then 0 else if A = univ then 1
      else 1/4 + (A.card : ℝ)/8 with hm
  have v : ∀ A : Finset (Fin 4), A ≠ ∅ → A ≠ univ → A.card = 2 → m A = 1/2 := by
    intro A a b c; simp only [hm, if_neg a, if_neg b, c]; norm_num
  have m1 := v {0,1} (by decide) (by decide) (by decide)
  have m2 := v {2,3} (by decide) (by decide) (by decide)
  have tot : pr P {0,1} + pr P {2,3} = 1 := by
    have h := hP.2
    rw [Fin.sum_univ_four] at h
    unfold pr
    rw [sum_pair (by decide), sum_pair (by decide)]; linarith
  by_cases c : l ≤ 1/2
  · have a : ∀ A : Finset (Fin 4), A.Nonempty → A ≠ univ → m A = 1/2 → A ∈ Mset m l 1 := by
      intro A x y z
      exact mem_filter.mpr ⟨mem_univ _, x, y, by rw [z]; exact c, by rw [z]; norm_num⟩
    have h1 := hM _ (a {0,1} (by decide) (by decide) m1)
    have h2 := hM _ (a {2,3} (by decide) (by decide) m2)
    rw [m1] at h1; rw [m2] at h2; linarith
  · push Not at c
    have a : ∀ A : Finset (Fin 4), A.Nonempty → A ≠ univ → m A = 1/2 → A ∈ Lset m l := by
      intro A x y z
      exact mem_filter.mpr ⟨mem_univ _, x, y, by rw [z]; exact c⟩
    have h1 := hL _ (a {0,1} (by decide) (by decide) m1)
    have h2 := hL _ (a {2,3} (by decide) (by decide) m2)
    rw [m1] at h1; rw [m2] at h2; linarith

theorem item_iv_three :
    FB (pr (fun _ : Fin 3 => (1:ℝ)/3)) (1/2) 1 ∧ ¬ SFB (pr (fun _ : Fin 3 => (1:ℝ)/3)) (1/2) 1 := by
  have hU : IsProb (fun _ : Fin 3 => (1:ℝ)/3) := ⟨fun _ => by norm_num, by simp⟩
  refine ⟨⟨_, hU, fun _ _ => le_rfl, fun _ _ => le_rfl⟩, ?_⟩
  rintro ⟨P, hP, hL, _⟩
  have a : ∀ x : Fin 3, P x < 1/3 := by
    intro x
    have s : ({x} : Finset (Fin 3)) ≠ univ := by
      intro h; have := congrArg Finset.card h; simp at this
    have m : pr (fun _ : Fin 3 => (1:ℝ)/3) {x} = 1/3 := by simp [pr]
    have := hL {x} (mem_filter.mpr ⟨mem_univ _, singleton_nonempty _, s, by rw [m]; norm_num⟩)
    rw [m] at this
    simpa [pr] using this
  have := hP.2
  rw [Fin.sum_univ_three] at this
  linarith [a 0, a 1, a 2]

end LPF.FB.Larger

#print axioms LPF.FB.Larger.item_i_FB
#print axioms LPF.FB.Larger.item_i_SFB
#print axioms LPF.FB.Larger.item_ii_open
#print axioms LPF.FB.Larger.item_ii_subspace
#print axioms LPF.FB.Larger.item_ii_nonaffine
#print axioms LPF.FB.Larger.item_iii
#print axioms LPF.FB.Larger.item_iv_four
#print axioms LPF.FB.Larger.item_iv_three

