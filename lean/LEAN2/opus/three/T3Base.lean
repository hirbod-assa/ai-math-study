import AmbCEU

/-!
Claim `amb:thm:three` for a GENERAL strictly convex capacity on three states, part 1 (base).

Setting (`APPROACH/claims/amb.tex`, Common setting and the paragraph before `amb:thm:three`):
* `S = Fin 3`; a capacity is `AmbCEU.Capacity v` (`v ∅ = 0`, `v S = 1`, monotone).
* `StrictConvex3 v`: for every ordering `(i,j,k)` of the three states (distinct `i j k`):
  `v(i)+v(j) < v(ij)`, `v(ij)+v(ik) < 1+v(i)`, `v(i)+v(jk) < 1` -- verbatim the document's definition.
* `core v = {p ∈ Δ | p(A) ≥ v(A) ∀ A}` with `p(A) = ∑_{x∈A} p x`.
* `mvec v (i,j,k)` is the document's marginal vector `p^σ`: `(p_i,p_j,p_k) = (v(i), v(ij)-v(i), 1-v(ij))`;
  `T3` = the six orderings (triples of distinct states); `V6 v` = the set of the six marginal vectors.
* The Choquet integral is `AmbCEU.choquet` (the document's integral formula
  `∫_0^∞ v(φ>t)dt + ∫_{-∞}^0 (v(φ>t)-v(S))dt`), imported unchanged.

This file: strict convexity implies (super-modular) convexity `SupMod`; the marginal vectors are the
general marginal vectors of `AmbCEU` (`marg_eq`, `Marg_eq_V6`); they lie in the core; the gap identity;
`core v = conv V6` (`core_eq`); the six marginal vectors are distinct (`mvec_inj`, `card_V6`) and are
exactly the extreme points of the core (`extreme_eq`): the core is a hexagon.  The Choquet integral is
`min_core` (`choquet_min`) with revealed set `core v` (`Cset_choquet_core`), and the layer formula
holds for every ordering of `φ` (`choquet_layer`).
The helper lemmas `hull_dot_le`, `supp_hull_eq`, `umax_of_strict` are copied from
`amb/amb_thm_band_pentA.lean` (namespace `AmbPent`), not imported.
-/
set_option linter.all false
open Finset Matrix
namespace AmbThreeG
open Amb AmbCEU AmbCones

/-! ### copied helpers (from `amb_thm_band_pentA.lean`) -/
section helpers
variable {S : Type*} [Fintype S] [DecidableEq S]

lemma hull_dot_le {V : Finset (S → ℝ)} {φ : S → ℝ} {r : ℝ} (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) :
    ∀ x ∈ convexHull ℝ (V : Set (S → ℝ)), x ⬝ᵥ φ ≤ r := by
  have := convexHull_min (s := (V : Set (S → ℝ))) (t := {x | x ⬝ᵥ φ ≤ r})
    (fun w hw => h w hw) (halfspace_convex φ r)
  exact fun x hx => this hx

lemma hull_ne {V : Finset (S → ℝ)} (ne : V.Nonempty) : (convexHull ℝ (V : Set (S → ℝ))).Nonempty :=
  (convexHull_nonempty_iff).2 (by exact_mod_cast ne)

lemma supp_hull_le' {V : Finset (S → ℝ)} (ne : V.Nonempty) {φ : S → ℝ} {r : ℝ}
    (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) : supp (convexHull ℝ (V : Set (S → ℝ))) φ ≤ r :=
  supp_le (hull_ne ne) (hull_dot_le h)

lemma supp_hull_eq {V : Finset (S → ℝ)} {φ : S → ℝ} {r : ℝ} {w0 : S → ℝ} (hw0 : w0 ∈ V)
    (h0 : w0 ⬝ᵥ φ = r) (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) : supp (convexHull ℝ (V : Set (S → ℝ))) φ = r := by
  refine le_antisymm (supp_hull_le' ⟨w0, hw0⟩ h) ?_
  rw [← h0]
  exact le_supp (V.finite_toSet.isCompact_convexHull ℝ) (subset_convexHull ℝ _ hw0) φ

lemma umax_of_strict (V : Finset (S → ℝ)) (φ p : S → ℝ) (hp : p ∈ V)
    (h : ∀ w ∈ V, w ≠ p → w ⬝ᵥ φ < p ⬝ᵥ φ) : UMax (convexHull ℝ (V : Set (S → ℝ))) φ p := by
  have le : ∀ w ∈ V, w ⬝ᵥ φ ≤ p ⬝ᵥ φ := fun w hw => by
    by_cases e : w = p
    · rw [e]
    · exact (h w hw e).le
  have sp : supp (convexHull ℝ (V : Set (S → ℝ))) φ = p ⬝ᵥ φ := supp_hull_eq hp rfl le
  refine ⟨subset_convexHull ℝ _ hp, sp.symm, fun q hq hqs => ?_⟩
  rw [sp] at hqs
  have cv : Convex ℝ {x : S → ℝ | x ⬝ᵥ φ < p ⬝ᵥ φ ∨ x = p} := by
    intro x hx y hy a b ha hb hab
    have key : ∀ (x y : S → ℝ), x ⬝ᵥ φ < p ⬝ᵥ φ ∨ x = p → y ⬝ᵥ φ < p ⬝ᵥ φ ∨ y = p →
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a • x + b • y) ⬝ᵥ φ < p ⬝ᵥ φ ∨ a • x + b • y = p := by
      intro x y hx hy a b ha hb hab
      have hc : a * (p ⬝ᵥ φ) + b * (p ⬝ᵥ φ) = p ⬝ᵥ φ := by rw [← add_mul, hab, one_mul]
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · left
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
        simp only [smul_eq_mul]
        rcases ha.eq_or_lt with h0 | h0
        · subst h0
          have : b = 1 := by linarith
          subst this; simpa using hy
        · nlinarith [mul_pos h0 (sub_pos.2 hx), mul_nonneg hb (sub_pos.2 hy).le]
      · rcases ha.eq_or_lt with h0 | h0
        · subst h0
          have : b = 1 := by linarith
          subst this; right; simp
        · left
          rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
          simp only [smul_eq_mul]
          nlinarith [mul_pos h0 (sub_pos.2 hx)]
      · rcases hb.eq_or_lt with h0 | h0
        · subst h0
          have : a = 1 := by linarith
          subst this; right; simp
        · left
          rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
          simp only [smul_eq_mul]
          nlinarith [mul_pos h0 (sub_pos.2 hy)]
      · right
        rw [← add_smul, hab, one_smul]
    exact key x y hx hy a b ha hb hab
  have sub := convexHull_min (s := (V : Set (S → ℝ))) (t := {x : S → ℝ | x ⬝ᵥ φ < p ⬝ᵥ φ ∨ x = p})
    (fun w hw => by
      by_cases e : w = p
      · exact Or.inr e
      · exact Or.inl (h w hw e)) cv hq
  rcases sub with s | s
  · exact absurd hqs (ne_of_lt s)
  · exact s

lemma dot_one (p : S → ℝ) (A : Finset S) : p ⬝ᵥ one A = ∑ x ∈ A, p x := by
  simp [dotProduct, Amb.one, Finset.sum_ite_mem]

end helpers

/-! ### definitions -/

/-- the six orderings `(i,j,k)` of the three states -/
def T3 : Finset (Fin 3 × Fin 3 × Fin 3) :=
  univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)

/-- the document's strict convexity, for every ordering `(i,j,k)` (`{i,j,k} = S`) -/
def StrictConvex3 (v : Finset (Fin 3) → ℝ) : Prop :=
  ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    v {i} + v {j} < v {i, j} ∧ v {i, j} + v {i, k} < 1 + v {i} ∧ v {i} + v {j, k} < 1

/-- the core `{p ∈ Δ | p(A) ≥ v(A) for all A}` -/
def core (v : Finset (Fin 3) → ℝ) : Set (Fin 3 → ℝ) :=
  {p | p ∈ stdSimplex ℝ (Fin 3) ∧ ∀ A : Finset (Fin 3), v A ≤ ∑ x ∈ A, p x}

/-- the document's marginal vector of the ordering `t = (i,j,k)`:
`(p_i, p_j, p_k) = (v(i), v(ij) - v(i), 1 - v(ij))` -/
def mvec (v : Finset (Fin 3) → ℝ) (t : Fin 3 × Fin 3 × Fin 3) : Fin 3 → ℝ := fun x =>
  if x = t.1 then v {t.1} else if x = t.2.1 then v {t.1, t.2.1} - v {t.1} else 1 - v {t.1, t.2.1}

/-- the set of the six marginal vectors -/
noncomputable def V6 (v : Finset (Fin 3) → ℝ) : Finset (Fin 3 → ℝ) := T3.image (mvec v)

/-- vertex value `p^σ · φ` -/
def yv (v : Finset (Fin 3) → ℝ) (φ : Fin 3 → ℝ) (t : Fin 3 × Fin 3 × Fin 3) : ℝ := mvec v t ⬝ᵥ φ

/-! ### finite combinatorics of three states -/

abbrev D3 (i j k : Fin 3) : Prop := i ≠ j ∧ j ≠ k ∧ i ≠ k

lemma mem_T3 {t : Fin 3 × Fin 3 × Fin 3} : t ∈ T3 ↔ D3 t.1 t.2.1 t.2.2 := by simp [T3]

lemma mem_T3' {i j k : Fin 3} : (i, j, k) ∈ T3 ↔ D3 i j k := mem_T3

lemma card_T3 : T3.card = 6 := by decide

lemma six_aux : ∀ (i j k : Fin 3), D3 i j k → ∀ t : Fin 3 × Fin 3 × Fin 3, D3 t.1 t.2.1 t.2.2 →
    t = (i,j,k) ∨ t = (i,k,j) ∨ t = (j,i,k) ∨ t = (j,k,i) ∨ t = (k,i,j) ∨ t = (k,j,i) := by
  decide

lemma six {i j k : Fin 3} (h : D3 i j k) {t : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ T3) :
    t = (i,j,k) ∨ t = (i,k,j) ∨ t = (j,i,k) ∨ t = (j,k,i) ∨ t = (k,i,j) ∨ t = (k,j,i) :=
  six_aux i j k h t (mem_T3.1 ht)

lemma cover_aux : ∀ (i j k : Fin 3), D3 i j k → ∀ x : Fin 3, x = i ∨ x = j ∨ x = k := by decide

lemma fs3 : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨ A = {0, 2} ∨
    A = {1, 2} ∨ A = univ := by decide

lemma sum3 {i j k : Fin 3} (h : D3 i j k) (f : Fin 3 → ℝ) : ∑ x, f x = f i + f j + f k := by
  obtain ⟨h1, h2, h3⟩ := h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h1 h2 h3 ⊢ <;>
    simp [Fin.sum_univ_three] <;> ring

lemma dot3g {i j k : Fin 3} (h : D3 i j k) (p φ : Fin 3 → ℝ) :
    p ⬝ᵥ φ = p i * φ i + p j * φ j + p k * φ k := by
  rw [dotProduct]; exact sum3 h _

lemma D3.p1 {i j k : Fin 3} (h : D3 i j k) : D3 i k j := ⟨h.2.2, h.2.1.symm, h.1⟩
lemma D3.p2 {i j k : Fin 3} (h : D3 i j k) : D3 j i k := ⟨h.1.symm, h.2.2, h.2.1⟩
lemma D3.p3 {i j k : Fin 3} (h : D3 i j k) : D3 j k i := ⟨h.2.1, h.2.2.symm, h.1.symm⟩
lemma D3.p4 {i j k : Fin 3} (h : D3 i j k) : D3 k i j := ⟨h.2.2.symm, h.1, h.2.1.symm⟩
lemma D3.p5 {i j k : Fin 3} (h : D3 i j k) : D3 k j i := ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

/-! ### the marginal vectors -/

variable {v : Finset (Fin 3) → ℝ}

lemma mv_i {i j k : Fin 3} : mvec v (i, j, k) i = v {i} := by simp [mvec]
lemma mv_j {i j k : Fin 3} (h : D3 i j k) : mvec v (i, j, k) j = v {i, j} - v {i} := by
  simp [mvec, h.1.symm]
lemma mv_k {i j k : Fin 3} (h : D3 i j k) : mvec v (i, j, k) k = 1 - v {i, j} := by
  simp [mvec, h.2.2.symm, h.2.1.symm]

lemma yv_eq {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    yv v φ (i, j, k) = v {i} * φ i + (v {i, j} - v {i}) * φ j + (1 - v {i, j}) * φ k := by
  rw [yv, dot3g h, mv_i, mv_j h, mv_k h]

/-- the layer value: `p^(i,j,k) · φ = φ_k + (φ_j - φ_k) v(ij) + (φ_i - φ_j) v(i)` -/
lemma yv_layer {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    yv v φ (i, j, k) = φ k + (φ j - φ k) * v {i, j} + (φ i - φ j) * v {i} := by
  rw [yv_eq h]; ring

/-- the nine strict inequalities in normal form -/
structure SC9 (v : Finset (Fin 3) → ℝ) : Prop where
  s01 : v {0} + v {1} < v {0, 1}
  s02 : v {0} + v {2} < v {0, 2}
  s12 : v {1} + v {2} < v {1, 2}
  g0 : v {0, 1} + v {0, 2} < 1 + v {0}
  g1 : v {0, 1} + v {1, 2} < 1 + v {1}
  g2 : v {0, 2} + v {1, 2} < 1 + v {2}
  k0 : v {0} + v {1, 2} < 1
  k1 : v {1} + v {0, 2} < 1
  k2 : v {2} + v {0, 1} < 1

lemma sc9 (hs : StrictConvex3 v) : SC9 v := by
  have a := hs 0 1 2 (by decide) (by decide) (by decide)
  have b := hs 1 0 2 (by decide) (by decide) (by decide)
  have c := hs 2 0 1 (by decide) (by decide) (by decide)
  have d := hs 0 2 1 (by decide) (by decide) (by decide)
  have e := hs 1 2 0 (by decide) (by decide) (by decide)
  rw [show ({1, 0} : Finset (Fin 3)) = {0, 1} by decide] at b
  rw [show ({2, 0} : Finset (Fin 3)) = {0, 2} by decide,
    show ({2, 1} : Finset (Fin 3)) = {1, 2} by decide] at c
  exact ⟨a.1, d.1, e.1, a.2.1, b.2.1, c.2.1, a.2.2, b.2.2, c.2.2⟩

/-- strict convexity (with `v ∅ = 0`, `v S = 1`) implies convexity (supermodularity) -/
theorem supmod_of_strict (hv : Capacity v) (hs : StrictConvex3 v) : SupMod v := by
  obtain ⟨s01, s02, s12, g0, g1, g2, k0, k1, k2⟩ := sc9 hs
  have h0 := hv.empty
  have h1 := hv.top
  intro A B
  rcases fs3 A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fs3 B with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (∅ ∪ ∅ : Finset (Fin 3)) = ∅ by decide, show (∅ ∩ ∅ : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show (∅ ∪ {0} : Finset (Fin 3)) = {0} by decide, show (∅ ∩ {0} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show (∅ ∪ {1} : Finset (Fin 3)) = {1} by decide, show (∅ ∩ {1} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show (∅ ∪ {2} : Finset (Fin 3)) = {2} by decide, show (∅ ∩ {2} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show (∅ ∪ {0, 1} : Finset (Fin 3)) = {0, 1} by decide, show (∅ ∩ {0, 1} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show (∅ ∪ {0, 2} : Finset (Fin 3)) = {0, 2} by decide, show (∅ ∩ {0, 2} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show (∅ ∪ {1, 2} : Finset (Fin 3)) = {1, 2} by decide, show (∅ ∩ {1, 2} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show (∅ ∪ univ : Finset (Fin 3)) = univ by decide, show (∅ ∩ univ : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({0} ∪ ∅ : Finset (Fin 3)) = {0} by decide, show ({0} ∩ ∅ : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({0} ∪ {0} : Finset (Fin 3)) = {0} by decide, show ({0} ∩ {0} : Finset (Fin 3)) = {0} by decide]; try linarith
  · rw [show ({0} ∪ {1} : Finset (Fin 3)) = {0, 1} by decide, show ({0} ∩ {1} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({0} ∪ {2} : Finset (Fin 3)) = {0, 2} by decide, show ({0} ∩ {2} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({0} ∪ {0, 1} : Finset (Fin 3)) = {0, 1} by decide, show ({0} ∩ {0, 1} : Finset (Fin 3)) = {0} by decide]; try linarith
  · rw [show ({0} ∪ {0, 2} : Finset (Fin 3)) = {0, 2} by decide, show ({0} ∩ {0, 2} : Finset (Fin 3)) = {0} by decide]; try linarith
  · rw [show ({0} ∪ {1, 2} : Finset (Fin 3)) = univ by decide, show ({0} ∩ {1, 2} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({0} ∪ univ : Finset (Fin 3)) = univ by decide, show ({0} ∩ univ : Finset (Fin 3)) = {0} by decide]; try linarith
  · rw [show ({1} ∪ ∅ : Finset (Fin 3)) = {1} by decide, show ({1} ∩ ∅ : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({1} ∪ {0} : Finset (Fin 3)) = {0, 1} by decide, show ({1} ∩ {0} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({1} ∪ {1} : Finset (Fin 3)) = {1} by decide, show ({1} ∩ {1} : Finset (Fin 3)) = {1} by decide]; try linarith
  · rw [show ({1} ∪ {2} : Finset (Fin 3)) = {1, 2} by decide, show ({1} ∩ {2} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({1} ∪ {0, 1} : Finset (Fin 3)) = {0, 1} by decide, show ({1} ∩ {0, 1} : Finset (Fin 3)) = {1} by decide]; try linarith
  · rw [show ({1} ∪ {0, 2} : Finset (Fin 3)) = univ by decide, show ({1} ∩ {0, 2} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({1} ∪ {1, 2} : Finset (Fin 3)) = {1, 2} by decide, show ({1} ∩ {1, 2} : Finset (Fin 3)) = {1} by decide]; try linarith
  · rw [show ({1} ∪ univ : Finset (Fin 3)) = univ by decide, show ({1} ∩ univ : Finset (Fin 3)) = {1} by decide]; try linarith
  · rw [show ({2} ∪ ∅ : Finset (Fin 3)) = {2} by decide, show ({2} ∩ ∅ : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({2} ∪ {0} : Finset (Fin 3)) = {0, 2} by decide, show ({2} ∩ {0} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({2} ∪ {1} : Finset (Fin 3)) = {1, 2} by decide, show ({2} ∩ {1} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({2} ∪ {2} : Finset (Fin 3)) = {2} by decide, show ({2} ∩ {2} : Finset (Fin 3)) = {2} by decide]; try linarith
  · rw [show ({2} ∪ {0, 1} : Finset (Fin 3)) = univ by decide, show ({2} ∩ {0, 1} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({2} ∪ {0, 2} : Finset (Fin 3)) = {0, 2} by decide, show ({2} ∩ {0, 2} : Finset (Fin 3)) = {2} by decide]; try linarith
  · rw [show ({2} ∪ {1, 2} : Finset (Fin 3)) = {1, 2} by decide, show ({2} ∩ {1, 2} : Finset (Fin 3)) = {2} by decide]; try linarith
  · rw [show ({2} ∪ univ : Finset (Fin 3)) = univ by decide, show ({2} ∩ univ : Finset (Fin 3)) = {2} by decide]; try linarith
  · rw [show ({0, 1} ∪ ∅ : Finset (Fin 3)) = {0, 1} by decide, show ({0, 1} ∩ ∅ : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({0, 1} ∪ {0} : Finset (Fin 3)) = {0, 1} by decide, show ({0, 1} ∩ {0} : Finset (Fin 3)) = {0} by decide]; try linarith
  · rw [show ({0, 1} ∪ {1} : Finset (Fin 3)) = {0, 1} by decide, show ({0, 1} ∩ {1} : Finset (Fin 3)) = {1} by decide]; try linarith
  · rw [show ({0, 1} ∪ {2} : Finset (Fin 3)) = univ by decide, show ({0, 1} ∩ {2} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({0, 1} ∪ {0, 1} : Finset (Fin 3)) = {0, 1} by decide, show ({0, 1} ∩ {0, 1} : Finset (Fin 3)) = {0, 1} by decide]; try linarith
  · rw [show ({0, 1} ∪ {0, 2} : Finset (Fin 3)) = univ by decide, show ({0, 1} ∩ {0, 2} : Finset (Fin 3)) = {0} by decide]; try linarith
  · rw [show ({0, 1} ∪ {1, 2} : Finset (Fin 3)) = univ by decide, show ({0, 1} ∩ {1, 2} : Finset (Fin 3)) = {1} by decide]; try linarith
  · rw [show ({0, 1} ∪ univ : Finset (Fin 3)) = univ by decide, show ({0, 1} ∩ univ : Finset (Fin 3)) = {0, 1} by decide]; try linarith
  · rw [show ({0, 2} ∪ ∅ : Finset (Fin 3)) = {0, 2} by decide, show ({0, 2} ∩ ∅ : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({0, 2} ∪ {0} : Finset (Fin 3)) = {0, 2} by decide, show ({0, 2} ∩ {0} : Finset (Fin 3)) = {0} by decide]; try linarith
  · rw [show ({0, 2} ∪ {1} : Finset (Fin 3)) = univ by decide, show ({0, 2} ∩ {1} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({0, 2} ∪ {2} : Finset (Fin 3)) = {0, 2} by decide, show ({0, 2} ∩ {2} : Finset (Fin 3)) = {2} by decide]; try linarith
  · rw [show ({0, 2} ∪ {0, 1} : Finset (Fin 3)) = univ by decide, show ({0, 2} ∩ {0, 1} : Finset (Fin 3)) = {0} by decide]; try linarith
  · rw [show ({0, 2} ∪ {0, 2} : Finset (Fin 3)) = {0, 2} by decide, show ({0, 2} ∩ {0, 2} : Finset (Fin 3)) = {0, 2} by decide]; try linarith
  · rw [show ({0, 2} ∪ {1, 2} : Finset (Fin 3)) = univ by decide, show ({0, 2} ∩ {1, 2} : Finset (Fin 3)) = {2} by decide]; try linarith
  · rw [show ({0, 2} ∪ univ : Finset (Fin 3)) = univ by decide, show ({0, 2} ∩ univ : Finset (Fin 3)) = {0, 2} by decide]; try linarith
  · rw [show ({1, 2} ∪ ∅ : Finset (Fin 3)) = {1, 2} by decide, show ({1, 2} ∩ ∅ : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({1, 2} ∪ {0} : Finset (Fin 3)) = univ by decide, show ({1, 2} ∩ {0} : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show ({1, 2} ∪ {1} : Finset (Fin 3)) = {1, 2} by decide, show ({1, 2} ∩ {1} : Finset (Fin 3)) = {1} by decide]; try linarith
  · rw [show ({1, 2} ∪ {2} : Finset (Fin 3)) = {1, 2} by decide, show ({1, 2} ∩ {2} : Finset (Fin 3)) = {2} by decide]; try linarith
  · rw [show ({1, 2} ∪ {0, 1} : Finset (Fin 3)) = univ by decide, show ({1, 2} ∩ {0, 1} : Finset (Fin 3)) = {1} by decide]; try linarith
  · rw [show ({1, 2} ∪ {0, 2} : Finset (Fin 3)) = univ by decide, show ({1, 2} ∩ {0, 2} : Finset (Fin 3)) = {2} by decide]; try linarith
  · rw [show ({1, 2} ∪ {1, 2} : Finset (Fin 3)) = {1, 2} by decide, show ({1, 2} ∩ {1, 2} : Finset (Fin 3)) = {1, 2} by decide]; try linarith
  · rw [show ({1, 2} ∪ univ : Finset (Fin 3)) = univ by decide, show ({1, 2} ∩ univ : Finset (Fin 3)) = {1, 2} by decide]; try linarith
  · rw [show (univ ∪ ∅ : Finset (Fin 3)) = univ by decide, show (univ ∩ ∅ : Finset (Fin 3)) = ∅ by decide]; try linarith
  · rw [show (univ ∪ {0} : Finset (Fin 3)) = univ by decide, show (univ ∩ {0} : Finset (Fin 3)) = {0} by decide]; try linarith
  · rw [show (univ ∪ {1} : Finset (Fin 3)) = univ by decide, show (univ ∩ {1} : Finset (Fin 3)) = {1} by decide]; try linarith
  · rw [show (univ ∪ {2} : Finset (Fin 3)) = univ by decide, show (univ ∩ {2} : Finset (Fin 3)) = {2} by decide]; try linarith
  · rw [show (univ ∪ {0, 1} : Finset (Fin 3)) = univ by decide, show (univ ∩ {0, 1} : Finset (Fin 3)) = {0, 1} by decide]; try linarith
  · rw [show (univ ∪ {0, 2} : Finset (Fin 3)) = univ by decide, show (univ ∩ {0, 2} : Finset (Fin 3)) = {0, 2} by decide]; try linarith
  · rw [show (univ ∪ {1, 2} : Finset (Fin 3)) = univ by decide, show (univ ∩ {1, 2} : Finset (Fin 3)) = {1, 2} by decide]; try linarith
  · rw [show (univ ∪ univ : Finset (Fin 3)) = univ by decide, show (univ ∩ univ : Finset (Fin 3)) = univ by decide]; try linarith

lemma v_nonneg (hv : Capacity v) (A : Finset (Fin 3)) : 0 ≤ v A := by
  have := hv.mono ∅ A (empty_subset A); rw [hv.empty] at this; exact this

/-! ### the general marginal vectors of `AmbCEU` are the document's ones -/

lemma T1 (σ : Fin (2+1) ≃ Fin 3) : T σ 1 = {σ 0} := by
  have := T_succ σ 0
  simpa [T_zero] using this

lemma T2 (σ : Fin (2+1) ≃ Fin 3) : T σ 2 = {σ 0, σ 1} := by
  have := T_succ σ 1
  simp only [Fin.val_one, T1] at this
  rw [this, pair_comm]

lemma T3' (σ : Fin (2+1) ≃ Fin 3) : T σ 3 = univ := T_full σ

lemma marg_eq (hv : Capacity v) (σ : Fin (2+1) ≃ Fin 3) :
    marg v σ = mvec v (σ 0, σ 1, σ 2) := by
  funext s
  obtain ⟨a, rfl⟩ := σ.surjective s
  have n01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have n02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have n12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  simp only [marg, Equiv.symm_apply_apply]
  fin_cases a
  · simp [T1, T_zero, hv.empty, mvec]
  · simp [T1, T2, mvec, n01.symm]
  · simp [T2, T3', hv.top, mvec, n02.symm, n12.symm]

lemma perm3 {t : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ T3) :
    ∃ σ : Fin (2+1) ≃ Fin 3, σ 0 = t.1 ∧ σ 1 = t.2.1 ∧ σ 2 = t.2.2 := by
  obtain ⟨i, j, k⟩ := t
  obtain ⟨h1, h2, h3⟩ := mem_T3'.1 ht
  have inj : Function.Injective (![i, j, k] : Fin 3 → Fin 3) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
      first
        | exact h1 hab | exact h1 hab.symm | exact h2 hab | exact h2 hab.symm
        | exact h3 hab | exact h3 hab.symm
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), rfl, rfl, rfl⟩

lemma tri_mem (σ : Fin (2+1) ≃ Fin 3) : (σ 0, σ 1, σ 2) ∈ T3 :=
  mem_T3'.2 ⟨σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide)⟩

/-- the set of marginal vectors in the general sense (`AmbCEU.Marg`) is `V6` -/
theorem Marg_eq_V6 (hv : Capacity v) : Marg v 2 = (V6 v : Set (Fin 3 → ℝ)) := by
  ext w
  constructor
  · rintro ⟨σ, rfl⟩
    show marg v σ ∈ _
    rw [marg_eq hv]
    exact mem_coe.2 (mem_image_of_mem _ (tri_mem σ))
  · intro hw
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    obtain ⟨σ, h0, h1, h2⟩ := perm3 ht
    refine ⟨σ, ?_⟩
    simp only
    rw [marg_eq hv, h0, h1, h2]

/-! ### the marginal vectors are in the core; the gap identity -/

lemma mvec_core (hv : Capacity v) (hs : StrictConvex3 v) {t : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ T3) :
    mvec v t ∈ core v := by
  obtain ⟨σ, h0, h1, h2⟩ := perm3 ht
  have e : mvec v t = marg v σ := by rw [marg_eq hv, h0, h1, h2]
  have sm := supmod_of_strict hv hs
  rw [e]
  refine ⟨⟨fun x => ?_, ?_⟩, fun A => core_sup v hv.empty sm σ A⟩
  · have := core_sup v hv.empty sm σ {x}
    rw [sum_singleton] at this
    linarith [v_nonneg hv {x}]
  · rw [sum_marg, hv.top, hv.empty]; ring

lemma core_sum {p : Fin 3 → ℝ} (hp : p ∈ core v) {i j k : Fin 3} (h : D3 i j k) :
    p i + p j + p k = 1 := by
  rw [← sum3 h]; exact hp.1.2

lemma core_i {p : Fin 3 → ℝ} (hp : p ∈ core v) (i : Fin 3) : v {i} ≤ p i := by
  have := hp.2 {i}; rwa [sum_singleton] at this

lemma core_ij {p : Fin 3 → ℝ} (hp : p ∈ core v) {i j : Fin 3} (h : i ≠ j) : v {i, j} ≤ p i + p j := by
  have := hp.2 {i, j}; rwa [sum_pair h] at this

/-- the gap inequality: for `φ_i ≥ φ_j ≥ φ_k` and `p` in the core, `p^(i,j,k)·φ ≤ p·φ` -/
lemma core_ge {p : Fin 3 → ℝ} (hp : p ∈ core v) {i j k : Fin 3} (h : D3 i j k) {φ : Fin 3 → ℝ}
    (h1 : φ j ≤ φ i) (h2 : φ k ≤ φ j) : yv v φ (i, j, k) ≤ p ⬝ᵥ φ := by
  rw [yv_layer h, dot3g h]
  have hs := core_sum hp h
  have a := core_i hp i
  have b := core_ij hp h.1
  have pk : p k = 1 - p i - p j := by linarith
  rw [pk]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 a)]

/-! ### differences of vertex values -/

lemma d_n1 {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    yv v φ (i, k, j) - yv v φ (i, j, k) = (φ j - φ k) * (1 + v {i} - v {i, j} - v {i, k}) := by
  rw [yv_eq h.p1, yv_eq h]; ring

lemma d_n2 {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    yv v φ (j, i, k) - yv v φ (i, j, k) = (φ i - φ j) * (v {i, j} - v {i} - v {j}) := by
  rw [yv_eq h.p2, yv_eq h, pair_comm j i]; ring

lemma d_b {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    yv v φ (j, k, i) - yv v φ (j, i, k) = (φ i - φ k) * (1 + v {j} - v {j, k} - v {i, j}) := by
  rw [yv_eq h.p3, yv_eq h.p2, pair_comm j i]; ring

lemma d_c {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    yv v φ (k, i, j) - yv v φ (i, k, j) = (φ i - φ k) * (v {i, k} - v {i} - v {k}) := by
  rw [yv_eq h.p4, yv_eq h.p1, pair_comm k i]; ring

lemma d_d {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    yv v φ (k, j, i) - yv v φ (i, k, j) =
      (φ i - φ j) * (1 - v {j, k} - v {i}) + (φ j - φ k) * (v {i, k} - v {i} - v {k}) := by
  rw [yv_eq h.p5, yv_eq h.p1, pair_comm k j]; ring

/-- positivity of the five constants, from strict convexity -/
lemma pos5 (hs : StrictConvex3 v) {i j k : Fin 3} (h : D3 i j k) :
    0 < 1 + v {i} - v {i, j} - v {i, k} ∧ 0 < v {i, j} - v {i} - v {j} ∧
    0 < 1 + v {j} - v {j, k} - v {i, j} ∧ 0 < v {i, k} - v {i} - v {k} ∧
    0 < 1 - v {j, k} - v {i} := by
  have a := hs i j k h.1 h.2.1 h.2.2
  have b := hs j i k h.1.symm h.2.2 h.2.1
  have c := hs i k j h.2.2 h.2.1.symm h.1
  rw [pair_comm j i] at b
  refine ⟨by linarith [a.2.1], by linarith [a.1], by linarith [b.2.1], by linarith [c.1],
    by linarith [a.2.2]⟩

variable (hv : Capacity v) (hs : StrictConvex3 v)
include hv hs

/-- the marginal vector of a sorting ordering gives the smallest vertex value -/
lemma min_vertex {i j k : Fin 3} (h : D3 i j k) {φ : Fin 3 → ℝ} (h1 : φ j ≤ φ i) (h2 : φ k ≤ φ j)
    {u : Fin 3 × Fin 3 × Fin 3} (hu : u ∈ T3) : yv v φ (i, j, k) ≤ yv v φ u :=
  core_ge (mvec_core hv hs hu) h h1 h2

/-- every other vertex value is at least the smaller of the two neighbours' values -/
lemma ge_nbr {i j k : Fin 3} (h : D3 i j k) {φ : Fin 3 → ℝ} (h1 : φ j ≤ φ i) (h2 : φ k ≤ φ j)
    {u : Fin 3 × Fin 3 × Fin 3} (hu : u ∈ T3) (hne : u ≠ (i, j, k)) :
    min (yv v φ (i, k, j)) (yv v φ (j, i, k)) ≤ yv v φ u := by
  obtain ⟨_, _, pb, pc, pd⟩ := pos5 hs h
  have eb := d_b (v := v) h φ
  have ec := d_c (v := v) h φ
  have ed := d_d (v := v) h φ
  rcases six h hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact min_le_left _ _
  · exact min_le_right _ _
  · refine (min_le_right _ _).trans ?_
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ φ i - φ k) pb.le]
  · refine (min_le_left _ _).trans ?_
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ φ i - φ k) pc.le]
  · refine (min_le_left _ _).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.2 h1) pd.le, mul_nonneg (sub_nonneg.2 h2) pc.le]

/-- strictly sorted `φ`: the sorting vertex is the unique minimiser among the six -/
lemma strict_min {i j k : Fin 3} (h : D3 i j k) {φ : Fin 3 → ℝ} (h1 : φ j < φ i) (h2 : φ k < φ j)
    {u : Fin 3 × Fin 3 × Fin 3} (hu : u ∈ T3) (hne : u ≠ (i, j, k)) :
    yv v φ (i, j, k) < yv v φ u := by
  obtain ⟨pa, pn, pb, pc, pd⟩ := pos5 hs h
  have e1 := d_n1 (v := v) h φ
  have e2 := d_n2 (v := v) h φ
  have l1 : yv v φ (i, j, k) < yv v φ (i, k, j) := by
    nlinarith [mul_pos (sub_pos.2 h2) pa]
  have l2 : yv v φ (i, j, k) < yv v φ (j, i, k) := by
    nlinarith [mul_pos (sub_pos.2 h1) pn]
  exact lt_of_lt_of_le (lt_min l1 l2) (ge_nbr hv hs h h1.le h2.le hu hne)

omit hv hs in
/-- a strictly sorted act along a given ordering -/
lemma sorted_witness {i j k : Fin 3} (h : D3 i j k) :
    ∃ φ : Fin 3 → ℝ, φ j < φ i ∧ φ k < φ j := by
  refine ⟨fun x => if x = i then 2 else if x = j then 1 else 0, ?_, ?_⟩
  · simp [h.1.symm]
  · simp [h.2.2.symm, h.2.1.symm, h.1.symm]

/-- the six marginal vectors are pairwise distinct -/
theorem mvec_inj {t t' : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ T3) (ht' : t' ∈ T3)
    (e : mvec v t = mvec v t') : t = t' := by
  by_contra hne
  obtain ⟨i, j, k⟩ := t
  obtain ⟨φ, h1, h2⟩ := sorted_witness (mem_T3'.1 ht)
  have := strict_min hv hs (mem_T3'.1 ht) h1 h2 ht' (Ne.symm hne)
  simp only [yv] at this
  rw [e] at this
  exact lt_irrefl _ this

theorem card_V6 : (V6 v).card = 6 := by
  rw [V6, card_image_of_injOn (fun t ht t' ht' e => mvec_inj hv hs ht ht' e), card_T3]

/-! ### the core is the hexagon `conv V6` -/

omit hv hs in
lemma core_convex : Convex ℝ (core v) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_stdSimplex ℝ (Fin 3) hp.1 hq.1 ha hb hab, fun A => ?_⟩
  have e : ∑ x ∈ A, (a • p + b • q) x = a * ∑ x ∈ A, p x + b * ∑ x ∈ A, q x := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  rw [e]
  have : v A = a * v A + b * v A := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hp.2 A) ha, mul_le_mul_of_nonneg_left (hq.2 A) hb]

omit hs in
/-- a sorting ordering of any act -/
lemma sorted (φ : Fin 3 → ℝ) : ∃ i j k : Fin 3, D3 i j k ∧ φ j ≤ φ i ∧ φ k ≤ φ j := by
  obtain ⟨σ, hσ⟩ := rk_cover (Equiv.refl (Fin 3) : Fin (2+1) ≃ Fin 3) φ
  exact ⟨σ 0, σ 1, σ 2, mem_T3'.1 (tri_mem σ), hσ (by decide : (0 : Fin 3) ≤ 1),
    hσ (by decide : (1 : Fin 3) ≤ 2)⟩

theorem core_eq : core v = convexHull ℝ (V6 v : Set (Fin 3 → ℝ)) := by
  have cpt : IsCompact (convexHull ℝ (V6 v : Set (Fin 3 → ℝ))) :=
    (V6 v).finite_toSet.isCompact_convexHull ℝ
  have ne : (V6 v).Nonempty := ⟨mvec v (0, 1, 2), mem_image_of_mem _ (by decide)⟩
  apply Set.Subset.antisymm
  · intro p hp
    refine mem_of_le_supp (convex_convexHull ℝ _) cpt (hull_ne ne) (fun φ => ?_)
    obtain ⟨i, j, k, h, h1, h2⟩ := sorted hv (-φ)
    have := core_ge hp h h1 h2
    have m : mvec v (i, j, k) ∈ convexHull ℝ (V6 v : Set (Fin 3 → ℝ)) :=
      subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ (mem_T3'.2 h)))
    have := le_supp cpt m φ
    simp only [yv, dotProduct_neg] at *
    linarith
  · refine convexHull_min (fun w hw => ?_) core_convex
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_coe.1 hw)
    exact mvec_core hv hs ht

lemma core_cpt : IsCompact (core v) := by
  rw [core_eq hv hs]; exact (V6 v).finite_toSet.isCompact_convexHull ℝ

/-- the extreme points of the core are exactly the six marginal vectors -/
theorem extreme_eq : (core v).extremePoints ℝ = (V6 v : Set (Fin 3 → ℝ)) := by
  rw [core_eq hv hs]
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro w hw
  obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_coe.1 hw)
  obtain ⟨i, j, k⟩ := t
  have h := mem_T3'.1 ht
  obtain ⟨φ, h1, h2⟩ := sorted_witness h
  have u : UMax (convexHull ℝ (V6 v : Set (Fin 3 → ℝ))) (-φ) (mvec v (i, j, k)) := by
    refine umax_of_strict _ _ _ (mem_image_of_mem _ ht) (fun w hw hne => ?_)
    obtain ⟨t', ht', rfl⟩ := mem_image.1 hw
    have hne' : t' ≠ (i, j, k) := fun e => hne (by rw [e])
    have := strict_min hv hs h h1 h2 ht' hne'
    simp only [yv] at this
    rw [dotProduct_neg, dotProduct_neg]; linarith
  refine exposedPoints_subset_extremePoints ⟨u.1, dotL (-φ), fun y hy => ⟨?_, fun hle => ?_⟩⟩
  · rw [dotL_apply, dotL_apply, dotProduct_comm, dotProduct_comm (-φ), u.2.1]
    exact le_supp ((V6 v).finite_toSet.isCompact_convexHull ℝ) hy _
  · rw [dotL_apply, dotL_apply, dotProduct_comm, dotProduct_comm (-φ)] at hle
    refine u.2.2 y hy (le_antisymm ?_ ?_)
    · exact le_supp ((V6 v).finite_toSet.isCompact_convexHull ℝ) hy _
    · rw [← u.2.1]; exact hle

/-! ### the Choquet integral -/

/-- the revealed set of `CEU_v` is the core -/
theorem Cset_choquet_core : Cset (choquet v) = core v := by
  rw [Cset_choquet (Equiv.refl (Fin 3) : Fin (2+1) ≃ Fin 3) hv, Marg_eq_V6 hv, core_eq hv hs]

/-- `CEU_v = min_core` -/
theorem choquet_min (φ : Fin 3 → ℝ) : choquet v φ = -supp (core v) (-φ) := by
  rw [← Cset_choquet_core hv hs]
  exact convex_min (Equiv.refl (Fin 3) : Fin (2+1) ≃ Fin 3) hv (supmod_of_strict hv hs) φ

omit hs in
/-- the layer formula of the document for every ordering `φ_i ≥ φ_j ≥ φ_k` -/
theorem choquet_layer {i j k : Fin 3} (h : D3 i j k) {φ : Fin 3 → ℝ} (h1 : φ j ≤ φ i)
    (h2 : φ k ≤ φ j) :
    choquet v φ = yv v φ (i, j, k) ∧ yv v φ (i, j, k) = φ k + (φ j - φ k) * v {i, j} + (φ i - φ j) * v {i} := by
  refine ⟨?_, yv_layer h φ⟩
  obtain ⟨σ, h0, e1, e2⟩ := perm3 (mem_T3'.2 h)
  have hr : φ ∈ rk σ := by
    intro a b hab
    simp only at h0 e1 e2
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> simp only [h0, e1, e2] <;> linarith
  rw [choquet_rk_dot v hv.empty σ hr, marg_eq hv, h0, e1, e2]; rfl

end AmbThreeG
