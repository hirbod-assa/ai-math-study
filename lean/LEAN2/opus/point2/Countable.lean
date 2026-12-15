/-
dep:point:thm (opus/point2), module 6: more operations on solutions.

* `sol_of_null`: a null piece carries the trivial solution;
* `Sol.shift`: adding a constant to `G`;
* `Sol.smul`: scaling the measure;
* `pw`, `Sol.glue_iUnion`: gluing countably many solutions on pairwise disjoint pieces
  ("countable disjoint unions of Borel sets of full measure give an invertible
  measure-preserving map", used in the proofs of Lemmas depP:point:thmA and depP:point:thmB).
-/
import PointSol

open MeasureTheory Set Filter Function

namespace DepPoint

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {l u : ℝ}

theorem sol_of_null {A : Set X} (hA : μ A = 0) (hl : l ≤ 0) (hu : 0 ≤ u) :
    Sol (μ.restrict A) f l u := by
  apply sol_zero _ hl hu
  rw [Measure.restrict_eq_zero.2 hA]
  simp

theorem Sol.shift (h : Sol μ f l u) (c : ℝ) : Sol μ f (l + c) (u + c) := by
  obtain ⟨S, T, G, hS, hT, hG, hSP, hTS, hST, hGb, hEq⟩ := h
  refine ⟨S, T, fun x => G x + c, hS, hT, hG.add_const c, hSP, hTS, hST,
    fun x => ⟨by show l + c ≤ G x + c; linarith [(hGb x).1],
      by show G x + c ≤ u + c; linarith [(hGb x).2]⟩, ?_⟩
  filter_upwards [hEq] with x hx
  show f x = G x + c - (G (S x) + c)
  rw [hx]; ring

theorem Sol.smul (h : Sol μ f l u) (c : ENNReal) : Sol (c • μ) f l u := by
  obtain ⟨S, T, G, hS, hT, hG, hSP, hTS, hST, hGb, hEq⟩ := h
  refine ⟨S, T, G, hS, hT, hG, ⟨hS, ?_⟩, Measure.ae_smul_measure hTS c,
    Measure.ae_smul_measure hST c, hGb, Measure.ae_smul_measure hEq c⟩
  rw [Measure.map_smul, hSP.map_eq]
  exact hS.aemeasurable

/-- Piecewise function over a sequence of sets (using the first index whose set contains the
point; the default `d` outside all sets). -/
noncomputable def pw {Y : Type*} (A : ℕ → Set X) (F : ℕ → X → Y) (d : X → Y) (x : X) : Y :=
  open Classical in if h : ∃ j, x ∈ A j then F (Nat.find h) x else d x

theorem pw_of_mem {Y : Type*} {A : ℕ → Set X} (hd : Pairwise (Disjoint on A))
    (F : ℕ → X → Y) (d : X → Y) {j : ℕ} {x : X} (hx : x ∈ A j) : pw A F d x = F j x := by
  classical
  have h : ∃ j, x ∈ A j := ⟨j, hx⟩
  have key : ∀ k, k = j → F k x = F j x := fun k hk => by rw [hk]
  unfold pw
  rw [dif_pos h]
  apply key
  by_contra hne
  have hdj : Disjoint (A (Nat.find h)) (A j) := hd hne
  exact Set.disjoint_left.1 hdj (Nat.find_spec h) hx

theorem pw_of_not {Y : Type*} {A : ℕ → Set X} (F : ℕ → X → Y) (d : X → Y) {x : X}
    (hx : ∀ j, x ∉ A j) : pw A F d x = d x := by
  classical
  unfold pw
  rw [dif_neg (fun ⟨j, hj⟩ => hx j hj)]

theorem pw_measurable {Y : Type*} [MeasurableSpace Y] {A : ℕ → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (hd : Pairwise (Disjoint on A)) {F : ℕ → X → Y}
    (hF : ∀ j, Measurable (F j)) {d : X → Y} (hdm : Measurable d) : Measurable (pw A F d) := by
  intro E hE
  have hset : pw A F d ⁻¹' E = (⋃ j, A j ∩ F j ⁻¹' E) ∪ ((⋃ j, A j)ᶜ ∩ d ⁻¹' E) := by
    ext x
    by_cases hx : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := hx
      constructor
      · intro h
        have h' : pw A F d x ∈ E := h
        rw [pw_of_mem hd F d hj] at h'
        exact Or.inl (mem_iUnion.2 ⟨j, hj, h'⟩)
      · rintro (h | h)
        · obtain ⟨k, hk, hkE⟩ := mem_iUnion.1 h
          have hkj : k = j := by
            by_contra hne
            have hdj : Disjoint (A k) (A j) := hd hne
            exact Set.disjoint_left.1 hdj hk hj
          show pw A F d x ∈ E
          rw [pw_of_mem hd F d hj, ← hkj]
          exact hkE
        · exact absurd (mem_iUnion.2 ⟨j, hj⟩) h.1
    · have hx' : ∀ j, x ∉ A j := not_exists.1 hx
      constructor
      · intro h
        have h' : pw A F d x ∈ E := h
        rw [pw_of_not F d hx'] at h'
        exact Or.inr ⟨fun hmem => hx (mem_iUnion.1 hmem), h'⟩
      · rintro (h | h)
        · obtain ⟨k, hk, _⟩ := mem_iUnion.1 h
          exact absurd hk (hx' k)
        · show pw A F d x ∈ E
          rw [pw_of_not F d hx']
          exact h.2
  rw [hset]
  exact (MeasurableSet.iUnion fun j => (hA j).inter (hF j hE)).union
    ((MeasurableSet.iUnion hA).compl.inter (hdm hE))

/-- Gluing countably many solutions on pairwise disjoint measurable pieces. -/
theorem Sol.glue_iUnion {A : ℕ → Set X} (hA : ∀ j, MeasurableSet (A j))
    (hd : Pairwise (Disjoint on A)) (hl : l ≤ 0) (hu : 0 ≤ u)
    (h : ∀ j, Sol (μ.restrict (A j)) f l u) : Sol (μ.restrict (⋃ j, A j)) f l u := by
  unfold Sol at h
  choose S T G hS hT hG hSP hTS hST hGb hEq using h
  have hmem : ∀ j, ∀ᵐ x ∂μ.restrict (A j), x ∈ A j := fun j => ae_restrict_mem (hA j)
  have hSA : ∀ j, ∀ᵐ x ∂μ.restrict (A j), S j x ∈ A j := fun j =>
    (hSP j).quasiMeasurePreserving.ae (hmem j)
  have hTA : ∀ j, ∀ᵐ x ∂μ.restrict (A j), T j x ∈ A j := fun j =>
    (measurePreserving_inverse (hSP j) (hT j) (hTS j)).quasiMeasurePreserving.ae (hmem j)
  have hSm : Measurable (pw A S id) := pw_measurable hA hd hS measurable_id
  have hTm : Measurable (pw A T id) := pw_measurable hA hd hT measurable_id
  have hGm : Measurable (pw A G (fun _ => (0:ℝ))) := pw_measurable hA hd hG measurable_const
  refine ⟨pw A S id, pw A T id, pw A G (fun _ => 0), hSm, hTm, hGm, ⟨hSm, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext E hE
    rw [Measure.map_apply hSm hE, Measure.restrict_iUnion hd hA,
      Measure.sum_apply _ (hSm hE), Measure.sum_apply _ hE]
    refine tsum_congr fun j => ?_
    have h1 : μ.restrict (A j) (pw A S id ⁻¹' E) = μ.restrict (A j) (S j ⁻¹' E) := by
      apply measure_congr
      filter_upwards [hmem j] with x hx
      show (pw A S id x ∈ E) = (S j x ∈ E)
      rw [pw_of_mem hd S id hx]
    rw [h1, (hSP j).measure_preimage hE.nullMeasurableSet]
  · rw [ae_restrict_iUnion_iff]
    intro j
    filter_upwards [hmem j, hSA j, hTS j] with x hx hx' hx''
    rw [pw_of_mem hd S id hx, pw_of_mem hd T id hx', hx'']
  · rw [ae_restrict_iUnion_iff]
    intro j
    filter_upwards [hmem j, hTA j, hST j] with x hx hx' hx''
    rw [pw_of_mem hd T id hx, pw_of_mem hd S id hx', hx'']
  · intro x
    by_cases hx : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := hx
      rw [pw_of_mem hd G _ hj]
      exact hGb j x
    · rw [pw_of_not G _ (not_exists.1 hx)]
      exact ⟨hl, hu⟩
  · rw [ae_restrict_iUnion_iff]
    intro j
    filter_upwards [hmem j, hSA j, hEq j] with x hx hx' hx''
    rw [pw_of_mem hd G _ hx, pw_of_mem hd S id hx, pw_of_mem hd G _ hx', hx'']

end DepPoint
