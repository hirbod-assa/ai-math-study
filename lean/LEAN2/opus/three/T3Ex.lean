import T3Main

/-!
Claim `amb:thm:three`: the document's example re-derived as a corollary of the general theorem
`three_general`.  `v0(i) = 1/6`, `v0(ij) = 1/2` (with `v0 ∅ = 0`, `v0 S = 1`) is a strictly convex
capacity (`v0_cap`, `v0_sc`); for `φ = (1,-1,0)`: `CEU = -1/3`, `U = -1/6`, `max_C φ = 1/3`.
-/
set_option linter.all false
open Finset Matrix
namespace AmbThreeG
open Amb AmbCEU AmbCones

/-- the document's example capacity: `v(i) = 1/6`, `v(ij) = 1/2` -/
noncomputable def v0 (A : Finset (Fin 3)) : ℝ :=
  if A.card = 0 then 0 else if A.card = 1 then 1/6 else if A.card = 2 then 1/2 else 1

lemma v0_single (i : Fin 3) : v0 {i} = 1/6 := by simp [v0]
lemma v0_pair {i j : Fin 3} (h : i ≠ j) : v0 {i, j} = 1/2 := by simp [v0, card_pair h]

lemma v0_cap : Capacity v0 := by
  refine ⟨by simp [v0], by simp [v0], fun A B hAB => ?_⟩
  have h1 := card_le_card hAB
  have h2 : B.card ≤ 3 := by simpa using card_le_univ B
  unfold v0
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma v0_sc : StrictConvex3 v0 := by
  intro i j k hij hjk hik
  simp only [v0_single, v0_pair hij, v0_pair hik, v0_pair hjk]
  norm_num

lemma yv0 {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    yv v0 φ (i, j, k) = φ i / 6 + φ j / 3 + φ k / 2 := by
  rw [yv_eq h, v0_single, v0_pair h.1]; ring

/-- the example of the document, obtained from the general theorem -/
theorem example_general :
    choquet v0 ![1, -1, 0] = -1/3 ∧ Uf (core v0) v0 ![1, -1, 0] = -1/6 ∧
      supp (core v0) ![1, -1, 0] = 1/3 := by
  have T := three_general v0 v0_cap v0_sc
  refine ⟨?_, ?_, ?_⟩
  · rw [(choquet_layer v0_cap (by decide : D3 0 2 1) (by norm_num) (by norm_num)).1]
    simp (disch := decide) only [yv0]; norm_num
  · rw [T.2.2.2.1, s2_local (t0 := (0, 2, 1)) (r := (0, 1, 2)) (by decide) (by decide) (by decide)
      ?_ ?_]
    · simp (disch := decide) only [yv0]; norm_num
    · simp (disch := decide) only [yv0]; norm_num
    · intro u hu hne
      rcases six (by decide : D3 0 1 2) hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (simp (disch := decide) only [yv0]; norm_num)
  · rw [T.1.1]
    refine supp_hull_eq (w0 := mvec v0 (1, 2, 0)) (mem_image_of_mem _ (by decide)) ?_ ?_
    · show yv v0 _ (1, 2, 0) = _
      simp (disch := decide) only [yv0]; norm_num
    · intro w hw
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      show yv v0 _ t ≤ _
      rcases six (by decide : D3 0 1 2) ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp (disch := decide) only [yv0]; norm_num)

end AmbThreeG

#print axioms AmbThreeG.example_general
