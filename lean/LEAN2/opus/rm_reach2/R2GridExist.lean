/-
# rm:prud:reach, first sentence: existence of the grid

For a finite set `P ⊆ [lo, hi]` containing `lo < hi` and any `hh > 0` there is a strictly
increasing `g : ℕ → ℝ` with `g 0 = lo`, `g K = hi`, every point of `P` among `g 0..g K`, and
all spacings `g (j+1) - g j ≤ hh` for `j < K` (the grid `𝒢` of the proof text): the sorted
union of `P` with a uniform grid of mesh `≤ hh`.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

namespace RMReach2

open Finset

noncomputable section

theorem grid_exists (P : Finset ℝ) {lo hi hh : ℝ} (hlo : lo ∈ P) (hhi : hi ∈ P)
    (hP : ∀ p ∈ P, lo ≤ p ∧ p ≤ hi) (hlohi : lo < hi) (hh0 : 0 < hh) :
    ∃ (K : ℕ) (g : ℕ → ℝ), 0 < K ∧ (∀ j, g j < g (j + 1)) ∧ g 0 = lo ∧ g K = hi ∧
      (∀ j < K, g (j + 1) - g j ≤ hh) ∧ (∀ p ∈ P, ∃ j ≤ K, g j = p) := by
  -- the uniform grid
  set N : ℕ := ⌈(hi - lo) / hh⌉₊ + 1
  have hN : (0 : ℝ) < N := by positivity
  set δ := (hi - lo) / N
  have hδ : 0 < δ := div_pos (by linarith) hN
  have hδh : δ ≤ hh := by
    rw [div_le_iff₀ hN]
    have h1 : (hi - lo) / hh ≤ (⌈(hi - lo) / hh⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(hi - lo) / hh⌉₊ : ℝ) ≤ N := by simp [N]
    rw [div_le_iff₀ hh0] at h1
    nlinarith
  have hNδ : (N : ℝ) * δ = hi - lo := by simp only [δ]; field_simp
  set W := (range (N + 1)).image (fun k : ℕ => lo + k * δ)
  set U := P ∪ W
  have hU : ∀ u ∈ U, lo ≤ u ∧ u ≤ hi := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · exact hP u h
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
      constructor
      · have : 0 ≤ (k : ℝ) * δ := by positivity
        linarith
      · have : (k : ℝ) * δ ≤ N * δ := mul_le_mul_of_nonneg_right hk' hδ.le
        linarith
  have loU : lo ∈ U := mem_union_left _ hlo
  have hiU : hi ∈ U := mem_union_left _ hhi
  set n := U.card
  have hn2 : 2 ≤ n := by
    have : ({lo, hi} : Finset ℝ) ⊆ U := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have := card_le_card this
    rw [card_pair hlohi.ne] at this
    exact this
  set emb := U.orderEmbOfFin (rfl : U.card = n)
  set K := n - 1
  have hKn : K < n := by omega
  have hUne : U.Nonempty := ⟨lo, loU⟩
  have e0 : emb ⟨0, by omega⟩ = lo := by
    rw [orderEmbOfFin_zero rfl (by omega)]
    exact le_antisymm (U.min'_le lo loU) ((hU _ (U.min'_mem _)).1)
  have eK : emb ⟨K, hKn⟩ = hi := by
    rw [orderEmbOfFin_last rfl (by omega)]
    exact le_antisymm (hU _ (U.max'_mem _)).2 (U.le_max' hi hiU)
  set g : ℕ → ℝ := fun j => if h : j < n then emb ⟨j, h⟩ else hi + ((j : ℝ) - K)
  have gK : g K = hi := by simp only [g, dif_pos hKn]; exact eK
  have glt : ∀ j (h : j < n), g j = emb ⟨j, h⟩ := fun j h => by simp only [g, dif_pos h]
  refine ⟨K, g, by omega, fun j => ?_, by rw [glt 0 (by omega)]; exact e0, gK, ?_, ?_⟩
  · -- strict monotonicity
    rcases lt_or_ge (j + 1) n with h | h
    · rw [glt j (by omega), glt (j + 1) h]
      exact emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    · have hj1 : ¬ (j + 1 < n) := by omega
      simp only [g, dif_neg hj1]
      rcases lt_or_ge j n with h' | h'
      · have hjK : j = K := by omega
        rw [dif_pos h']
        have : emb ⟨j, h'⟩ = hi := by
          have : (⟨j, h'⟩ : Fin n) = ⟨K, hKn⟩ := Fin.ext hjK
          rw [this, eK]
        rw [this, hjK]; push_cast; linarith
      · rw [dif_neg (by omega)]; push_cast; linarith
  · -- spacings
    intro j hj
    have hj1 : j + 1 < n := by omega
    rw [glt j (by omega), glt (j + 1) hj1]
    set y := emb ⟨j, by omega⟩
    have hy : y < hi := by
      rw [← eK]; exact emb.strictMono (Fin.mk_lt_mk.mpr hj)
    have hy0 : lo ≤ y := (hU y (U.orderEmbOfFin_mem rfl _)).1
    set r := (y - lo) / δ
    have hr0 : 0 ≤ r := div_nonneg (by linarith) hδ.le
    have hrN : r < N := by
      rw [div_lt_iff₀ hδ]; linarith
    set k := ⌊r⌋₊ + 1
    have hkN : k ≤ N := by
      have := (Nat.floor_lt hr0).mpr hrN
      omega
    set u := lo + (k : ℝ) * δ
    have hu : u ∈ U := mem_union_right _ (mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩)
    have hyu : y < u := by
      have h1 : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
      have h2 : y - lo = r * δ := by simp only [r]; field_simp
      have : (k : ℝ) = ⌊r⌋₊ + 1 := by simp [k]
      simp only [u]; rw [this]; nlinarith
    have huy : u ≤ y + δ := by
      have h1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0
      have h2 : y - lo = r * δ := by simp only [r]; field_simp
      have : (k : ℝ) = ⌊r⌋₊ + 1 := by simp [k]
      simp only [u]; rw [this]; nlinarith
    -- `u` is a grid point above `y`, so the next grid point is at most `u`
    have : u ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hu
    obtain ⟨m, hm⟩ := this
    have hjm : (⟨j, by omega⟩ : Fin n) < m := by
      rw [← emb.lt_iff_lt, hm]; exact hyu
    have hle : emb ⟨j + 1, hj1⟩ ≤ emb m :=
      emb.monotone (Fin.mk_le_of_le_val (by simpa [Fin.lt_def] using hjm))
    rw [hm] at hle
    linarith
  · -- every point of `P` is a grid point
    intro p hp
    have : p ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact mem_union_left _ hp
    obtain ⟨m, hm⟩ := this
    exact ⟨m.val, by omega, by rw [glt m.val m.isLt]; exact hm⟩

end

end RMReach2
