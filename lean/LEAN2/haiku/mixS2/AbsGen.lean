import Mathlib

set_option maxHeartbeats 1000000

open Finset

namespace MixS


/-- rounding: an integer vector with the right sum, each coordinate within distance < 1 -/
theorem round_int {J : ℕ} (x : Fin J → ℝ) (m : ℕ) (hx : ∑ j, x j = (m : ℝ)) :
    ∃ k : Fin J → ℤ, ∑ j, k j = (m : ℤ) ∧ ∀ j, |(k j : ℝ) - x j| < 1 := by
  set f : Fin J → ℤ := fun j => ⌊x j⌋ with hf
  set fr : Fin J → ℝ := fun j => x j - (f j : ℝ) with hfr
  have hfr0 : ∀ j, 0 ≤ fr j := fun j => by
    simp only [hfr, hf]; linarith [Int.floor_le (x j)]
  have hfr1 : ∀ j, fr j < 1 := fun j => by
    simp only [hfr, hf]; linarith [Int.lt_floor_add_one (x j)]
  have hsumfr : ∑ j, fr j = (m : ℝ) - ∑ j, ((f j : ℤ) : ℝ) := by
    simp only [hfr, Finset.sum_sub_distrib]; rw [hx]
  set r : ℤ := (m : ℤ) - ∑ j, f j with hr
  have hrR : (r : ℝ) = ∑ j, fr j := by
    rw [hsumfr, hr]; push_cast; ring
  have hr0 : 0 ≤ r := by
    have : (0 : ℝ) ≤ (r : ℝ) := by
      rw [hrR]; exact Finset.sum_nonneg (fun j _ => hfr0 j)
    exact_mod_cast this
  set T : Finset (Fin J) := univ.filter (fun j => 0 < fr j) with hT
  have hrT : r.toNat ≤ T.card := by
    have h1 : (r : ℝ) ≤ (T.card : ℝ) := by
      rw [hrR]
      have e1 : ∑ j, fr j = ∑ j ∈ T, fr j := by
        rw [hT, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : 0 < fr j
        · simp [h]
        · have : fr j = 0 := le_antisymm (not_lt.mp h) (hfr0 j)
          simp [this]
      rw [e1]
      calc ∑ j ∈ T, fr j ≤ ∑ j ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun j _ => (hfr1 j).le)
        _ = (T.card : ℝ) := by simp
    have h2 : r ≤ (T.card : ℤ) := by exact_mod_cast h1
    omega
  obtain ⟨U, hUT, hUc⟩ := Finset.exists_subset_card_eq hrT
  refine ⟨fun j => f j + (if j ∈ U then 1 else 0), ?_, ?_⟩
  · have hU1 : ∑ j ∈ U, (1 : ℤ) = ((U.card : ℕ) : ℤ) := by simp
    have hrc : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hU1, hUc, hrc, hr]; ring
  · intro j
    by_cases hj : j ∈ U
    · have hjT : j ∈ T := hUT hj
      have hpos : 0 < fr j := by
        simpa [hT] using hjT
      simp only [hj, if_true]
      have : ((f j + 1 : ℤ) : ℝ) - x j = 1 - fr j := by
        simp only [hfr]; push_cast; ring
      rw [this, abs_lt]
      constructor <;> linarith [hfr1 j]
    · simp only [hj, if_false, add_zero]
      have : ((f j : ℤ) : ℝ) - x j = - fr j := by
        simp only [hfr]; ring
      rw [this, abs_lt]
      constructor <;> linarith [hfr0 j, hfr1 j]


/-- the admissible count vectors S_eps(y): nonnegative integer vectors with sum m and
phi(x) >= phi(y) - eps, where phi(x) = sum alpha_j x_j -/
def absS {J : ℕ} (α : Fin J → ℝ) (ε : ℝ) (m : ℕ) (y : Fin J → ℝ) : Set (Fin J → ℝ) :=
  {x | (∃ n : Fin J → ℕ, ∀ j, x j = (n j : ℝ)) ∧ ∑ j, x j = (m : ℝ) ∧
      ∑ j, α j * y j - ε ≤ ∑ j, α j * x j}

theorem absS_finite {J : ℕ} (α : Fin J → ℝ) (ε : ℝ) (m : ℕ) (y : Fin J → ℝ) :
    (absS α ε m y).Finite := by
  apply Set.Finite.subset
    (Set.finite_range (fun κ : Fin J → Fin (m + 1) => fun j => ((κ j : ℕ) : ℝ)))
  rintro x ⟨⟨n, hn⟩, hsum, -⟩
  have hle : ∀ j, n j ≤ m := by
    intro j
    have h1 : (n j : ℝ) ≤ ∑ i, (n i : ℝ) :=
      Finset.single_le_sum (f := fun i => (n i : ℝ)) (fun i _ => Nat.cast_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ i, (n i : ℝ) = (m : ℝ) := by
      rw [← hsum]; exact Finset.sum_congr rfl (fun i _ => (hn i).symm)
    have : (n j : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨fun j => ⟨n j, Nat.lt_succ_of_le (hle j)⟩, ?_⟩
  funext j
  simp [hn j]

/-- absorber step: with the constant R (depending only on alpha, e, eps, gamma), every
direction w with sum 0 has an admissible count vector k with w.(k - y) >= 0 -/
theorem absorber_step {J : ℕ} (α : Fin J → ℝ) (hα : ∃ i j, α i ≠ α j)
    (e : Fin J → ℤ) (he : ∑ j, e j = 0) (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (hγε : γ ≤ ε) (hγdef : ∑ j, α j * (e j : ℝ) = γ) :
    ∃ R : ℝ, ∀ (m : ℕ) (y : Fin J → ℝ), ∑ j, y j = (m : ℝ) → (∀ j, R ≤ y j) →
      ∀ w : Fin J → ℝ, ∑ j, w j = 0 → ∃ x ∈ absS α ε m y, 0 ≤ ∑ j, w j * (x j - y j) := by
  classical
  obtain ⟨i0, j0, hij⟩ := hα
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast i0.pos
  set ab : ℝ := (∑ i, α i) / (J : ℝ) with hab
  set g : Fin J → ℝ := fun j => α j - ab with hg
  set B : ℝ := ∑ j, |g j| with hB
  set Ehat : ℝ := ∑ j, |(e j : ℝ)| with hEhat
  set Q : ℝ := (B + ε) / γ + 1 with hQ
  set M : ℝ := 1 + Q * Ehat with hM
  set rho : ℝ := (J : ℝ) * M with hrho
  set R : ℝ := rho + M with hR
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hE0 : 0 ≤ Ehat := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hQpos : 0 < Q := by
    have : 0 ≤ (B + ε) / γ := div_nonneg (by linarith) hγ.le
    linarith
  have hMpos : 0 < M := by
    have : 0 ≤ Q * Ehat := mul_nonneg hQpos.le hE0
    linarith
  have hrho0 : 0 ≤ rho := mul_nonneg hJpos.le hMpos.le
  have hEe : ∀ j, |(e j : ℝ)| ≤ Ehat := fun j =>
    Finset.single_le_sum (f := fun j => |(e j : ℝ)|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ j)
  have hgsum : ∑ j, g j = 0 := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hab]; field_simp; ring
  -- alpha . d = g . d for d with zero sum
  have hdiff : ∀ d : Fin J → ℝ, ∑ j, d j = 0 → ∑ j, α j * d j = ∑ j, g j * d j := by
    intro d hd
    have : ∑ j, α j * d j = ∑ j, g j * d j + ab * ∑ j, d j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hg]; ring
    rw [this, hd]; ring
  have hG2 : 0 < ∑ j, g j ^ 2 := by
    rcases (Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (g j))).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g j))).mp h.symm
      have gi : g i0 = 0 := by simpa using hz i0 (Finset.mem_univ _)
      have gj : g j0 = 0 := by simpa using hz j0 (Finset.mem_univ _)
      apply hij
      simp only [hg] at gi gj
      linarith
  refine ⟨R, fun m y hy hyR w hw => ?_⟩
  -- decomposition w = c g + v with v orthogonal to g
  set c : ℝ := (∑ j, w j * g j) / (∑ j, g j ^ 2) with hcdef
  set v : Fin J → ℝ := fun j => w j - c * g j with hvdef
  have hwv : ∀ j, w j = c * g j + v j := fun j => by simp only [hvdef]; ring
  have hvsum : ∑ j, v j = 0 := by
    simp only [hvdef, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hgsum, hw]; ring
  have hcG : c * ∑ j, g j ^ 2 = ∑ j, w j * g j := by
    rw [hcdef, div_mul_cancel₀ _ hG2.ne']
  have hvg : ∑ j, v j * g j = 0 := by
    have : ∑ j, v j * g j = ∑ j, w j * g j - c * ∑ j, g j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hvdef]; ring
    rw [this, hcG, sub_self]
  set S2 : ℝ := ∑ j, v j ^ 2 with hS2
  set N : ℝ := Real.sqrt S2 with hN
  have hS2nn : 0 ≤ S2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = S2 := Real.sq_sqrt hS2nn
  have hvN : ∀ j, |v j| ≤ N := fun j => by
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  -- the moved point x = y + t v, with |t| |v| <= rho
  set t : ℝ := rho / N with htdef
  set x : Fin J → ℝ := fun j => y j + t * v j with hxdef
  have hxy : ∀ j, x j - y j = t * v j := fun j => by simp only [hxdef]; ring
  have hxsum : ∑ j, x j = (m : ℝ) := by
    simp only [hxdef, Finset.sum_add_distrib, ← Finset.mul_sum, hvsum, mul_zero, add_zero, hy]
  have htS : t * S2 = rho * N := by
    by_cases h0 : N = 0
    · have hS : S2 = 0 := by rw [← hN2, h0]; ring
      rw [hS, h0]; simp
    · rw [htdef, ← hN2, div_mul_eq_mul_div, div_eq_iff h0]; ring
  have hvxy : ∑ j, v j * (x j - y j) = t * S2 := by
    rw [hS2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hxy j]; ring
  have hgxy : ∑ j, g j * (x j - y j) = 0 := by
    have : ∑ j, g j * (x j - y j) = t * ∑ j, v j * g j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hxy j]; ring
    rw [this, hvg, mul_zero]
  have hxysum : ∑ j, (x j - y j) = 0 := by
    rw [Finset.sum_sub_distrib, hxsum, hy, sub_self]
  -- rounding of x to an integer vector k
  obtain ⟨k, hksum, hkd⟩ := round_int x m hxsum
  have hksumR : ∑ j, (k j : ℝ) = (m : ℝ) := by exact_mod_cast hksum
  set δ0 : ℝ := ∑ j, α j * (k j : ℝ) - ∑ j, α j * y j with hδ0
  have hδ0eq : δ0 = ∑ j, g j * ((k j : ℝ) - x j) := by
    have hk_y : ∑ j, ((k j : ℝ) - y j) = 0 := by
      rw [Finset.sum_sub_distrib, hksumR, hy, sub_self]
    have h1 : ∑ j, α j * ((k j : ℝ) - y j) = ∑ j, g j * ((k j : ℝ) - y j) :=
      hdiff (fun j => (k j : ℝ) - y j) hk_y
    have h2 : ∑ j, g j * ((k j : ℝ) - y j)
        = ∑ j, g j * ((k j : ℝ) - x j) + ∑ j, g j * (x j - y j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    have hδ : δ0 = ∑ j, α j * ((k j : ℝ) - y j) := by
      rw [hδ0]; simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hδ, h1, h2, hgxy, add_zero]
  have hδB : |δ0| ≤ B := by
    rw [hδ0eq]
    calc |∑ j, g j * ((k j : ℝ) - x j)|
        ≤ ∑ j, |g j * ((k j : ℝ) - x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |g j| := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hkd j).le)
      _ = B := rfl
  -- the integer correction q along e
  obtain ⟨q, hqQ, hqpos, hqneg⟩ : ∃ q : ℤ, |(q : ℝ)| ≤ Q ∧
      (0 ≤ c → 0 ≤ δ0 + q * γ ∧ δ0 + q * γ < γ) ∧
      (c < 0 → -ε ≤ δ0 + q * γ ∧ δ0 + q * γ < 0) := by
    rcases le_or_gt 0 c with hc | hc
    · set q : ℤ := ⌈-δ0 / γ⌉ with hqdef
      have h1 : -δ0 / γ ≤ (q : ℝ) := Int.le_ceil _
      have h2 : (q : ℝ) < -δ0 / γ + 1 := Int.ceil_lt_add_one _
      have h1' : -δ0 ≤ (q : ℝ) * γ := by rwa [div_le_iff₀ hγ] at h1
      have h2' : (q : ℝ) * γ < -δ0 + γ := by
        have h3 : (q : ℝ) - 1 < -δ0 / γ := by linarith
        rw [lt_div_iff₀ hγ] at h3
        linarith
      have hbnd : |(q : ℝ) * γ| ≤ B + ε + γ := by
        rw [abs_le]
        have hb := abs_le.mp hδB
        constructor <;> linarith [hb.1, hb.2]
      have hqQ' : |(q : ℝ)| ≤ Q := by
        have hγabs : |(q : ℝ) * γ| = |(q : ℝ)| * γ := by rw [abs_mul, abs_of_pos hγ]
        have h4 : |(q : ℝ)| ≤ (B + ε + γ) / γ := by
          rw [le_div_iff₀ hγ]; linarith
        rw [add_div, div_self hγ.ne'] at h4
        rw [hQ]; linarith
      exact ⟨q, hqQ', fun _ => ⟨by linarith, by linarith⟩, fun h => absurd h (not_lt.mpr hc)⟩
    · set q : ℤ := ⌈(-ε - δ0) / γ⌉ with hqdef
      have h1 : (-ε - δ0) / γ ≤ (q : ℝ) := Int.le_ceil _
      have h2 : (q : ℝ) < (-ε - δ0) / γ + 1 := Int.ceil_lt_add_one _
      have h1' : -ε - δ0 ≤ (q : ℝ) * γ := by rwa [div_le_iff₀ hγ] at h1
      have h2' : (q : ℝ) * γ < -ε - δ0 + γ := by
        have h3 : (q : ℝ) - 1 < (-ε - δ0) / γ := by linarith
        rw [lt_div_iff₀ hγ] at h3
        linarith
      have hbnd : |(q : ℝ) * γ| ≤ B + ε + γ := by
        rw [abs_le]
        have hb := abs_le.mp hδB
        constructor <;> linarith [hb.1, hb.2]
      have hqQ' : |(q : ℝ)| ≤ Q := by
        have hγabs : |(q : ℝ) * γ| = |(q : ℝ)| * γ := by rw [abs_mul, abs_of_pos hγ]
        have h4 : |(q : ℝ)| ≤ (B + ε + γ) / γ := by
          rw [le_div_iff₀ hγ]; linarith
        rw [add_div, div_self hγ.ne'] at h4
        rw [hQ]; linarith
      exact ⟨q, hqQ', fun h => absurd h (not_le.mpr hc),
        fun _ => ⟨by linarith, by linarith⟩⟩
  -- the corrected integer vector k' = k + q e
  set k' : Fin J → ℤ := fun j => k j + q * e j with hk'
  have hk'R : ∀ j, (k' j : ℝ) = (k j : ℝ) + (q : ℝ) * (e j : ℝ) := fun j => by
    simp [hk']
  have hk'sum : ∑ j, k' j = (m : ℤ) := by
    simp only [hk', Finset.sum_add_distrib, ← Finset.mul_sum, he, hksum, mul_zero, add_zero]
  have hk'sumR : ∑ j, (k' j : ℝ) = (m : ℝ) := by exact_mod_cast hk'sum
  have hD0 : ∑ j, α j * (k' j : ℝ) = ∑ j, α j * (k j : ℝ) + (q : ℝ) * γ := by
    have : ∑ j, α j * (k' j : ℝ) = ∑ j, α j * (k j : ℝ) + (q : ℝ) * ∑ j, α j * (e j : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hk'R j]; ring
    rw [this, hγdef]
  have hD : ∑ j, α j * (k' j : ℝ) - ∑ j, α j * y j = δ0 + (q : ℝ) * γ := by
    rw [hD0, hδ0]; ring
  set D : ℝ := δ0 + (q : ℝ) * γ with hDdef
  have hdM : ∀ j, |(k' j : ℝ) - x j| < M := by
    intro j
    have h0 : (k' j : ℝ) - x j = ((k j : ℝ) - x j) + (q : ℝ) * (e j : ℝ) := by
      rw [hk'R j]; ring
    rw [h0]
    calc |((k j : ℝ) - x j) + (q : ℝ) * (e j : ℝ)|
        ≤ |(k j : ℝ) - x j| + |(q : ℝ) * (e j : ℝ)| := abs_add_le _ _
      _ < 1 + Q * Ehat := by
          rw [abs_mul]
          have h1 : |(q : ℝ)| * |(e j : ℝ)| ≤ Q * Ehat :=
            mul_le_mul hqQ (hEe j) (abs_nonneg _) hQpos.le
          linarith [hkd j]
      _ = M := by rw [hM]
  have hDge : -ε ≤ D := by
    rcases le_or_gt 0 c with hc | hc
    · obtain ⟨h1, _⟩ := hqpos hc
      linarith
    · obtain ⟨h1, _⟩ := hqneg hc
      linarith
  have hcD : 0 ≤ c * D := by
    rcases le_or_gt 0 c with hc | hc
    · obtain ⟨h1, _⟩ := hqpos hc
      exact mul_nonneg hc h1
    · obtain ⟨_, h2⟩ := hqneg hc
      have hDneg : 0 ≤ -D := by linarith only [h2, hDdef]
      have hc0 : 0 ≤ -c := by linarith only [hc]
      have e1 := mul_nonneg hc0 hDneg
      have e2 : (-c) * (-D) = c * D := by ring
      linarith only [e1, e2]
  -- the sum over the coordinates
  have hk'y0 : ∑ j, ((k' j : ℝ) - y j) = 0 := by
    rw [Finset.sum_sub_distrib, hk'sumR, hy, sub_self]
  have hgk' : ∑ j, g j * ((k' j : ℝ) - y j) = D := by
    have h : ∑ j, α j * ((k' j : ℝ) - y j) = ∑ j, g j * ((k' j : ℝ) - y j) :=
      hdiff (fun j => (k' j : ℝ) - y j) hk'y0
    have h' : ∑ j, α j * ((k' j : ℝ) - y j) = D := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith [hD, hDdef]
    rw [← h, h']
  have hsplit : ∑ j, w j * ((k' j : ℝ) - y j)
      = c * D + (∑ j, v j * ((k' j : ℝ) - x j) + rho * N) := by
    have e1 : ∑ j, w j * ((k' j : ℝ) - y j)
        = c * ∑ j, g j * ((k' j : ℝ) - y j) + ∑ j, v j * ((k' j : ℝ) - y j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hwv j]; ring
    have e2 : ∑ j, v j * ((k' j : ℝ) - y j) = ∑ j, v j * ((k' j : ℝ) - x j) + rho * N := by
      have : ∑ j, v j * ((k' j : ℝ) - y j)
          = ∑ j, v j * ((k' j : ℝ) - x j) + ∑ j, v j * (x j - y j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [this, hvxy, htS]
    rw [e1, e2, hgk']
  have hvd : -(rho * N) ≤ ∑ j, v j * ((k' j : ℝ) - x j) := by
    have hterm : ∀ j, -(N * M) ≤ v j * ((k' j : ℝ) - x j) := by
      intro j
      have h2 : |v j * ((k' j : ℝ) - x j)| ≤ N * M := by
        rw [abs_mul]
        exact mul_le_mul (hvN j) (hdM j).le (abs_nonneg _) hN0
      exact (abs_le.mp h2).1
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin J))) => hterm j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [hrho]
    linarith
  -- bound on the moved point
  have hxy_bd : ∀ j, |x j - y j| ≤ rho := by
    intro j
    rw [hxy j, abs_mul]
    by_cases hN00 : N = 0
    · simp [htdef, hN00, hrho0]
    · have hNp : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hN00)
      have htabs : |t| = rho / N := by
        rw [htdef, abs_div, abs_of_nonneg hrho0, abs_of_pos hNp]
      rw [htabs, div_mul_eq_mul_div, div_le_iff₀ hNp]
      exact mul_le_mul_of_nonneg_left (hvN j) hrho0
  -- the membership of k' in the admissible set
  have hk'nn : ∀ j, (0 : ℤ) ≤ k' j := by
    intro j
    have h1 : (0 : ℝ) < (k' j : ℝ) := by
      have h := (abs_lt.mp (hdM j)).1
      have h2 := (abs_le.mp (hxy_bd j)).1
      have h3 := hyR j
      linarith [hR]
    have h4 : (0 : ℤ) < k' j := by exact_mod_cast h1
    exact le_of_lt h4
  have hmem : (fun j => (k' j : ℝ)) ∈ absS α ε m y := by
    unfold absS
    rw [Set.mem_setOf_eq]
    refine ⟨⟨fun j => (k' j).toNat, fun j => ?_⟩, ?_, ?_⟩
    · show (k' j : ℝ) = (((k' j).toNat : ℕ) : ℝ)
      have h := Int.toNat_of_nonneg (hk'nn j)
      exact_mod_cast h.symm
    · show ∑ j, (k' j : ℝ) = (m : ℝ)
      exact hk'sumR
    · show ∑ j, α j * y j - ε ≤ ∑ j, α j * (k' j : ℝ)
      linarith [hD, hDge]
  refine ⟨fun j => (k' j : ℝ), hmem, ?_⟩
  show 0 ≤ ∑ j, w j * ((k' j : ℝ) - y j)
  rw [hsplit]
  linarith [hcD, hvd]

/-- **absorber lemma (general J, case N1 input).** Given e in the integer lattice with
sum 0 and 0 < alpha.e = gamma <= eps, there is R such that every y with sum m and
min y >= R lies in the convex hull of its admissible count vectors. -/
theorem absorber_general {J : ℕ} (α : Fin J → ℝ) (hα : ∃ i j, α i ≠ α j)
    (e : Fin J → ℤ) (he : ∑ j, e j = 0) (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ)
    (hγε : γ ≤ ε) (hγdef : ∑ j, α j * (e j : ℝ) = γ) :
    ∃ R : ℝ, ∀ (m : ℕ) (y : Fin J → ℝ), ∑ j, y j = (m : ℝ) → (∀ j, R ≤ y j) →
      y ∈ convexHull ℝ (absS α ε m y) := by
  obtain ⟨R, hR⟩ := absorber_step α hα e he ε γ hε hγ hγε hγdef
  refine ⟨R, fun m y hy hyR => ?_⟩
  by_contra hnot
  have hcl : IsClosed (convexHull ℝ (absS α ε m y)) :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (absS_finite α ε m y)).isClosed
  have hconv : Convex ℝ (convexHull ℝ (absS α ε m y)) := convex_convexHull ℝ _
  obtain ⟨f, u, hfy, hfS⟩ := _root_.geometric_hahn_banach_point_closed (E := Fin J → ℝ) hconv hcl hnot
  have hf : ∀ z : Fin J → ℝ, f z = ∑ j, z j * f (Pi.single j 1) := by
    intro z
    have hz : z = ∑ j, z j • (Pi.single j (1 : ℝ) : Fin J → ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    simp [map_smul, smul_eq_mul]
  have hJpos : (0 : ℝ) < (J : ℝ) := by
    obtain ⟨i0, _, _⟩ := hα
    exact_mod_cast i0.pos
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * (J : ℝ) = ∑ j, f (Pi.single j 1) :=
    ⟨(∑ j, f (Pi.single j 1)) / (J : ℝ), div_mul_cancel₀ _ hJpos.ne'⟩
  have hwsum : ∑ j, (-(f (Pi.single j 1) - τ)) = 0 := by
    simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination hτ
  obtain ⟨x, hxS, hx⟩ := hR m y hy hyR (fun j => -(f (Pi.single j 1) - τ)) hwsum
  simp only [absS, Set.mem_setOf_eq] at hxS
  have hxS0 := hxS
  obtain ⟨_, hxsum, _⟩ := hxS
  have hxy0 : ∑ j, (x j - y j) = 0 := by
    rw [Finset.sum_sub_distrib, hxsum, hy, sub_self]
  have hfdiff : f x - f y = ∑ j, (f (Pi.single j 1) - τ) * (x j - y j) := by
    have : ∑ j, (f (Pi.single j 1) - τ) * (x j - y j)
        = ∑ j, f (Pi.single j 1) * (x j - y j) - τ * ∑ j, (x j - y j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [this, hxy0, mul_zero, sub_zero, hf x, hf y, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _; ring
  have h1 := hfS x (subset_convexHull ℝ _ hxS0)
  have h3 : 0 < ∑ j, (f (Pi.single j 1) - τ) * (x j - y j) := by linarith
  simp only [neg_mul, Finset.sum_neg_distrib] at hx
  linarith

end MixS
