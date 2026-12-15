
namespace HexpCross

lemma alg (g a b s ε σ β τ A T1 T2 E1 E2 ag sg bg : ℝ) (hε : ε ≠ 0) (hσ : σ ≠ 0) (hβ : β ≠ 0)
    (hsg : sg = s * σ) (hbg : bg = b * β) :
    T1 - T2 + bg * (sg * ((g ^ 2 * a * ((A - σ⁻¹) / (-ε)) + E1)
        + (g * ag * ((τ - (β * σ)⁻¹) / (-ε)) + E2)))
      - (g ^ 2 * a * bg + g * ag * b) * (s * (1 - σ) / ε)
    = (T1 - T2 + bg * (sg * (E1 + E2))) + g ^ 2 * a * bg * σ * s * ((1 - A) / ε)
      + g * ag * b * σ * s * ((1 - τ * β) / ε) := by
  subst hsg hbg
  field_simp
  ring

/-- The explicit constant of the expansion bound, for a fixed `a ∈ (0,1)`:
`C(a) = 140 + 3 (L(2a) + L(2(1-a)))` with `L(k) = |log k| exp |log k|`. -/
noncomputable def hexpC (a : ℝ) : ℝ := 140 + 3 * (Lc (2 * a) + Lc (2 * (1 - a)))

set_option maxHeartbeats 1000000 in
theorem hexp_bound_aux (a g ε s : ℝ) (hgε : g = 1 + ε) (ha : 0 < a) (ha1 : a < 1)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    |Rfun g a s - 1 + (1 - a ^ g - (1 - a) ^ g)
      - (g ^ 2 * a * (1 - a) ^ g + g * a ^ g * (1 - a)) * (s * (1 - s ^ ε) / ε)|
      ≤ hexpC a * s := by
  have hg1 : 1 < g := by linarith
  have hg2 : g ≤ 3 / 2 := by linarith
  have hb : 0 < 1 - a := by linarith
  have hgm : -g + 1 = -ε := by rw [hgε]; ring
  obtain ⟨u0, hu0⟩ : ∃ u0 : ℝ, u0 = 1 / (2 * a) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (1 - (1 - a) * s) / a := ⟨_, rfl⟩
  have hu0pos : 0 < u0 := by rw [hu0]; positivity
  have hau : a * u0 = 1 / 2 := by rw [hu0]; field_simp
  have haU : a * U = 1 - (1 - a) * s := by rw [hU]; field_simp
  have hbs : (1 - a) * s ≤ s := mul_le_of_le_one_left hs.le (by linarith)
  have hsu : s ≤ u0 := by
    have := mul_le_of_le_one_left hu0pos.le ha1.le
    linarith
  have hu0U : u0 ≤ U := by
    rw [hU, le_div_iff₀ ha, mul_comm]; linarith
  have hUpos : 0 < U := lt_of_lt_of_le hu0pos hu0U
  -- split Ecorr
  have hsplit : Ecorr g a s
      = (∫ v in s..u0, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1))
        + (∫ v in u0..U, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1)) := by
    unfold Ecorr
    rw [← hU]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (F_intervalIntegrable g a s s u0 ha ha1 hs (by linarith) le_rfl hsu (hU ▸ hu0U))
      (F_intervalIntegrable g a s u0 U ha ha1 hs (by linarith) hsu hu0U hU.le)).symm
  have hK1 := K1_bound g a s hg1 hg2 ha ha1 hs hs2
  have hK2 := K2_bound g a s hg1 hg2 ha ha1 hs hs2
  rw [← hu0] at hK1 hK2
  rw [← hU] at hK2
  set I1 := ∫ v in s..u0, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1) with hI1def
  set I2 := ∫ v in u0..U, g * v ^ (-(g + 1)) * ((1 - a * v) ^ (-g) - 1) with hI2def
  -- the power abbreviations
  set σ := s ^ ε with hσ
  set β := (1 - a) ^ ε with hβ
  set τ := (2:ℝ) ^ ε with hτ
  set A := (2 * a) ^ ε with hA
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hs _
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hb _
  have hσ1 : σ ≤ 1 := Real.rpow_le_one hs.le (by linarith) hε.le
  have hsg : s ^ g = s * σ := by rw [hgε, Real.rpow_add hs, Real.rpow_one]
  have hbg : (1 - a) ^ g = (1 - a) * β := by rw [hgε, Real.rpow_add hb, Real.rpow_one]
  have hM1 : ((u0 ^ (-g + 1) - s ^ (-g + 1)) / (-g + 1)) = (A - σ⁻¹) / (-ε) := by
    rw [hgm, hu0, Real.rpow_neg (by positivity), Real.div_rpow zero_le_one (by positivity),
      Real.one_rpow, one_div, inv_inv, Real.rpow_neg hs.le]
  have hM2 : (((1 / 2) ^ (-g + 1) - ((1 - a) * s) ^ (-g + 1)) / (-g + 1))
      = (τ - (β * σ)⁻¹) / (-ε) := by
    rw [hgm, Real.rpow_neg (by norm_num), Real.div_rpow zero_le_one (by norm_num),
      Real.one_rpow, one_div, inv_inv, Real.rpow_neg (by positivity),
      Real.mul_rpow hb.le hs.le]
  rw [hM1] at hK1
  rw [hM2] at hK2
  obtain ⟨E1, hE1⟩ : ∃ E : ℝ, E = I1 - g ^ 2 * a * ((A - σ⁻¹) / (-ε)) := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E : ℝ, E = I2 - g * a ^ g * ((τ - (β * σ)⁻¹) / (-ε)) := ⟨_, rfl⟩
  rw [← hE1] at hK1
  rw [← hE2] at hK2
  have hI1 : I1 = g ^ 2 * a * ((A - σ⁻¹) / (-ε)) + E1 := by rw [hE1]; ring
  have hI2 : I2 = g * a ^ g * ((τ - (β * σ)⁻¹) / (-ε)) + E2 := by rw [hE2]; ring
  have hEq : Rfun g a s - 1 + (1 - a ^ g - (1 - a) ^ g)
      - (g ^ 2 * a * (1 - a) ^ g + g * a ^ g * (1 - a)) * (s * (1 - σ) / ε)
      = (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1) - (1 - a) ^ g * (s ^ g * U ^ (-g))
          + (1 - a) ^ g * (s ^ g * (E1 + E2)))
        + g ^ 2 * a * (1 - a) ^ g * σ * s * ((1 - A) / ε)
        + g * a ^ g * (1 - a) * σ * s * ((1 - τ * β) / ε) := by
    rw [Rfun_decomp g a s ha ha1 hs (by linarith), ← hU, hsplit, hI1, hI2]
    exact alg g a (1 - a) s ε σ β τ A _ _ E1 E2 (a ^ g) (s ^ g) ((1 - a) ^ g) hε.ne'
      hσ0.ne' hβ0.ne' hsg hbg
  rw [hEq]
  -- bounds on the pieces
  have hag0 : 0 < a ^ g := Real.rpow_pos_of_pos ha _
  have hagle : a ^ g ≤ 1 := Real.rpow_le_one ha.le ha1.le (by linarith)
  have hbg0 : 0 < (1 - a) ^ g := Real.rpow_pos_of_pos hb _
  have hbgle : (1 - a) ^ g ≤ 1 := Real.rpow_le_one hb.le (by linarith) (by linarith)
  have hsg0 : 0 < s ^ g := Real.rpow_pos_of_pos hs _
  have hsgle : s ^ g ≤ s := by
    have := Real.rpow_le_rpow_of_exponent_ge hs (by linarith : s ≤ 1) hg1.le
    rwa [Real.rpow_one] at this
  have hT1 : |a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1)| ≤ 24 * s := by
    obtain ⟨h1, -, h3⟩ := pow_bounds ((1 - a) * s) g (by positivity) (by linarith)
      (by linarith) (by linarith)
    rw [abs_of_nonneg (mul_nonneg hag0.le (by linarith))]
    calc a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1) ≤ 1 * (24 * ((1 - a) * s)) :=
          mul_le_mul hagle (by linarith) (by linarith) zero_le_one
      _ ≤ 24 * s := by linarith
  have hT2 : |(1 - a) ^ g * (s ^ g * U ^ (-g))| ≤ 2 * s := by
    have hq0 : 0 < (1 - a) * s / U := by positivity
    have hU2 : 1 / 2 ≤ U := by
      have := mul_le_of_le_one_left hUpos.le ha1.le
      linarith
    have hq2 : (1 - a) * s / U ≤ 2 * s := by
      rw [div_le_iff₀ hUpos]
      have := mul_le_mul_of_nonneg_left hU2 (by linarith : (0:ℝ) ≤ 2 * s)
      linarith
    have hq1 : (1 - a) * s / U ≤ 1 := by linarith
    have heq : (1 - a) ^ g * (s ^ g * U ^ (-g)) = ((1 - a) * s / U) ^ g := by
      rw [Real.div_rpow (by positivity) hUpos.le, Real.mul_rpow hb.le hs.le,
        Real.rpow_neg hUpos.le]
      ring
    rw [heq, abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
    have := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hg1.le
    rw [Real.rpow_one] at this
    linarith
  have hT3 : |(1 - a) ^ g * (s ^ g * (E1 + E2))| ≤ 114 * s := by
    have hE : |E1 + E2| ≤ 114 := by
      have := abs_add_le E1 E2
      linarith
    rw [abs_mul, abs_mul, abs_of_pos hbg0, abs_of_pos hsg0]
    calc (1 - a) ^ g * (s ^ g * |E1 + E2|) ≤ 1 * (s * 114) :=
          mul_le_mul hbgle (mul_le_mul hsgle hE (abs_nonneg _) hs.le)
            (by positivity) zero_le_one
      _ = 114 * s := by ring
  have hR1 : |g ^ 2 * a * (1 - a) ^ g * σ * s * ((1 - A) / ε)| ≤ 9 / 4 * s * Lc (2 * a) := by
    apply abs_prod_le _ _ _ _ _ (by positivity) _ hs.le
      (one_sub_rpow_div_le (2 * a) ε (by positivity) hε (by linarith))
    have hg9 : g ^ 2 ≤ 9 / 4 := by
      have := pow_le_pow_left₀ (by linarith) hg2 2
      norm_num at this ⊢; linarith
    calc g ^ 2 * a * (1 - a) ^ g * σ ≤ 9 / 4 * 1 * 1 * 1 := by
          gcongr
      _ = 9 / 4 := by ring
  have hR2 : |g * a ^ g * (1 - a) * σ * s * ((1 - τ * β) / ε)|
      ≤ 3 / 2 * s * Lc (2 * (1 - a)) := by
    have hτβ : τ * β = (2 * (1 - a)) ^ ε := by
      rw [hτ, hβ, Real.mul_rpow (by norm_num) hb.le]
    rw [hτβ]
    apply abs_prod_le _ _ _ _ _ (by positivity) _ hs.le
      (one_sub_rpow_div_le (2 * (1 - a)) ε (by positivity) hε (by linarith))
    calc g * a ^ g * (1 - a) * σ ≤ 3 / 2 * 1 * 1 * 1 := by
          gcongr; linarith
      _ = 3 / 2 := by ring
  have hL1 := Lc_nonneg (2 * a)
  have hL2 := Lc_nonneg (2 * (1 - a))
  have htri := abs_add_le (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1)
      - (1 - a) ^ g * (s ^ g * U ^ (-g)) + (1 - a) ^ g * (s ^ g * (E1 + E2))
      + g ^ 2 * a * (1 - a) ^ g * σ * s * ((1 - A) / ε))
    (g * a ^ g * (1 - a) * σ * s * ((1 - τ * β) / ε))
  have htri2 := abs_add_le (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1)
      - (1 - a) ^ g * (s ^ g * U ^ (-g)) + (1 - a) ^ g * (s ^ g * (E1 + E2)))
    (g ^ 2 * a * (1 - a) ^ g * σ * s * ((1 - A) / ε))
  have htri3 := abs_add_le (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1)
      - (1 - a) ^ g * (s ^ g * U ^ (-g))) ((1 - a) ^ g * (s ^ g * (E1 + E2)))
  have htri4 := abs_sub (a ^ g * ((1 - (1 - a) * s) ^ (-g) - 1))
      ((1 - a) ^ g * (s ^ g * U ^ (-g)))
  unfold hexpC
  rw [show (140 + 3 * (Lc (2 * a) + Lc (2 * (1 - a)))) * s
      = 140 * s + 3 * (s * Lc (2 * a)) + 3 * (s * Lc (2 * (1 - a))) by ring]
  have e1 : 9 / 4 * s * Lc (2 * a) = 9 / 4 * (s * Lc (2 * a)) := by ring
  have e2 : 3 / 2 * s * Lc (2 * (1 - a)) = 3 / 2 * (s * Lc (2 * (1 - a))) := by ring
  rw [e1] at hR1
  rw [e2] at hR2
  linarith [mul_nonneg hs.le hL1, mul_nonneg hs.le hL2]

/-- **The expansion bound `hexp` (lemma depP:cross:L2)**, proved for every fixed `a ∈ (0,1)`,
with the explicit constant `C = hexpC a`, uniformly in `0 < ε ≤ 1/2`, `0 < s ≤ 1/2`. -/
theorem hexp_bound (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∀ ε s : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < s → s ≤ 1 / 2 →
      |Rfun (1 + ε) a s - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (s * (1 - s ^ ε) / ε)| ≤ hexpC a * s :=
  fun ε s hε hε2 hs hs2 => hexp_bound_aux a (1 + ε) ε s rfl ha ha1 hε hε2 hs hs2

/-- `hexp` in exactly the form taken by `dep_cross_asym_given` / `dep_cross_rate_false`. -/
theorem hexp (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, ∀ ε s : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < s → s ≤ 1 / 2 →
      |Rfun (1 + ε) a s - 1 + (1 - a ^ (1 + ε) - (1 - a) ^ (1 + ε))
        - ((1 + ε) ^ 2 * a * (1 - a) ^ (1 + ε) + (1 + ε) * a ^ (1 + ε) * (1 - a))
            * (s * (1 - s ^ ε) / ε)| ≤ C * s :=
  ⟨hexpC a, hexp_bound a ha ha1⟩

end HexpCross

#print axioms HexpCross.K1_bound
#print axioms HexpCross.K2_bound
#print axioms HexpCross.hexp_bound
#print axioms HexpCross.hexp
