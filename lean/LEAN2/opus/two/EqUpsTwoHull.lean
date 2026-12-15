/-
eq:ups:two, convex-geometry tools (opus worker).
* `mean_between`: the mean of a real function lies between two of its (good) values.
* `mean_mem_convexHull2`: the mean of an integrable function with values (a.e.) in a set
  `A ⊆ ℝ²` lies in the convex hull of `A` (no closedness of `A` needed): Lemma eqP:ups:layer(b)
  in dimension two, proved by one supporting line and the one-dimensional case.
* `sep_lower`: Lemma eqP:ups:sep in dimension two: if `K = S - ℝ²₊` is convex and `u ∈ S` is not
  strictly dominated in both coordinates by a point of `S`, then `u` maximises `λ · v` over `S`
  for some `λ ≥ 0`, `λ ≠ 0`.
-/
import Mathlib
open MeasureTheory Set Filter

namespace EqUpsTwoOpus

/-- One-dimensional case: the mean of `g` lies between two values of `g` at good points. -/
theorem mean_between {T : Type*} [MeasurableSpace T] (μ : Measure T) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (g : T → ℝ) (hg : Integrable g μ) (Good : T → Prop)
    (hG : ∀ᵐ t ∂μ, Good t) :
    (∃ t, Good t ∧ g t ≤ (μ.real univ)⁻¹ * ∫ t, g t ∂μ) ∧
    (∃ t, Good t ∧ (μ.real univ)⁻¹ * ∫ t, g t ∂μ ≤ g t) := by
  have hc : 0 < μ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  set m := (μ.real univ)⁻¹ * ∫ t, g t ∂μ with hm
  have hint : ∫ t, g t ∂μ = μ.real univ * m := by rw [hm]; field_simp
  have : (ae μ).NeBot := ae_neBot.2 hμ
  constructor
  · by_contra h
    push Not at h
    have hpos : 0 ≤ᵐ[μ] fun t => g t - m := hG.mono fun t ht => by
      show (0:ℝ) ≤ g t - m; linarith [h t ht]
    have hI : Integrable (fun t => g t - m) μ := hg.sub (integrable_const m)
    have hz : ∫ t, (g t - m) ∂μ = 0 := by
      rw [integral_sub hg (integrable_const m), integral_const, hint, smul_eq_mul]; ring
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hpos hI).1 hz
    obtain ⟨t, ht1, ht2⟩ := (hG.and h0).exists
    have := h t ht1
    simp only [Pi.zero_apply] at ht2
    linarith
  · by_contra h
    push Not at h
    have hpos : 0 ≤ᵐ[μ] fun t => m - g t := hG.mono fun t ht => by
      show (0:ℝ) ≤ m - g t; linarith [h t ht]
    have hI : Integrable (fun t => m - g t) μ := (integrable_const m).sub hg
    have hz : ∫ t, (m - g t) ∂μ = 0 := by
      rw [integral_sub (integrable_const m) hg, integral_const, hint, smul_eq_mul]; ring
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hpos hI).1 hz
    obtain ⟨t, ht1, ht2⟩ := (hG.and h0).exists
    have := h t ht1
    simp only [Pi.zero_apply] at ht2
    linarith

/-- A linear functional on `ℝ × ℝ` is given by its values on the unit vectors. -/
lemma linear_formula (g : (ℝ × ℝ) →ₗ[ℝ] ℝ) (y : ℝ × ℝ) :
    g y = g (1, 0) * y.1 + g (0, 1) * y.2 := by
  have hy : y = y.1 • ((1:ℝ), (0:ℝ)) + y.2 • ((0:ℝ), (1:ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hy]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma inj2 {a b d1 d2 : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (h1 : a * d1 + b * d2 = 0)
    (h2 : -b * d1 + a * d2 = 0) : d1 = 0 ∧ d2 = 0 := by
  have hs : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg b]
    · have := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg a]
  have e1 : (a ^ 2 + b ^ 2) * d1 = 0 := by linear_combination a * h1 - b * h2
  have e2 : (a ^ 2 + b ^ 2) * d2 = 0 := by linear_combination b * h1 + a * h2
  exact ⟨(mul_eq_zero.1 e1).resolve_left hs.ne', (mul_eq_zero.1 e2).resolve_left hs.ne'⟩

/-- Weak separation of a point from the convex hull of a nonempty set in the plane. -/
theorem sep_point (A : Set (ℝ × ℝ)) (hAne : A.Nonempty) (p : ℝ × ℝ)
    (hp : p ∉ convexHull ℝ A) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ y ∈ A, a * y.1 + b * y.2 ≤ a * p.1 + b * p.2 := by
  by_cases hint : (interior (convexHull ℝ A)).Nonempty
  · obtain ⟨g, hg0, hg⟩ := geometric_hahn_banach_of_nonempty_interior_point
      (convex_convexHull ℝ A) (fun h => hp (interior_subset h)) hint
    have key : ∀ y, g y = g (1, 0) * y.1 + g (0, 1) * y.2 := fun y =>
      linear_formula (g : (ℝ × ℝ) →ₗ[ℝ] ℝ) y
    refine ⟨g (1, 0), g (0, 1), ?_, fun y hy => ?_⟩
    · by_contra hcon
      push Not at hcon
      apply hg0
      refine ContinuousLinearMap.ext fun y => ?_
      rw [key y, hcon.1, hcon.2]
      simp
    · have := hg y (subset_convexHull ℝ A hy)
      rw [key y, key p] at this
      exact this
  · have hspan : affineSpan ℝ A ≠ ⊤ := fun h =>
      hint ((interior_convexHull_nonempty_iff_affineSpan_eq_top).2 h)
    have hdir : vectorSpan ℝ A ≠ ⊤ := by
      intro h
      apply hspan
      have hne : ((affineSpan ℝ A : AffineSubspace ℝ (ℝ × ℝ)) : Set (ℝ × ℝ)).Nonempty :=
        hAne.mono (subset_affineSpan ℝ A)
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne, direction_affineSpan]
      exact h
    obtain ⟨g, hg0, hgk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hdir)
    obtain ⟨y0, hy0⟩ := hAne
    have hconst : ∀ y ∈ A, g y = g y0 := by
      intro y hy
      have hm : y -ᵥ y0 ∈ vectorSpan ℝ A := vsub_mem_vectorSpan ℝ hy hy0
      have := hgk hm
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
      exact this
    have hnz : g (1, 0) ≠ 0 ∨ g (0, 1) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hg0
      refine LinearMap.ext fun y => ?_
      rw [linear_formula g y, hcon.1, hcon.2]; simp
    by_cases hle : g y0 ≤ g p
    · refine ⟨g (1, 0), g (0, 1), hnz, fun y hy => ?_⟩
      rw [← linear_formula g, ← linear_formula g, hconst y hy]
      exact hle
    · refine ⟨-g (1, 0), -g (0, 1), ?_, fun y hy => ?_⟩
      · rcases hnz with h | h
        · exact Or.inl (neg_ne_zero.2 h)
        · exact Or.inr (neg_ne_zero.2 h)
      · have e1 := linear_formula g y
        have e2 := linear_formula g p
        rw [hconst y hy] at e1
        push Not at hle
        nlinarith

/-- Lemma eqP:ups:layer(b) in the plane: the mean of an integrable `f` with values a.e. in `A`
lies in the convex hull of `A` (no closedness needed). -/
theorem mean_mem_convexHull2 {T : Type*} [MeasurableSpace T] (μ : Measure T)
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) (f : T → ℝ × ℝ) (hf : Integrable f μ)
    (A : Set (ℝ × ℝ)) (hA : ∀ᵐ t ∂μ, f t ∈ A) :
    (μ.real univ)⁻¹ • ∫ t, f t ∂μ ∈ convexHull ℝ A := by
  set c := μ.real univ with hcdef
  have hc : 0 < c := by
    rw [hcdef, measureReal_def]
    exact ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  set p := c⁻¹ • ∫ t, f t ∂μ with hp
  have : (ae μ).NeBot := ae_neBot.2 hμ
  have hf1 : Integrable (fun t => (f t).1) μ := hf.fst
  have hf2 : Integrable (fun t => (f t).2) μ := hf.snd
  have hI1 : ∫ t, (f t).1 ∂μ = c * p.1 := by
    rw [hp, Prod.smul_fst, smul_eq_mul, fst_integral hf]; field_simp
  have hI2 : ∫ t, (f t).2 ∂μ = c * p.2 := by
    rw [hp, Prod.smul_snd, smul_eq_mul, snd_integral hf]; field_simp
  by_contra hpC
  have hAne : A.Nonempty := by
    obtain ⟨t, ht⟩ := hA.exists
    exact ⟨f t, ht⟩
  obtain ⟨a, b, hab, hsep⟩ := sep_point A hAne p hpC
  -- Step 2: the functional is a.e. equal to its value at p
  set Lp := a * p.1 + b * p.2 with hLp
  have hpos : 0 ≤ᵐ[μ] fun t => Lp - (a * (f t).1 + b * (f t).2) :=
    hA.mono fun t ht => by simp only [Pi.zero_apply]; linarith [hsep (f t) ht]
  have hLi : Integrable (fun t => a * (f t).1 + b * (f t).2) μ :=
    (hf1.const_mul a).add (hf2.const_mul b)
  have hI : Integrable (fun t => Lp - (a * (f t).1 + b * (f t).2)) μ :=
    (integrable_const Lp).sub hLi
  have hz : ∫ t, (Lp - (a * (f t).1 + b * (f t).2)) ∂μ = 0 := by
    rw [integral_sub (integrable_const Lp) hLi, integral_const,
      integral_add (hf1.const_mul a) (hf2.const_mul b), integral_const_mul,
      integral_const_mul, hI1, hI2, smul_eq_mul, hLp]
    ring
  have hL := (integral_eq_zero_iff_of_nonneg_ae hpos hI).1 hz
  -- Step 3: one-dimensional case along the line
  have hGood : ∀ᵐ t ∂μ, f t ∈ A ∧ a * (f t).1 + b * (f t).2 = Lp :=
    (hA.and hL).mono fun t ht => by
      refine ⟨ht.1, ?_⟩
      have h2 := ht.2
      simp only [Pi.zero_apply] at h2
      linarith
  have hGi : Integrable (fun t => -b * (f t).1 + a * (f t).2) μ :=
    (hf1.const_mul (-b)).add (hf2.const_mul a)
  have hGint : c⁻¹ * ∫ t, (-b * (f t).1 + a * (f t).2) ∂μ = -b * p.1 + a * p.2 := by
    rw [integral_add (hf1.const_mul (-b)) (hf2.const_mul a), integral_const_mul,
      integral_const_mul, hI1, hI2]
    field_simp
  obtain ⟨⟨t1, ⟨hA1, hL1⟩, hG1⟩, ⟨t2, ⟨hA2, hL2⟩, hG2⟩⟩ :=
    mean_between μ hμ _ hGi _ hGood
  rw [← hcdef, hGint] at hG1 hG2
  set y1 := f t1
  set y2 := f t2
  apply hpC
  apply segment_subset_convexHull hA1 hA2
  by_cases heq : -b * y1.1 + a * y1.2 = -b * y2.1 + a * y2.2
  · have hd := inj2 hab (d1 := y1.1 - p.1) (d2 := y1.2 - p.2) (by linarith) (by linarith)
    have : y1 = p := Prod.ext (by linarith [hd.1]) (by linarith [hd.2])
    rw [← this]
    exact left_mem_segment ℝ y1 y2
  · have hlt : -b * y1.1 + a * y1.2 < -b * y2.1 + a * y2.2 :=
      lt_of_le_of_ne (le_trans hG1 hG2) heq
    set G1 := -b * y1.1 + a * y1.2
    set G2 := -b * y2.1 + a * y2.2
    set Gp := -b * p.1 + a * p.2
    set θ := (G2 - Gp) / (G2 - G1) with hθ
    have hden : 0 < G2 - G1 := by linarith
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).2 (by linarith)
    have hθG : θ * G1 + (1 - θ) * G2 = Gp := by
      rw [hθ]; field_simp; ring
    have hd := inj2 hab (d1 := θ * y1.1 + (1 - θ) * y2.1 - p.1)
      (d2 := θ * y1.2 + (1 - θ) * y2.2 - p.2)
      (by linear_combination θ * hL1 + (1 - θ) * hL2) (by linear_combination hθG)
    refine ⟨θ, 1 - θ, hθ0, by linarith, by ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith [hd.1]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith [hd.2]

/-- `K = S - ℝ²₊`, the set of points dominated by a point of `S`. -/
def lowerSet2 (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {v | ∃ u ∈ S, v.1 ≤ u.1 ∧ v.2 ≤ u.2}

/-- If `S` is convex then so is `S - ℝ²₊`. -/
theorem lowerSet2_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) : Convex ℝ (lowerSet2 S) := by
  intro v ⟨u, hu, h1, h2⟩ v' ⟨u', hu', h1', h2'⟩ a b ha hb hab
  refine ⟨a • u + b • u', hS hu hu' ha hb hab, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h1' hb]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h2' hb]

lemma comb_lt {a b y z k k' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hy : y < k)
    (hz : z < k') : a * y + b * z < a * k + b * k' := by
  have hm : 0 < min (k - y) (k' - z) := lt_min (by linarith) (by linarith)
  have e1 : a * min (k - y) (k' - z) ≤ a * (k - y) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) ha
  have e2 : b * min (k - y) (k' - z) ≤ b * (k' - z) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hb
  have e3 : a * min (k - y) (k' - z) + b * min (k - y) (k' - z) = min (k - y) (k' - z) := by
    rw [← add_mul, hab, one_mul]
  nlinarith

/-- Lemma eqP:ups:sep in the plane. -/
theorem sep_lower (S : Set (ℝ × ℝ)) (hK : Convex ℝ (lowerSet2 S)) (u : ℝ × ℝ) (hu : u ∈ S)
    (hnd : ∀ v ∈ S, ¬ (u.1 < v.1 ∧ u.2 < v.2)) :
    ∃ l1 l2 : ℝ, 0 ≤ l1 ∧ 0 ≤ l2 ∧ (l1 ≠ 0 ∨ l2 ≠ 0) ∧
      ∀ v ∈ S, l1 * v.1 + l2 * v.2 ≤ l1 * u.1 + l2 * u.2 := by
  set O : Set (ℝ × ℝ) := {y | ∃ k ∈ S, y.1 < k.1 ∧ y.2 < k.2} with hO
  have hOopen : IsOpen O := by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨k, hk, h1, h2⟩ => ⟨{z | z.1 < k.1 ∧ z.2 < k.2},
      fun z hz => ⟨k, hk, hz⟩, ?_, ⟨h1, h2⟩⟩
    exact (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)
  have hOconv : Convex ℝ O := by
    intro y ⟨k, hk, h1, h2⟩ z ⟨k', hk', h1', h2'⟩ a b ha hb hab
    obtain ⟨k'', hk'', e1, e2⟩ := hK ⟨k, hk, le_rfl, le_rfl⟩ ⟨k', hk', le_rfl, le_rfl⟩ ha hb hab
    refine ⟨k'', hk'', ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at e1 ⊢
      exact lt_of_lt_of_le (comb_lt ha hb hab h1 h1') e1
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at e2 ⊢
      exact lt_of_lt_of_le (comb_lt ha hb hab h2 h2') e2
  have huO : u ∉ O := fun ⟨k, hk, h1, h2⟩ => hnd k hk ⟨h1, h2⟩
  obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point hOconv hOopen huO
  have key : ∀ y, g y = g (1, 0) * y.1 + g (0, 1) * y.2 := fun y =>
    linear_formula (g : (ℝ × ℝ) →ₗ[ℝ] ℝ) y
  set l1 := g (1, 0)
  set l2 := g (0, 1)
  have hlt : ∀ t > 0, ∀ s > 0, ∀ k ∈ S,
      l1 * (k.1 - t) + l2 * (k.2 - s) < l1 * u.1 + l2 * u.2 := by
    intro t ht s hs k hk
    have := hg (k.1 - t, k.2 - s) ⟨k, hk, by simp; linarith, by simp; linarith⟩
    rwa [key (k.1 - t, k.2 - s), key u] at this
  have hl1 : 0 ≤ l1 := by
    by_contra h
    push Not at h
    have := hlt ((|l2| + 1) / (-l1)) (div_pos (by positivity) (by linarith)) 1 one_pos u hu
    have e : l1 * ((|l2| + 1) / (-l1)) = -(|l2| + 1) := by
      rw [mul_div_assoc', div_eq_iff (neg_ne_zero.2 h.ne)]; ring
    have := le_abs_self l2
    nlinarith
  have hl2 : 0 ≤ l2 := by
    by_contra h
    push Not at h
    have := hlt 1 one_pos ((|l1| + 1) / (-l2)) (div_pos (by positivity) (by linarith)) u hu
    have e : l2 * ((|l1| + 1) / (-l2)) = -(|l1| + 1) := by
      rw [mul_div_assoc', div_eq_iff (neg_ne_zero.2 h.ne)]; ring
    have := le_abs_self l1
    nlinarith
  have hsum : 0 < l1 + l2 := by
    have := hlt 1 one_pos 1 one_pos u hu
    linarith
  refine ⟨l1, l2, hl1, hl2, ?_, ?_⟩
  · by_contra h
    push Not at h
    linarith [h.1, h.2]
  · intro v hv
    by_contra h
    push Not at h
    set ε := (l1 * v.1 + l2 * v.2 - (l1 * u.1 + l2 * u.2)) / (l1 + l2) with hε
    have hεpos : 0 < ε := div_pos (by linarith) hsum
    have := hlt ε hεpos ε hεpos v hv
    have e : ε * (l1 + l2) = l1 * v.1 + l2 * v.2 - (l1 * u.1 + l2 * u.2) := by
      rw [hε]; field_simp
    nlinarith

#print axioms mean_between
#print axioms mean_mem_convexHull2
#print axioms sep_point
#print axioms lowerSet2_convex
#print axioms sep_lower

end EqUpsTwoOpus
