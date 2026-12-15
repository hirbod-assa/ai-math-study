/-
rdu:wcts, part (i): h_1, h_2 ∈ W_u.  Together with the earlier unconditional parts this makes the
whole proposition Lean-checked.

(a) Claim (rdu:wcts (i)).  Let u be the PL utility on I = [0,8] through (0,0),(1,1),(7,13),(8,17)
and h_1, h_2 the continuous PL weightings through
  h_1 : (0,0), (11993/14000, 1/20), (6/7, 654/875), (999/1000, 52327/70000), (1,1),
  h_2 : (0,0), (1839/2000, 1/20), (23/25, 23907/28415), (999/1000, 47819683/56830000), (1,1).
Then (u,h_1) and (u,h_2) are weakly risk averse: h_1, h_2 ∈ W_u.

(b) Lean objects (all from the module `rduwcts`, file PROOF/LEAN2/rdu/rduwcts.lean, compiled
unchanged into lib/):  `u2 = max3 2 1 4 15` is t ↦ max(t, 2t-1, 4t-15), i.e. the PL utility
through the four points (lemma `u2_pieces`);  `H1`, `H2` are `plh` through the listed nodes
(`plh` = sum of clamped segments);  `Wu I u = {h | IsWeighting h ∧ WRAon I u h}`, where WRAon
quantifies over ALL finite lotteries with values in I (gap V_h(X) - u(E X) ≤ 0), V_h the
rank-dependent value with h applied to the survival levels P(X ≥ x_i) — the document's W_u.
`nu u2 0 8` is the normalised utility ū.

(c) Proof route: the document's.  rdu:wcompact(b) (Lean theorem `wcompact_b`, FULL) reduces WRA of
a convex PL utility to (E) h ≤ ū on [0,1] and (K_g) at the interior normalised knots g = 1/8, 7/8.
(E) is checked piece by piece.  For (K_g) the pair (s_3,s_2) is split into cells (piece of h at
s_3) × (piece of h at s_2) × (strip of z = (g-s_3)/(s_2-s_3) between normalised knots); after
multiplying by d = s_2 - s_3 > 0 the slack is a quadratic polynomial in (s_3,s_2) on a polygon and
its nonnegativity is proved by `nlinarith` (a Positivstellensatz certificate of degree 2, exact
rational arithmetic, kernel-checked).  No difference from the document's statement.
-/
import rduwcts

namespace LPB1
open Set

lemma seg_lo' {a b s : ℝ} (hab : a ≤ b) (hs : s ≤ a) : seg a b s = 0 := by
  unfold seg; rw [max_eq_right hs, min_eq_left hab]; ring
lemma seg_in' {a b s : ℝ} (ha : a ≤ s) (hb : s ≤ b) : seg a b s = s - a := by
  unfold seg; rw [max_eq_left ha, min_eq_left hb]
lemma seg_hi' {a b s : ℝ} (hab : a ≤ b) (hs : b ≤ s) : seg a b s = b - a := by
  unfold seg; rw [max_eq_left (le_trans hab hs), min_eq_right hs]

/-! ## pieces of h_1 -/

lemma H1_cases (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (0 ≤ s ∧ s ≤ 11993/14000 ∧ H1 s = 700/11993 * s) ∨
    (11993/14000 ≤ s ∧ s ≤ 6/7 ∧ H1 s = 1/20 + 9764/7 * (s - 11993/14000)) ∨
    (6/7 ≤ s ∧ s ≤ 999/1000 ∧ H1 s = 654/875 + 7/9930 * (s - 6/7)) ∨
    (999/1000 ≤ s ∧ s ≤ 1 ∧ H1 s = 52327/70000 + 17673/70 * (s - 999/1000)) := by
  unfold H1 plh
  rcases le_total s (11993/14000) with a | a
  · left; refine ⟨h0, a, ?_⟩
    rw [seg_in' h0 a, seg_lo' (by norm_num) a, seg_lo' (by norm_num) (by linarith),
      seg_lo' (by norm_num) (by linarith)]; ring
  rcases le_total s (6/7) with b | b
  · right; left; refine ⟨a, b, ?_⟩
    rw [seg_hi' (by norm_num) a, seg_in' a b, seg_lo' (by norm_num) b,
      seg_lo' (by norm_num) (by linarith)]; ring
  rcases le_total s (999/1000) with c | c
  · right; right; left; refine ⟨b, c, ?_⟩
    rw [seg_hi' (by norm_num) (by linarith), seg_hi' (by norm_num) b, seg_in' b c,
      seg_lo' (by norm_num) c]; ring
  · right; right; right; refine ⟨c, h1, ?_⟩
    rw [seg_hi' (by norm_num) (by linarith), seg_hi' (by norm_num) (by linarith),
      seg_hi' (by norm_num) c, seg_in' c h1]; ring

lemma H2_cases (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (0 ≤ s ∧ s ≤ 1839/2000 ∧ H2 s = 100/1839 * s) ∨
    (1839/2000 ≤ s ∧ s ≤ 23/25 ∧ H2 s = 1/20 + 8994500/5683 * (s - 1839/2000)) ∨
    (23/25 ≤ s ∧ s ≤ 999/1000 ∧ H2 s = 23907/28415 + 1/790 * (s - 23/25)) ∨
    (999/1000 ≤ s ∧ s ≤ 1 ∧ H2 s = 47819683/56830000 + 9010317/56830 * (s - 999/1000)) := by
  unfold H2 plh
  rcases le_total s (1839/2000) with a | a
  · left; refine ⟨h0, a, ?_⟩
    rw [seg_in' h0 a, seg_lo' (by norm_num) a, seg_lo' (by norm_num) (by linarith),
      seg_lo' (by norm_num) (by linarith)]; ring
  rcases le_total s (23/25) with b | b
  · right; left; refine ⟨a, b, ?_⟩
    rw [seg_hi' (by norm_num) a, seg_in' a b, seg_lo' (by norm_num) b,
      seg_lo' (by norm_num) (by linarith)]; ring
  rcases le_total s (999/1000) with c | c
  · right; right; left; refine ⟨b, c, ?_⟩
    rw [seg_hi' (by norm_num) (by linarith), seg_hi' (by norm_num) b, seg_in' b c,
      seg_lo' (by norm_num) c]; ring
  · right; right; right; refine ⟨c, h1, ?_⟩
    rw [seg_hi' (by norm_num) (by linarith), seg_hi' (by norm_num) (by linarith),
      seg_hi' (by norm_num) c, seg_in' c h1]; ring

/-! ## pieces of the normalised utility ū -/

lemma nu_cases (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    (0 ≤ z ∧ z ≤ 1/8 ∧ nu u2 0 8 z = 0 + 8/17 * z) ∨
    (1/8 ≤ z ∧ z ≤ 7/8 ∧ nu u2 0 8 z = -1/17 + 16/17 * z) ∨
    (7/8 ≤ z ∧ z ≤ 1 ∧ nu u2 0 8 z = -15/17 + 32/17 * z) := by
  rw [nu_u2]
  rcases le_total z (1/8) with a | a
  · left; refine ⟨h0, a, ?_⟩
    rw [u2_pieces.1 (8*z) ⟨by linarith, by linarith⟩]; ring
  rcases le_total z (7/8) with b | b
  · right; left; refine ⟨a, b, ?_⟩
    rw [u2_pieces.2.1 (8*z) ⟨by linarith, by linarith⟩]; ring
  · right; right; refine ⟨b, h1, ?_⟩
    rw [u2_pieces.2.2 (8*z) ⟨by linarith, by linarith⟩]; ring

lemma nu_g1 : nu u2 0 8 (1/8) = 1/17 := by
  rcases nu_cases (1/8) (by norm_num) (by norm_num) with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨h, -, -⟩
  · rw [e]; norm_num
  · rw [e]; norm_num
  · norm_num at h
lemma nu_g7 : nu u2 0 8 (7/8) = 13/17 := by
  rcases nu_cases (7/8) (by norm_num) (by norm_num) with ⟨-, h, -⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
  · norm_num at h
  · rw [e]; norm_num
  · rw [e]; norm_num

/-- Clearing the denominator `d = s_2 - s_3` in (K_g). -/
lemma cell_reduce {A B z d g s3 a3 a2 c : ℝ} (hd : 0 < d) (hzd : z * d = g - s3)
    (hQ : (d - (A*d + B*(g-s3)))*a3 + (A*d + B*(g-s3))*a2 ≤ d*c) :
    (1 - (A + B*z))*a3 + (A + B*z)*a2 ≤ c := by
  have e : d * ((1 - (A + B*z))*a3 + (A + B*z)*a2)
      = (d - (A*d + B*(g-s3)))*a3 + (A*d + B*(g-s3))*a2 := by rw [← hzd]; ring
  have : d * ((1 - (A + B*z))*a3 + (A + B*z)*a2) ≤ d * c := e ▸ hQ
  exact le_of_mul_le_mul_left this hd

/-- Common preparation: `z = (g - s3)/(s2 - s3) ∈ [0,1]` and `z * (s2 - s3) = g - s3`. -/
lemma z_facts {g s3 s2 : ℝ} (h3 : s3 < g) (h2 : g < s2) :
    0 ≤ (g - s3)/(s2 - s3) ∧ (g - s3)/(s2 - s3) ≤ 1 ∧
      (g - s3)/(s2 - s3) * (s2 - s3) = g - s3 := by
  have hd : 0 < s2 - s3 := by linarith
  refine ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith), div_mul_cancel₀ _ hd.ne'⟩

/-- (K_g) for `H1`, `g = 1/8`. -/
lemma K_H1_1 (s2 s3 : ℝ) (h0 : 0 ≤ s3) (h3 : s3 < 1/8) (h2 : 1/8 < s2) (h1 : s2 ≤ 1) :
    (1 - nu u2 0 8 ((1/8 - s3)/(s2 - s3))) * H1 s3 + nu u2 0 8 ((1/8 - s3)/(s2 - s3)) * H1 s2
      ≤ nu u2 0 8 (1/8) := by
  obtain ⟨hz0, hz1, hzd⟩ := z_facts h3 h2
  have hd : 0 < s2 - s3 := by linarith
  set z := (1/8 - s3)/(s2 - s3) with hz
  rw [nu_g1]
  rcases H1_cases s3 h0 (by linarith) with ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ <;>
  rcases H1_cases s2 (by linarith) h1 with ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ <;>
  rcases nu_cases z hz0 hz1 with ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ <;>
  first
  | (exfalso; linarith)
  | (rw [e3, e2, eN]
     have l1 := mul_le_mul_of_nonneg_right c1 hd.le
     have l2 := mul_le_mul_of_nonneg_right c2 hd.le
     rw [hzd] at l1 l2
     apply cell_reduce hd hzd
     clear_value z
     clear e3 e2 eN hz c1 c2 hzd hz0 hz1
     nlinarith)

/-- (K_g) for `H1`, `g = 7/8`. -/
lemma K_H1_7 (s2 s3 : ℝ) (h0 : 0 ≤ s3) (h3 : s3 < 7/8) (h2 : 7/8 < s2) (h1 : s2 ≤ 1) :
    (1 - nu u2 0 8 ((7/8 - s3)/(s2 - s3))) * H1 s3 + nu u2 0 8 ((7/8 - s3)/(s2 - s3)) * H1 s2
      ≤ nu u2 0 8 (7/8) := by
  obtain ⟨hz0, hz1, hzd⟩ := z_facts h3 h2
  have hd : 0 < s2 - s3 := by linarith
  set z := (7/8 - s3)/(s2 - s3) with hz
  rw [nu_g7]
  rcases H1_cases s3 h0 (by linarith) with ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ <;>
  rcases H1_cases s2 (by linarith) h1 with ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ <;>
  rcases nu_cases z hz0 hz1 with ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ <;>
  first
  | (exfalso; linarith)
  | (rw [e3, e2, eN]
     have l1 := mul_le_mul_of_nonneg_right c1 hd.le
     have l2 := mul_le_mul_of_nonneg_right c2 hd.le
     rw [hzd] at l1 l2
     apply cell_reduce hd hzd
     clear_value z
     clear e3 e2 eN hz c1 c2 hzd hz0 hz1
     nlinarith)

/-- (K_g) for `H2`, `g = 1/8`. -/
lemma K_H2_1 (s2 s3 : ℝ) (h0 : 0 ≤ s3) (h3 : s3 < 1/8) (h2 : 1/8 < s2) (h1 : s2 ≤ 1) :
    (1 - nu u2 0 8 ((1/8 - s3)/(s2 - s3))) * H2 s3 + nu u2 0 8 ((1/8 - s3)/(s2 - s3)) * H2 s2
      ≤ nu u2 0 8 (1/8) := by
  obtain ⟨hz0, hz1, hzd⟩ := z_facts h3 h2
  have hd : 0 < s2 - s3 := by linarith
  set z := (1/8 - s3)/(s2 - s3) with hz
  rw [nu_g1]
  rcases H2_cases s3 h0 (by linarith) with ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ <;>
  rcases H2_cases s2 (by linarith) h1 with ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ <;>
  rcases nu_cases z hz0 hz1 with ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ <;>
  first
  | (exfalso; linarith)
  | (rw [e3, e2, eN]
     have l1 := mul_le_mul_of_nonneg_right c1 hd.le
     have l2 := mul_le_mul_of_nonneg_right c2 hd.le
     rw [hzd] at l1 l2
     apply cell_reduce hd hzd
     clear_value z
     clear e3 e2 eN hz c1 c2 hzd hz0 hz1
     nlinarith)

/-- (K_g) for `H2`, `g = 7/8`. -/
lemma K_H2_7 (s2 s3 : ℝ) (h0 : 0 ≤ s3) (h3 : s3 < 7/8) (h2 : 7/8 < s2) (h1 : s2 ≤ 1) :
    (1 - nu u2 0 8 ((7/8 - s3)/(s2 - s3))) * H2 s3 + nu u2 0 8 ((7/8 - s3)/(s2 - s3)) * H2 s2
      ≤ nu u2 0 8 (7/8) := by
  obtain ⟨hz0, hz1, hzd⟩ := z_facts h3 h2
  have hd : 0 < s2 - s3 := by linarith
  set z := (7/8 - s3)/(s2 - s3) with hz
  rw [nu_g7]
  rcases H2_cases s3 h0 (by linarith) with ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ | ⟨a1, a2, e3⟩ <;>
  rcases H2_cases s2 (by linarith) h1 with ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ | ⟨b1, b2, e2⟩ <;>
  rcases nu_cases z hz0 hz1 with ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ <;>
  first
  | (exfalso; linarith)
  | (rw [e3, e2, eN]
     have l1 := mul_le_mul_of_nonneg_right c1 hd.le
     have l2 := mul_le_mul_of_nonneg_right c2 hd.le
     rw [hzd] at l1 l2
     apply cell_reduce hd hzd
     clear_value z
     clear e3 e2 eN hz c1 c2 hzd hz0 hz1
     nlinarith)

/-- (E): `h ≤ ū` on `[0,1]`. -/
lemma E_H1 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : H1 s ≤ nu u2 0 8 s := by
  rcases H1_cases s hs.1 hs.2 with ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ <;>
  rcases nu_cases s hs.1 hs.2 with ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ <;>
  rw [e, eN] <;> linarith

lemma E_H2 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : H2 s ≤ nu u2 0 8 s := by
  rcases H2_cases s hs.1 hs.2 with ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ <;>
  rcases nu_cases s hs.1 hs.2 with ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ | ⟨c1, c2, eN⟩ <;>
  rw [e, eN] <;> linarith

/-- **rdu:wcts (i)** for `h_1`: `(u, h_1)` is weakly risk averse on `[0,8]`. -/
theorem wcts_i_H1 : H1 ∈ Wu (Set.Icc 0 8) u2 := by
  refine ⟨H1_props.1, (WRAon_Icc 0 8 u2 H1).2 ?_⟩
  refine (wcompact_b 0 8 (by norm_num) u2 H1 u2_utility u2_convex H1_props.1 _ u2_knots).2
    ⟨E_H1, ?_⟩
  intro g hg s2 s3 h0 h3 h2 h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · exact K_H1_1 s2 s3 h0 h3 h2 h1
  · exact K_H1_7 s2 s3 h0 h3 h2 h1

/-- **rdu:wcts (i)** for `h_2`. -/
theorem wcts_i_H2 : H2 ∈ Wu (Set.Icc 0 8) u2 := by
  refine ⟨H2_props.1, (WRAon_Icc 0 8 u2 H2).2 ?_⟩
  refine (wcompact_b 0 8 (by norm_num) u2 H2 u2_utility u2_convex H2_props.1 _ u2_knots).2
    ⟨E_H2, ?_⟩
  intro g hg s2 s3 h0 h3 h2 h1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · exact K_H2_1 s2 s3 h0 h3 h2 h1
  · exact K_H2_7 s2 s3 h0 h3 h2 h1

/-- **rdu:wcts (ii)**, now unconditional: `max(h_1,h_2)` is a continuous strictly increasing
weighting, `≤ φ_u` on `[0,1]`, and not WRA. -/
theorem wcts_ii :
    (IsWeighting Hm ∧ ContinuousOn Hm (Set.Icc 0 1) ∧ StrictMonoOn Hm (Set.Icc 0 1)) ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, Hm p ≤ phi (Set.Icc 0 8) u2 p) ∧ ¬ WRA 0 8 u2 Hm :=
  ⟨Hm_props, wcts_ii_le wcts_i_H1 wcts_i_H2, wcts_not_WRA⟩

/-- **rdu:wcts (iii)**, now unconditional: `h_1 ∈ W_u`, and `h_1` is not below any convex minorant
`ψ` of `φ_u` on `[0,1]` (in particular not below the largest one, `ψ_u`). -/
theorem wcts_iii_full : H1 ∈ Wu (Set.Icc 0 8) u2 ∧
    ∀ ψ : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0:ℝ) 1) ψ →
      (∀ p ∈ Set.Icc (0:ℝ) 1, ψ p ≤ phi (Set.Icc 0 8) u2 p) →
      ¬ ∀ p ∈ Set.Icc (0:ℝ) 1, H1 p ≤ ψ p :=
  ⟨wcts_i_H1, fun ψ hψ hle => wcts_iii_cond wcts_i_H1 ψ hψ hle⟩

end LPB1

#print axioms LPB1.wcts_i_H1
#print axioms LPB1.wcts_i_H2
#print axioms LPB1.wcts_ii
#print axioms LPB1.wcts_iii_full
