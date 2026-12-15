/-
EqTK: shared module for the one-parameter inverse-S weighting function w_g(p) = p^g/(p^g+(1-p)^g)^(1/g),
g = 71/100 (eq:rdu:tk, eq:ups:D8, eq:rdu:cortk). Compiled to eq/lib/EqTK.olean.

Contents.
* Copied verbatim (namespace renamed) from PROOF/H12team/lean/TK_points.lean (K1, 7 Dec; generated numerals,
  all checked by Lean): rational enclosures lo ≤ x^(71/100) ≤ hi via lo^100 ≤ x^71 ≤ hi^100, and enclosures
  of w_g at 84243/100000, 433/1000, 25729/1000000, 81/1000, 1/7, 2/15; `D8_agent1`, `D8_agentj`, `D8_sum`,
  `n7_fails` (every concave majorant h ≥ w_g on [0,1] has h(1/7) > w_g(1/7)).
* NEW (LEAN2, this helper): `wTK_strictMono` — w_g is strictly increasing on [0,1]. Proof: on (0,1),
  w_g = exp G with G(p) = g log p - (1/g) log(p^g + (1-p)^g), and
  G'(p) = g/p - (A/p - B/q)/(A+B) > 0 (A = p^g ≤ 1, B = q^g ≥ q, q = 1-p), by the mean value theorem;
  endpoints w_g(0) = 0, w_g(1) = 1, 0 < w_g < 1 inside. `wTK_weight`: w_g is a weighting function.
-/
import EqBase
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp

open Set

namespace EqTK

noncomputable def wTK (p : ℝ) : ℝ :=
  p ^ (71/100 : ℝ) / (p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ)) ^ (100/71 : ℝ)

theorem rpow_pow_eq (x : ℝ) (hx : 0 ≤ x) (m n : ℕ) (hn : n ≠ 0) :
    (x ^ ((m:ℝ)/n)) ^ n = x ^ m := by
  rw [← Real.rpow_natCast (x ^ ((m:ℝ)/n)) n, ← Real.rpow_mul hx]
  have : (m:ℝ)/n * n = m := by field_simp
  rw [this, Real.rpow_natCast]

theorem rpow_ge (x lo : ℝ) (m n : ℕ) (hn : n ≠ 0) (hx : 0 ≤ x) (hlo : 0 ≤ lo)
    (h : lo ^ n ≤ x ^ m) : lo ≤ x ^ ((m:ℝ)/n) := by
  have hy : 0 ≤ x ^ ((m:ℝ)/n) := Real.rpow_nonneg hx _
  rw [← rpow_pow_eq x hx m n hn] at h
  exact (pow_le_pow_iff_left₀ hlo hy hn).1 h

theorem rpow_le (x hi : ℝ) (m n : ℕ) (hn : n ≠ 0) (hx : 0 ≤ x) (hhi : 0 ≤ hi)
    (h : x ^ m ≤ hi ^ n) : x ^ ((m:ℝ)/n) ≤ hi := by
  have hy : 0 ≤ x ^ ((m:ℝ)/n) := Real.rpow_nonneg hx _
  rw [← rpow_pow_eq x hx m n hn] at h
  exact (pow_le_pow_iff_left₀ hy hhi hn).1 h

theorem g_eq : (71/100 : ℝ) = ((71:ℕ):ℝ) / ((100:ℕ):ℝ) := by norm_num
theorem ginv_eq : (100/71 : ℝ) = ((100:ℕ):ℝ) / ((71:ℕ):ℝ) := by norm_num

theorem A_bounds (x lo hi : ℝ) (hx : 0 ≤ x) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo ^ 100 ≤ x ^ 71) (h2 : x ^ 71 ≤ hi ^ 100) :
    lo ≤ x ^ (71/100 : ℝ) ∧ x ^ (71/100 : ℝ) ≤ hi := by
  rw [g_eq]
  exact ⟨rpow_ge x lo 71 100 (by norm_num) hx hlo h1, rpow_le x hi 71 100 (by norm_num) hx hhi h2⟩

theorem wTK_upper (p Alo Ahi Blo Clo : ℝ) (hp1 : p ≤ 1)
    (hA1 : Alo ≤ p ^ (71/100 : ℝ)) (hA2 : p ^ (71/100 : ℝ) ≤ Ahi) (hB : Blo ≤ (1 - p) ^ (71/100 : ℝ))
    (hAlo : 0 ≤ Alo) (hBlo : 0 ≤ Blo) (hClo : 0 < Clo) (hC : Clo ^ 71 ≤ (Alo + Blo) ^ 100) :
    wTK p ≤ Ahi / Clo := by
  unfold wTK
  set A := p ^ (71/100 : ℝ)
  set B := (1 - p) ^ (71/100 : ℝ)
  have hA0 : 0 ≤ A := le_trans hAlo hA1
  have hSn : 0 ≤ A + B := by linarith
  have hC' : Clo ≤ (A + B) ^ (100/71 : ℝ) := by
    rw [ginv_eq]
    apply rpow_ge _ _ 100 71 (by norm_num) hSn hClo.le
    exact le_trans hC (pow_le_pow_left₀ (by linarith) (by linarith) 100)
  set C := (A + B) ^ (100/71 : ℝ)
  have hCpos : 0 < C := lt_of_lt_of_le hClo hC'
  rw [div_le_div_iff₀ hCpos hClo]
  nlinarith [mul_le_mul_of_nonneg_left hC' hA0, mul_le_mul_of_nonneg_right hA2 hCpos.le]

theorem wTK_lower (p Alo Ahi Bhi Chi : ℝ) (hp1 : p ≤ 1)
    (hA1 : Alo ≤ p ^ (71/100 : ℝ)) (hA2 : p ^ (71/100 : ℝ) ≤ Ahi) (hB : (1 - p) ^ (71/100 : ℝ) ≤ Bhi)
    (hAlo : 0 < Alo) (hChi : 0 < Chi) (hC : (Ahi + Bhi) ^ 100 ≤ Chi ^ 71) :
    Alo / Chi ≤ wTK p := by
  unfold wTK
  have hB0 : 0 ≤ (1 - p) ^ (71/100 : ℝ) := Real.rpow_nonneg (by linarith) _
  set A := p ^ (71/100 : ℝ)
  set B := (1 - p) ^ (71/100 : ℝ)
  have hApos : 0 < A := lt_of_lt_of_le hAlo hA1
  have hSpos : 0 < A + B := by linarith
  have hC' : (A + B) ^ (100/71 : ℝ) ≤ Chi := by
    rw [ginv_eq]
    apply rpow_le _ _ 100 71 (by norm_num) hSpos.le hChi.le
    exact le_trans (pow_le_pow_left₀ hSpos.le (by linarith) 100) hC
  have hCpos : 0 < (A + B) ^ (100/71 : ℝ) := Real.rpow_pos_of_pos hSpos _
  set C := (A + B) ^ (100/71 : ℝ)
  rw [div_le_div_iff₀ hChi hCpos]
  nlinarith [mul_le_mul_of_nonneg_left hC' hAlo.le, mul_le_mul_of_nonneg_right hA1 hChi.le]


/-- bounds at p = 84243/100000 -/
theorem P1_A : (885378588842193/1000000000000000 : ℝ) ≤ (84243/100000 : ℝ) ^ (71/100 : ℝ) ∧ (84243/100000 : ℝ) ^ (71/100 : ℝ) ≤ (221344647210549/250000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem P1_B : (26928130904969/100000000000000 : ℝ) ≤ (1 - (84243/100000 : ℝ)) ^ (71/100 : ℝ) ∧ (1 - (84243/100000 : ℝ)) ^ (71/100 : ℝ) ≤ (269281309049693/1000000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem P1_up : wTK (84243/100000 : ℝ) ≤ (221344647210549/250000000000000 : ℝ) / (612256636266199/500000000000000 : ℝ) :=
  wTK_upper (84243/100000 : ℝ) _ _ _ _ (by norm_num) P1_A.1 P1_A.2 P1_B.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
theorem P1_lo : (885378588842193/1000000000000000 : ℝ) / (122451327253241/100000000000000 : ℝ) ≤ wTK (84243/100000 : ℝ) :=
  wTK_lower (84243/100000 : ℝ) _ _ _ _ (by norm_num) P1_A.1 P1_A.2 P1_B.2 (by norm_num) (by norm_num) (by norm_num)

/-- bounds at p = 433/1000 -/
theorem p433_A : (551958475435173/1000000000000000 : ℝ) ≤ (433/1000 : ℝ) ^ (71/100 : ℝ) ∧ (433/1000 : ℝ) ^ (71/100 : ℝ) ≤ (68994809429397/125000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem p433_B : (133682318008609/200000000000000 : ℝ) ≤ (1 - (433/1000 : ℝ)) ^ (71/100 : ℝ) ∧ (1 - (433/1000 : ℝ)) ^ (71/100 : ℝ) ≤ (83551448755381/125000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem p433_up : wTK (433/1000 : ℝ) ≤ (68994809429397/125000000000000 : ℝ) / (165473743590267/125000000000000 : ℝ) :=
  wTK_upper (433/1000 : ℝ) _ _ _ _ (by norm_num) p433_A.1 p433_A.2 p433_B.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
theorem p433_lo : (551958475435173/1000000000000000 : ℝ) / (330947487180537/250000000000000 : ℝ) ≤ wTK (433/1000 : ℝ) :=
  wTK_lower (433/1000 : ℝ) _ _ _ _ (by norm_num) p433_A.1 p433_A.2 p433_B.2 (by norm_num) (by norm_num) (by norm_num)

/-- bounds at p = 25729/1000000 -/
theorem Pj_A : (7437042510563/100000000000000 : ℝ) ≤ (25729/1000000 : ℝ) ^ (71/100 : ℝ) ∧ (25729/1000000 : ℝ) ^ (71/100 : ℝ) ≤ (74370425105633/1000000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem Pj_B : (490831746863281/500000000000000 : ℝ) ≤ (1 - (25729/1000000 : ℝ)) ^ (71/100 : ℝ) ∧ (1 - (25729/1000000 : ℝ)) ^ (71/100 : ℝ) ≤ (196332698745313/200000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem Pj_up : wTK (25729/1000000 : ℝ) ≤ (74370425105633/1000000000000000 : ℝ) / (215962877252731/200000000000000 : ℝ) :=
  wTK_upper (25729/1000000 : ℝ) _ _ _ _ (by norm_num) Pj_A.1 Pj_A.2 Pj_B.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
theorem Pj_lo : (7437042510563/100000000000000 : ℝ) / (539907193131833/500000000000000 : ℝ) ≤ wTK (25729/1000000 : ℝ) :=
  wTK_lower (25729/1000000 : ℝ) _ _ _ _ (by norm_num) Pj_A.1 Pj_A.2 Pj_B.2 (by norm_num) (by norm_num) (by norm_num)

/-- bounds at p = 81/1000 -/
theorem p081_A : (83944909983637/500000000000000 : ℝ) ≤ (81/1000 : ℝ) ^ (71/100 : ℝ) ∧ (81/1000 : ℝ) ^ (71/100 : ℝ) ≤ (167889819967277/1000000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem p081_B : (94178986625629/100000000000000 : ℝ) ≤ (1 - (81/1000 : ℝ)) ^ (71/100 : ℝ) ∧ (1 - (81/1000 : ℝ)) ^ (71/100 : ℝ) ≤ (941789866256293/1000000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem p081_up : wTK (81/1000 : ℝ) ≤ (167889819967277/1000000000000000 : ℝ) / (1157866908617579/1000000000000000 : ℝ) :=
  wTK_upper (81/1000 : ℝ) _ _ _ _ (by norm_num) p081_A.1 p081_A.2 p081_B.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
theorem p081_lo : (83944909983637/500000000000000 : ℝ) / (115786690861759/100000000000000 : ℝ) ≤ wTK (81/1000 : ℝ) :=
  wTK_lower (81/1000 : ℝ) _ _ _ _ (by norm_num) p081_A.1 p081_A.2 p081_B.2 (by norm_num) (by norm_num) (by norm_num)

/-- bounds at p = 1/7 -/
theorem p17_A : (251177302231491/1000000000000000 : ℝ) ≤ (1/7 : ℝ) ^ (71/100 : ℝ) ∧ (1/7 : ℝ) ^ (71/100 : ℝ) ≤ (125588651115747/500000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem p17_B : (896329684102471/1000000000000000 : ℝ) ≤ (1 - (1/7 : ℝ)) ^ (71/100 : ℝ) ∧ (1 - (1/7 : ℝ)) ^ (71/100 : ℝ) ≤ (448164842051237/500000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem p17_up : wTK (1/7 : ℝ) ≤ (125588651115747/500000000000000 : ℝ) / (1213842804821191/1000000000000000 : ℝ) :=
  wTK_upper (1/7 : ℝ) _ _ _ _ (by norm_num) p17_A.1 p17_A.2 p17_B.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
theorem p17_lo : (251177302231491/1000000000000000 : ℝ) / (1213842804821203/1000000000000000 : ℝ) ≤ wTK (1/7 : ℝ) :=
  wTK_lower (1/7 : ℝ) _ _ _ _ (by norm_num) p17_A.1 p17_A.2 p17_B.2 (by norm_num) (by norm_num) (by norm_num)

/-- bounds at p = 2/15 -/
theorem p215_A : (47833977912481/200000000000000 : ℝ) ≤ (2/15 : ℝ) ^ (71/100 : ℝ) ∧ (2/15 : ℝ) ^ (71/100 : ℝ) ≤ (29896236195301/125000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem p215_B : (90338939123441/100000000000000 : ℝ) ≤ (1 - (2/15 : ℝ)) ^ (71/100 : ℝ) ∧ (1 - (2/15 : ℝ)) ^ (71/100 : ℝ) ≤ (903389391234413/1000000000000000 : ℝ) :=
  A_bounds _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem p215_up : wTK (2/15 : ℝ) ≤ (29896236195301/125000000000000 : ℝ) / (150809732092031/125000000000000 : ℝ) :=
  wTK_upper (2/15 : ℝ) _ _ _ _ (by norm_num) p215_A.1 p215_A.2 p215_B.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
theorem p215_lo : (47833977912481/200000000000000 : ℝ) / (1206477856736259/1000000000000000 : ℝ) ≤ wTK (2/15 : ℝ) :=
  wTK_lower (2/15 : ℝ) _ _ _ _ (by norm_num) p215_A.1 p215_A.2 p215_B.2 (by norm_num) (by norm_num) (by norm_num)

/-- (B3) D8, agent 1: w(P1) < U_1 = c + (1-c) w(433/1000), c = 21/40, P1 = 84243/100000 -/
theorem D8_agent1 : wTK (84243/100000) < 21/40 + (1 - 21/40) * wTK (433/1000) := by
  have u := P1_up
  have l := p433_lo
  have m : (221344647210549/250000000000000 : ℝ) / (612256636266199/500000000000000 : ℝ) < 21/40 + (1 - 21/40) * ((551958475435173/1000000000000000 : ℝ) / (330947487180537/250000000000000 : ℝ)) := by norm_num
  nlinarith

/-- (B3) D8, agents j = 2..8: w(Pj) < U_j = (1-c) w(81/1000), Pj = 25729/1000000 -/
theorem D8_agentj : wTK (25729/1000000) < (1 - 21/40) * wTK (81/1000) := by
  have u := Pj_up
  have l := p081_lo
  have m : (74370425105633/1000000000000000 : ℝ) / (215962877252731/200000000000000 : ℝ) < (1 - 21/40) * ((83944909983637/500000000000000 : ℝ) / (115786690861759/100000000000000 : ℝ)) := by norm_num
  nlinarith

theorem D8_sum : (84243/100000 : ℝ) + 7 * (25729/1000000) > 1 ∧ (433/1000 : ℝ) + 7 * (81/1000) = 1 := by
  constructor <;> norm_num

noncomputable def G (p : ℝ) : ℝ :=
  71/100 * Real.log p - 100/71 * Real.log (p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ))

lemma S_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ) := by
  have := Real.rpow_pos_of_pos hp0 (71/100 : ℝ)
  have := Real.rpow_nonneg (show (0:ℝ) ≤ 1 - p by linarith) (71/100 : ℝ)
  linarith

lemma wTK_eq_exp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : wTK p = Real.exp (G p) := by
  unfold wTK G
  rw [Real.rpow_def_of_pos (S_pos hp0 hp1) (100/71 : ℝ)]
  rw [Real.rpow_def_of_pos hp0 (71/100 : ℝ), ← Real.exp_sub]
  congr 1; ring

lemma key_ineq {p q A B : ℝ} (hp : 0 < p) (hq : 0 < q) (hA0 : 0 < A) (hA1 : A ≤ 1) (hB : q ≤ B)
    (hpq : p + q = 1) : (A / p - B / q) / (A + B) < (71/100) / p := by
  have hAB : 0 < A + B := by linarith
  rw [div_lt_div_iff₀ hAB hp]
  have h1 : p ≤ B * p / q := by rw [le_div_iff₀ hq]; nlinarith
  have e : (A / p - B / q) * p = A - B * p / q := by field_simp
  rw [e]
  nlinarith

lemma G_hasDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt G (71/100 * p⁻¹ - 100/71 * ((71/100 * p ^ ((71/100 : ℝ) - 1) +
      -1 * (71/100) * (1 - p) ^ ((71/100 : ℝ) - 1)) / (p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ)))) p := by
  have hq : (1 - p) ≠ 0 := by linarith
  have h1 := (Real.hasDerivAt_log hp0.ne').const_mul (71/100 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => x ^ (71/100 : ℝ)) (71/100 * p ^ ((71/100 : ℝ) - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
  have h3 : HasDerivAt (fun x : ℝ => (1 - x) ^ (71/100 : ℝ)) (-1 * (71/100) * (1 - p) ^ ((71/100 : ℝ) - 1)) p := by
    have := ((hasDerivAt_id p).const_sub 1).rpow_const (p := (71/100 : ℝ)) (Or.inl hq)
    simpa using this
  have h4 := ((h2.add h3).log (S_pos hp0 hp1).ne').const_mul (100/71 : ℝ)
  exact h1.sub h4

lemma G_deriv_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < 71/100 * p⁻¹ - 100/71 * ((71/100 * p ^ ((71/100 : ℝ) - 1) +
      -1 * (71/100) * (1 - p) ^ ((71/100 : ℝ) - 1)) / (p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ))) := by
  have hq : 0 < 1 - p := by linarith
  rw [Real.rpow_sub_one hp0.ne', Real.rpow_sub_one hq.ne']
  set A := p ^ (71/100 : ℝ)
  set B := (1 - p) ^ (71/100 : ℝ)
  have hA0 : 0 < A := Real.rpow_pos_of_pos hp0 _
  have hA1 : A ≤ 1 := Real.rpow_le_one hp0.le hp1.le (by norm_num)
  have hB : 1 - p ≤ B := by
    have := Real.rpow_le_rpow_of_exponent_ge hq (by linarith) (show (71/100 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have k := key_ineq hp0 hq hA0 hA1 hB (by ring)
  have e : 100/71 * ((71/100 * (A / p) + -1 * (71/100) * (B / (1 - p))) / (A + B)) =
      (A / p - B / (1 - p)) / (A + B) := by ring
  rw [e]
  have e2 : (71/100 : ℝ) * p⁻¹ = 71/100 / p := by ring
  rw [e2]; linarith

lemma G_strictMono : StrictMonoOn G (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro x hx; exact (G_hasDeriv hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(G_hasDeriv hx.1 hx.2).deriv]
    exact G_deriv_pos hx.1 hx.2

lemma wTK_zero : wTK 0 = 0 := by
  unfold wTK; rw [Real.zero_rpow (by norm_num)]; simp

lemma wTK_one : wTK 1 = 1 := by
  unfold wTK
  rw [sub_self, Real.one_rpow, Real.zero_rpow (by norm_num), add_zero, Real.one_rpow, div_one]

lemma wTK_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < wTK p := by
  rw [wTK_eq_exp hp0 hp1]; exact Real.exp_pos _

lemma wTK_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : wTK p < 1 := by
  unfold wTK
  have hS := S_pos hp0 hp1
  have hq : 0 < 1 - p := by linarith
  have hB := Real.rpow_pos_of_pos hq (71/100 : ℝ)
  have hpA : p ≤ p ^ (71/100 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (show (71/100 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have hqB : 1 - p ≤ (1 - p) ^ (71/100 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hq (by linarith) (show (71/100 : ℝ) ≤ 1 by norm_num)
    simpa using this
  set S := p ^ (71/100 : ℝ) + (1 - p) ^ (71/100 : ℝ)
  have hS1 : 1 ≤ S := by linarith
  have hSS : S ≤ S ^ (100/71 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1:ℝ) ≤ 100/71 by norm_num)
    simpa using this
  rw [div_lt_one (by linarith)]
  linarith

theorem wTK_strictMono : StrictMonoOn wTK (Icc 0 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha.1 with h0 | h0
  · subst h0
    rw [wTK_zero]
    rcases eq_or_lt_of_le hb.2 with h1 | h1
    · rw [h1, wTK_one]; norm_num
    · exact wTK_pos hab h1
  · rcases eq_or_lt_of_le hb.2 with h1 | h1
    · rw [h1, wTK_one]; exact wTK_lt_one h0 (by linarith)
    · rw [wTK_eq_exp h0 (by linarith), wTK_eq_exp (by linarith) h1]
      exact Real.exp_lt_exp.2 (G_strictMono ⟨h0, by linarith⟩ ⟨by linarith, h1⟩ hab)

/-- (A4) n <= 7: no concave majorant of w on [0,1] touches w at 1/7 (1/7 = (90/91)(2/15) + (1/91) 1) -/
theorem n7_fails (h : ℝ → ℝ) (hc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) h)
    (hw : ∀ x ∈ Set.Icc (0:ℝ) 1, wTK x ≤ h x) : wTK (1/7) < h (1/7) := by
  have key := hc.2 (show (2/15:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num, le_refl _⟩)
    (show (0:ℝ) ≤ 90/91 by norm_num) (show (0:ℝ) ≤ 1/91 by norm_num) (show (90/91:ℝ) + 1/91 = 1 by norm_num)
  simp only [smul_eq_mul] at key
  rw [show (90/91:ℝ) * (2/15) + 1/91 * 1 = 1/7 by norm_num] at key
  have h1 := hw 1 ⟨by norm_num, le_refl _⟩
  have h2 := hw (2/15) ⟨by norm_num, by norm_num⟩
  rw [wTK_one] at h1
  have u := p17_up
  have l := p215_lo
  have m : (125588651115747/500000000000000 : ℝ) / (1213842804821191/1000000000000000 : ℝ) < 90/91 * ((47833977912481/200000000000000 : ℝ) / (1206477856736259/1000000000000000 : ℝ)) + 1/91 := by norm_num
  nlinarith


theorem wTK_weight : EqBase.IsWeight wTK where
  mono := wTK_strictMono.monotoneOn
  zero := wTK_zero
  one := wTK_one

end EqTK
