/-
eq:ups:cav3c (Example "a three-agent Pareto optimum that is not a jackpot allocation"; text as
corrected 9-10 Dec: the claim is only "Pareto optimal and not a jackpot", plus the stated facts).

Claim: X ≡ 1, n = 3, distortion agents with w piecewise linear through (0,0),(1/3,1/2),(1/2,13/20),
(2/3,7/10),(5/6,4/5),(1,1) (cavex, γ = 1/2, so H-RDU holds for n = 3). The allocation (1,0,0) w.p. 1/4,
(0,1,0) w.p. 1/4, (0,0,1) w.p. 1/3, (9/19,0,10/19) w.p. 1/12, (0,9/19,10/19) w.p. 1/12 has utility
(33/76,33/76,11/19). It is λ-optimal for λ = (3,3,5) (the inequality 3w(s1)+3w(s2)+5w(s3) ≤
1 + 9/2(s1+s2+s3) on [0,1]^3 gives the bound 11/2), hence Pareto optimal, and it is not a jackpot
allocation. The maximisers of p ↦ λ·ŵ(p) form the triangle with vertices (1/6,1/3,1/2), (1/3,1/6,1/2),
(1/3,1/3,1/3). The utility vector is the combination of the three vertex vectors with weights
5/19, 5/19, 9/19, and this combination cannot be realised by three jackpot partitions in which each
agent's three winning events are nested. (Status caution: the same vector is ŵ(11/38,11/38,8/19).)

Lean (EqBase objects; arbitrary probability space with a measurable partition into five cells of the
stated probabilities):
* `w_weight`, `w_cavex`, `env`, `gamma_half` : weighting function, cavex (p0 = 1/2), concave envelope
  `wb` (= w on [0,1/2], chord to (1,1) after), γ(w) = 1/2 (greatest element of `gammaSet`); hence
  γ ≥ 1/3, the H-RDU condition for n = 3;
* `alloc_utility` : the five-cell allocation is an allocation of 1 with utilities 33/76, 33/76, 11/19;
* `dual_bound`, `lamOpt` : 3w(s1)+3w(s2)+5w(s3) ≤ 1 + 9/2 Σ s_i on [0,1]^3, and the allocation is
  λ-optimal for λ = (3,3,5) with value 11/2 (bound over ALL allocations, by integrating the separable
  inequality through `rho_le_affine`);
* `pareto` : it is Pareto optimal; `not_jackpot` : it is not a jackpot allocation (agent 0 receives
  9/19 on a cell of probability 1/12);
* `maximisers` : on Δ_3, λ·ŵ(p) ≤ 11/2, with equality iff p is a convex combination of the three
  vertices (the triangle);
* `combination` : U = 5/19 ŵ(V1) + 5/19 ŵ(V2) + 9/19 ŵ(V3);
* `no_nested_realisation` : there are NO three measurable partitions (A^k_i) with P(A^k_i) = V_k(i) in
  which, for every agent i, the three events A^1_i, A^2_i, A^3_i are pairwise nested (so the
  combination is realised by no nested jackpots, whatever the weights);
* `caution` : ŵ(11/38,11/38,8/19) = (33/76,33/76,11/19).
Everything in the claim is covered; nothing is assumed.
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqUpsCav3c

noncomputable def w (s : ℝ) : ℝ :=
  if s ≤ 1/3 then 3/2 * s else if s ≤ 1/2 then 1/2 + 9/10 * (s - 1/3)
  else if s ≤ 2/3 then 13/20 + 3/10 * (s - 1/2) else if s ≤ 5/6 then 7/10 + 3/5 * (s - 2/3)
  else 4/5 + 6/5 * (s - 5/6)

lemma w_nodes : w 0 = 0 ∧ w (1/3) = 1/2 ∧ w (1/2) = 13/20 ∧ w (2/3) = 7/10 ∧ w (5/6) = 4/5 ∧
    w 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [w]

lemma w_weight : IsWeight w where
  mono := by
    intro a _ b _ hab
    unfold w
    split_ifs <;> linarith
  zero := by norm_num [w]
  one := by norm_num [w]

set_option maxHeartbeats 2000000 in
/-- min/max representation on `[0,1]` -/
lemma w_eq_minmax {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    w s = min (min (3/2 * s) (1/5 + 9/10 * s))
      (max (max (1/2 + 3/10 * s) (3/10 + 3/5 * s)) (-1/5 + 6/5 * s)) := by
  obtain ⟨h0, h1⟩ := hs
  unfold w
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma w_cavex : IsCavex w := by
  refine ⟨?_, 1/2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hc : Continuous (fun s : ℝ => min (min (3/2 * s) (1/5 + 9/10 * s))
        (max (max (1/2 + 3/10 * s) (3/10 + 3/5 * s)) (-1/5 + 6/5 * s))) := by fun_prop
    exact hc.continuousOn.congr (fun s hs => w_eq_minmax hs)
  · have hconc : ConcaveOn ℝ (Icc 0 (1/2)) ((fun s : ℝ => 0 + 3/2 * s) ⊓ fun s => 1/5 + 9/10 * s) :=
      (concaveOn_affine _ (convex_Icc _ _) _ _).inf (concaveOn_affine _ (convex_Icc _ _) _ _)
    refine hconc.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    simp only [Pi.inf_apply, w, min_def]
    split_ifs <;> linarith
  · have hconv : ConvexOn ℝ (Icc (1/2) 1) (((fun s : ℝ => 1/2 + 3/10 * s) ⊔
        fun s => 3/10 + 3/5 * s) ⊔ fun s => -1/5 + 6/5 * s) :=
      ((convexOn_affine _ (convex_Icc _ _) _ _).sup (convexOn_affine _ (convex_Icc _ _) _ _)).sup
        (convexOn_affine _ (convex_Icc _ _) _ _)
    refine hconv.congr (fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs
    simp only [Pi.sup_apply, w, max_def]
    split_ifs <;> linarith

/-- the concave envelope: `w` on `[0,1/2]`, chord from `(1/2,13/20)` to `(1,1)` after -/
noncomputable def wb (s : ℝ) : ℝ := min (min (3/2 * s) (1/5 + 9/10 * s)) (3/10 + 7/10 * s)

lemma wb_eq_w {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1/2) : wb s = w s := by
  unfold wb w; simp only [min_def]; split_ifs <;> linarith

lemma w_lt_wb {s : ℝ} (h0 : 1/2 < s) (h1 : s < 1) : w s < wb s := by
  unfold wb w; simp only [min_def]; split_ifs <;> linarith

theorem env : IsConcEnv w wb := by
  refine ⟨?_, ?_, ?_⟩
  · have := ((concaveOn_affine (Icc (0:ℝ) 1) (convex_Icc _ _) 0 (3/2)).inf
      (concaveOn_affine _ (convex_Icc _ _) (1/5) (9/10))).inf
      (concaveOn_affine _ (convex_Icc _ _) (3/10) (7/10))
    refine this.congr (fun s _ => ?_)
    simp [wb]
  · intro s ⟨h0, h1⟩
    unfold wb w; simp only [min_def]; split_ifs <;> linarith
  · intro h hh hw s ⟨h0, h1⟩
    by_cases hs : s ≤ 1/2
    · rw [wb_eq_w h0 hs]; exact hw s ⟨h0, h1⟩
    · push_neg at hs
      have ch := concave_chord hh (x := 1/2) (y := 1) (s := s) (by norm_num) (by norm_num) le_rfl
        hs.le h1
      have a1 := hw (1/2) ⟨by norm_num, by norm_num⟩
      have a2 := hw 1 ⟨by norm_num, le_rfl⟩
      rw [w_nodes.2.2.1] at a1; rw [w_nodes.2.2.2.2.2] at a2
      have e : wb s = 3/10 + 7/10 * s := by unfold wb; simp only [min_def]; split_ifs <;> linarith
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 1 - s by linarith),
        mul_le_mul_of_nonneg_left a2 (show (0:ℝ) ≤ s - 1/2 by linarith)]

theorem gamma_half : IsGreatest (gammaSet w wb) (1/2) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, fun s hs => (wb_eq_w hs.1 hs.2).symm⟩, ?_⟩
  rintro p ⟨⟨hp0, hp1⟩, hp⟩
  by_contra hlt
  push_neg at hlt
  have := hp ((1/2 + p)/2) ⟨by linarith, by linarith⟩
  have := w_lt_wb (s := (1/2 + p)/2) (by linarith) (by linarith)
  linarith

/-- H-RDU for n = 3 needs γ ≥ 1/3 -/
theorem hrdu_three : ∃ g, IsGreatest (gammaSet w wb) g ∧ (1:ℝ)/3 ≤ g :=
  ⟨1/2, gamma_half, by norm_num⟩

/-! The separable dual inequality. -/

lemma bound3 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : w s ≤ 3/2 * s := by
  unfold w; split_ifs <;> linarith

lemma bound5 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : w s ≤ 1/5 + 9/10 * s := by
  unfold w; split_ifs <;> linarith

lemma eq3_iff {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 3 * w s = 9/2 * s ↔ s ≤ 1/3 := by
  constructor
  · intro h; by_contra hc; push_neg at hc; unfold w at h; split_ifs at h <;> linarith
  · intro h; unfold w; rw [if_pos h]; ring

lemma eq5_iff {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    5 * w s = 1 + 9/2 * s ↔ 1/3 ≤ s ∧ s ≤ 1/2 := by
  constructor
  · intro h; unfold w at h; split_ifs at h <;> constructor <;> linarith
  · rintro ⟨a, b⟩; unfold w; split_ifs <;> linarith

theorem dual_bound (s1 s2 s3 : ℝ) (h1 : s1 ∈ Icc (0:ℝ) 1) (h2 : s2 ∈ Icc (0:ℝ) 1)
    (h3 : s3 ∈ Icc (0:ℝ) 1) : 3 * w s1 + 3 * w s2 + 5 * w s3 ≤ 1 + 9/2 * (s1 + s2 + s3) := by
  linarith [bound3 h1.1 h1.2, bound3 h2.1 h2.2, bound5 h3.1 h3.2]

/-! The allocation. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def tab : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![9/19, 0, 10/19], ![0, 9/19, 10/19]]

noncomputable def prob : Fin 5 → ℝ := ![1/4, 1/4, 1/3, 1/12, 1/12]

/-- the allocation built on a five-cell partition -/
noncomputable def Y (C : Fin 5 → Set Ω) : Fin 3 → Ω → ℝ := fun i => cellFun C (fun k => tab k i)

theorem alloc_utility {C : Fin 5 → Set Ω} (hC : IsCellPartition C)
    (hp : ∀ k, μ.real (C k) = prob k) :
    IsAlloc (fun _ => (1:ℝ)) (Y C) ∧ rho μ w (Y C 0) = 33/76 ∧ rho μ w (Y C 1) = 33/76 ∧
      rho μ w (Y C 2) = 11/19 := by
  refine ⟨cell_isAlloc hC tab (fun k i => by fin_cases k <;> fin_cases i <;> simp [tab] <;> norm_num)
    (fun k ω _ => by fin_cases k <;> simp [tab, Fin.sum_univ_three] <;> norm_num), ?_, ?_, ?_⟩
  · show rho μ w (cellFun C fun k => tab k 0) = 33/76
    rw [rho_cell_two_level (d1 := 9/19) (d2 := 10/19) w_weight hC (by norm_num) (by norm_num)
      (fun k => by fin_cases k <;> simp [tab] <;> norm_num)]
    simp only [hp]; simp [tab, prob, Fin.sum_univ_succ]; norm_num [w]
  · show rho μ w (cellFun C fun k => tab k 1) = 33/76
    rw [rho_cell_two_level (d1 := 9/19) (d2 := 10/19) w_weight hC (by norm_num) (by norm_num)
      (fun k => by fin_cases k <;> simp [tab] <;> norm_num)]
    simp only [hp]; simp [tab, prob, Fin.sum_univ_succ]; norm_num [w]
  · show rho μ w (cellFun C fun k => tab k 2) = 11/19
    rw [rho_cell_two_level (d1 := 10/19) (d2 := 9/19) w_weight hC (by norm_num) (by norm_num)
      (fun k => by fin_cases k <;> simp [tab] <;> norm_num)]
    simp only [hp]; simp [tab, prob, Fin.sum_univ_succ]; norm_num [w]

lemma alloc_le_one {Z : Fin 3 → Ω → ℝ} (hZ : IsAlloc (fun _ => (1:ℝ)) Z) (i : Fin 3) (ω : Ω) :
    Z i ω ≤ 1 := by
  obtain ⟨_, hn, hs⟩ := hZ
  have := hs ω; simp only [Fin.sum_univ_three] at this
  fin_cases i <;> simp <;> linarith [hn 0 ω, hn 1 ω, hn 2 ω]

lemma alloc_mean {Z : Fin 3 → Ω → ℝ} (hZ : IsAlloc (fun _ => (1:ℝ)) Z) :
    ∫ ω, Z 0 ω ∂μ + ∫ ω, Z 1 ω ∂μ + ∫ ω, Z 2 ω ∂μ = 1 := by
  obtain ⟨hm, hn, hs⟩ := hZ
  have hi : ∀ i, Integrable (Z i) μ := fun i =>
    integrable_of_bounded (hm i) (hn i) (alloc_le_one ⟨hm, hn, hs⟩ i)
  have h := integral_finset_sum (μ := μ) Finset.univ (fun i _ => hi i)
  simp only [hs] at h
  simp only [Fin.sum_univ_three] at h
  rw [← h]; simp

/-- every allocation of 1 has `3U_1 + 3U_2 + 5U_3 ≤ 11/2` -/
theorem value_bound {Z : Fin 3 → Ω → ℝ} (hZ : IsAlloc (fun _ => (1:ℝ)) Z) :
    3 * rho μ w (Z 0) + 3 * rho μ w (Z 1) + 5 * rho μ w (Z 2) ≤ 11/2 := by
  have r0 := rho_le_affine (μ := μ) w_weight (a := 0) (b := 3/2)
    (fun s hs => by linarith [bound3 hs.1 hs.2]) (hZ.1 0) (hZ.2.1 0) (alloc_le_one hZ 0)
  have r1 := rho_le_affine (μ := μ) w_weight (a := 0) (b := 3/2)
    (fun s hs => by linarith [bound3 hs.1 hs.2]) (hZ.1 1) (hZ.2.1 1) (alloc_le_one hZ 1)
  have r2 := rho_le_affine (μ := μ) w_weight (a := 1/5) (b := 9/10)
    (fun s hs => bound5 hs.1 hs.2) (hZ.1 2) (hZ.2.1 2) (alloc_le_one hZ 2)
  linarith [alloc_mean (μ := μ) hZ]

noncomputable def lam : Fin 3 → ℝ := ![3, 3, 5]

theorem lamOpt {C : Fin 5 → Set Ω} (hC : IsCellPartition C) (hp : ∀ k, μ.real (C k) = prob k) :
    IsLamOpt μ w (fun _ => (1:ℝ)) lam (Y C) ∧ ∑ i, lam i * rho μ w (Y C i) = 11/2 := by
  obtain ⟨hA, u0, u1, u2⟩ := alloc_utility (μ := μ) hC hp
  have hv : ∑ i, lam i * rho μ w (Y C i) = 11/2 := by
    simp only [Fin.sum_univ_three, lam, u0, u1, u2]; norm_num
  refine ⟨⟨hA, fun Z hZ => ?_⟩, hv⟩
  rw [hv]
  simp only [Fin.sum_univ_three, lam]
  simpa using value_bound (μ := μ) hZ

theorem pareto {C : Fin 5 → Set Ω} (hC : IsCellPartition C) (hp : ∀ k, μ.real (C k) = prob k) :
    IsPO μ w (fun _ => (1:ℝ)) (Y C) :=
  isPO_of_lamOpt (fun i => by fin_cases i <;> simp [lam]) (lamOpt hC hp).1

theorem not_jackpot {C : Fin 5 → Set Ω} (hC : IsCellPartition C) (hp : ∀ k, μ.real (C k) = prob k) :
    ¬ IsJackpot μ (fun _ => (1:ℝ)) (Y C) := by
  have h3 : μ (C 3) ≠ 0 := by
    intro h; have := hp 3; simp [Measure.real, h, prob] at this
  exact not_jackpot_of_value 0 (c := 9/19) (by norm_num) (by norm_num) h3
    (fun ω hω => by simp only [Y]; rw [cellFun_of_mem hC _ hω]; simp [tab])

/-! The maximisers of `p ↦ λ·ŵ(p)` on `Δ_3`. -/

noncomputable def V1 : Fin 3 → ℝ := ![1/6, 1/3, 1/2]
noncomputable def V2 : Fin 3 → ℝ := ![1/3, 1/6, 1/2]
noncomputable def V3 : Fin 3 → ℝ := ![1/3, 1/3, 1/3]

theorem maximisers (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : p 0 + p 1 + p 2 = 1) :
    3 * w (p 0) + 3 * w (p 1) + 5 * w (p 2) ≤ 11/2 ∧
    (3 * w (p 0) + 3 * w (p 1) + 5 * w (p 2) = 11/2 ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ p = a • V1 + b • V2 + c • V3) := by
  have i0 : p 0 ≤ 1 := by linarith [hp 1, hp 2]
  have i1 : p 1 ≤ 1 := by linarith [hp 0, hp 2]
  have i2 : p 2 ≤ 1 := by linarith [hp 0, hp 1]
  have b0 := bound3 (hp 0) i0; have b1 := bound3 (hp 1) i1; have b2 := bound5 (hp 2) i2
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have e0 : 3 * w (p 0) = 9/2 * p 0 := by linarith
    have e1 : 3 * w (p 1) = 9/2 * p 1 := by linarith
    have e2 : 5 * w (p 2) = 1 + 9/2 * p 2 := by linarith
    have q0 := (eq3_iff (hp 0) i0).1 e0
    have q1 := (eq3_iff (hp 1) i1).1 e1
    obtain ⟨q2, q3⟩ := (eq5_iff (hp 2) i2).1 e2
    refine ⟨(1 - (3 - 6 * p 2))/2 - 3 * (p 0 - p 1), (1 - (3 - 6 * p 2))/2 + 3 * (p 0 - p 1),
      3 - 6 * p 2, by linarith, by linarith, by linarith, by ring, ?_⟩
    ext i; fin_cases i <;> simp [V1, V2, V3] <;> linarith
  · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    simp [V1, V2, V3] at hp hs ⊢
    have e0 := (eq3_iff (s := a * 6⁻¹ + b * 3⁻¹ + c * 3⁻¹) (by linarith) (by linarith)).2
      (by linarith)
    have e1 := (eq3_iff (s := a * 3⁻¹ + b * 6⁻¹ + c * 3⁻¹) (by linarith) (by linarith)).2
      (by linarith)
    have e2 := (eq5_iff (s := a * 2⁻¹ + b * 2⁻¹ + c * 3⁻¹) (by linarith) (by linarith)).2
      ⟨by linarith, by linarith⟩
    linarith

/-- the utility vector as the 5/19, 5/19, 9/19 combination of the vertex jackpot vectors -/
theorem combination :
    (5/19 : ℝ) • (fun i => w (V1 i)) + (5/19 : ℝ) • (fun i => w (V2 i)) +
      (9/19 : ℝ) • (fun i => w (V3 i)) = ![33/76, 33/76, 11/19] := by
  ext i; fin_cases i <;> simp [V1, V2, V3] <;> norm_num [w]

/-- status caution: the same vector is the jackpot vector `ŵ(11/38,11/38,8/19)` -/
theorem caution : (fun i => w ((![11/38, 11/38, 8/19] : Fin 3 → ℝ) i)) = ![33/76, 33/76, 11/19] := by
  ext i; fin_cases i <;> simp <;> norm_num [w]

lemma diff_null {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hn : A ⊆ B ∨ B ⊆ A) (he : μ.real A = μ.real B) : μ.real (A \ B) = 0 := by
  rcases hn with h | h
  · rw [Set.diff_eq_empty.2 h]; simp
  · rw [measureReal_diff h hB, he]; ring

/-- no three nested jackpot partitions with winning probabilities `V1, V2, V3` -/
theorem no_nested_realisation (A : Fin 3 → Fin 3 → Set Ω) (hm : ∀ k i, MeasurableSet (A k i))
    (hdisj : ∀ k, Pairwise fun i j => Disjoint (A k i) (A k j))
    (hp : ∀ k i, μ.real (A k i) = (![V1, V2, V3] : Fin 3 → Fin 3 → ℝ) k i)
    (hnest : ∀ i k l, A k i ⊆ A l i ∨ A l i ⊆ A k i) : False := by
  set X := A 1 0; set Yy := A 0 1; set Z := A 0 2
  have pX : μ.real X = 1/3 := by simpa [V2] using hp 1 0
  have pY : μ.real Yy = 1/3 := by simpa [V1] using hp 0 1
  have pZ : μ.real Z = 1/2 := by simpa [V1] using hp 0 2
  -- Y ∩ Z = ∅
  have dYZ : μ.real (Yy ∩ Z) = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.1 (hdisj 0 (show (1:Fin 3) ≠ 2 by decide))]; simp
  -- X ∩ Z null
  have n1 : μ.real (Z \ A 1 2) = 0 := diff_null (hm 0 2) (hm 1 2) (hnest 2 0 1)
    (by rw [hp, hp]; simp [V1, V2])
  have dX2 : μ.real (X ∩ A 1 2) = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.1 (hdisj 1 (show (0:Fin 3) ≠ 2 by decide))]; simp
  have dXZ : μ.real (X ∩ Z) = 0 := by
    have hsub : X ∩ Z ⊆ (X ∩ A 1 2) ∪ (Z \ A 1 2) := by
      intro ω ⟨hx, hz⟩
      by_cases h : ω ∈ A 1 2
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hz, h⟩
    have := (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le (μ := μ) (X ∩ A 1 2) (Z \ A 1 2))
    linarith [measureReal_nonneg (μ := μ) (s := X ∩ Z)]
  -- X ∩ Y null
  have n2 : μ.real (X \ A 2 0) = 0 := diff_null (hm 1 0) (hm 2 0) (hnest 0 1 2)
    (by rw [hp, hp]; simp [V2, V3])
  have n3 : μ.real (Yy \ A 2 1) = 0 := diff_null (hm 0 1) (hm 2 1) (hnest 1 0 2)
    (by rw [hp, hp]; simp [V1, V3])
  have d3 : μ.real (A 2 0 ∩ A 2 1) = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.1 (hdisj 2 (show (0:Fin 3) ≠ 1 by decide))]; simp
  have dXY : μ.real (X ∩ Yy) = 0 := by
    have hsub : X ∩ Yy ⊆ ((X \ A 2 0) ∪ (Yy \ A 2 1)) ∪ (A 2 0 ∩ A 2 1) := by
      intro ω ⟨hx, hy⟩
      by_cases h0 : ω ∈ A 2 0
      · by_cases h1 : ω ∈ A 2 1
        · exact Or.inr ⟨h0, h1⟩
        · exact Or.inl (Or.inr ⟨hy, h1⟩)
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
    have q1 := measureReal_mono (μ := μ) hsub (measure_ne_top _ _)
    have q2 := measureReal_union_le (μ := μ) ((X \ A 2 0) ∪ (Yy \ A 2 1)) (A 2 0 ∩ A 2 1)
    have q3 := measureReal_union_le (μ := μ) (X \ A 2 0) (Yy \ A 2 1)
    linarith [measureReal_nonneg (μ := μ) (s := X ∩ Yy)]
  have u1 := measureReal_union_add_inter (μ := μ) (s := A 1 0) (t := A 0 1) (hm 0 1)
    (measure_ne_top _ _) (measure_ne_top _ _)
  have hXYZ : μ.real ((X ∪ Yy) ∩ Z) = 0 := by
    have := (measureReal_mono (show (X ∪ Yy) ∩ Z ⊆ (X ∩ Z) ∪ (Yy ∩ Z) by
      rw [Set.union_inter_distrib_right]) (measure_ne_top _ _)).trans (measureReal_union_le (μ := μ) (X ∩ Z) (Yy ∩ Z))
    linarith [measureReal_nonneg (μ := μ) (s := (X ∪ Yy) ∩ Z)]
  have u2 := measureReal_union_add_inter (μ := μ) (s := A 1 0 ∪ A 0 1) (t := A 0 2) (hm 0 2)
    (measure_ne_top _ _) (measure_ne_top _ _)
  have hle : μ.real (X ∪ Yy ∪ Z) ≤ 1 := measureReal_le_one
  linarith

end EqUpsCav3c

#print axioms EqUpsCav3c.w_cavex
#print axioms EqUpsCav3c.env
#print axioms EqUpsCav3c.gamma_half
#print axioms EqUpsCav3c.alloc_utility
#print axioms EqUpsCav3c.lamOpt
#print axioms EqUpsCav3c.pareto
#print axioms EqUpsCav3c.not_jackpot
#print axioms EqUpsCav3c.maximisers
#print axioms EqUpsCav3c.combination
#print axioms EqUpsCav3c.caution
#print axioms EqUpsCav3c.no_nested_realisation
