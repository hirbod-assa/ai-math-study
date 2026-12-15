/-
eq:layer:cex (Proposition "counterexamples").

Claim: (i) Let h*(t) = t on [0,1/4], (t+1/4)/2 on [1/4,1/2], (5t-1)/4 on [1/2,1] (inverse-S). For
n = 2 the identity □²ρ_{h*}(X) = ρ_{h*□h*}(X) holds for every X with at most two values and fails for
some three-valued X (value 3/4 < 7/8); it also fails for n = 3. (ii) If h ∈ H is continuous and equals
its convex envelope on [0,1/n], the identity holds for every bounded X ≥ 0 (with enough randomness);
this includes C¹ distortions that are not S-shaped.

Definitions (claims file, Section layer): ρ_h(Y) = ∫_0^∞ h(P(Y>t)) dt (EqBase `rho`);
□^n h(s) = inf{Σ h(x_i) : x_i ∈ [0,1], Σ x_i = s}; □^n ρ_h(X) = inf over allocations of Σ ρ_h(X_i).
Lean: `box2 h s`, `box3 h s` are these infima (sInf over the attainable values); h* = `hs`.
* `hs_weight`, `hs_inverseS` : h* ∈ H; concave on [0,1/2], convex on [1/2,1], neither concave nor
  convex on [0,1] (so inverse-S with τ = 1/2);
* `box2_one`, `box2_34`, `box2_14`, `box3_34`, `box3_14` : (h*□h*)(1) = 3/4 (split (1/2,1/2)),
  (h*□h*)(3/4) = 5/8, (h*□h*)(1/4) = 1/4, □³h*(3/4) = 5/8, □³h*(1/4) = 1/4 (each as IsLeast);
* `fails_n2` : for the three-valued X = 1_D + 1_C (C ⊆ D, P(C) = 1/4, P(D) = 3/4), built on a
  measurable partition into four cells of probability 1/4, the allocation (1_E, 1_F) with E ∩ F = C,
  E ∪ F = D costs ρ(1_E) + ρ(1_F) = 3/4 while ρ_{h*□h*}(X) = 7/8; hence □²ρ_{h*}(X) ≤ 3/4 < 7/8;
* `fails_n3` : the same with a third agent receiving 0: cost 3/4 < 7/8 = ρ_{□³h*}(X);
* `box2_mono`, `box3_mono` : □²h*, □³h* are nondecreasing on [0,1] (used to evaluate ρ_{□h*}).
The first half of (i), "the identity holds for every X with at most two values", is proved in
eq_layer_cex_two.lean (EqLayerCexTwo.identity: lower bound over all allocations on any space, attained
given enough randomness to split A and A^c).
NOT formalised: part (ii) (it rests on a cited theorem for convex distortions, not reproved in the
document, and a randomisation independent of X; plus the C¹ example with a cosine term). Verdict PARTIAL:
(i) FULL, (ii) not done.
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqLayerCex

noncomputable def hs (t : ℝ) : ℝ :=
  if t ≤ 1/4 then t else if t ≤ 1/2 then (t + 1/4) / 2 else (5 * t - 1) / 4

lemma hs_weight : IsWeight hs where
  mono := by
    intro a _ b _ hab
    unfold hs
    split_ifs <;> linarith
  zero := by norm_num [hs]
  one := by norm_num [hs]

lemma hs_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ hs t := by unfold hs; split_ifs <;> linarith

theorem hs_inverseS :
    ConcaveOn ℝ (Icc 0 (1/2)) hs ∧ ConvexOn ℝ (Icc (1/2) 1) hs ∧
    ¬ ConcaveOn ℝ (Icc 0 1) hs ∧ ¬ ConvexOn ℝ (Icc 0 1) hs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : ConcaveOn ℝ (Icc 0 (1/2)) ((fun s : ℝ => 0 + 1 * s) ⊓ fun s => 1/8 + 1/2 * s) :=
      (concaveOn_affine _ (convex_Icc _ _) _ _).inf (concaveOn_affine _ (convex_Icc _ _) _ _)
    refine hc.congr (fun s hs' => ?_)
    obtain ⟨h0, h1⟩ := hs'
    simp only [Pi.inf_apply, hs, min_def]
    split_ifs <;> linarith
  · refine (convexOn_affine (Icc (1/2:ℝ) 1) (convex_Icc _ _) (-1/4) (5/4)).congr (fun s hs' => ?_)
    obtain ⟨h0, h1⟩ := hs'
    simp only [hs]
    split_ifs <;> linarith
  · intro hc
    have := hc.2 (show (1/4:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) + 1/2 = 1 by norm_num)
    norm_num [hs] at this
  · intro hc
    have := hc.2 (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) + 1/2 = 1 by norm_num)
    norm_num [hs] at this

/-- `□²h(s)` -/
noncomputable def box2 (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {v | ∃ x y : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ x + y = s ∧ v = h x + h y}

/-- `□³h(s)` -/
noncomputable def box3 (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {v | ∃ x y z : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ z ∈ Icc (0:ℝ) 1 ∧ x + y + z = s ∧
    v = h x + h y + h z}

lemma box2_eq {s v : ℝ} (hlb : ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → x + y = s →
    v ≤ hs x + hs y) (x0 y0 : ℝ) (hx0 : x0 ∈ Icc (0:ℝ) 1) (hy0 : y0 ∈ Icc (0:ℝ) 1)
    (hs0 : x0 + y0 = s) (hv : v = hs x0 + hs y0) : box2 hs s = v := by
  apply IsLeast.csInf_eq
  refine ⟨⟨x0, y0, hx0, hy0, hs0, hv⟩, ?_⟩
  rintro u ⟨x, y, hx, hy, hxy, rfl⟩
  exact hlb x y hx hy hxy

lemma box3_eq {s v : ℝ} (hlb : ∀ x y z : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → z ∈ Icc (0:ℝ) 1 →
    x + y + z = s → v ≤ hs x + hs y + hs z) (x0 y0 z0 : ℝ) (hx0 : x0 ∈ Icc (0:ℝ) 1)
    (hy0 : y0 ∈ Icc (0:ℝ) 1) (hz0 : z0 ∈ Icc (0:ℝ) 1)
    (hs0 : x0 + y0 + z0 = s) (hv : v = hs x0 + hs y0 + hs z0) : box3 hs s = v := by
  apply IsLeast.csInf_eq
  refine ⟨⟨x0, y0, z0, hx0, hy0, hz0, hs0, hv⟩, ?_⟩
  rintro u ⟨x, y, z, hx, hy, hz, hxyz, rfl⟩
  exact hlb x y z hx hy hz hxyz

theorem box2_one : box2 hs 1 = 3/4 :=
  box2_eq (fun x y hx hy hxy => by
      obtain ⟨_, _⟩ := hx; obtain ⟨_, _⟩ := hy
      unfold hs; split_ifs <;> linarith)
    (1/2) (1/2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num [hs])

theorem box2_34 : box2 hs (3/4) = 5/8 :=
  box2_eq (fun x y hx hy hxy => by
      obtain ⟨_, _⟩ := hx; obtain ⟨_, _⟩ := hy
      unfold hs; split_ifs <;> linarith)
    (1/2) (1/4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num [hs])

theorem box2_14 : box2 hs (1/4) = 1/4 :=
  box2_eq (fun x y hx hy hxy => by
      obtain ⟨_, _⟩ := hx; obtain ⟨_, _⟩ := hy
      unfold hs; split_ifs <;> linarith)
    (1/4) 0 ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩ (by norm_num)
    (by norm_num [hs])

theorem box3_34 : box3 hs (3/4) = 5/8 :=
  box3_eq (fun x y z hx hy hz hxyz => by
      obtain ⟨_, _⟩ := hx; obtain ⟨_, _⟩ := hy; obtain ⟨_, _⟩ := hz
      unfold hs; split_ifs <;> linarith)
    (1/2) (1/4) 0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩
    (by norm_num) (by norm_num [hs])

theorem box3_14 : box3 hs (1/4) = 1/4 :=
  box3_eq (fun x y z hx hy hz hxyz => by
      obtain ⟨_, _⟩ := hx; obtain ⟨_, _⟩ := hy; obtain ⟨_, _⟩ := hz
      unfold hs; split_ifs <;> linarith)
    (1/4) 0 0 ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
    (by norm_num) (by norm_num [hs])

lemma box2_zero : box2 hs 0 = 0 :=
  box2_eq (fun x y hx hy hxy => by
      have : x = 0 := by linarith [hx.1, hy.1]
      have : y = 0 := by linarith [hx.1, hy.1]
      subst_vars; norm_num [hs])
    0 0 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num [hs])

lemma box3_zero : box3 hs 0 = 0 :=
  box3_eq (fun x y z hx hy hz hxyz => by
      have : x = 0 := by linarith [hx.1, hy.1, hz.1]
      have : y = 0 := by linarith [hx.1, hy.1, hz.1]
      have : z = 0 := by linarith [hx.1, hy.1, hz.1]
      subst_vars; norm_num [hs])
    0 0 0 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ (by norm_num)
    (by norm_num [hs])

/-- `□²h*` is nondecreasing on `[0,1]` -/
lemma box2_mono : MonotoneOn (box2 hs) (Icc 0 1) := by
  intro s hs0 s' hs0' hss'
  have hne : ∀ r ∈ Icc (0:ℝ) 1,
      {v | ∃ x y : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ x + y = r ∧ v = hs x + hs y}.Nonempty :=
    fun r hr => ⟨_, r, 0, hr, ⟨le_rfl, by norm_num⟩, by ring, rfl⟩
  have hbdd : ∀ r, BddBelow
      {v | ∃ x y : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ x + y = r ∧ v = hs x + hs y} :=
    fun r => ⟨0, by rintro v ⟨x, y, hx, hy, _, rfl⟩; linarith [hs_nonneg hx.1, hs_nonneg hy.1]⟩
  apply le_csInf (hne s' hs0')
  rintro v ⟨x, y, hx, hy, hxy, rfl⟩
  -- shrink the split of s' to a split of s
  refine csInf_le_of_le (hbdd s) ⟨min x s, s - min x s, ⟨le_min hx.1 hs0.1, (min_le_left _ _).trans hx.2⟩,
    ⟨by linarith [min_le_right x s], by
      rcases le_total x s with h | h
      · rw [min_eq_left h]; linarith [hy.2]
      · rw [min_eq_right h]; linarith [hs0.2]⟩, by ring, rfl⟩ ?_
  have h1 : hs (min x s) ≤ hs x := hs_weight.mono ⟨le_min hx.1 hs0.1, (min_le_left _ _).trans hx.2⟩
    hx (min_le_left _ _)
  have h2 : hs (s - min x s) ≤ hs y := by
    apply hs_weight.mono ⟨by linarith [min_le_right x s], by
      rcases le_total x s with h | h
      · rw [min_eq_left h]; linarith [hy.2]
      · rw [min_eq_right h]; linarith [hs0.2]⟩ hy
    rcases le_total x s with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [hy.1]
  linarith

lemma box3_mono : MonotoneOn (box3 hs) (Icc 0 1) := by
  intro s hs0 s' hs0' hss'
  have hne : {v | ∃ x y z : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ z ∈ Icc (0:ℝ) 1 ∧
      x + y + z = s' ∧ v = hs x + hs y + hs z}.Nonempty :=
    ⟨_, s', 0, 0, hs0', ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, by ring, rfl⟩
  have hbdd : BddBelow {v | ∃ x y z : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ z ∈ Icc (0:ℝ) 1 ∧
      x + y + z = s ∧ v = hs x + hs y + hs z} :=
    ⟨0, by rintro v ⟨x, y, z, hx, hy, hz, _, rfl⟩
           linarith [hs_nonneg hx.1, hs_nonneg hy.1, hs_nonneg hz.1]⟩
  apply le_csInf hne
  rintro v ⟨x, y, z, hx, hy, hz, hxyz, rfl⟩
  -- shrink: x' = min x s, y' = min y (s - x'), z' = s - x' - y'
  set x' := min x s
  have hx' : x' ∈ Icc (0:ℝ) 1 := ⟨le_min hx.1 hs0.1, (min_le_left _ _).trans hx.2⟩
  set y' := min y (s - x')
  have hsx : 0 ≤ s - x' := by linarith [min_le_right x s]
  have hy' : y' ∈ Icc (0:ℝ) 1 := ⟨le_min hy.1 hsx, (min_le_left _ _).trans hy.2⟩
  have hz' : s - x' - y' ∈ Icc (0:ℝ) 1 := by
    constructor
    · linarith [min_le_right y (s - x')]
    · linarith [hs0.2, hx'.1, hy'.1]
  have hz'le : s - x' - y' ≤ z := by
    rcases le_total x s with h | h
    · have ex : x' = x := min_eq_left h
      rcases le_total y (s - x') with h' | h'
      · have ey : y' = y := min_eq_left h'
        rw [ex, ey]; linarith
      · have ey : y' = s - x' := min_eq_right h'
        rw [ey]; linarith [hz.1]
    · have ex : x' = s := min_eq_right h
      have ey : y' = 0 := by
        show min y (s - x') = 0
        rw [ex, sub_self]; exact min_eq_right hy.1
      rw [ex, ey]; linarith [hz.1]
  refine csInf_le_of_le hbdd ⟨x', y', s - x' - y', hx', hy', hz', by ring, rfl⟩ ?_
  have h1 := hs_weight.mono hx' hx (min_le_left x s)
  have h2 := hs_weight.mono hy' hy (min_le_left y (s - x'))
  have h3 := hs_weight.mono hz' hz hz'le
  linarith

/-! The three-valued counterexample on four cells of probability 1/4:
cell 0 = C, cell 1 = E \ C, cell 2 = F \ C, cell 3 = Ω \ D. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def Xv : Fin 4 → ℝ := ![2, 1, 1, 0]
noncomputable def X1v : Fin 4 → ℝ := ![1, 1, 0, 0]
noncomputable def X2v : Fin 4 → ℝ := ![1, 0, 1, 0]

theorem fails_n2 {K : Fin 4 → Set Ω} (hK : IsCellPartition K) (hp : ∀ k, μ.real (K k) = 1/4) :
    (∀ ω, cellFun K X1v ω + cellFun K X2v ω = cellFun K Xv ω) ∧
    (∀ ω, 0 ≤ cellFun K X1v ω ∧ 0 ≤ cellFun K X2v ω) ∧
    rho μ hs (cellFun K X1v) + rho μ hs (cellFun K X2v) = 3/4 ∧
    rho μ (box2 hs) (cellFun K Xv) = 7/8 := by
  refine ⟨fun ω => ?_, fun ω => ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hK.cover ω
    rw [cellFun_of_mem hK _ hk, cellFun_of_mem hK _ hk, cellFun_of_mem hK _ hk]
    fin_cases k <;> simp [X1v, X2v, Xv] <;> norm_num
  · obtain ⟨k, hk⟩ := hK.cover ω
    rw [cellFun_of_mem hK _ hk, cellFun_of_mem hK _ hk]
    fin_cases k <;> simp [X1v, X2v]
  · rw [rho_cell_two_level (d1 := 1) (d2 := 0) hs_weight hK one_pos le_rfl
        (fun k => by fin_cases k <;> simp [X1v]),
      rho_cell_two_level (d1 := 1) (d2 := 0) hs_weight hK one_pos le_rfl
        (fun k => by fin_cases k <;> simp [X2v])]
    simp only [hp]; simp [X1v, X2v, Fin.sum_univ_succ]; norm_num [hs]
  · rw [rho_cell_two_level' (d1 := 1) (d2 := 1) box2_mono box2_zero hK one_pos zero_le_one
        (fun k => by fin_cases k <;> simp [Xv] <;> norm_num)]
    simp only [hp]; simp [Xv, Fin.sum_univ_succ]; norm_num
    rw [box2_34, box2_14]; norm_num

theorem fails_n3 {K : Fin 4 → Set Ω} (hK : IsCellPartition K) (hp : ∀ k, μ.real (K k) = 1/4) :
    (∀ ω, cellFun K X1v ω + cellFun K X2v ω + 0 = cellFun K Xv ω) ∧
    rho μ hs (cellFun K X1v) + rho μ hs (cellFun K X2v) + rho μ hs (fun _ => 0) = 3/4 ∧
    rho μ (box3 hs) (cellFun K Xv) = 7/8 := by
  obtain ⟨h1, -, h3, -⟩ := fails_n2 (μ := μ) hK hp
  refine ⟨fun ω => by rw [add_zero]; exact h1 ω, by rw [h3, rho_const hs_weight le_rfl]; norm_num, ?_⟩
  rw [rho_cell_two_level' (d1 := 1) (d2 := 1) box3_mono box3_zero hK one_pos zero_le_one
      (fun k => by fin_cases k <;> simp [Xv] <;> norm_num)]
  simp only [hp]; simp [Xv, Fin.sum_univ_succ]; norm_num
  rw [box3_34, box3_14]; norm_num

end EqLayerCex

#print axioms EqLayerCex.hs_inverseS
#print axioms EqLayerCex.box2_one
#print axioms EqLayerCex.box3_34
#print axioms EqLayerCex.fails_n2
#print axioms EqLayerCex.fails_n3
