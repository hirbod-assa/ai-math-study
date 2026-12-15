
namespace AggCEU
open LPC.Choquet Finset

/-! ## capacities on 2 and 3 states -/

/-- capacity (document): monotone, `v ∅ = 0`, `v S = 1`, values in `[0,1]` follow -/
def IsCap {m : ℕ} (v : Finset (Fin m) → ℝ) : Prop :=
  (∀ s t, s ⊆ t → v s ≤ v t) ∧ v ∅ = 0 ∧ v univ = 1

/-- convex = supermodular -/
def Supermod {m : ℕ} (v : Finset (Fin m) → ℝ) : Prop :=
  ∀ s t, v s + v t ≤ v (s ∪ t) + v (s ∩ t)

/-- values on `{1},{2},{3},{12},{13},{23}` -/
noncomputable def cap3 (a b c d e f : ℝ) (s : Finset (Fin 3)) : ℝ :=
  if 0 ∈ s then (if 1 ∈ s then (if 2 ∈ s then 1 else d) else (if 2 ∈ s then e else a))
  else (if 1 ∈ s then (if 2 ∈ s then f else b) else (if 2 ∈ s then c else 0))

noncomputable def cap2 (a b : ℝ) (s : Finset (Fin 2)) : ℝ :=
  if 0 ∈ s then (if 1 ∈ s then 1 else a) else (if 1 ∈ s then b else 0)

lemma cap3_isCap (a b c d e f : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ d ∧ b ≤ d ∧ a ≤ e ∧ c ≤ e ∧
    b ≤ f ∧ c ≤ f ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) : IsCap (cap3 a b c d e f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨fun s t hst => ?_, by simp [cap3], by simp [cap3]⟩
  have i0 : (0 : Fin 3) ∈ s → (0 : Fin 3) ∈ t := fun h => hst h
  have i1 : (1 : Fin 3) ∈ s → (1 : Fin 3) ∈ t := fun h => hst h
  have i2 : (2 : Fin 3) ∈ s → (2 : Fin 3) ∈ t := fun h => hst h
  unfold cap3
  by_cases a0 : (0 : Fin 3) ∈ s <;> by_cases a1 : (1 : Fin 3) ∈ s <;>
    by_cases a2 : (2 : Fin 3) ∈ s <;> by_cases b0 : (0 : Fin 3) ∈ t <;>
    by_cases b1 : (1 : Fin 3) ∈ t <;> by_cases b2 : (2 : Fin 3) ∈ t <;>
    simp only [a0, a1, a2, b0, b1, b2, if_true, if_false, not_true, not_false_iff,
      imp_false, imp_true_iff, forall_const] at i0 i1 i2 ⊢ <;>
    linarith

lemma cap3_supermod (a b c d e f : ℝ) (h : a + b ≤ d ∧ a + c ≤ e ∧ b + c ≤ f ∧
    d + e ≤ 1 + a ∧ d + f ≤ 1 + b ∧ e + f ≤ 1 + c ∧
    d + c ≤ 1 ∧ e + b ≤ 1 ∧ f + a ≤ 1 ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ d ∧ b ≤ d ∧ a ≤ e ∧ c ≤ e ∧
    b ≤ f ∧ c ≤ f ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) : Supermod (cap3 a b c d e f) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  intro s t
  unfold cap3
  simp only [mem_union, mem_inter]
  by_cases a0 : (0 : Fin 3) ∈ s <;> by_cases a1 : (1 : Fin 3) ∈ s <;>
    by_cases a2 : (2 : Fin 3) ∈ s <;> by_cases b0 : (0 : Fin 3) ∈ t <;>
    by_cases b1 : (1 : Fin 3) ∈ t <;> by_cases b2 : (2 : Fin 3) ∈ t <;>
    simp only [a0, a1, a2, b0, b1, b2, if_true, if_false, or_true, true_or, or_false,
      and_true, and_false, true_and, false_and, or_self, and_self] <;>
    linarith

lemma A3_one (σ : Equiv.Perm (Fin 3)) : A σ 1 = {σ 0} := by
  ext s
  obtain ⟨j, rfl⟩ := σ.surjective s
  simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, mem_singleton,
    σ.injective.eq_iff]
  fin_cases j <;> simp

lemma A3_two (σ : Equiv.Perm (Fin 3)) : A σ 2 = {σ 0, σ 1} := by
  ext s
  obtain ⟨j, rfl⟩ := σ.surjective s
  simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, mem_insert,
    mem_singleton, σ.injective.eq_iff]
  fin_cases j <;> simp

lemma chain3 (σ : Equiv.Perm (Fin 3)) (B : Finset (Fin 3)) :
    B ∈ chain σ ↔ B = {σ 0} ∨ B = {σ 0, σ 1} := by
  rw [mem_chain]
  constructor
  · rintro ⟨k, h1, h2, rfl⟩
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · exact Or.inl (A3_one σ)
    · exact Or.inr (A3_two σ)
  · rintro (rfl | rfl)
    · exact ⟨1, le_rfl, by omega, A3_one σ⟩
    · exact ⟨2, by omega, le_rfl, A3_two σ⟩

lemma chq3 (v : Finset (Fin 3) → ℝ) (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    chq v σ x = x (σ 2) + (x (σ 0) - x (σ 1)) * v {σ 0} + (x (σ 1) - x (σ 2)) * v {σ 0, σ 1} := by
  unfold chq
  rw [show (3 - 1 : ℕ) = 2 from rfl, sum_range_succ, sum_range_one, A3_one, A3_two]
  simp [ys]
  ring

/-- the chain condition of Corollary CP -/
def ChainCond {m n : ℕ} (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), ∃ lam ∈ Delta n, ∀ B ∈ chain σ, v0 B = vmix lam v B

lemma delta3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    ![a, b, c] ∈ Delta 3 :=
  ⟨fun i => by fin_cases i <;> simpa, by rw [Fin.sum_univ_three]; exact h⟩

lemma delta2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) : ![a, b] ∈ Delta 2 :=
  ⟨fun i => by fin_cases i <;> simpa, by rw [Fin.sum_univ_two]; exact h⟩

lemma chain3_cond {n : ℕ} (v0 : Finset (Fin 3) → ℝ) (v : Fin n → Finset (Fin 3) → ℝ)
    (h : ∀ a b : Fin 3, a ≠ b → ∃ lam ∈ Delta n, v0 {a} = vmix lam v {a} ∧
      v0 {a, b} = vmix lam v {a, b}) : ChainCond v0 v := by
  intro σ
  have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  obtain ⟨lam, hl, h1, h2⟩ := h (σ 0) (σ 1) hne
  refine ⟨lam, hl, fun B hB => ?_⟩
  rcases (chain3 σ B).mp hB with rfl | rfl
  · exact h1
  · exact h2

/-! ## agg:ex:nonsuff (i): m = n = 2 -/
namespace N1
noncomputable def v1 := cap2 (1/2) (1/2)
noncomputable def v2 := cap2 (1/4) (1/4)
noncomputable def v0 := cap2 (1/2) (1/4)
noncomputable def vv : Fin 2 → Finset (Fin 2) → ℝ := ![v1, v2]

lemma cap2_isCap (a b : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ a ≤ 1 ∧ b ≤ 1) : IsCap (cap2 a b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun s t hst => ?_, by simp [cap2], by simp [cap2]⟩
  have i0 : (0 : Fin 2) ∈ s → (0 : Fin 2) ∈ t := fun h => hst h
  have i1 : (1 : Fin 2) ∈ s → (1 : Fin 2) ∈ t := fun h => hst h
  unfold cap2
  by_cases a0 : (0 : Fin 2) ∈ s <;> by_cases a1 : (1 : Fin 2) ∈ s <;>
    by_cases b0 : (0 : Fin 2) ∈ t <;> by_cases b1 : (1 : Fin 2) ∈ t <;>
    simp only [a0, a1, b0, b1, if_true, if_false, not_true, not_false_iff,
      imp_false, imp_true_iff, forall_const] at i0 i1 ⊢ <;>
    linarith

lemma A2_one (σ : Equiv.Perm (Fin 2)) : A σ 1 = {σ 0} := by
  ext s
  obtain ⟨j, rfl⟩ := σ.surjective s
  simp only [A, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply, mem_singleton,
    σ.injective.eq_iff]
  fin_cases j <;> simp

lemma chq2 (v : Finset (Fin 2) → ℝ) (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℝ) :
    chq v σ x = x (σ 1) + (x (σ 0) - x (σ 1)) * v {σ 0} := by
  unfold chq
  rw [show (2 - 1 : ℕ) = 1 from rfl, sum_range_one, A2_one]
  simp [ys]

theorem nonsuff_i :
    IsCap v0 ∧ IsCap v1 ∧ IsCap v2 ∧ ChainCond v0 vv ∧
    (∀ i, choquet (vv i) ![0, 1] = choquet (vv i) ![1, 0]) ∧
    choquet v0 ![0, 1] = 1/4 ∧ choquet v0 ![1, 0] = 1/2 ∧
    ∀ {L : Type} (u : L → ℝ), (interior (Set.range u)).Nonempty → CP u v0 vv ∧ ¬ FP u v0 vv := by
  have cc : ChainCond v0 vv := by
    intro σ
    have h : ∀ a : Fin 2, ∃ lam ∈ Delta 2, v0 {a} = vmix lam vv {a} := by
      intro a
      fin_cases a
      · exact ⟨![1, 0], delta2 _ _ (by norm_num) le_rfl (by norm_num), by
          norm_num [vmix, vv, v0, v1, v2, cap2, Fin.sum_univ_two, Fin.ext_iff]⟩
      · exact ⟨![0, 1], delta2 _ _ le_rfl (by norm_num) (by norm_num), by
          norm_num [vmix, vv, v0, v1, v2, cap2, Fin.sum_univ_two, Fin.ext_iff]⟩
    obtain ⟨lam, hl, h1⟩ := h (σ 0)
    refine ⟨lam, hl, fun B hB => ?_⟩
    obtain ⟨k, k1, k2, rfl⟩ := mem_chain.mp hB
    have : k = 1 := by omega
    subst this; rw [A2_one]; exact h1
  have c1 : (![0, 1] : Fin 2 → ℝ) ∈ Cone (Equiv.swap 0 1) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have c2 : (![1, 0] : Fin 2 → ℝ) ∈ Cone (Equiv.refl _) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have e1 : ∀ v : Finset (Fin 2) → ℝ, choquet v ![0, 1] = v {1} := by
    intro v; rw [choquet_eq c1, chq2]; simp
  have e2 : ∀ v : Finset (Fin 2) → ℝ, choquet v ![1, 0] = v {0} := by
    intro v; rw [choquet_eq c2, chq2]; simp
  have ind : ∀ i, choquet (vv i) ![0, 1] = choquet (vv i) ![1, 0] := by
    intro i; rw [e1, e2]; fin_cases i <;> norm_num [vv, v1, v2, cap2, Fin.ext_iff]
  have x1 : choquet v0 ![0, 1] = 1/4 := by rw [e1]; norm_num [v0, cap2, Fin.ext_iff]
  have x2 : choquet v0 ![1, 0] = 1/2 := by rw [e2]; norm_num [v0, cap2, Fin.ext_iff]
  refine ⟨cap2_isCap _ _ (by norm_num), cap2_isCap _ _ (by norm_num),
    cap2_isCap _ _ (by norm_num), cc, ind, x1, x2, fun u hU => ⟨?_, ?_⟩⟩
  · exact (corCP le_rfl u hU v0 vv).mpr cc
  · rw [FP_iff_real le_rfl u hU]
    intro h
    have := h ![0, 1] ![1, 0] (fun i => (ind i).ge)
    rw [x1, x2] at this; norm_num at this
end N1

/-! ## agg:ex:nonsuff (ii): convex, m = n = 3 -/
namespace N2
noncomputable def v1 := cap3 (7/24) (1/24) (1/12) (1/3) (13/24) (1/6)
noncomputable def v2 := cap3 (1/24) (1/3) (1/24) (2/3) (1/3) (11/24)
noncomputable def v3 := cap3 (1/6) (1/3) (1/8) (13/24) (11/24) (1/2)
noncomputable def v0 := cap3 (31/168) (13/48) (17/168) (1/2) (13/28) (67/168)
noncomputable def vv : Fin 3 → Finset (Fin 3) → ℝ := ![v1, v2, v3]
noncomputable def xx : Fin 3 → ℝ := ![25/12, 13/12, -11/12]
def yy : Fin 3 → ℝ := ![0, 1, 0]

theorem nonsuff_ii_convex :
    (IsCap v0 ∧ IsCap v1 ∧ IsCap v2 ∧ IsCap v3) ∧
    (Supermod v0 ∧ Supermod v1 ∧ Supermod v2 ∧ Supermod v3) ∧
    ChainCond v0 vv ∧
    (∀ i, choquet (vv i) yy ≤ choquet (vv i) xx) ∧
    choquet v0 xx = 15/56 ∧ choquet v0 yy = 13/48 ∧
    ∀ {L : Type} (u : L → ℝ), (interior (Set.range u)).Nonempty → CP u v0 vv ∧ ¬ FP u v0 vv := by
  have cc : ChainCond v0 vv := by
    apply chain3_cond
    have w1 : ![(2/7:ℝ), 1/7, 4/7] ∈ Delta 3 :=
      delta3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have w2 : ![(3/14:ℝ), 1/42, 16/21] ∈ Delta 3 :=
      delta3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have w3 : ![(3/14:ℝ), 5/7, 1/14] ∈ Delta 3 :=
      delta3 _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | (refine ⟨_, w1, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, v3, cap3, Fin.sum_univ_three, Fin.ext_iff]; done)
      | (refine ⟨_, w2, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, v3, cap3, Fin.sum_univ_three, Fin.ext_iff]; done)
      | (refine ⟨_, w3, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, v3, cap3, Fin.sum_univ_three, Fin.ext_iff]; done)
  have cx : xx ∈ Cone (Equiv.refl _) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [xx] at hij ⊢ <;> norm_num
  have cy : yy ∈ Cone (Equiv.swap 0 1) := by
    intro i j hij
    have a : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    fin_cases i <;> fin_cases j <;> simp [yy, a] at hij ⊢
  have ex : ∀ v : Finset (Fin 3) → ℝ, choquet v xx = -11/12 + v {0} + 2 * v {0, 1} := by
    intro v; rw [choquet_eq cx, chq3]; simp [xx]; ring
  have ey : ∀ v : Finset (Fin 3) → ℝ, choquet v yy = v {1} := by
    intro v
    have a : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    rw [choquet_eq cy, chq3]; simp [yy, a]
  have ind : ∀ i, choquet (vv i) yy ≤ choquet (vv i) xx := by
    intro i; rw [ex, ey]; fin_cases i <;> norm_num [vv, v1, v2, v3, cap3, Fin.ext_iff]
  have x1 : choquet v0 xx = 15/56 := by rw [ex]; norm_num [v0, cap3, Fin.ext_iff]
  have x2 : choquet v0 yy = 13/48 := by rw [ey]; norm_num [v0, cap3, Fin.ext_iff]
  refine ⟨⟨cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num),
      cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num)⟩,
    ⟨cap3_supermod _ _ _ _ _ _ (by norm_num), cap3_supermod _ _ _ _ _ _ (by norm_num),
      cap3_supermod _ _ _ _ _ _ (by norm_num), cap3_supermod _ _ _ _ _ _ (by norm_num)⟩,
    cc, ind, x1, x2, fun u hU => ⟨?_, ?_⟩⟩
  · exact (corCP (by norm_num) u hU v0 vv).mpr cc
  · rw [FP_iff_real (by norm_num) u hU]
    intro h
    have := h xx yy ind
    rw [x1, x2] at this; norm_num at this
end N2

/-! ## agg:ex:nonsuff, non-convex instance: m = 3, n = 2 -/
namespace N3
noncomputable def v1 := cap3 (1/3) (1/3) (1/3) (2/3) (2/3) (2/3)
noncomputable def v2 := cap3 (1/6) (1/6) (1/6) (2/3) (2/3) (2/3)
noncomputable def v0 := cap3 (1/3) (1/6) (1/4) (2/3) (2/3) (2/3)
noncomputable def vv : Fin 2 → Finset (Fin 3) → ℝ := ![v1, v2]
def xx : Fin 3 → ℝ := ![0, 1, 0]
def yy : Fin 3 → ℝ := ![1, 0, 0]

theorem nonsuff_ii_nonconvex :
    (IsCap v0 ∧ IsCap v1 ∧ IsCap v2) ∧ ¬ Supermod v2 ∧ ChainCond v0 vv ∧
    (∀ i, choquet (vv i) xx = choquet (vv i) yy) ∧
    choquet v0 xx = 1/6 ∧ choquet v0 yy = 1/3 ∧
    ∀ {L : Type} (u : L → ℝ), (interior (Set.range u)).Nonempty → CP u v0 vv ∧ ¬ FP u v0 vv := by
  have cc : ChainCond v0 vv := by
    apply chain3_cond
    have w1 : ![(1:ℝ), 0] ∈ Delta 2 := delta2 _ _ (by norm_num) le_rfl (by norm_num)
    have w2 : ![(0:ℝ), 1] ∈ Delta 2 := delta2 _ _ le_rfl (by norm_num) (by norm_num)
    have w3 : ![(1/2:ℝ), 1/2] ∈ Delta 2 := delta2 _ _ (by norm_num) (by norm_num) (by norm_num)
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | (refine ⟨_, w1, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, cap3, Fin.sum_univ_two, Fin.ext_iff]; done)
      | (refine ⟨_, w2, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, cap3, Fin.sum_univ_two, Fin.ext_iff]; done)
      | (refine ⟨_, w3, ?_, ?_⟩ <;>
          norm_num [vmix, vv, v0, v1, v2, cap3, Fin.sum_univ_two, Fin.ext_iff]; done)
  have a2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have cx : xx ∈ Cone (Equiv.swap 0 1) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [xx, a2] at hij ⊢
  have cy : yy ∈ Cone (Equiv.refl _) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [yy] at hij ⊢
  have ex : ∀ v : Finset (Fin 3) → ℝ, choquet v xx = v {1} := by
    intro v; rw [choquet_eq cx, chq3]; simp [xx, a2]
  have ey : ∀ v : Finset (Fin 3) → ℝ, choquet v yy = v {0} := by
    intro v; rw [choquet_eq cy, chq3]; simp [yy]
  have ind : ∀ i, choquet (vv i) xx = choquet (vv i) yy := by
    intro i; rw [ex, ey]; fin_cases i <;> norm_num [vv, v1, v2, cap3, Fin.ext_iff]
  have x1 : choquet v0 xx = 1/6 := by rw [ex]; norm_num [v0, cap3, Fin.ext_iff]
  have x2 : choquet v0 yy = 1/3 := by rw [ey]; norm_num [v0, cap3, Fin.ext_iff]
  refine ⟨⟨cap3_isCap _ _ _ _ _ _ (by norm_num), cap3_isCap _ _ _ _ _ _ (by norm_num),
      cap3_isCap _ _ _ _ _ _ (by norm_num)⟩, ?_, cc, ind, x1, x2, fun u hU => ⟨?_, ?_⟩⟩
  · intro h
    have := h {0, 1} {0, 2}
    have e1 : ({0, 1} : Finset (Fin 3)) ∪ {0, 2} = univ := by decide
    have e2 : ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = {0} := by decide
    rw [e1, e2] at this
    norm_num [v2, cap3, Fin.ext_iff] at this
  · exact (corCP (by norm_num) u hU v0 vv).mpr cc
  · rw [FP_iff_real (by norm_num) u hU]
    intro h
    have := h xx yy (fun i => (ind i).ge)
    rw [x1, x2] at this; norm_num at this
end N3

/-! ## agg:ex:D3 -/
namespace D3
noncomputable def v1 := cap3 (5/24) (1/24) (1/24) (3/4) (7/24) (5/24)
noncomputable def v2 := cap3 (1/8) (1/24) (1/6) (1/6) (7/12) (1/2)
noncomputable def v3 := cap3 (1/8) (1/4) (1/12) (5/12) (1/4) (3/4)
noncomputable def v0 := cap3 (35/216) (19/216) (49/432) (235/432) (41/108) (83/216)
noncomputable def vv : Fin 3 → Finset (Fin 3) → ℝ := ![v1, v2, v3]

/-- a certificate for the ordered pair of chains `({a},{a,b})`, `({c},{c,d})` -/
def Cert (a b c d : Fin 3) : Prop :=
  ∃ lam, lam ∈ Delta 3 ∧ vmix lam vv {a} ≤ v0 {a} ∧ vmix lam vv {a, b} ≤ v0 {a, b} ∧
    v0 {c} ≤ vmix lam vv {c} ∧ v0 {c, d} ≤ vmix lam vv {c, d}

set_option maxHeartbeats 1000000
