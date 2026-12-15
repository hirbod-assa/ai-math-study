import T3Base

/-!
Claim `amb:thm:three`, general strictly convex `v`, part 2: the functionals `U` and `L` of the band
built from `(C, v) = (core v, v)` exactly as in the document (`K_A^- = {p ∈ C | p(A) ≤ v(A)}`,
`K_A^+ = {p ∈ C | p(A) ≥ v(A)}`, `U = min_{A interior} max_{K_A^-}`, `L = max_{A interior} min_{K_A^+}`).
* `edge1`, `edge2`: `K_{i}^-` and `K_{ij}^-` are the edges `[p^(i,j,k), p^(i,k,j)]` and
  `[p^(i,j,k), p^(j,i,k)]`: the max over them is the larger endpoint value (weak duality).
* `s2` = min over pairs of distinct orderings of the larger vertex value = the second smallest of the
  six vertex values (`s2_spec`: at least two vertex values are `≤ s2`, and if one is `< s2` every
  other is `≥ s2`; the six vertices are distinct by `mvec_inj`).
* `Uf_eq_s2`: `U = s2`; `Lf_eq`: `L = CEU_v`; `Ub_eq`: `U` of the band theorem (`Amb.Ub I`) is
  `Uf (core v) v` for every `I` with revealed set `core v` and bets `v`.
-/
set_option linter.all false
open Finset Matrix
namespace AmbThreeG
open Amb AmbCEU AmbCones

/-- `K_A^- = {p ∈ C | p(A) ≤ v(A)}` -/
def Km (C : Set (Fin 3 → ℝ)) (v : Finset (Fin 3) → ℝ) (A : Finset (Fin 3)) : Set (Fin 3 → ℝ) :=
  {p | p ∈ C ∧ ∑ x ∈ A, p x ≤ v A}

/-- `K_A^+ = {p ∈ C | p(A) ≥ v(A)}` -/
def Kp (C : Set (Fin 3 → ℝ)) (v : Finset (Fin 3) → ℝ) (A : Finset (Fin 3)) : Set (Fin 3 → ℝ) :=
  {p | p ∈ C ∧ v A ≤ ∑ x ∈ A, p x}

lemma hne3 : (Amb.Inter (Fin 3)).Nonempty := Inter_ne (by simp)

/-- `U(φ) = min_{A interior} max_{K_A^-} φ` -/
noncomputable def Uf (C : Set (Fin 3 → ℝ)) (v : Finset (Fin 3) → ℝ) (φ : Fin 3 → ℝ) : ℝ :=
  (Amb.Inter (Fin 3)).inf' hne3 (fun A => supp (Km C v A) φ)

/-- `L(φ) = max_{A interior} min_{K_A^+} φ`, with `min_K φ = - max_K (-φ)` -/
noncomputable def Lf (C : Set (Fin 3 → ℝ)) (v : Finset (Fin 3) → ℝ) (φ : Fin 3 → ℝ) : ℝ :=
  (Amb.Inter (Fin 3)).sup' hne3 (fun A => -supp (Kp C v A) (-φ))

/-- pairs of distinct orderings -/
def P6 : Finset ((Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3)) :=
  (T3 ×ˢ T3).filter (fun q => q.1 ≠ q.2)

lemma P6_ne : P6.Nonempty := ⟨((0, 1, 2), (0, 2, 1)), by decide⟩

/-- the second smallest of the six vertex values `p^σ · φ` -/
noncomputable def s2 (v : Finset (Fin 3) → ℝ) (φ : Fin 3 → ℝ) : ℝ :=
  P6.inf' P6_ne (fun q => max (yv v φ q.1) (yv v φ q.2))

variable {v : Finset (Fin 3) → ℝ}

lemma mem_P6 {t t' : Fin 3 × Fin 3 × Fin 3} : (t, t') ∈ P6 ↔ t ∈ T3 ∧ t' ∈ T3 ∧ t ≠ t' := by
  simp [P6, and_assoc]

lemma s2_le {φ : Fin 3 → ℝ} {t t' : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ T3) (ht' : t' ∈ T3)
    (hne : t ≠ t') : s2 v φ ≤ max (yv v φ t) (yv v φ t') := by
  have hm : (t, t') ∈ P6 := mem_P6.2 ⟨ht, ht', hne⟩
  have := inf'_le (fun q : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) =>
    max (yv v φ q.1) (yv v φ q.2)) hm
  exact this

/-- `s2` is the second order statistic of the six vertex values -/
theorem s2_spec (φ : Fin 3 → ℝ) :
    (∃ t ∈ T3, ∃ t' ∈ T3, t ≠ t' ∧ yv v φ t ≤ s2 v φ ∧ yv v φ t' ≤ s2 v φ) ∧
    (∀ t ∈ T3, ∀ t' ∈ T3, t ≠ t' → yv v φ t < s2 v φ → s2 v φ ≤ yv v φ t') := by
  constructor
  · obtain ⟨q, hq, e⟩ := exists_mem_eq_inf' P6_ne (fun q => max (yv v φ q.1) (yv v φ q.2))
    obtain ⟨t, t'⟩ := q
    obtain ⟨ht, ht', hne⟩ := mem_P6.1 hq
    refine ⟨t, ht, t', ht', hne, ?_, ?_⟩ <;> rw [s2, e]
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro t ht t' ht' hne hlt
    have := s2_le (v := v) (φ := φ) ht ht' hne
    rcases le_total (yv v φ t) (yv v φ t') with c | c
    · rw [max_eq_right c] at this; exact this
    · rw [max_eq_left c] at this; linarith

/-- if `t0 ≠ r` and every vertex other than `t0` has value `≥` the value at `r ≥` the value at
`t0`, then the second smallest vertex value is the value at `r` -/
lemma s2_local {φ : Fin 3 → ℝ} {t0 r : Fin 3 × Fin 3 × Fin 3} (h0 : t0 ∈ T3) (hr : r ∈ T3)
    (hne : t0 ≠ r) (h1 : yv v φ t0 ≤ yv v φ r) (h2 : ∀ u ∈ T3, u ≠ t0 → yv v φ r ≤ yv v φ u) :
    s2 v φ = yv v φ r := by
  apply le_antisymm
  · exact (s2_le h0 hr hne).trans (max_le h1 le_rfl)
  · unfold s2
    refine le_inf' _ _ (fun q hq => ?_)
    obtain ⟨t, t'⟩ := q
    obtain ⟨ht, ht', htt⟩ := mem_P6.1 hq
    by_cases e : t = t0
    · have : t' ≠ t0 := fun e' => htt (e.trans e'.symm)
      exact (h2 t' ht' this).trans (le_max_right _ _)
    · exact (h2 t ht e).trans (le_max_left _ _)

lemma mem_Inter {A : Finset (Fin 3)} :
    A ∈ Amb.Inter (Fin 3) ↔ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2} := by
  simp only [Amb.Inter, mem_filter, mem_univ, true_and]
  revert A; decide

lemma single_mem {i j k : Fin 3} (h : D3 i j k) : ({i} : Finset (Fin 3)) ∈ Amb.Inter (Fin 3) := by
  simp only [Amb.Inter, mem_filter, mem_univ, true_and]
  refine ⟨singleton_ne_empty i, fun e => h.1 ?_⟩
  have : j ∈ ({i} : Finset (Fin 3)) := e ▸ mem_univ j
  exact (mem_singleton.1 this).symm

lemma pair_mem {i j k : Fin 3} (h : D3 i j k) : ({i, j} : Finset (Fin 3)) ∈ Amb.Inter (Fin 3) := by
  simp only [Amb.Inter, mem_filter, mem_univ, true_and]
  refine ⟨insert_ne_empty i {j}, fun e => ?_⟩
  have : k ∈ ({i, j} : Finset (Fin 3)) := e ▸ mem_univ k
  rcases mem_insert.1 this with e1 | e1
  · exact h.2.2 e1.symm
  · exact h.2.1 (mem_singleton.1 e1).symm

lemma Uf_le {C : Set (Fin 3 → ℝ)} {A : Finset (Fin 3)} (hA : A ∈ Amb.Inter (Fin 3)) (φ : Fin 3 → ℝ) :
    Uf C v φ ≤ supp (Km C v A) φ := by
  unfold Uf
  exact inf'_le (fun A => supp (Km C v A) φ) hA

/-- the band's `U` for any `I` with revealed set `core v` and bets `v` is `Uf (core v) v` -/
lemma Ub_eq {I : (Fin 3 → ℝ) → ℝ} (hC : Cset I = core v) (hb : ∀ A, I (one A) = v A) :
    Ub I hne3 = Uf (core v) v := by
  funext φ
  unfold Ub Uf
  congr 1
  funext A
  congr 1
  ext p
  simp only [Kle, Km, Set.mem_inter_iff, Set.mem_setOf_eq, hC, hb, dot_one]

variable (hv : Capacity v) (hs : StrictConvex3 v)
include hv hs

lemma Km_cpt (A : Finset (Fin 3)) : IsCompact (Km (core v) v A) :=
  (core_cpt hv hs).inter_right (isClosed_le (continuous_finset_sum _ (fun i _ => continuous_apply i))
    continuous_const)

lemma Km_mem {t : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ T3) {A : Finset (Fin 3)}
    (e : ∑ x ∈ A, mvec v t x = v A) : mvec v t ∈ Km (core v) v A :=
  ⟨mvec_core hv hs ht, e.le⟩

/-- weak duality for `max_{K_A^-}` -/
lemma supp_Km_le (A : Finset (Fin 3)) (φ : Fin 3 → ℝ) (M : ℝ) (ne : (Km (core v) v A).Nonempty)
    (h : ∀ t ∈ T3, (∑ x ∈ A, mvec v t x = v A ∧ yv v φ t ≤ M) ∨ v A < ∑ x ∈ A, mvec v t x) :
    supp (Km (core v) v A) φ ≤ M := by
  set T : ℝ := ∑ t ∈ T3, max 0 ((yv v φ t - M) / (∑ x ∈ A, mvec v t x - v A)) with hT
  have T0 : 0 ≤ T := sum_nonneg (fun t _ => le_max_left _ _)
  have key : ∀ t ∈ T3, yv v φ t - T * (∑ x ∈ A, mvec v t x) + T * v A ≤ M := by
    intro t ht
    rcases h t ht with ⟨e, hy⟩ | hlt
    · rw [e]; linarith
    · have sp : 0 < ∑ x ∈ A, mvec v t x - v A := by linarith
      have h1 : (yv v φ t - M) / (∑ x ∈ A, mvec v t x - v A) ≤ T :=
        (le_max_right _ _).trans (single_le_sum
          (f := fun t => max 0 ((yv v φ t - M) / (∑ x ∈ A, mvec v t x - v A)))
          (fun t _ => le_max_left _ _) ht)
      rw [div_le_iff₀ sp] at h1
      linarith [mul_sub T (∑ x ∈ A, mvec v t x) (v A)]
  refine supp_le ne (fun p hp => ?_)
  obtain ⟨hpC, hpA⟩ := hp
  rw [core_eq hv hs] at hpC
  have := hull_dot_le (V := V6 v) (φ := φ - T • one A) (r := M - T * v A) (fun w hw => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_one]
    have := key t ht
    simp only [yv] at this
    linarith) p hpC
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_one] at this
  nlinarith [mul_le_mul_of_nonneg_left hpA T0]

lemma edge_ge {t t' : Fin 3 × Fin 3 × Fin 3} (ht : t ∈ T3) (ht' : t' ∈ T3) {A : Finset (Fin 3)}
    (e : ∑ x ∈ A, mvec v t x = v A) (e' : ∑ x ∈ A, mvec v t' x = v A) (φ : Fin 3 → ℝ) :
    max (yv v φ t) (yv v φ t') ≤ supp (Km (core v) v A) φ :=
  max_le (le_supp (Km_cpt hv hs A) (Km_mem hv hs ht e) φ) (le_supp (Km_cpt hv hs A) (Km_mem hv hs ht' e') φ)

/-- `K_{i}^-` is the edge `[p^(i,j,k), p^(i,k,j)]` -/
theorem edge1 {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    supp (Km (core v) v {i}) φ = max (yv v φ (i, j, k)) (yv v φ (i, k, j)) := by
  have hij := h.1; have hjk := h.2.1; have hik := h.2.2
  have hji := hij.symm; have hkj := hjk.symm; have hki := hik.symm
  have e1 : ∑ x ∈ ({i} : Finset (Fin 3)), mvec v (i, j, k) x = v {i} := by simp [mvec]
  have e2 : ∑ x ∈ ({i} : Finset (Fin 3)), mvec v (i, k, j) x = v {i} := by simp [mvec]
  refine le_antisymm (supp_Km_le hv hs {i} φ _ ⟨_, Km_mem hv hs (mem_T3'.2 h) e1⟩ (fun t ht => ?_))
    (edge_ge hv hs (mem_T3'.2 h) (mem_T3'.2 h.p1) e1 e2 φ)
  rcases six h ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨e1, le_max_left _ _⟩
  · exact Or.inl ⟨e2, le_max_right _ _⟩
  · right
    have := (hs j i k hji hik hjk).1
    simp [mvec, hij, hji, hjk, hkj, hik, hki]; linarith
  · right
    have := (hs i j k hij hjk hik).2.2
    simp [mvec, hij, hji, hjk, hkj, hik, hki]; linarith
  · right
    have := (hs k i j hki hij hkj).1
    simp [mvec, hij, hji, hjk, hkj, hik, hki]; linarith
  · right
    have := (hs i k j hik hkj hij).2.2
    simp [mvec, hij, hji, hjk, hkj, hik, hki]; linarith

/-- `K_{ij}^-` is the edge `[p^(i,j,k), p^(j,i,k)]` -/
theorem edge2 {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    supp (Km (core v) v {i, j}) φ = max (yv v φ (i, j, k)) (yv v φ (j, i, k)) := by
  have hij := h.1; have hjk := h.2.1; have hik := h.2.2
  have hji := hij.symm; have hkj := hjk.symm; have hki := hik.symm
  have hp : v {j, i} = v {i, j} := by rw [pair_comm]
  have e1 : ∑ x ∈ ({i, j} : Finset (Fin 3)), mvec v (i, j, k) x = v {i, j} := by
    rw [sum_pair hij]; simp [mvec, hij, hji]
  have e2 : ∑ x ∈ ({i, j} : Finset (Fin 3)), mvec v (j, i, k) x = v {i, j} := by
    rw [sum_pair hij]; simp [mvec, hij, hji]; rw [hp]
  refine le_antisymm (supp_Km_le hv hs {i, j} φ _ ⟨_, Km_mem hv hs (mem_T3'.2 h) e1⟩ (fun t ht => ?_))
    (edge_ge hv hs (mem_T3'.2 h) (mem_T3'.2 h.p2) e1 e2 φ)
  rcases six h ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨e1, le_max_left _ _⟩
  · right
    have := (hs i j k hij hjk hik).2.1
    rw [sum_pair hij]; simp [mvec, hij, hji, hjk, hkj, hik, hki]; linarith
  · exact Or.inl ⟨e2, le_max_right _ _⟩
  · right
    have := (hs j i k hji hik hjk).2.1
    rw [hp] at this
    rw [sum_pair hij]; simp [mvec, hij, hji, hjk, hkj, hik, hki]; linarith
  · right
    have := (hs k i j hki hij hkj).2.2
    rw [sum_pair hij]; simp [mvec, hij, hji, hjk, hkj, hik, hki]; linarith
  · right
    have := (hs k i j hki hij hkj).2.2
    rw [sum_pair hij]; simp [mvec, hij, hji, hjk, hkj, hik, hki]; linarith

/-- **`U` is the second smallest of the six vertex values** -/
theorem Uf_eq_s2 (φ : Fin 3 → ℝ) : Uf (core v) v φ = s2 v φ := by
  apply le_antisymm
  · obtain ⟨i, j, k, h, h1, h2⟩ := sorted hv φ
    have u1 : Uf (core v) v φ ≤ yv v φ (i, k, j) := by
      have := Uf_le (v := v) (C := core v) (single_mem h) φ
      rw [edge1 hv hs h] at this
      exact this.trans (max_le (min_vertex hv hs h h1 h2 (mem_T3'.2 h.p1)) le_rfl)
    have u2 : Uf (core v) v φ ≤ yv v φ (j, i, k) := by
      have := Uf_le (v := v) (C := core v) (pair_mem h) φ
      rw [edge2 hv hs h] at this
      exact this.trans (max_le (min_vertex hv hs h h1 h2 (mem_T3'.2 h.p2)) le_rfl)
    have m := le_min u1 u2
    unfold s2
    refine le_inf' _ _ (fun q hq => ?_)
    obtain ⟨t, t'⟩ := q
    obtain ⟨ht, ht', hne⟩ := mem_P6.1 hq
    by_cases e : t = (i, j, k)
    · have hne' : t' ≠ (i, j, k) := fun e' => hne (e.trans e'.symm)
      exact m.trans ((ge_nbr hv hs h h1 h2 ht' hne').trans (le_max_right _ _))
    · exact m.trans ((ge_nbr hv hs h h1 h2 ht e).trans (le_max_left _ _))
  · unfold Uf
    refine le_inf' _ _ (fun A hA => ?_)
    rcases mem_Inter.1 hA with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [edge1 hv hs (by decide : D3 0 1 2)]; exact s2_le (by decide) (by decide) (by decide)
    · rw [edge1 hv hs (by decide : D3 1 0 2)]; exact s2_le (by decide) (by decide) (by decide)
    · rw [edge1 hv hs (by decide : D3 2 0 1)]; exact s2_le (by decide) (by decide) (by decide)
    · rw [edge2 hv hs (by decide : D3 0 1 2)]; exact s2_le (by decide) (by decide) (by decide)
    · rw [edge2 hv hs (by decide : D3 0 2 1)]; exact s2_le (by decide) (by decide) (by decide)
    · rw [edge2 hv hs (by decide : D3 1 2 0)]; exact s2_le (by decide) (by decide) (by decide)

/-- **`L = CEU_v`** (every `K_A^+` is the whole core) -/
theorem Lf_eq (φ : Fin 3 → ℝ) : Lf (core v) v φ = choquet v φ := by
  have e : ∀ A, Kp (core v) v A = core v := fun A =>
    Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, h.2 A⟩⟩
  unfold Lf
  have : (fun A => -supp (Kp (core v) v A) (-φ)) = fun _ => -supp (core v) (-φ) := by
    funext A; rw [e]
  rw [this, sup'_const, choquet_min hv hs]

end AmbThreeG
