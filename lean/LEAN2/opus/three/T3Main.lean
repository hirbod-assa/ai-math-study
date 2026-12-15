import T3Edge

/-!
Claim `amb:thm:three` (three states, strictly convex bet capacity) for EVERY capacity `v` on
`S = {0,1,2}` that is strictly convex in the document's sense.  Main theorem: `three_general`.

Statement of the document: "Let `n = 3`, `v` strictly convex and `C = core(v)`. Then `C` is a hexagon
whose vertices are the six marginal vectors; `CEU_v = min_C = L`; `U(φ)` is the second smallest of
the six vertex values `p^σ · φ`; both `CEU_v` and `U` lie in `J(C,v)`; every `I ∈ J(C,v)` satisfies
`CEU_v ≤ I ≤ U`; and `U(φ) > CEU_v(φ)` iff `φ` has three distinct coordinates."

Lean (definitions in `T3Base`, `T3Edge`, `AmbCEU`, `amb_thm_band`):
* hexagon: `core v = conv V6`, `extremePoints (core v) = V6`, `card V6 = 6`, and `V6 = Marg v 2`
  (the general marginal vectors of `AmbCEU`);
* `CEU_v = min_C`: `choquet v φ = -supp (core v) (-φ)`; `L = CEU_v`: `Lf (core v) v = choquet v`;
* `Uf (core v) v φ = s2 v φ`;
* `J(C,v) = Jset C v = {I | IB I ∧ Cset I = C ∧ ∀ A, I (one A) = v A}` (invariant biseparable, revealed
  set = Clarke differential at 0 (`Amb.Cset`, see `IB.clarke_eq`), bet capacity `v`);
  `choquet v ∈ Jset`, `Uf (core v) v ∈ Jset`;
* extremality and strictness.
`example_general` re-derives the document's example from `three_general`.
-/
set_option linter.all false
open Finset Matrix Filter Topology
namespace AmbThreeG
open Amb AmbCEU AmbCones

/-- `J(C,v)`: invariant biseparable functionals with revealed set `C` and bet capacity `v` -/
def Jset (C : Set (Fin 3 → ℝ)) (v : Finset (Fin 3) → ℝ) : Set ((Fin 3 → ℝ) → ℝ) :=
  {I | IB I ∧ Cset I = C ∧ ∀ A : Finset (Fin 3), I (one A) = v A}

variable {v : Finset (Fin 3) → ℝ}

lemma triple_ne1 {i j k : Fin 3} (h : D3 i j k) : (i, k, j) ≠ (i, j, k) :=
  fun e => h.2.1 (Prod.mk.inj (Prod.mk.inj e).2).2
lemma triple_ne2 {i j k : Fin 3} (h : D3 i j k) : (j, i, k) ≠ (i, j, k) :=
  fun e => h.1 (Prod.mk.inj e).1.symm

lemma distinct_iff {i j k : Fin 3} (h : D3 i j k) (φ : Fin 3 → ℝ) :
    (φ 0 ≠ φ 1 ∧ φ 1 ≠ φ 2 ∧ φ 0 ≠ φ 2) ↔ (φ i ≠ φ j ∧ φ j ≠ φ k ∧ φ i ≠ φ k) := by
  constructor
  · rintro ⟨a, b, c⟩
    have inj : Function.Injective φ := by
      intro x y hxy
      by_contra hne
      fin_cases x <;> fin_cases y <;> simp_all
    exact ⟨inj.ne h.1, inj.ne h.2.1, inj.ne h.2.2⟩
  · rintro ⟨a, b, c⟩
    have inj : Function.Injective φ := by
      intro x y hxy
      by_contra hne
      rcases cover_aux i j k h x with rfl | rfl | rfl <;>
        rcases cover_aux _ _ _ h y with rfl | rfl | rfl <;> simp_all
    exact ⟨inj.ne (by decide), inj.ne (by decide), inj.ne (by decide)⟩

lemma ev_lt (p q ψ : Fin 3 → ℝ) (h : p ⬝ᵥ ψ < q ⬝ᵥ ψ) : ∀ᶠ φ in 𝓝 ψ, p ⬝ᵥ φ < q ⬝ᵥ φ :=
  ((cont_dot' p).continuousAt).eventually_lt ((cont_dot' q).continuousAt) h

variable (hv : Capacity v) (hs : StrictConvex3 v)
include hv hs

lemma two3 : 2 ≤ Fintype.card (Fin 3) := by simp

lemma choquet_IB3 : IB (choquet v) := choquet_IB (Equiv.refl (Fin 3) : Fin (2+1) ≃ Fin 3) hv

lemma Ub_choquet : Ub (choquet v) hne3 = Uf (core v) v :=
  Ub_eq (Cset_choquet_core hv hs) (fun A => choquet_one v hv.empty A)

/-- every vertex `p^r` is a gradient of `U`: near a suitable `ψ` the order
`p^(i,j,k)·φ < p^r·φ < (others)` persists and `U(φ) = p^r · φ` -/
lemma vertex_grad {r : Fin 3 × Fin 3 × Fin 3} (hr : r ∈ T3) : mvec v r ∈ Gset (Uf (core v) v) := by
  obtain ⟨a, b, c⟩ := r
  have hr' := mem_T3'.1 hr
  have h : D3 a c b := hr'.p1
  obtain ⟨pa, pn, pb, pc, pd⟩ := pos5 hs h
  set α := 1 + v {a} - v {a, c} - v {a, b} with hα
  set β := v {a, c} - v {a} - v {c} with hβ
  let ψ : Fin 3 → ℝ := fun x => if x = a then 2 * α + β else if x = c then β else 0
  have ψa : ψ a = 2 * α + β := by simp [ψ]
  have ψc : ψ c = β := by simp [ψ, h.1.symm]
  have ψb : ψ b = 0 := by simp [ψ, hr'.1.symm, hr'.2.1]
  have e1 := d_n1 (v := v) h ψ
  have e2 := d_n2 (v := v) h ψ
  have eb := d_b (v := v) h ψ
  have ec := d_c (v := v) h ψ
  have ed := d_d (v := v) h ψ
  rw [ψc, ψb] at e1; rw [ψa, ψc] at e2; rw [ψa, ψb] at eb ec; rw [ψa, ψc, ψb] at ed
  have l0 : yv v ψ (a, c, b) < yv v ψ (a, b, c) := by nlinarith [mul_pos pn pa]
  have lu : ∀ u ∈ T3, u ≠ (a, c, b) → u ≠ (a, b, c) → yv v ψ (a, b, c) < yv v ψ u := by
    intro u hu n0 n1
    rcases six h hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl n0
    · exact absurd rfl n1
    · nlinarith [mul_pos pn pa]
    · nlinarith [mul_pos pn pa, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * α + β - 0) pb.le]
    · nlinarith [mul_pos (by linarith : (0:ℝ) < 2 * α + β - 0) pc]
    · nlinarith [mul_pos (by linarith : (0:ℝ) < 2 * α + β - β) pd,
        mul_pos (by linarith : (0:ℝ) < β - 0) pc]
  have ev : ∀ᶠ φ in 𝓝 ψ, yv v φ (a, c, b) < yv v φ (a, b, c) ∧
      ∀ u ∈ T3, u ≠ (a, c, b) → u ≠ (a, b, c) → yv v φ (a, b, c) < yv v φ u := by
    refine (ev_lt _ _ ψ l0).and ((eventually_all_finset T3).2 (fun u hu => ?_))
    by_cases n0 : u = (a, c, b)
    · exact Eventually.of_forall (fun _ h0 => absurd n0 h0)
    by_cases n1 : u = (a, b, c)
    · exact Eventually.of_forall (fun _ _ h1 => absurd n1 h1)
    filter_upwards [ev_lt _ _ ψ (lu u hu n0 n1)] with φ hφ _ _ using hφ
  have ev' : ∀ᶠ φ in 𝓝 ψ, Uf (core v) v φ = mvec v (a, b, c) ⬝ᵥ φ + 0 := by
    filter_upwards [ev] with φ ⟨h1, h2⟩
    rw [add_zero, Uf_eq_s2 hv hs]
    refine s2_local (mem_T3'.2 h) hr (triple_ne1 hr') h1.le (fun u hu hne => ?_)
    by_cases e : u = (a, b, c)
    · rw [e]
    · exact (h2 u hu hne e).le
  obtain ⟨hd, hg⟩ := grad_of_eventually_dot (mvec v (a, b, c)) ψ 0 ev'
  exact ⟨ψ, hd, hg.symm⟩

/-- **`U ∈ J(C,v)`**: invariant biseparable, revealed set `core v`, bets `v` -/
theorem Uf_J : Uf (core v) v ∈ Jset (core v) v := by
  have hb := band (choquet v) (choquet_IB3 hv hs) (two3 hv hs)
  have eU := Ub_choquet hv hs
  refine ⟨?_, ?_, fun B => ?_⟩
  · rw [← eU]; exact hb.2.2.2.1
  · apply Set.Subset.antisymm
    · have := hb.2.2.2.2.2.1
      rw [Cset_choquet_core hv hs] at this
      rw [← eU]; exact this
    · intro p hp
      rw [core_eq hv hs] at hp
      refine convexHull_min (fun w hw => ?_) C_convex hp
      obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_coe.1 hw)
      exact G_sub_C (vertex_grad hv hs ht)
  · rw [← eU, (hb.2.2.1 B).1, choquet_one v hv.empty B]

/-- **`CEU_v ∈ J(C,v)`** -/
theorem choquet_J : choquet v ∈ Jset (core v) v :=
  ⟨choquet_IB3 hv hs, Cset_choquet_core hv hs, fun A => choquet_one v hv.empty A⟩

/-- **extremality**: every `I ∈ J(C,v)` lies between `CEU_v` and `U` -/
theorem extremal {I : (Fin 3 → ℝ) → ℝ} (hI : I ∈ Jset (core v) v) (φ : Fin 3 → ℝ) :
    choquet v φ ≤ I φ ∧ I φ ≤ Uf (core v) v φ := by
  obtain ⟨hIB, hC, hb⟩ := hI
  constructor
  · have m := hIB.mv_lower φ 0
    simp only [hIB.zero, sub_zero, zero_sub] at m
    rw [hC] at m
    rw [choquet_min hv hs]; linarith
  · have b := ((band I hIB (two3 hv hs)).2.1 φ).2
    rw [← Ub_eq hC hb]
    exact b

/-- **strictness**: `U(φ) > CEU_v(φ)` iff `φ` has three distinct coordinates -/
theorem strict_iff (φ : Fin 3 → ℝ) :
    choquet v φ < Uf (core v) v φ ↔ (φ 0 ≠ φ 1 ∧ φ 1 ≠ φ 2 ∧ φ 0 ≠ φ 2) := by
  obtain ⟨i, j, k, h, h1, h2⟩ := sorted hv φ
  rw [Uf_eq_s2 hv hs, (choquet_layer hv h h1 h2).1, distinct_iff h φ]
  constructor
  · intro hlt
    have n1 : φ j ≠ φ k := by
      intro e
      have d := d_n1 (v := v) h φ
      rw [e, sub_self, zero_mul] at d
      have := s2_le (v := v) (φ := φ) (mem_T3'.2 h) (mem_T3'.2 h.p1) (triple_ne1 h).symm
      rw [show yv v φ (i, k, j) = yv v φ (i, j, k) by linarith, max_self] at this
      linarith
    refine ⟨fun e => ?_, n1, fun e => n1 (le_antisymm (h1.trans e.le) h2)⟩
    have d := d_n2 (v := v) h φ
    rw [e, sub_self, zero_mul] at d
    have := s2_le (v := v) (φ := φ) (mem_T3'.2 h) (mem_T3'.2 h.p2) (triple_ne2 h).symm
    rw [show yv v φ (j, i, k) = yv v φ (i, j, k) by linarith, max_self] at this
    linarith
  · rintro ⟨n1, n2, _⟩
    have s1 : φ j < φ i := lt_of_le_of_ne h1 (Ne.symm n1)
    have s2' : φ k < φ j := lt_of_le_of_ne h2 (Ne.symm n2)
    obtain ⟨q, hq, e⟩ := exists_mem_eq_inf' P6_ne (fun q => max (yv v φ q.1) (yv v φ q.2))
    obtain ⟨t, t'⟩ := q
    obtain ⟨ht, ht', hne⟩ := mem_P6.1 hq
    unfold s2
    rw [e]
    by_cases et : t = (i, j, k)
    · have : t' ≠ (i, j, k) := fun e' => hne (et.trans e'.symm)
      exact (strict_min hv hs h s1 s2' ht' this).trans_le (le_max_right _ _)
    · exact (strict_min hv hs h s1 s2' ht et).trans_le (le_max_left _ _)

omit hv hs in
/-- **Theorem `amb:thm:three`, general strictly convex `v`** -/
theorem three_general (v : Finset (Fin 3) → ℝ) (hv : Capacity v) (hs : StrictConvex3 v) :
    -- `C = core(v)` is a hexagon whose vertices are the six marginal vectors
    (core v = convexHull ℝ (V6 v : Set (Fin 3 → ℝ)) ∧
      (core v).extremePoints ℝ = (V6 v : Set (Fin 3 → ℝ)) ∧ (V6 v).card = 6 ∧
      (∀ t ∈ T3, ∀ t' ∈ T3, mvec v t = mvec v t' → t = t') ∧
      Marg v 2 = (V6 v : Set (Fin 3 → ℝ))) ∧
    -- `CEU_v = min_C = L`
    (∀ φ, choquet v φ = -supp (core v) (-φ)) ∧ (∀ φ, Lf (core v) v φ = choquet v φ) ∧
    -- `U(φ)` is the second smallest of the six vertex values
    (∀ φ, Uf (core v) v φ = s2 v φ) ∧
    -- both lie in `J(C,v)`
    choquet v ∈ Jset (core v) v ∧ Uf (core v) v ∈ Jset (core v) v ∧
    -- every `I ∈ J(C,v)` satisfies `CEU_v ≤ I ≤ U`
    (∀ I ∈ Jset (core v) v, ∀ φ, choquet v φ ≤ I φ ∧ I φ ≤ Uf (core v) v φ) ∧
    -- `U(φ) > CEU_v(φ)` iff three distinct coordinates
    (∀ φ, choquet v φ < Uf (core v) v φ ↔ (φ 0 ≠ φ 1 ∧ φ 1 ≠ φ 2 ∧ φ 0 ≠ φ 2)) :=
  ⟨⟨core_eq hv hs, extreme_eq hv hs, card_V6 hv hs, fun t ht t' ht' e => mvec_inj hv hs ht ht' e,
      Marg_eq_V6 hv⟩,
    choquet_min hv hs, Lf_eq hv hs, Uf_eq_s2 hv hs, choquet_J hv hs, Uf_J hv hs,
    fun I hI φ => extremal hv hs hI φ, strict_iff hv hs⟩

end AmbThreeG

#print axioms AmbThreeG.three_general
#print axioms AmbThreeG.s2_spec
#print axioms AmbThreeG.choquet_layer
