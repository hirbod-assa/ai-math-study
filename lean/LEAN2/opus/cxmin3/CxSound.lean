/-
CxSound (opus/cxmin3): the dual check, the success and failure certificates and their
soundness theorems `scert_sound`, `fcert_sound`.
-/
import CxCert

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace CxMin3
open CxRest CxMin

/-! ### Basic facts about the law -/

lemma uL_eq (l : List ℕ) : F3 l = fun _ : Fin 3 => unifM (fun j : Fin l.length => ((l.get j : ℕ) : ℝ)) :=
  rfl

lemma uL_prob {l : List ℕ} (hl : l ≠ []) : IsProbabilityMeasure (uL l) :=
  isProb_avg (by simpa using hl) _

lemma uL_int {l : List ℕ} (hl : l ≠ []) (f : ℝ → ℝ) : Integrable f (uL l) :=
  integrable_avg (by simpa using hl) _ f

lemma uL_inj {l : List ℕ} (hnd : l.Nodup) :
    Function.Injective (fun j : Fin l.length => ((l.get j : ℕ) : ℝ)) := by
  intro a b h
  have h' : ((l.get a : ℕ) : ℝ) = ((l.get b : ℕ) : ℝ) := h
  exact (List.Nodup.get_inj_iff hnd).1 (by exact_mod_cast h')

/-! ### The dual check -/

/-- v_i + v_j + v_m ≤ g(x_i + x_j + x_m) for all index triples i ≤ j ≤ m -/
def dualOK (l : List ℕ) (g : ℤ → ℤ) (v : List ℤ) : Bool :=
  (v.length == l.length) &&
  (List.range l.length).all fun i => (List.range' i (l.length - i)).all fun j =>
    (List.range' j (l.length - j)).all fun m =>
      decide (v.getD i 0 + v.getD j 0 + v.getD m 0 ≤
        g ((l.getD i 0 : ℤ) + (l.getD j 0 : ℤ) + (l.getD m 0 : ℤ)))

lemma dualOK_sorted {l : List ℕ} {g : ℤ → ℤ} {v : List ℤ} (h : dualOK l g v = true)
    {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (hm : m < l.length) :
    v.getD i 0 + v.getD j 0 + v.getD m 0 ≤
      g ((l.getD i 0 : ℤ) + (l.getD j 0 : ℤ) + (l.getD m 0 : ℤ)) := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_range',
    decide_eq_true_eq] at h
  exact h.2 i (by omega) j ⟨j - i, by omega, by omega⟩ m ⟨m - j, by omega, by omega⟩

lemma dualOK_all {l : List ℕ} {g : ℤ → ℤ} {v : List ℤ} (h : dualOK l g v = true)
    {i j m : ℕ} (hi : i < l.length) (hj : j < l.length) (hm : m < l.length) :
    v.getD i 0 + v.getD j 0 + v.getD m 0 ≤
      g ((l.getD i 0 : ℤ) + (l.getD j 0 : ℤ) + (l.getD m 0 : ℤ)) := by
  -- permutation invariance of both sides
  have P : ∀ a b c : ℕ, a < l.length → b < l.length → c < l.length →
      (v.getD a 0 + v.getD b 0 + v.getD c 0 ≤
        g ((l.getD a 0 : ℤ) + (l.getD b 0 : ℤ) + (l.getD c 0 : ℤ))) →
      (v.getD b 0 + v.getD a 0 + v.getD c 0 ≤
        g ((l.getD b 0 : ℤ) + (l.getD a 0 : ℤ) + (l.getD c 0 : ℤ))) ∧
      (v.getD a 0 + v.getD c 0 + v.getD b 0 ≤
        g ((l.getD a 0 : ℤ) + (l.getD c 0 : ℤ) + (l.getD b 0 : ℤ))) := by
    intro a b c _ _ _ hh
    constructor
    · have e1 : v.getD b 0 + v.getD a 0 + v.getD c 0 = v.getD a 0 + v.getD b 0 + v.getD c 0 := by ring
      have e2 : (l.getD b 0 : ℤ) + (l.getD a 0 : ℤ) + (l.getD c 0 : ℤ) =
          (l.getD a 0 : ℤ) + (l.getD b 0 : ℤ) + (l.getD c 0 : ℤ) := by ring
      rw [e1, e2]; exact hh
    · have e1 : v.getD a 0 + v.getD c 0 + v.getD b 0 = v.getD a 0 + v.getD b 0 + v.getD c 0 := by ring
      have e2 : (l.getD a 0 : ℤ) + (l.getD c 0 : ℤ) + (l.getD b 0 : ℤ) =
          (l.getD a 0 : ℤ) + (l.getD b 0 : ℤ) + (l.getD c 0 : ℤ) := by ring
      rw [e1, e2]; exact hh
  rcases le_total i j with h1 | h1 <;> rcases le_total j m with h2 | h2 <;>
    rcases le_total i m with h3 | h3
  · exact dualOK_sorted h h1 h2 hm
  · exact dualOK_sorted h h1 h2 hm
  · -- i ≤ j, m ≤ j, i ≤ m : sorted (i, m, j)
    exact (P i m j hi hm hj (dualOK_sorted h h3 h2 hj)).2
  · -- m ≤ i ≤ j : sorted (m, i, j)
    have s := dualOK_sorted h h3 h1 hj
    have s1 := (P m i j hm hi hj s).1
    exact (P i m j hi hm hj s1).2
  · -- j ≤ i ≤ m : sorted (j, i, m)
    exact (P j i m hj hi hm (dualOK_sorted h h1 h3 hm)).1
  · -- j ≤ i, j ≤ m, m ≤ i : sorted (j, m, i)
    have s := dualOK_sorted h h2 h3 hi
    have s1 := (P j m i hj hm hi s).2
    exact (P j i m hj hi hm s1).1
  · -- j ≤ i, m ≤ j : sorted (m, j, i)
    have s := dualOK_sorted h h2 h1 hi
    have s1 := (P m j i hm hj hi s).1
    have s2 := (P j m i hj hm hi s1).2
    exact (P j i m hj hi hm s2).1
  · have s := dualOK_sorted h h2 h1 hi
    have s1 := (P m j i hm hj hi s).1
    have s2 := (P j m i hj hm hi s1).2
    exact (P j i m hj hi hm s2).1

/-- the dual lower bound: for every coupling π', 3·mean(v) ≤ ∫ G(Σ y) dπ' -/
theorem dual_lower {l : List ℕ} (hnd : l.Nodup) (hl : l ≠ []) {g : ℤ → ℤ} {v : List ℤ}
    (h : dualOK l g v = true) (G : ℝ → ℝ) (hG : ∀ s : ℤ, ((g s : ℤ) : ℝ) ≤ G s)
    {π' : Measure (Fin 3 → ℝ)} (hπ' : π' ∈ Coup (F3 l))
    (hint : Integrable (fun y : Fin 3 → ℝ => G (∑ i, y i)) π') :
    3 * ((l.length : ℝ)⁻¹ * (v.sum : ℝ)) ≤ ∫ y, G (∑ i, y i) ∂π' := by
  have hk : l.length ≠ 0 := by simpa using hl
  have hv : v.length = l.length := by
    simp only [dualOK, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  have key := dual_bound hk (fun j : Fin l.length => ((l.get j : ℕ) : ℝ)) (uL_inj hnd)
    (fun j => ((v.getD j 0 : ℤ) : ℝ)) (fun y => G (∑ i, y i)) hπ' hint
    (fun j1 j2 j3 => by
      have := dualOK_all h j1.2 j2.2 j3.2
      have hgd : ∀ j : Fin l.length, l.getD j 0 = l.get j := fun j => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
      rw [hgd, hgd, hgd] at this
      have h2 := hG ((l.get j1 : ℤ) + (l.get j2 : ℤ) + (l.get j3 : ℤ))
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h3 : ((v.getD j1 0 + v.getD j2 0 + v.getD j3 0 : ℤ) : ℝ) ≤
          ((g ((l.get j1 : ℤ) + (l.get j2 : ℤ) + (l.get j3 : ℤ)) : ℤ) : ℝ) := by
        exact_mod_cast this
      push_cast at h2 h3
      linarith)
  have hs : ∑ j : Fin l.length, ((v.getD j 0 : ℤ) : ℝ) = ((v.sum : ℤ) : ℝ) := by
    rw [← List.sum_ofFn, Int.cast_list_sum]
    congr 1
    apply List.ext_getElem (by simp [hv])
    intro n h1 h2
    have hn : n < v.length := by simpa [hv] using h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  rw [hs] at key
  exact key

/-! ### Small list lemmas over ℝ -/

lemma lsum_mul_left {β : Type*} (L : List β) (c : ℝ) (f : β → ℝ) :
    (L.map fun e => c * f e).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simp [ih, mul_add]

lemma lsum_le {β : Type*} (L : List β) (f g : β → ℝ) (h : ∀ e ∈ L, f e ≤ g e) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h e List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem e hx))

/-! ### Stop-loss transforms of integer sums are affine between integers -/

lemma hinge_interp (s j : ℤ) (t : ℝ) (h1 : (j : ℝ) ≤ t) (h2 : t ≤ j + 1) :
    max ((s : ℝ) - t) 0 =
      ((j : ℝ) + 1 - t) * max ((s : ℝ) - j) 0 + (t - j) * max ((s : ℝ) - ((j : ℝ) + 1)) 0 := by
  rcases le_or_gt s j with h | h
  · have hs : (s : ℝ) ≤ j := by exact_mod_cast h
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · have h' : j + 1 ≤ s := h
    have hs : (j : ℝ) + 1 ≤ s := by exact_mod_cast h'
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

lemma ae_intsum {l : List ℕ} {π' : Measure (Fin 3 → ℝ)} (hπ' : π' ∈ Coup (F3 l)) :
    ∀ᵐ y ∂π', ∃ s : ℤ, ∑ i, y i = (s : ℝ) := by
  filter_upwards [ae_atoms (fun j : Fin l.length => ((l.get j : ℕ) : ℝ)) hπ'] with y hy
  obtain ⟨j0, h0⟩ := hy 0
  obtain ⟨j1, h1⟩ := hy 1
  obtain ⟨j2, h2⟩ := hy 2
  refine ⟨(l.get j0 : ℤ) + (l.get j1 : ℤ) + (l.get j2 : ℤ), ?_⟩
  rw [Fin.sum_univ_three, ← h0, ← h1, ← h2]
  push_cast; ring

lemma hF3 {l : List ℕ} (hl : l ≠ []) : ∀ i, Integrable (id : ℝ → ℝ) (F3 l i) :=
  fun _ => uL_int hl id

lemma stop_interp {l : List ℕ} (hl : l ≠ []) {π' : Measure (Fin 3 → ℝ)} (hπ' : π' ∈ Coup (F3 l))
    (j : ℤ) (t : ℝ) (h1 : (j : ℝ) ≤ t) (h2 : t ≤ j + 1) :
    stop π' t = ((j : ℝ) + 1 - t) * stop π' j + (t - j) * stop π' ((j : ℝ) + 1) := by
  have := hπ'.1
  have i1 := (integrable_stop_fun hπ' (hF3 hl) (j : ℝ)).const_mul ((j : ℝ) + 1 - t)
  have i2 := (integrable_stop_fun hπ' (hF3 hl) ((j : ℝ) + 1)).const_mul (t - j)
  unfold stop
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_congr_ae ?_
  filter_upwards [ae_intsum hπ'] with y hy
  obtain ⟨s, hs⟩ := hy
  rw [hs]
  exact hinge_interp s j t h1 h2

/-- integer levels suffice -/
theorem stop_le_of_int {l : List ℕ} (hl : l ≠ []) {π π' : Measure (Fin 3 → ℝ)}
    (hπ : π ∈ Coup (F3 l)) (hπ' : π' ∈ Coup (F3 l)) (h : ∀ j : ℤ, stop π j ≤ stop π' j)
    (t : ℝ) : stop π t ≤ stop π' t := by
  set j := ⌊t⌋
  have h1 : (j : ℝ) ≤ t := Int.floor_le t
  have h2 : t ≤ j + 1 := (Int.lt_floor_add_one t).le
  rw [stop_interp hl hπ j t h1 h2, stop_interp hl hπ' j t h1 h2]
  have a := h j
  have b := h (j + 1)
  push_cast at b
  have c1 : 0 ≤ (j : ℝ) + 1 - t := by linarith
  have c2 : 0 ≤ t - j := by linarith
  nlinarith [mul_le_mul_of_nonneg_left a c1, mul_le_mul_of_nonneg_left b c2]

/-! ### Success certificates -/

structure SCert where
  atoms : List ℕ
  coup : List Ent
  lo : ℕ
  hi : ℕ
  levels : List (ℕ × ℕ × List ℤ)

/-- N_t = Σ_e w_e (s_e - t)_+ (integer) -/
def nval (C : List Ent) (t : ℤ) : ℤ := (C.map fun e => (e.1 : ℤ) * max ((esum e : ℤ) - t) 0).sum

def levelOK (l : List ℕ) (C : List Ent) (L : ℕ × ℕ × List ℤ) : Bool :=
  decide (0 < L.2.1) &&
  dualOK l (fun s => (L.2.1 : ℤ) * max (s - (L.1 : ℤ)) 0) L.2.2 &&
  decide ((l.length : ℤ) * (L.2.1 : ℤ) * nval C L.1 ≤ 3 * (wt C : ℤ) * L.2.2.sum)

def scheck (c : SCert) : Bool :=
  decide (c.atoms ≠ []) && decide c.atoms.Nodup && coupOK c.atoms c.coup &&
  c.coup.all (fun e => decide (c.lo ≤ esum e + 1 ∧ esum e ≤ c.hi + 1)) &&
  (List.range' c.lo (c.hi + 1 - c.lo)).all
    (fun t => c.levels.any fun L => (L.1 == t) && levelOK c.atoms c.coup L)

lemma stop_cmeas' (C : List Ent) (hW : 0 < wt C) (t : ℤ) :
    stop (cmeas C) t = ((wt C : ℕ) : ℝ)⁻¹ * ((nval C t : ℤ) : ℝ) := by
  rw [stop_cmeas, nval, Int.cast_list_sum, List.map_map]
  have : (C.map fun e : Ent => (e.1 : ℝ) * (3 * max ((esum e : ℝ) - (t : ℝ)) 0)) =
      C.map fun e => 3 * ((Int.cast ∘ fun e : Ent => (e.1 : ℤ) * max ((esum e : ℤ) - t) 0) e) :=
    List.map_congr_left fun e _ => by simp only [Function.comp]; push_cast; ring
  rw [this, lsum_mul_left]
  push_cast
  ring

lemma coupOK_wt {l : List ℕ} {C : List Ent} (h : coupOK l C = true) : 0 < wt C := by
  simp only [coupOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem level_bound {l : List ℕ} (hnd : l.Nodup) (hl : l ≠ []) {C : List Ent}
    (hC : coupOK l C = true) {L : ℕ × ℕ × List ℤ} (hL : levelOK l C L = true)
    {π' : Measure (Fin 3 → ℝ)} (hπ' : π' ∈ Coup (F3 l)) :
    stop (cmeas C) (L.1 : ℤ) ≤ stop π' (L.1 : ℤ) := by
  obtain ⟨t, D, v⟩ := L
  simp only [levelOK, Bool.and_eq_true, decide_eq_true_eq] at hL
  obtain ⟨⟨hD, hdual⟩, hval⟩ := hL
  have := hπ'.1
  have hW := coupOK_wt hC
  have low := dual_lower hnd hl hdual (fun s => (D : ℝ) * max (s - (t : ℝ)) 0)
    (fun s => by push_cast; exact le_refl _) hπ'
    ((integrable_stop_fun hπ' (hF3 hl) (t : ℝ)).const_mul (D : ℝ))
  rw [integral_const_mul] at low
  change 3 * ((l.length : ℝ)⁻¹ * (v.sum : ℝ)) ≤ (D : ℝ) * stop π' (t : ℝ) at low
  rw [stop_cmeas' C hW]
  push_cast
  have hk : (0 : ℝ) < l.length := by
    have : l.length ≠ 0 := by simpa using hl
    exact_mod_cast Nat.pos_of_ne_zero this
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hW' : (0 : ℝ) < wt C := by exact_mod_cast hW
  have hv : (l.length : ℝ) * D * (nval C t : ℝ) ≤ 3 * (wt C : ℝ) * (v.sum : ℝ) := by
    exact_mod_cast hval
  set N := (nval C t : ℝ)
  set S := stop π' (t : ℝ)
  set V := (v.sum : ℝ)
  -- N / W ≤ 3V/(kD) ≤ S
  have e1 : 3 * V ≤ (l.length : ℝ) * D * S := by
    have := mul_le_mul_of_nonneg_left low hk.le
    rw [← mul_assoc, mul_comm (l.length : ℝ) 3, mul_assoc, ← mul_assoc (l.length : ℝ),
      mul_inv_cancel₀ hk.ne', one_mul] at this
    linarith
  rw [inv_mul_le_iff₀ hW']
  have : (l.length : ℝ) * D * N ≤ (l.length : ℝ) * D * ((wt C : ℝ) * S) := by
    nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma mean_minus {l : List ℕ} (hl : l ≠ []) {π : Measure (Fin 3 → ℝ)} (hπ : π ∈ Coup (F3 l))
    (t : ℝ) : ∫ y, ((∑ i, y i) - t) ∂π = mean (F3 l) - t := by
  haveI := hπ.1
  rw [integral_sub (integrable_finsetSum _ (fun i _ => integrable_coord hπ (hF3 hl) i))
    (integrable_const t), integral_sum_coord hπ (hF3 hl), integral_const]
  simp [mean]

theorem scheck_int {c : SCert} (h : scheck c = true) {π' : Measure (Fin 3 → ℝ)}
    (hπ' : π' ∈ Coup (F3 c.atoms)) (t : ℤ) :
    stop (cmeas c.coup) t ≤ stop π' t := by
  simp only [scheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq, List.mem_range'] at h
  obtain ⟨⟨⟨⟨hl, hnd⟩, hC⟩, hrange⟩, hlev⟩ := h
  have hmem := cmeas_mem hnd hC
  have := hπ'.1
  haveI := hmem.1
  have hW := coupOK_wt hC
  by_cases hlo : t < c.lo
  · -- every scenario sum is ≥ t: stop = mean - t
    have hge : ∀ e ∈ c.coup, (t : ℝ) ≤ esum e := by
      intro e he
      have := (hrange e he).1
      have : t ≤ (esum e : ℤ) := by omega
      exact_mod_cast this
    have e1 : stop (cmeas c.coup) t = ∫ y, ((∑ i, y i) - t) ∂(cmeas c.coup) := by
      unfold stop
      rw [integral_cmeas, integral_cmeas]
      congr 2
      refine List.map_congr_left fun e he => ?_
      simp only [sum_shv]
      rw [max_eq_left (by linarith [hge e he])]
    rw [e1, mean_minus hl hmem]
    exact stop_ge_lin hπ' (hF3 hl) t
  by_cases hhi : (c.hi : ℤ) < t
  · have hle : ∀ e ∈ c.coup, (esum e : ℝ) ≤ t := by
      intro e he
      have := (hrange e he).2
      have : (esum e : ℤ) ≤ t := by omega
      exact_mod_cast this
    have e1 : stop (cmeas c.coup) t = 0 := by
      unfold stop
      rw [integral_cmeas]
      have : (c.coup.map fun e : Ent => (e.1 : ℝ) * ∑ r, max ((∑ i, shv e r i) - t) 0) =
          c.coup.map fun _ => (0 : ℝ) := List.map_congr_left fun e he => by
        simp only [sum_shv]
        rw [max_eq_right (by linarith [hle e he])]
        simp
      rw [this]
      simp
    rw [e1]
    exact stop_nonneg _ _
  push Not at hlo hhi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = (n : ℤ) := ⟨t.toNat, by omega⟩
  obtain ⟨L, hL, hLt, hLok⟩ := hlev n ⟨n - c.lo, by omega, by omega⟩
  have := level_bound hnd hl hC hLok hπ'
  rw [hLt] at this
  exact_mod_cast this

/-- soundness of the success check: a cx-minimum exists -/
theorem scert_sound {c : SCert} (h : scheck c = true) : ∃ π, IsCxMinimum (F3 c.atoms) π := by
  have h' := h
  simp only [scheck, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨hl, hnd⟩, hC⟩, _⟩, _⟩ := h'
  haveI : ∀ i, IsProbabilityMeasure (F3 c.atoms i) := fun _ => uL_prob hl
  have hmem := cmeas_mem hnd hC
  refine (exists_cxMin_iff (F3 c.atoms) (hF3 hl)).2 ⟨cmeas c.coup, hmem, fun t => ?_⟩
  refine le_antisymm ?_ (mm_le_stop hmem t)
  apply le_csInf ⟨_, Set.mem_image_of_mem _ hmem⟩
  rintro _ ⟨π', hπ', rfl⟩
  exact stop_le_of_int hl hmem hπ' (fun j => scheck_int h hπ' j) t

/-! ### Failure certificates -/

structure FCert where
  atoms : List ℕ
  ups : List (ℕ × List Ent)
  lam : List ℕ
  v : List ℤ

/-- the combined hinge Σ_r c_r (s - t_r)_+ -/
def gF (Q : List ((ℕ × List Ent) × ℕ)) (s : ℤ) : ℤ :=
  (Q.map fun q => (q.2 : ℤ) * max (s - (q.1.1 : ℤ)) 0).sum

def fcheck (c : FCert) (W : ℕ) : Bool :=
  decide (c.atoms ≠ []) && decide c.atoms.Nodup &&
  c.ups.all (fun u => coupOK c.atoms u.2 && (wt u.2 == W)) &&
  dualOK c.atoms (gF (c.ups.zip c.lam)) c.v &&
  decide ((c.atoms.length : ℤ) * ((c.ups.zip c.lam).map fun q => (q.2 : ℤ) * nval q.1.2 q.1.1).sum
    < 3 * (W : ℤ) * c.v.sum)

lemma integral_gF {l : List ℕ} (hl : l ≠ []) {π : Measure (Fin 3 → ℝ)} [IsProbabilityMeasure π]
    (hπ : π ∈ Coup (F3 l)) (Q : List ((ℕ × List Ent) × ℕ)) :
    Integrable (fun y : Fin 3 → ℝ =>
      (Q.map fun q => (q.2 : ℝ) * max ((∑ i, y i) - (q.1.1 : ℝ)) 0).sum) π ∧
    ∫ y, (Q.map fun q => (q.2 : ℝ) * max ((∑ i, y i) - (q.1.1 : ℝ)) 0).sum ∂π =
      (Q.map fun q => (q.2 : ℝ) * stop π (q.1.1 : ℝ)).sum := by
  induction Q with
  | nil => simp
  | cons q Q ih =>
    simp only [List.map_cons, List.sum_cons]
    have i1 := (integrable_stop_fun hπ (hF3 hl) (q.1.1 : ℝ)).const_mul (q.2 : ℝ)
    refine ⟨i1.add ih.1, ?_⟩
    rw [integral_add i1 ih.1, integral_const_mul, ih.2]
    rfl

/-- soundness of the failure check: no cx-minimum -/
theorem fcert_sound {c : FCert} {W : ℕ} (h : fcheck c W = true) :
    ¬ ∃ π, IsCxMinimum (F3 c.atoms) π := by
  rintro ⟨π, hmin⟩
  simp only [fcheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hl, hnd⟩, hups⟩, hdual⟩, hval⟩ := h
  have hπ := hmin.1
  haveI := hπ.1
  set Q := c.ups.zip c.lam
  have hQ : ∀ q ∈ Q, q.1 ∈ c.ups := fun q hq => (List.of_mem_zip hq).1
  have hk : (0 : ℝ) < c.atoms.length := by
    have : c.atoms.length ≠ 0 := by simpa using hl
    exact_mod_cast Nat.pos_of_ne_zero this
  have hW : 0 < W := by
    rcases hQ0 : Q with _ | ⟨q, Q'⟩
    · rw [hQ0] at hval; simp at hval
      have : (0 : ℤ) < c.v.sum * (3 * W) := by linarith
      by_contra hW0
      have : W = 0 := by omega
      subst this; simp at hval
    · have hq : q ∈ Q := by rw [hQ0]; exact List.mem_cons_self
      have := hups q.1 (hQ q hq)
      rw [← this.2]; exact coupOK_wt this.1
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  -- lower bound
  have low := dual_lower hnd hl hdual
    (fun s => (Q.map fun q => (q.2 : ℝ) * max (s - (q.1.1 : ℝ)) 0).sum)
    (fun s => by
      simp only [gF, Int.cast_list_sum, List.map_map]
      exact le_of_eq (congrArg List.sum (List.map_congr_left fun q _ => by
        simp only [Function.comp]; push_cast; rfl)))
    hπ (integral_gF hl hπ Q).1
  rw [(integral_gF hl hπ Q).2] at low
  -- upper bounds at each level
  have up : (Q.map fun q => (q.2 : ℝ) * stop π (q.1.1 : ℝ)).sum ≤
      (Q.map fun q => (q.2 : ℝ) * ((W : ℝ)⁻¹ * (nval q.1.2 q.1.1 : ℝ))).sum := by
    apply lsum_le
    intro q hq
    have hu := hups q.1 (hQ q hq)
    have hm := cmeas_mem hnd hu.1
    have := stop_le_of_cxMin (hF3 hl) hmin hm (q.1.1 : ℝ)
    have e := stop_cmeas' q.1.2 (coupOK_wt hu.1) (q.1.1 : ℤ)
    rw [hu.2] at e
    push_cast at e
    rw [e] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hv : (c.atoms.length : ℝ) * ((Q.map fun q => (q.2 : ℤ) * nval q.1.2 q.1.1).sum : ℝ) <
      3 * (W : ℝ) * (c.v.sum : ℝ) := by exact_mod_cast hval
  have e2 : (Q.map fun q => (q.2 : ℝ) * ((W : ℝ)⁻¹ * (nval q.1.2 q.1.1 : ℝ))).sum =
      (W : ℝ)⁻¹ * (((Q.map fun q => (q.2 : ℤ) * nval q.1.2 q.1.1).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map, ← lsum_mul_left]
    exact congrArg List.sum (List.map_congr_left fun q _ => by
      simp only [Function.comp]; push_cast; ring)
  rw [e2] at up
  set T := (((Q.map fun q => (q.2 : ℤ) * nval q.1.2 q.1.1).sum : ℤ) : ℝ)
  set V := (c.v.sum : ℝ)
  -- 3 V / k ≤ T / W  and  k T < 3 W V
  have a1 : 3 * V ≤ (c.atoms.length : ℝ) * ((W : ℝ)⁻¹ * T) := by
    have := mul_le_mul_of_nonneg_left (low.trans up) hk.le
    rw [← mul_assoc, mul_comm (c.atoms.length : ℝ) 3, mul_assoc, ← mul_assoc (c.atoms.length : ℝ),
      mul_inv_cancel₀ hk.ne', one_mul] at this
    exact this
  have a2 : 3 * V * W ≤ (c.atoms.length : ℝ) * T := by
    have := mul_le_mul_of_nonneg_right a1 hW'.le
    rw [show (c.atoms.length : ℝ) * ((W : ℝ)⁻¹ * T) * W = (c.atoms.length : ℝ) * T * ((W : ℝ)⁻¹ * W)
      by ring, inv_mul_cancel₀ hW'.ne', mul_one] at this
    exact this
  linarith

end CxMin3
