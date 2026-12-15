import FanCheck

/-!
# Checks on a list of integer ray generators

* `good_split` : the two branches of a split give the parent branch;
* `listOK` : each listed vector generates a `KerLine` (hence, by the bridge, an extreme ray of a
  cell), certified by explicit combinations of the forms vanishing at it;
* `pairsOK` : no two listed vectors are positive multiples of each other;
* `zOK` : every listed vector has a sum `Z = X + Y` of one sign.
-/

set_option linter.all false

namespace FanO

variable {n : ℕ}

theorem good_split (listed : List (List ℤ)) (f : ℕ) (T1 N1 : List ℕ)
    (hz : Good n listed (f :: T1) N1) (hnz : Good n listed T1 (f :: N1)) : Good n listed T1 N1 := by
  intro p hp hT hN
  by_cases hf : ev ((rowsF n).getD f []) p = 0
  · exact hz p hp (by
      intro i hi; rcases List.mem_cons.1 hi with h | h
      · subst h; exact hf
      · exact hT i h) hN
  · exact hnz p hp hT (by
      intro i hi; rcases List.mem_cons.1 hi with h | h
      · subst h; exact hf
      · exact hN i h)

/-- certificate that `g` generates a kernel line: pivot `c`, row indices `idx` (all vanishing at
`g`), and for each `k`: `a0 e_c + Σ a_i row_i = d e_k` with `d ≠ 0` -/
def lineCert (n : ℕ) (H : List (List ℤ)) (g : List ℤ) (c : ℕ) (idx : List ℕ)
    (cs : List (ℤ × List ℤ × ℤ)) : Bool :=
  g.length == 2 * n && inKZ n g && g.getD c 0 != 0 && decide (c < 2 * n) &&
  idx.all (fun i => decide (i < H.length) && dz (H.getD i []) g == 0) &&
  (List.range (2 * n)).all (fun k => match cs[k]? with
     | some (a0, a, d) => d != 0 &&
         veqP (vadd (smul a0 (unitV (2 * n) c)) (lc a (idx.map (fun i => H.getD i []))))
           (smul d (unitV (2 * n) k))
     | none => false)

lemma ofZ_getD (g : List ℤ) (hg : g.length = 2 * n) (k : ℕ) (hk : k < 2 * n) :
    (cl (ofZ n g)).getD k 0 = ((g.getD k 0 : ℤ) : ℝ) := by
  rw [cl_ofZ g hg, getD_cast]

theorem lineCert_sound (H : List (List ℤ)) (hH : H = rowsF n) (g : List ℤ) (c : ℕ) (idx : List ℕ)
    (cs : List (ℤ × List ℤ × ℤ)) (h : lineCert n H g c idx cs = true) : KerLine (ofZ n g) := by
  subst hH
  simp only [lineCert, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, hK⟩, hgc⟩, hcN⟩, hidx⟩, hall⟩ := h
  have hidx' : ∀ i ∈ idx, i < (allForms n).length ∧ dz ((rowsF n).getD i []) g = 0 := by
    intro i hi
    have := List.all_eq_true.1 hidx i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨by simpa [rowsF] using this.1, this.2⟩
  refine ⟨(inKZ_iff g).1 hK, ?_, ?_⟩
  · intro h0
    apply hgc
    have e := ofZ_getD g hl c hcN
    rw [h0] at e
    have z0 : (cl (0 : Pt n)).getD c 0 = 0 := by
      by_cases hc : c < n
      · have := cl_getD_x (0 : Pt n) ⟨c, hc⟩; simpa using this
      · have := cl_getD_y (0 : Pt n) ⟨c - n, by omega⟩
        simp only [show n + (c - n) = c by omega] at this; simpa using this
    rw [z0] at e
    exact_mod_cast e.symm
  · intro d hd
    -- the vanishing rows vanish at d
    have hR : ∀ v ∈ idx.map (fun i => (rowsF n).getD i []), dq v (cl d) = 0 := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
      obtain ⟨hil, hiz⟩ := hidx' i hi
      have h1 : ((allForms n)[i]).val (ofZ n g) = 0 := by
        rw [← rowsF_getD_form i hil, ev_ofZ _ _ hl, hiz]; simp
      have := hd _ h1
      rw [← rowsF_getD_form i hil] at this
      exact this
    have hRg : ∀ v ∈ idx.map (fun i => (rowsF n).getD i []), dq v (cl (ofZ n g)) = 0 := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
      obtain ⟨hil, hiz⟩ := hidx' i hi
      have : ev ((rowsF n).getD i []) (ofZ n g) = 0 := by rw [ev_ofZ _ _ hl, hiz]; simp
      exact this
    have key : ∀ k < 2 * n, ((g.getD c 0 : ℤ) : ℝ) * (cl d).getD k 0 =
        (cl d).getD c 0 * ((g.getD k 0 : ℤ) : ℝ) := by
      intro k hk
      have := List.all_eq_true.1 hall k (List.mem_range.2 hk)
      cases hck : cs[k]? with
      | none => rw [hck] at this; simp at this
      | some q =>
        obtain ⟨a0, a, dd⟩ := q
        rw [hck] at this
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
        obtain ⟨hdd, he⟩ := this
        have eu := dq_veqP _ _ he (cl d)
        have el := dq_veqP _ _ he (cl (ofZ n g))
        rw [dq_vadd, dq_smul, dq_smul, dq_unitV _ _ hcN, dq_unitV _ _ hk, dq_lc _ _ _ hR] at eu
        rw [dq_vadd, dq_smul, dq_smul, dq_unitV _ _ hcN, dq_unitV _ _ hk, dq_lc _ _ _ hRg] at el
        rw [cl_ofZ g hl, getD_cast, getD_cast] at el
        have hd' : (dd : ℝ) ≠ 0 := by exact_mod_cast hdd
        have e2 : (dd : ℝ) * (((g.getD c 0 : ℤ) : ℝ) * (cl d).getD k 0
            - (cl d).getD c 0 * ((g.getD k 0 : ℤ) : ℝ)) = 0 := by
          linear_combination (-((g.getD c 0 : ℤ) : ℝ)) * eu + ((cl d).getD c 0) * el
        have := (mul_eq_zero.1 e2).resolve_left hd'
        linarith
    have hgc' : ((g.getD c 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hgc
    refine ⟨(cl d).getD c 0 / ((g.getD c 0 : ℤ) : ℝ), ?_⟩
    apply eq_smul_ofZ
    intro k hk
    field_simp
    linarith [key k hk]

/-- not a positive multiple: some product of coordinates is negative or some 2×2 minor is nonzero -/
def notPos (N : ℕ) (g h : List ℤ) : Bool :=
  (List.range N).any (fun k => decide (g.getD k 0 * h.getD k 0 < 0)) ||
  (List.range N).any (fun i => (List.range N).any (fun j =>
    g.getD i 0 * h.getD j 0 - g.getD j 0 * h.getD i 0 != 0))

def pairsOK (N : ℕ) : List (List ℤ) → Bool
  | [] => true
  | g :: gs => gs.all (fun h => notPos N g h) && pairsOK N gs


lemma notPos_sound (g h : List ℤ) (hg : g.length = 2 * n) (hh : h.length = 2 * n)
    (hc : notPos (2 * n) g h = true) : ¬ ∃ c : ℝ, 0 < c ∧ ofZ n g = c • ofZ n h := by
  rintro ⟨c, hc0, he⟩
  have co : ∀ k < 2 * n, ((g.getD k 0 : ℤ) : ℝ) = c * ((h.getD k 0 : ℤ) : ℝ) := by
    intro k hk
    rw [← ofZ_getD g hg k hk, he, cl_smul, getD_map0 _ 0 0 (by simp), ofZ_getD h hh k hk]
  simp only [notPos, Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hc
  rcases hc with ⟨k, hk, hneg⟩ | ⟨i, hi, j, hj, hm⟩
  · have : ((g.getD k 0 * h.getD k 0 : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
    push_cast at this
    rw [co k hk] at this
    nlinarith [sq_nonneg ((h.getD k 0 : ℤ) : ℝ)]
  · apply hm
    have : ((g.getD i 0 * h.getD j 0 - g.getD j 0 * h.getD i 0 : ℤ) : ℝ) = 0 := by
      push_cast; rw [co i hi, co j hj]; ring
    exact_mod_cast this

theorem pairsOK_sound (L : List (List ℤ)) (hl : L.all (fun g => g.length == 2 * n) = true)
    (h : pairsOK (2 * n) L = true) :
    L.Pairwise (fun g h => ¬ ∃ c : ℝ, 0 < c ∧ ofZ n g = c • ofZ n h) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hl
    simp only [pairsOK, Bool.and_eq_true] at h
    refine List.Pairwise.cons (fun h' hh' => ?_) (ih hl.2 h.2)
    have := List.all_eq_true.1 h.1 h' hh'
    have hl' := List.all_eq_true.1 hl.2 h' hh'
    simp only [beq_iff_eq] at hl'
    exact notPos_sound g h' hl.1 hl' this

/-- `Z = X + Y` of one sign -/
def zOK (n : ℕ) (g : List ℤ) : Bool :=
  (List.range n).all (fun i => decide (0 ≤ g.getD i 0 + g.getD (n + i) 0)) ||
  (List.range n).all (fun i => decide (g.getD i 0 + g.getD (n + i) 0 ≤ 0))

lemma zOK_sound (g : List ℤ) (h : zOK n g = true) (c : ℝ) (hc : 0 < c) :
    (∀ i, 0 ≤ (c • ofZ n g).1 i + (c • ofZ n g).2 i) ∨
    (∀ i, (c • ofZ n g).1 i + (c • ofZ n g).2 i ≤ 0) := by
  simp only [zOK, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rcases h with h | h
  · left; intro i
    have := h i i.isLt
    simp only [ofZ, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have : (0:ℝ) ≤ ((g.getD i 0 + g.getD (n + i) 0 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this
    nlinarith
  · right; intro i
    have := h i i.isLt
    simp only [ofZ, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have : ((g.getD i 0 + g.getD (n + i) 0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast this
    push_cast at this
    nlinarith

end FanO

namespace FanO

theorem listed_fanRay {n : ℕ} (H : List (List ℤ)) (hH : H = rowsF n) (L : List (List ℤ))
    (C : List (List ℤ × ℕ × List ℕ × List (ℤ × List ℤ × ℤ))) (hC : C.map (fun q => q.1) = L)
    (hok : C.all (fun q => lineCert n H q.1 q.2.1 q.2.2.1 q.2.2.2) = true) :
    ∀ g ∈ L, FanRay (ofZ n g) := by
  intro g hg
  rw [← hC] at hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
  exact kerLine_fanRay (lineCert_sound H hH _ _ _ _ (List.all_eq_true.1 hok q hq))

theorem zsign_of {n : ℕ} (L : List (List ℤ)) (hz : L.all (zOK n) = true)
    (hcomp : ∀ p : Pt n, FanRay p → ∃ g ∈ L, ∃ c : ℝ, 0 < c ∧ p = c • ofZ n g) :
    ∀ p : Pt n, FanRay p → (∀ i, 0 ≤ p.1 i + p.2 i) ∨ (∀ i, p.1 i + p.2 i ≤ 0) := by
  intro p hp
  obtain ⟨g, hg, c, hc, rfl⟩ := hcomp p hp
  exact zOK_sound g (List.all_eq_true.1 hz g hg) c hc

end FanO

namespace FanO

/-- cross check between two lists -/
def crossOK (N : ℕ) (l1 l2 : List (List ℤ)) : Bool := l1.all (fun g => l2.all (fun h => notPos N g h))

theorem crossOK_sound {n : ℕ} (l1 l2 : List (List ℤ)) (h1 : l1.all (fun g => g.length == 2 * n) = true)
    (h2 : l2.all (fun g => g.length == 2 * n) = true) (h : crossOK (2 * n) l1 l2 = true) :
    ∀ a ∈ l1, ∀ b ∈ l2, ¬ ∃ c : ℝ, 0 < c ∧ ofZ n a = c • ofZ n b := by
  intro a ha b hb
  have la := List.all_eq_true.1 h1 a ha
  have lb := List.all_eq_true.1 h2 b hb
  simp only [beq_iff_eq] at la lb
  exact notPos_sound a b la lb (List.all_eq_true.1 (List.all_eq_true.1 h a ha) b hb)

theorem cross_app {R : List ℤ → List ℤ → Prop} {l1 l2 l3 : List (List ℤ)}
    (h1 : ∀ a ∈ l1, ∀ b ∈ l3, R a b) (h2 : ∀ a ∈ l2, ∀ b ∈ l3, R a b) :
    ∀ a ∈ l1 ++ l2, ∀ b ∈ l3, R a b := by
  intro a ha b hb
  rcases List.mem_append.1 ha with h | h
  · exact h1 a h b hb
  · exact h2 a h b hb

theorem pw_app {R : List ℤ → List ℤ → Prop} {l1 l2 : List (List ℤ)} (h1 : l1.Pairwise R)
    (h2 : l2.Pairwise R) (h3 : ∀ a ∈ l1, ∀ b ∈ l2, R a b) : (l1 ++ l2).Pairwise R :=
  List.pairwise_append.2 ⟨h1, h2, h3⟩

end FanO
