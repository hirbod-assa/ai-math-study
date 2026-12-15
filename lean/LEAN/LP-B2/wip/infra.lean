import Mathlib
open Finset

noncomputable section
namespace LPB2

variable {n : ℕ}

/-- closed simplex -/
def Δ (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ w, 0 ≤ x w) ∧ ∑ w, x w = 1}
/-- open (relative-interior) simplex -/
def S (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ w, 0 < x w) ∧ ∑ w, x w = 1}

/-- the direction `e_w - e_v` -/
def e (w v : Fin n) : Fin n → ℝ := Pi.single w 1 - Pi.single v 1

/-- `D_{wv} H (x)`: derivative of `H` along `e_w - e_v` at `x` -/
def D (H : (Fin n → ℝ) → ℝ) (w v : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => H (x + t • e w v)) 0

/-- `H` is `C^k` on the open simplex: it agrees on `S n` with a function that is `C^k`
on an open neighbourhood of `S n`. -/
def CkOnS (k : ℕ) (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ S n ⊆ U ∧
    ∃ G : (Fin n → ℝ) → ℝ, ContDiffOn ℝ k G U ∧ Set.EqOn H G (S n)

lemma sum_e (w v : Fin n) : ∑ u, e w v u = 0 := by
  simp [e, Finset.sum_sub_distrib]

lemma e_apply (w v u : Fin n) : e w v u = (if u = w then 1 else 0) - (if u = v then 1 else 0) := by
  simp [e, Pi.single_apply]

lemma e_self (w : Fin n) : e w w = 0 := by simp [e]

lemma e_sub (w v z : Fin n) : e w v = e w z - e v z := by
  simp [e]

/-- points of `S` near `x` along a zero-sum direction -/
lemma eventually_mem_S {x d : Fin n → ℝ} (hx : x ∈ S n) (hd : ∑ u, d u = 0) (s : ℝ)
    (hs : x + s • d ∈ S n) : ∀ᶠ t in nhds s, x + t • d ∈ S n := by
  have hpos : ∀ u, ∀ᶠ t in nhds s, 0 < x u + t * d u := by
    intro u
    have hc : Continuous (fun t : ℝ => x u + t * d u) := by fun_prop
    have h0 : 0 < x u + s * d u := by simpa using hs.1 u
    exact hc.continuousAt.eventually (lt_mem_nhds h0)
  filter_upwards [Filter.eventually_all.mpr hpos] with t ht
  refine ⟨fun u => by simpa using ht u, ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hd, hx.2]

lemma mem_S_line {x : Fin n → ℝ} (hx : x ∈ S n) (d : Fin n → ℝ) (hd : ∑ u, d u = 0) :
    ∀ᶠ t in nhds (0:ℝ), x + t • d ∈ S n :=
  eventually_mem_S hx hd 0 (by simpa using hx)

/-- On `S`, `D` is the Fréchet derivative of any `C^1` extension. -/
lemma D_eq_fderiv {H G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hG : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) (w v : Fin n) {x : Fin n → ℝ}
    (hx : x ∈ S n) : D H w v x = fderiv ℝ G x (e w v) := by
  have hGx : DifferentiableAt ℝ G x := hG.differentiableAt (hU.mem_nhds (hSU hx))
  have hline : HasDerivAt (fun t : ℝ => x + t • e w v) (e w v) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e w v)).const_add x
  have h1 : HasDerivAt (fun t : ℝ => G (x + t • e w v)) (fderiv ℝ G x (e w v)) 0 := by
    have hx0 : x + (0:ℝ) • e w v = x := by simp
    have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • e w v) := by rw [hx0]; exact hGx.hasFDerivAt
    exact hG0.comp_hasDerivAt (0:ℝ) hline
  have h2 : (fun t : ℝ => H (x + t • e w v)) =ᶠ[nhds 0] (fun t => G (x + t • e w v)) := by
    filter_upwards [mem_S_line hx (e w v) (sum_e w v)] with t ht
    exact hHG ht
  unfold D
  rw [h2.deriv_eq]; exact h1.deriv


/-! ### Points of the open simplex with prescribed coordinates -/

/-- prescribe the coordinates in `P` by `f`, spread the remaining mass equally on the rest -/
def fill (P : Finset (Fin n)) (f : Fin n → ℝ) : Fin n → ℝ :=
  fun u => if u ∈ P then f u else (1 - ∑ p ∈ P, f p) / ((n : ℝ) - P.card)

lemma fill_apply_of_mem {P : Finset (Fin n)} {f : Fin n → ℝ} {u : Fin n} (hu : u ∈ P) :
    fill P f u = f u := by simp [fill, hu]

lemma fill_mem {P : Finset (Fin n)} {f : Fin n → ℝ} (hcard : P.card < n)
    (hpos : ∀ p ∈ P, 0 < f p) (hsum : ∑ p ∈ P, f p < 1) : fill P f ∈ S n := by
  have hden : (0:ℝ) < (n:ℝ) - P.card := by
    have : (P.card : ℝ) < n := by exact_mod_cast hcard
    linarith
  refine ⟨fun u => ?_, ?_⟩
  · by_cases hu : u ∈ P
    · rw [fill_apply_of_mem hu]; exact hpos u hu
    · simp only [fill, hu, ite_false]
      exact div_pos (by linarith) hden
  · rw [← Finset.sum_add_sum_compl P]
    have h1 : ∑ i ∈ P, fill P f i = ∑ i ∈ P, f i :=
      Finset.sum_congr rfl (fun i hi => fill_apply_of_mem hi)
    have h2 : ∑ i ∈ Pᶜ, fill P f i = ∑ i ∈ Pᶜ, (1 - ∑ p ∈ P, f p) / ((n : ℝ) - P.card) :=
      Finset.sum_congr rfl (fun i hi => by
        have : i ∉ P := Finset.mem_compl.mp hi
        simp [fill, this])
    rw [h1, h2, Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hcard.le]
    field_simp
    ring

lemma sum_lt_one {x : Fin n → ℝ} (hx : x ∈ S n) (P : Finset (Fin n)) (hP : P.card < n) :
    ∑ p ∈ P, x p < 1 := by
  have hne : (Pᶜ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Finset.card_compl P
    rw [h, Fintype.card_fin] at this
    simp at this; omega
  have hpos : 0 < ∑ p ∈ Pᶜ, x p := Finset.sum_pos (fun i _ => hx.1 i) hne
  have := Finset.sum_add_sum_compl P x
  rw [hx.2] at this
  linarith

lemma exists_not_mem (P : Finset (Fin n)) (hP : P.card < n) : ∃ k, k ∉ P := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin n)) ⊆ P := fun k _ => h k
  have := Finset.card_le_card this
  simp at this; omega

/-- two prescribed coordinates -/
def p2 (w z : Fin n) (a d : ℝ) : Fin n → ℝ := fill {w, z} (fun u => if u = w then a else d)

lemma p2_w (w z : Fin n) (a d : ℝ) : p2 w z a d w = a := by
  simp [p2, fill_apply_of_mem (Finset.mem_insert_self w {z})]
lemma p2_z {w z : Fin n} (h : w ≠ z) (a d : ℝ) : p2 w z a d z = d := by
  rw [p2, fill_apply_of_mem (by simp)]; simp [Ne.symm h]
lemma p2_mem (hn : 3 ≤ n) {w z : Fin n} (h : w ≠ z) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (had : a + d < 1) : p2 w z a d ∈ S n := by
  apply fill_mem
  · rw [Finset.card_pair h]; omega
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp [ha, hd, Ne.symm h]
  · rw [Finset.sum_pair h]; simp [Ne.symm h]; linarith

/-- three prescribed coordinates -/
def p3 (w k z : Fin n) (a c d : ℝ) : Fin n → ℝ :=
  fill {w, k, z} (fun u => if u = w then a else if u = k then c else d)

lemma p3_w (w k z : Fin n) (a c d : ℝ) : p3 w k z a c d w = a := by
  rw [p3, fill_apply_of_mem (by simp)]; simp
lemma p3_k {w k z : Fin n} (hkw : k ≠ w) (a c d : ℝ) : p3 w k z a c d k = c := by
  rw [p3, fill_apply_of_mem (by simp)]; simp [hkw]
lemma p3_z {w k z : Fin n} (hzw : z ≠ w) (hzk : z ≠ k) (a c d : ℝ) : p3 w k z a c d z = d := by
  rw [p3, fill_apply_of_mem (by simp)]; simp [hzw, hzk]
lemma p3_mem (hn : 4 ≤ n) {w k z : Fin n} (hkw : k ≠ w) (hzw : z ≠ w) (hzk : z ≠ k) {a c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hs : a + c + d < 1) : p3 w k z a c d ∈ S n := by
  have hwk : w ∉ ({k, z} : Finset (Fin n)) := by simp [Ne.symm hkw, Ne.symm hzw]
  have hcard : ({w, k, z} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem hwk, Finset.card_pair (Ne.symm hzk)]
  apply fill_mem
  · omega
  · intro p hp; simp at hp
    rcases hp with rfl | rfl | rfl
    · simp [ha]
    · simp [hkw, hc]
    · simp [hzw, hzk, hd]
  · rw [Finset.sum_insert hwk, Finset.sum_pair (Ne.symm hzk)]
    simp [hkw, hzw, hzk]; linarith


/-! ### The Sincov-type functional equation on the open simplex (pure algebra) -/

lemma pair_sum_lt_one (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : x ∈ S n) {w z : Fin n} (h : w ≠ z) :
    x w + x z < 1 := by
  have := sum_lt_one hx {w, z} (by rw [Finset.card_pair h]; omega)
  rwa [Finset.sum_pair h] at this

/-- **Algebraic core.** Let `n ≥ 4` and let `Df w v x` be defined for `x ∈ S n`, additive in the
sense `Df w v = Df w z - Df v z`, and such that `Df w v x` depends on `x` only through
`(x w, x v)`. Then `Df w v x = α w (x w) - α v (x v)` for some functions `α`. -/
theorem sincov (hn : 4 ≤ n) (Df : Fin n → Fin n → (Fin n → ℝ) → ℝ)
    (hlin : ∀ x ∈ S n, ∀ w v z, Df w v x = Df w z x - Df v z x)
    (hI : ∀ w v, w ≠ v → ∀ x ∈ S n, ∀ y ∈ S n, x w = y w → x v = y v → Df w v x = Df w v y) :
    ∃ α : Fin n → ℝ → ℝ, ∀ x ∈ S n, ∀ w v, Df w v x = α w (x w) - α v (x v) := by
  have hn3 : 3 ≤ n := by omega
  set z : Fin n := ⟨0, by omega⟩ with hz
  set k0 : Fin n := ⟨1, by omega⟩ with hk0
  have hk0z : k0 ≠ z := by simp [hz, hk0, Fin.ext_iff]
  have hself : ∀ x ∈ S n, ∀ w, Df w w x = 0 := by
    intro x hx w; have := hlin x hx w w z; linarith
  -- ε
  let ε : Fin n → ℝ → ℝ → ℝ := fun w a d => Df w z (p2 w z a d)
  have F3 : ∀ x ∈ S n, ∀ w, w ≠ z → Df w z x = ε w (x w) (x z) := by
    intro x hx w hw
    apply hI w z hw x hx _ (p2_mem hn3 hw (hx.1 w) (hx.1 z) (pair_sum_lt_one hn3 hx hw))
    · rw [p2_w]
    · rw [p2_z hw]
  have F2 : ∀ w k, w ≠ z → k ≠ w → k ≠ z → ∀ a c d d' : ℝ, 0 < a → 0 < c → 0 < d → 0 < d' →
      a + c + d < 1 → a + c + d' < 1 → ε w a d - ε w a d' = ε k c d - ε k c d' := by
    intro w k hwz hkw hkz a c d d' ha hc hd hd' h1 h2
    have hx := p3_mem hn hkw (Ne.symm hwz) (Ne.symm hkz) ha hc hd h1
    have hx' := p3_mem hn hkw (Ne.symm hwz) (Ne.symm hkz) ha hc hd' h2
    have e1 := F3 _ hx w hwz
    have e2 := F3 _ hx k hkz
    have e3 := F3 _ hx' w hwz
    have e4 := F3 _ hx' k hkz
    rw [p3_w, p3_z (Ne.symm hwz) (Ne.symm hkz)] at e1 e3
    rw [p3_k hkw, p3_z (Ne.symm hwz) (Ne.symm hkz)] at e2 e4
    have l1 := hlin _ hx w k z
    have l2 := hlin _ hx' w k z
    have i1 := hI w k (Ne.symm hkw) _ hx _ hx' (by rw [p3_w, p3_w]) (by rw [p3_k hkw, p3_k hkw])
    linarith
  have L : ∀ w w', w ≠ z → w' ≠ z → ∀ a a' d d' : ℝ, 0 < a → 0 < a' → 0 < d → 0 < d' →
      a + d < 1 → a + d' < 1 → a' + d < 1 → a' + d' < 1 →
      ε w a d - ε w a d' = ε w' a' d - ε w' a' d' := by
    intro w w' hwz hw'z a a' d d' ha ha' hd hd' h1 h2 h3 h4
    obtain ⟨k, hk⟩ := exists_not_mem ({w, w', z} : Finset (Fin n))
      (lt_of_le_of_lt (Finset.card_le_three) (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨hkw, hkw', hkz⟩ := hk
    set c := min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) / 2 with hc
    have hc0 : 0 < c := by
      simp only [hc]; apply half_pos
      exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    have m1 : min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) ≤ 1 - a - d :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have m2 : min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) ≤ 1 - a - d' :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have m3 : min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) ≤ 1 - a' - d :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have m4 : min (min (1 - a - d) (1 - a - d')) (min (1 - a' - d) (1 - a' - d')) ≤ 1 - a' - d' :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have r1 := F2 w k hwz hkw hkz a c d d' ha hc0 hd hd' (by linarith) (by linarith)
    have r2 := F2 w' k hw'z hkw' hkz a' c d d' ha' hc0 hd hd' (by linarith) (by linarith)
    linarith
  -- β
  let c0 : ℝ → ℝ := fun d => min (1 - d) (1/2) / 2
  have c0_pos : ∀ d, d < 1 → 0 < c0 d := fun d hd => half_pos (lt_min (by linarith) (by norm_num))
  have c0_le1 : ∀ d, d < 1 → c0 d + d < 1 := by
    intro d h
    have : min (1 - d) (1/2) ≤ 1 - d := min_le_left _ _
    show min (1 - d) (1/2) / 2 + d < 1
    have : 0 < min (1 - d) (1/2) := lt_min (by linarith) (by norm_num)
    linarith
  have c0_le2 : ∀ d, c0 d + 1/2 < 1 := by
    intro d
    have h2 : min (1 - d) (1/2) ≤ 1/2 := min_le_right _ _
    show min (1 - d) (1/2) / 2 + 1/2 < 1
    linarith
  let β : ℝ → ℝ := fun d => ε k0 (c0 d) d - ε k0 (c0 d) (1/2)
  have Lβ2 : ∀ w, w ≠ z → ∀ a d d' : ℝ, 0 < a → 0 < d → 0 < d' → a + d < 1 → a + d' < 1 →
      ε w a d - ε w a d' = β d - β d' := by
    intro w hwz a d d' ha hd hd' h1 h2
    set c := min (c0 d) (c0 d') with hc
    have hd1 : d < 1 := by linarith
    have hd1' : d' < 1 := by linarith
    have hc0 : 0 < c := lt_min (c0_pos d hd1) (c0_pos d' hd1')
    have hcd : c + d < 1 := by have := c0_le1 d hd1; have : c ≤ c0 d := min_le_left _ _; linarith
    have hcd' : c + d' < 1 := by have := c0_le1 d' hd1'; have : c ≤ c0 d' := min_le_right _ _; linarith
    have hch : c + 1/2 < 1 := by have := c0_le2 d; have : c ≤ c0 d := min_le_left _ _; linarith
    have r1 := L w k0 hwz hk0z a c d d' ha hc0 hd hd' h1 h2 hcd hcd'
    have r2 := L k0 k0 hk0z hk0z (c0 d) c d (1/2) (c0_pos d hd1) hc0 hd (by norm_num)
      (c0_le1 d hd1) (c0_le2 d) hcd hch
    have r3 := L k0 k0 hk0z hk0z (c0 d') c d' (1/2) (c0_pos d' hd1') hc0 hd' (by norm_num)
      (c0_le1 d' hd1') (c0_le2 d') hcd' hch
    show _ = (ε k0 (c0 d) d - ε k0 (c0 d) (1/2)) - (ε k0 (c0 d') d' - ε k0 (c0 d') (1/2))
    linarith
  -- α
  let α : Fin n → ℝ → ℝ := fun w a => if w = z then -β a else ε w a ((1 - a)/2) - β ((1 - a)/2)
  have Lα : ∀ x ∈ S n, ∀ w, Df w z x = α w (x w) - α z (x z) := by
    intro x hx w
    by_cases hwz : w = z
    · subst hwz; rw [hself x hx]; ring
    · have h1 := F3 x hx w hwz
      have hxw := hx.1 w
      have hs := pair_sum_lt_one hn3 hx hwz
      have hxz := hx.1 z
      have h2 := Lβ2 w hwz (x w) (x z) ((1 - x w)/2) hxw (hx.1 z) (by linarith) hs (by linarith)
      simp only [α, hwz, ite_true, ite_false]
      linarith
  refine ⟨α, fun x hx w v => ?_⟩
  rw [hlin x hx w v z, Lα x hx w, Lα x hx v]; ring


/-! ### Calculus part -/

lemma clm_decomp (L : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) (hh : ∑ u, h u = 0) (z : Fin n) :
    L h = ∑ w, h w * L (e w z) := by
  have h1 : h = ∑ w, h w • (Pi.single w (1:ℝ) : Fin n → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single h]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [← Pi.single_smul]; simp
  have h2 : ∑ w, h w * L (e w z) = ∑ w, h w * L (Pi.single w 1) - (∑ w, h w) * L (Pi.single z 1) := by
    simp only [e, map_sub, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [h2, hh, zero_mul, sub_zero]
  conv_lhs => rw [h1]
  simp [map_sum]

lemma coord_lt_one (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ S n) (w : Fin n) : x w < 1 := by
  have := sum_lt_one hx {w} (by simp; omega)
  simpa using this

lemma segment_mem {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    x + t • (y - x) ∈ S n := by
  refine ⟨fun u => ?_, ?_⟩
  · have h1 := hx.1 u; have h2 := hy.1 u
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have : x u + t * (y u - x u) = (1 - t) * x u + t * y u := by ring
    rw [this]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simpa using h1
    · have : 0 ≤ 1 - t := by linarith [ht.2]
      positivity
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx.2, hy.2]

/-- **Separability from a separable derivative.** If `H` is `C^1` on the open simplex and
`D_{wv} H (x) = α w (x w) - α v (x v)` on `S n`, then `H = ∑_w φ_w (x_w)` on `S n`, with
`φ_w' = α_w` on `(0,1)`. -/
theorem separable_of_D_separable (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hreg : CkOnS 1 H)
    (α : Fin n → ℝ → ℝ) (hα : ∀ x ∈ S n, ∀ w v, D H w v x = α w (x w) - α v (x v)) :
    ∃ φ : Fin n → ℝ → ℝ, (∀ w, ∀ a ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (φ w) (α w a) a) ∧
      ∀ x ∈ S n, H x = ∑ w, φ w (x w) := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  have hD : ∀ w v, ∀ x ∈ S n, D H w v x = fderiv ℝ G x (e w v) :=
    fun w v x hx => D_eq_fderiv hU hSU hGd hHG w v hx
  -- continuity of α
  have hcont : ∀ w, ContinuousOn (α w) (Set.Ioo 0 1) := by
    intro w
    apply continuousOn_of_forall_continuousAt
    intro a0 ha0
    obtain ⟨v, hv⟩ := exists_not_mem ({w} : Finset (Fin n)) (by simp; omega)
    obtain ⟨u, hu⟩ := exists_not_mem ({w, v} : Finset (Fin n))
      (lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_singleton] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have hvw : w ≠ v := Ne.symm hv
    set b := (1 - a0) / 2 with hb
    have hx0 : p2 w v a0 b ∈ S n := p2_mem hn hvw ha0.1 (by simp only [hb]; linarith [ha0.2])
      (by simp only [hb]; linarith [ha0.2])
    set x0 := p2 w v a0 b with hx0def
    let q : ℝ → (Fin n → ℝ) := fun a => x0 + (a - a0) • e w u
    have hq_cont : Continuous q := by fun_prop
    have hq0 : q a0 = x0 := by simp [q]
    have hqw : ∀ a, q a w = a := by
      intro a; simp [q, x0, p2_w, e_apply, Ne.symm hu.1]
    have hqv : ∀ a, q a v = b := by
      intro a; simp [q, x0, p2_z hvw, e_apply, hvw.symm, Ne.symm hu.2]
    have hqS : ∀ᶠ a in nhds a0, q a ∈ S n := by
      have ht : Filter.Tendsto (fun a : ℝ => a - a0) (nhds a0) (nhds 0) := by
        have : Filter.Tendsto (fun a : ℝ => a - a0) (nhds a0) (nhds (a0 - a0)) :=
          (continuous_id.sub continuous_const).continuousAt
        simpa using this
      exact ht.eventually (mem_S_line hx0 (e w u) (sum_e w u))
    have hF : ContinuousOn (fun x => fderiv ℝ G x (e w v)) U :=
      (hG.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    have hFa : ContinuousAt (fun a => fderiv ℝ G (q a) (e w v) + α v b) a0 := by
      apply ContinuousAt.add _ continuousAt_const
      have h1 : ContinuousAt (fun x => fderiv ℝ G x (e w v)) (q a0) := by
        rw [hq0]; exact hF.continuousAt (hU.mem_nhds (hSU hx0))
      exact h1.comp hq_cont.continuousAt
    apply hFa.congr
    filter_upwards [hqS] with a ha
    have := hα (q a) ha w v
    rw [hqw, hqv, hD w v _ ha] at this
    linarith
  -- antiderivatives
  let φ : Fin n → ℝ → ℝ := fun w a => ∫ s in (1/2:ℝ)..a, α w s
  have hφ : ∀ w, ∀ a ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (φ w) (α w a) a := by
    intro w a ha
    have hsub : Set.uIcc (1/2:ℝ) a ⊆ Set.Ioo 0 1 := by
      intro s hs
      rcases Set.mem_uIcc.mp hs with h | h
      · exact ⟨by linarith [h.1], by linarith [h.2, ha.2]⟩
      · exact ⟨by linarith [h.1, ha.1], by linarith [h.2]⟩
    exact intervalIntegral.integral_hasDerivAt_right ((hcont w).mono hsub).intervalIntegrable
      ((hcont w).stronglyMeasurableAtFilter isOpen_Ioo a ha)
      ((hcont w).continuousAt (isOpen_Ioo.mem_nhds ha))
  -- G - ∑ φ is constant on S
  let g : (Fin n → ℝ) → ℝ := fun x => G x - ∑ w, φ w (x w)
  have hgconst : ∀ x ∈ S n, ∀ y ∈ S n, g y = g x := by
    intro x hx y hy
    let c : ℝ → (Fin n → ℝ) := fun t => x + t • (y - x)
    have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun t => g (c t)) 0 t := by
      intro t ht
      have hp : c t ∈ S n := segment_mem hx hy ht
      have hline : HasDerivAt c (y - x) t := by
        have := ((hasDerivAt_id t).smul_const (y - x)).const_add x
        simpa only [id, one_smul] using this
      have h1 : HasDerivAt (fun t => G (c t)) (fderiv ℝ G (c t) (y - x)) t :=
        ((hGd.differentiableAt (hU.mem_nhds (hSU hp))).hasFDerivAt).comp_hasDerivAt t hline
      have h2 : ∀ w ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun t => φ w (c t w)) (α w (c t w) * (y w - x w)) t := by
        intro w _
        have hcw : HasDerivAt (fun t => c t w) (y w - x w) t := by
          have : HasDerivAt (fun t : ℝ => x w + t * (y w - x w)) (y w - x w) t := by
            simpa using ((hasDerivAt_id t).mul_const (y w - x w)).const_add (x w)
          simpa [c] using this
        have hmem : c t w ∈ Set.Ioo (0:ℝ) 1 := ⟨hp.1 w, coord_lt_one (by omega) hp w⟩
        exact (hφ w _ hmem).comp t hcw
      have h3 := h1.sub (HasDerivAt.fun_sum h2)
      have hval : fderiv ℝ G (c t) (y - x) - ∑ w, α w (c t w) * (y w - x w) = 0 := by
        have hz : ∑ u, (y - x) u = 0 := by
          simp [Finset.sum_sub_distrib, hx.2, hy.2]
        rw [clm_decomp _ (y - x) hz ⟨0, by omega⟩]
        have : ∀ w, (y - x) w * fderiv ℝ G (c t) (e w ⟨0, by omega⟩) =
            (y w - x w) * α w (c t w) - (y w - x w) * α ⟨0, by omega⟩ (c t ⟨0, by omega⟩) := by
          intro w
          rw [← hD w _ _ hp, hα _ hp]; simp [mul_sub]
        rw [Finset.sum_congr rfl (fun w _ => this w), Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hz' : ∑ w, (y w - x w) = 0 := by simpa using hz
        rw [hz', zero_mul, sub_zero, ← Finset.sum_sub_distrib]
        simp [mul_comm]
      rw [hval] at h3
      exact h3
    have hc := constant_of_has_deriv_right_zero (f := fun t => g (c t)) (a := 0) (b := 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 ⟨by norm_num, le_rfl⟩
    simpa [c] using hc
  -- conclusion
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 ∈ S n := ⟨p2 ⟨0, by omega⟩ ⟨1, by omega⟩ (1/3) (1/3),
    p2_mem hn (by simp [Fin.ext_iff]) (by norm_num) (by norm_num) (by norm_num)⟩
  set C := g x1
  let z0 : Fin n := ⟨0, by omega⟩
  refine ⟨fun w a => φ w a + if w = z0 then C else 0, fun w a ha => ?_, fun x hx => ?_⟩
  · exact (hφ w a ha).add_const _
  · rw [hHG hx]
    have := hgconst x1 hx1 x hx
    simp only [g] at this
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    simp only [C, g]
    linarith


/-! ### Theorem 2.25: analytic core -/

/-- the pairwise property (i′) of Theorem 2.25: `D_{wv} H (x)` depends on `x ∈ S` only
through `(x_w, x_v)` -/
def Pairwise' (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ w v, w ≠ v → ∀ x ∈ S n, ∀ y ∈ S n, x w = y w → x v = y v → D H w v x = D H w v y

/-- additive separability (ii) of Theorem 2.25 on the open simplex -/
def Separable (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ φ : Fin n → ℝ → ℝ, ∀ x ∈ S n, H x = ∑ w, φ w (x w)

/-- (i′) ⇒ (ii) for `n ≥ 4`, under `C^1` only (stronger than the paper's `C^3`; convexity unused). -/
theorem separable_of_pairwise (hn : 4 ≤ n) (H : (Fin n → ℝ) → ℝ) (hreg : CkOnS 1 H)
    (hP : Pairwise' H) : Separable H := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  have hD : ∀ w v, ∀ x ∈ S n, D H w v x = fderiv ℝ G x (e w v) :=
    fun w v x hx => D_eq_fderiv hU hSU hGd hHG w v hx
  have hlin : ∀ x ∈ S n, ∀ w v z, D H w v x = D H w z x - D H v z x := by
    intro x hx w v z
    rw [hD w v x hx, hD w z x hx, hD v z x hx, e_sub w v z, map_sub]
  obtain ⟨α, hα⟩ := sincov hn (D H) hlin hP
  obtain ⟨φ, -, hφ⟩ := separable_of_D_separable (by omega) H ⟨U, hU, hSU, G, hG, hHG⟩ α hα
  exact ⟨φ, hφ⟩

/-- (ii) ⇒ (i′), for every `n` and every `H` (no regularity needed). -/
theorem pairwise_of_separable (H : (Fin n → ℝ) → ℝ) (hsep : Separable H) : Pairwise' H := by
  obtain ⟨φ, hφ⟩ := hsep
  intro w v _ x hx y hy hxw hxv
  have hev : (fun t : ℝ => H (x + t • e w v)) =ᶠ[nhds 0]
      (fun t => H (y + t • e w v) + (H x - H y)) := by
    filter_upwards [mem_S_line hx (e w v) (sum_e w v), mem_S_line hy (e w v) (sum_e w v)]
      with t htx hty
    rw [hφ _ htx, hφ _ hty, hφ x hx, hφ y hy]
    have hterm : ∀ u, φ u ((x + t • e w v) u) - φ u ((y + t • e w v) u) = φ u (x u) - φ u (y u) := by
      intro u
      by_cases huw : u = w
      · subst huw; simp [hxw]
      · by_cases huv : u = v
        · subst huv; simp [hxv]
        · simp [e_apply, huw, huv]
    have := Finset.sum_congr rfl (fun u (_ : u ∈ (Finset.univ : Finset (Fin n))) => hterm u)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
    linarith
  unfold D
  rw [hev.deriv_eq, deriv_add_const]

/-- **Theorem 2.25, analytic core, `n ≥ 4`**, with the paper's hypotheses (strictly convex on the
closed simplex, `C^3` on the open simplex): (i′) ⇔ (ii). -/
theorem T225_core (hn : 4 ≤ n) (H : (Fin n → ℝ) → ℝ) (_hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 3 H) : Pairwise' H ↔ Separable H := by
  refine ⟨fun hP => separable_of_pairwise hn H ?_ hP, pairwise_of_separable H⟩
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  exact ⟨U, hU, hSU, G, hG.of_le (by norm_num), hHG⟩

/-- For `n = 3`, (i′) holds for every `H`: two coordinates determine a point of `S 3`. -/
theorem T225_n3_pairwise_trivial (H : (Fin 3 → ℝ) → ℝ) : Pairwise' H := by
  intro w v hwv x hx y hy hxw hxv
  have hxy : x = y := by
    have hx2 := hx.2; have hy2 := hy.2
    simp only [Fin.sum_univ_three] at hx2 hy2
    funext u
    fin_cases w <;> fin_cases v <;> fin_cases u <;> simp_all <;> linarith
  rw [hxy]

end LPB2
