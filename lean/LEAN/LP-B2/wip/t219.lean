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


/-! ### Theorem 2.23: analytic core -/

lemma hlin_of_C1 {H : (Fin n → ℝ) → ℝ} (hreg : CkOnS 1 H) :
    ∀ x ∈ S n, ∀ w v z, D H w v x = D H w z x - D H v z x := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  intro x hx w v z
  rw [D_eq_fderiv hU hSU hGd hHG w v hx, D_eq_fderiv hU hSU hGd hHG w z hx,
    D_eq_fderiv hU hSU hGd hHG v z hx, e_sub w v z, map_sub]

lemma D_self {H : (Fin n → ℝ) → ℝ} (w : Fin n) (x : Fin n → ℝ) : D H w w x = 0 := by
  simp [D, e_self]

lemma sum_mul_e (c : Fin n → ℝ) (w v : Fin n) : ∑ u, c u * e w v u = c w - c v := by
  simp [e_apply, mul_sub, Finset.sum_sub_distrib]


/-! ### Points with prescribed ratios, convexity of `S`, monotonicity of `D` -/

/-- normalisation of a vector with positive sum -/
def nrm (y : Fin n → ℝ) : Fin n → ℝ := (∑ u, y u)⁻¹ • y

lemma nrm_mem (hn : 1 ≤ n) {y : Fin n → ℝ} (hy : ∀ u, 0 < y u) : nrm y ∈ S n := by
  have hs : 0 < ∑ u, y u := Finset.sum_pos (fun u _ => hy u) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨fun u => ?_, ?_⟩
  · simp only [nrm, Pi.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr hs) (hy u)
  · simp only [nrm, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs.ne'

lemma nrm_ratio (y : Fin n → ℝ) (hy : ∑ u, y u ≠ 0) (i j : Fin n) : nrm y i / nrm y j = y i / y j := by
  simp only [nrm, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ (inv_ne_zero hy)

/-- the vector with coordinate `i` equal to `r` and all others `1` -/
def yr (i : Fin n) (r : ℝ) : Fin n → ℝ := 1 + (r - 1) • Pi.single i 1

lemma yr_apply (i u : Fin n) (r : ℝ) : yr i r u = if u = i then r else 1 := by
  by_cases h : u = i
  · subst h; simp [yr]
  · simp [yr, Pi.single_apply, h]

lemma yr_pos (i : Fin n) {r : ℝ} (hr : 0 < r) (u : Fin n) : 0 < yr i r u := by
  rw [yr_apply]; split_ifs <;> linarith

lemma convex_S (n : ℕ) : Convex ℝ (S n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hx.1 w; have h2 := hy.1 w
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp at hab; subst hab; simpa using h2
    · have := mul_pos h h1; have := mul_nonneg hb h2.le; linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2]
    linarith

/-- the derivative along a line through a point of `S`, for a `C^1` extension -/
lemma hasDerivAt_line {H G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hG : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) {x d : Fin n → ℝ} (hx : x ∈ S n)
    (hd : ∑ u, d u = 0) : HasDerivAt (fun t : ℝ => H (x + t • d)) (fderiv ℝ G x d) 0 := by
  have hGx : DifferentiableAt ℝ G x := hG.differentiableAt (hU.mem_nhds (hSU hx))
  have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
  have hx0 : x + (0:ℝ) • d = x := by simp
  have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • d) := by rw [hx0]; exact hGx.hasFDerivAt
  have h1 := hG0.comp_hasDerivAt (0:ℝ) hline
  apply h1.congr_of_eventuallyEq
  filter_upwards [mem_S_line hx d hd] with t ht
  exact hHG ht

lemma line_comb (x d : Fin n → ℝ) (a b s1 s2 : ℝ) (hab : a + b = 1) :
    a • (x + s1 • d) + b • (x + s2 • d) = x + (a • s1 + b • s2) • d := by
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this; ring

/-- **Lemma L:mono**: under strict convexity, `D_{ij}H` is strictly increasing along `e_i - e_j`. -/
lemma D_strictMono {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    {x : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) {s1 s2 : ℝ}
    (h1 : x + s1 • e i j ∈ S n) (h2 : x + s2 • e i j ∈ S n) (hs : s1 < s2) :
    D H i j (x + s1 • e i j) < D H i j (x + s2 • e i j) := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  set I : Set ℝ := {s | x + s • e i j ∈ S n} with hI
  let f : ℝ → ℝ := fun s => H (x + s • e i j)
  have hconvI : Convex ℝ I := by
    intro s1 hs1 s2 hs2 a b ha hb hab
    have := convex_S n hs1 hs2 ha hb hab
    show x + (a • s1 + b • s2) • e i j ∈ S n
    rwa [line_comb x (e i j) a b s1 s2 hab] at this
  have hfconv : StrictConvexOn ℝ I f := by
    refine ⟨hconvI, ?_⟩
    intro s1 hs1 s2 hs2 hne a b ha hb hab
    have hSΔ : ∀ p ∈ S n, p ∈ Δ n := fun p hp => ⟨fun w => (hp.1 w).le, hp.2⟩
    have hp : x + s1 • e i j ≠ x + s2 • e i j := by
      intro h
      have := congrFun h i
      simp [e_apply, hij] at this
      exact hne this
    have := hconv.2 (hSΔ _ hs1) (hSΔ _ hs2) hp ha hb hab
    rw [line_comb x (e i j) a b s1 s2 hab] at this
    exact this
  have hderiv : ∀ s ∈ I, HasDerivAt f (D H i j (x + s • e i j)) s := by
    intro s hs
    have h := hasDerivAt_line hU hSU hGd hHG hs (sum_e i j)
    rw [← D_eq_fderiv hU hSU hGd hHG i j hs] at h
    rw [show (0:ℝ) = s - s from (sub_self s).symm] at h
    have h' := h.comp_sub_const s s
    convert h' using 1
    funext u
    simp only [f, Function.comp]
    congr 1
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hmono := hfconv.strictMonoOn_deriv (fun s hs => (hderiv s hs).differentiableAt)
  have := hmono h1 h2 hs
  rwa [(hderiv s1 h1).deriv, (hderiv s2 h2).deriv] at this


/-! ### Lemma L:int under `C^2` -/

lemma sum_yr (i : Fin n) (r : ℝ) : ∑ u, yr i r u = r + (n - 1) := by
  simp only [yr, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp; ring

lemma yr_ratio {i j : Fin n} (hij : i ≠ j) (r : ℝ) : yr i r i / yr i r j = r := by
  rw [yr_apply, yr_apply]; simp [Ne.symm hij]

/-- **Lemma L:int, specialised to `C^2`.** If `D_{ij}H = φ(γ_i/γ_j)` and `D_{jk}H = ψ(γ_j/γ_k)` on the open
simplex, then `φ` and `ψ` are `κ log + const` with one `κ`. -/
theorem logform_of_two_pairs (hn : 3 ≤ n) {H : (Fin n → ℝ) → ℝ} (hreg : CkOnS 2 H) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {φ ψ : ℝ → ℝ}
    (hφ : ∀ x ∈ S n, D H i j x = φ (x i / x j)) (hψ : ∀ x ∈ S n, D H j k x = ψ (x j / x k)) :
    ∃ κ c1 c2 : ℝ, (∀ r, 0 < r → φ r = κ * Real.log r + c1) ∧ (∀ r, 0 < r → ψ r = κ * Real.log r + c2) := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hG1 : ContDiffOn ℝ 1 G U := hG.of_le (by norm_num)
  have hGd : DifferentiableOn ℝ G U := hG1.differentiableOn (by norm_num)
  have hD : ∀ w v, ∀ x ∈ S n, D H w v x = fderiv ℝ G x (e w v) :=
    fun w v x hx => D_eq_fderiv hU hSU hGd hHG w v hx
  have hfd : DifferentiableOn ℝ (fderiv ℝ G) U :=
    (hG.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num)
  have hn1 : 1 ≤ n := by omega
  -- differentiability of a function of a ratio
  have hdiff : ∀ (a b : Fin n), a ≠ b → ∀ χ : ℝ → ℝ, (∀ x ∈ S n, D H a b x = χ (x a / x b)) →
      ∀ r, 0 < r → DifferentiableAt ℝ χ r := by
    intro a b hab χ hχ r0 hr0
    let q : ℝ → (Fin n → ℝ) := fun r => nrm (yr a r)
    have hsum_ne : ∀ r, 0 < r → ∑ u, yr a r u ≠ 0 := by
      intro r hr; rw [sum_yr]
      have : (1:ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hq_mem : ∀ r, 0 < r → q r ∈ S n := fun r hr => nrm_mem hn1 (yr_pos a hr)
    have hq_ratio : ∀ r, 0 < r → q r a / q r b = r := by
      intro r hr; simp only [q]; rw [nrm_ratio _ (hsum_ne r hr), yr_ratio hab]
    have hq_d : DifferentiableAt ℝ q r0 := by
      have h1 : DifferentiableAt ℝ (fun r => ∑ u, yr a r u) r0 := by
        have : (fun r => ∑ u, yr a r u) = fun r => r + ((n:ℝ) - 1) := by funext r; exact sum_yr a r
        rw [this]; fun_prop
      have h2 : DifferentiableAt ℝ (fun r => yr a r) r0 := by unfold yr; fun_prop
      exact (h1.inv (hsum_ne r0 hr0)).smul h2
    have hcomp : DifferentiableAt ℝ (fun r => fderiv ℝ G (q r) (e a b)) r0 := by
      have : DifferentiableAt ℝ (fun x => fderiv ℝ G x (e a b)) (q r0) :=
        (hfd.differentiableAt (hU.mem_nhds (hSU (hq_mem r0 hr0)))).clm_apply (differentiableAt_const _)
      exact this.comp r0 hq_d
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr0] with r hr
    rw [← hD a b _ (hq_mem r hr), hχ _ (hq_mem r hr), hq_ratio r hr]
  -- mixed second derivatives
  have hmixed : ∀ x ∈ S n, (x i / x j) * deriv φ (x i / x j) = (x j / x k) * deriv ψ (x j / x k) := by
    intro x hx
    have hxi := hx.1 i; have hxj := hx.1 j; have hxk := hx.1 k
    have hxU : x ∈ U := hSU hx
    have hsym : IsSymmSndFDerivAt ℝ G x :=
      (hG.contDiffAt (hU.mem_nhds hxU)).isSymmSndFDerivAt (by simp)
    have hfdx : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) x :=
      (hfd.differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
    -- A: along e_jk, of D_ij
    have hA1 : HasDerivAt (fun t : ℝ => fderiv ℝ G (x + t • e j k) (e i j))
        (fderiv ℝ (fderiv ℝ G) x (e j k) (e i j)) 0 := by
      have hline : HasDerivAt (fun t : ℝ => x + t • e j k) (e j k) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e j k)).const_add x
      have hx0 : x + (0:ℝ) • e j k = x := by simp
      have hf0 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) (x + (0:ℝ) • e j k) := by
        rw [hx0]; exact hfdx
      have := (hf0.comp_hasDerivAt (0:ℝ) hline)
      exact this.clm_apply (hasDerivAt_const (0:ℝ) (e i j)) |>.congr_deriv (by simp)
    have hA2 : HasDerivAt (fun t : ℝ => φ (x i / (x j + t)))
        (deriv φ (x i / x j) * (-(x i) / (x j)^2)) 0 := by
      have hin : HasDerivAt (fun t : ℝ => x i / (x j + t)) (-(x i) / (x j)^2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x j + t) 1 0 := by
          simpa using (hasDerivAt_id (0:ℝ)).const_add (x j)
        have := (hasDerivAt_const (0:ℝ) (x i)).div h1 (by simp; exact hxj.ne')
        convert this using 1; simp
      have hφd := (hdiff i j hij φ hφ (x i / x j) (div_pos hxi hxj)).hasDerivAt
      have hφd' : HasDerivAt φ (deriv φ (x i / x j)) (x i / (x j + 0)) := by simpa using hφd
      exact hφd'.comp (0:ℝ) hin
    have hAeq : (fun t : ℝ => fderiv ℝ G (x + t • e j k) (e i j)) =ᶠ[nhds 0]
        (fun t : ℝ => φ (x i / (x j + t))) := by
      filter_upwards [mem_S_line hx (e j k) (sum_e j k)] with t ht
      rw [← hD i j _ ht, hφ _ ht]
      simp [e_apply, hij, hik, hjk, Ne.symm hij, Ne.symm hjk]
    have hA := (hA1.congr_of_eventuallyEq hAeq.symm).unique hA2
    -- careful: hA1 is about the G-function; we transport hA2 to it
    -- B: along e_ij, of D_jk
    have hB1 : HasDerivAt (fun t : ℝ => fderiv ℝ G (x + t • e i j) (e j k))
        (fderiv ℝ (fderiv ℝ G) x (e i j) (e j k)) 0 := by
      have hline : HasDerivAt (fun t : ℝ => x + t • e i j) (e i j) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e i j)).const_add x
      have hx0 : x + (0:ℝ) • e i j = x := by simp
      have hf0 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) (x + (0:ℝ) • e i j) := by
        rw [hx0]; exact hfdx
      have := (hf0.comp_hasDerivAt (0:ℝ) hline)
      exact this.clm_apply (hasDerivAt_const (0:ℝ) (e j k)) |>.congr_deriv (by simp)
    have hB2 : HasDerivAt (fun t : ℝ => ψ ((x j - t) / x k))
        (deriv ψ (x j / x k) * (-1 / x k)) 0 := by
      have hin : HasDerivAt (fun t : ℝ => (x j - t) / x k) (-1 / x k) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x j - t) (-1) 0 := by
          simpa using (hasDerivAt_id (0:ℝ)).const_sub (x j)
        exact h1.div_const (x k)
      have hψd := (hdiff j k hjk ψ hψ (x j / x k) (div_pos hxj hxk)).hasDerivAt
      have hψd' : HasDerivAt ψ (deriv ψ (x j / x k)) ((x j - 0) / x k) := by simpa using hψd
      exact hψd'.comp (0:ℝ) hin
    have hBeq : (fun t : ℝ => fderiv ℝ G (x + t • e i j) (e j k)) =ᶠ[nhds 0]
        (fun t : ℝ => ψ ((x j - t) / x k)) := by
      filter_upwards [mem_S_line hx (e i j) (sum_e i j)] with t ht
      rw [← hD j k _ ht, hψ _ ht]
      simp [e_apply, hij, hik, hjk, Ne.symm hij, Ne.symm hjk, Ne.symm hik, sub_eq_add_neg]
    have hB := (hB1.congr_of_eventuallyEq hBeq.symm).unique hB2
    have hS := hsym (e j k) (e i j)
    -- combine
    have key : deriv φ (x i / x j) * (-(x i) / (x j)^2) = deriv ψ (x j / x k) * (-1 / x k) := by
      rw [← hA, ← hB, hS]
    have hxj0 : x j ≠ 0 := hxj.ne'
    have hxk0 : x k ≠ 0 := hxk.ne'
    field_simp at key
    field_simp
    linarith
  -- separate variables
  have hsep : ∀ r ρ : ℝ, 0 < r → 0 < ρ → r * deriv φ r = ρ * deriv ψ ρ := by
    intro r ρ hr hρ
    let y : Fin n → ℝ := 1 + (r * ρ - 1) • Pi.single i 1 + (ρ - 1) • Pi.single j 1
    have hyi : y i = r * ρ := by simp [y, Pi.single_apply, hij]
    have hyj : y j = ρ := by simp [y, Pi.single_apply, Ne.symm hij]
    have hyk : y k = 1 := by simp [y, Pi.single_apply, Ne.symm hik, Ne.symm hjk]
    have hypos : ∀ u, 0 < y u := by
      intro u
      by_cases hu : u = i
      · subst hu; rw [hyi]; positivity
      · by_cases hu' : u = j
        · subst hu'; rw [hyj]; exact hρ
        · simp [y, Pi.single_apply, hu, hu']
    have hs : ∑ u, y u ≠ 0 :=
      (Finset.sum_pos (fun u _ => hypos u) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩).ne'
    have hx := nrm_mem hn1 hypos
    have h := hmixed _ hx
    rw [nrm_ratio y hs, nrm_ratio y hs, hyi, hyj, hyk] at h
    have e1 : r * ρ / ρ = r := by field_simp
    rw [e1, div_one] at h
    exact h
  set κ := deriv φ 1 with hκ
  have hφ' : ∀ r, 0 < r → r * deriv φ r = κ := by
    intro r hr
    rw [hsep r 1 hr one_pos, ← hsep 1 1 one_pos one_pos]; ring
  have hψ' : ∀ ρ, 0 < ρ → ρ * deriv ψ ρ = κ := by
    intro ρ hρ
    rw [← hsep 1 ρ one_pos hρ]; ring
  have hint : ∀ χ : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ χ r) →
      (∀ r, 0 < r → r * deriv χ r = κ) → ∀ r, 0 < r → χ r = κ * Real.log r + χ 1 := by
    intro χ hχd hχ r hr
    let g : ℝ → ℝ := fun s => χ s - κ * Real.log s
    have hgd : ∀ s ∈ Set.Ioi (0:ℝ), HasDerivAt g 0 s := by
      intro s hs
      have h1 := (hχd s hs).hasDerivAt.sub ((Real.hasDerivAt_log (ne_of_gt hs)).const_mul κ)
      have h2 : deriv χ s - κ * s⁻¹ = 0 := by
        have := hχ s hs
        have hs0 : s ≠ 0 := ne_of_gt hs
        rw [← this]; field_simp; ring
      rw [h2] at h1; exact h1
    have := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (fun y hy => (hgd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hgd y hy).deriv) (show r ∈ Set.Ioi (0:ℝ) from hr) (Set.mem_Ioi.mpr one_pos)
    simp only [g, Real.log_one, mul_zero, sub_zero] at this
    linarith
  refine ⟨κ, φ 1, ψ 1, hint φ (hdiff i j hij φ hφ) hφ', hint ψ (hdiff j k hjk ψ hψ) hψ'⟩


/-! ### Theorem 2.15 -/

lemma D_anti {H : (Fin n → ℝ) → ℝ} (hlin : ∀ x ∈ S n, ∀ w v z, D H w v x = D H w z x - D H v z x)
    {x : Fin n → ℝ} (hx : x ∈ S n) (w v : Fin n) : D H v w x = - D H w v x := by
  have := hlin x hx v w v; rw [D_self] at this; linarith

/-- uniqueness of a log-affine representation -/
lemma logaffine_unique (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) {κ1 c1 κ2 c2 : ℝ}
    (h : ∀ x ∈ S n, κ1 * Real.log (x a / x b) + c1 = κ2 * Real.log (x a / x b) + c2) :
    κ1 = κ2 ∧ c1 = c2 := by
  have hn1 : 1 ≤ n := by omega
  have hs : ∀ r, 0 < r → ∑ u, yr a r u ≠ 0 := by
    intro r hr; rw [sum_yr]
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := h _ (nrm_mem hn1 (yr_pos a one_pos))
  have h2 := h _ (nrm_mem hn1 (yr_pos a two_pos))
  rw [nrm_ratio _ (hs 1 one_pos), yr_ratio hab] at h1
  rw [nrm_ratio _ (hs 2 two_pos), yr_ratio hab] at h2
  simp only [Real.log_one, mul_zero, zero_add] at h1
  have hl : Real.log 2 ≠ 0 := by positivity
  refine ⟨?_, h1⟩
  have : (κ1 - κ2) * Real.log 2 = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hl

/-- **Theorem 2.15 (1), analytic form, `C^2`.** Two overlapping pairs whose `D`'s are functions of the
ratio force `κ log + const` with one `κ > 0`, and then `D_{ik}H` is a function of `γ_i/γ_k`. -/
theorem T215_part1 (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {φ ψ : ℝ → ℝ}
    (hφ : ∀ x ∈ S n, D H i j x = φ (x i / x j)) (hψ : ∀ x ∈ S n, D H j k x = ψ (x j / x k)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c1 c2 : ℝ, (∀ r, 0 < r → φ r = κ * Real.log r + c1) ∧
      (∀ r, 0 < r → ψ r = κ * Real.log r + c2) ∧
      ∀ x ∈ S n, D H i k x = κ * Real.log (x i / x k) + (c1 + c2) := by
  obtain ⟨κ, c1, c2, h1, h2⟩ := logform_of_two_pairs hn hreg hij hjk hik hφ hψ
  have hreg1 : CkOnS 1 H := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    exact ⟨U, hU, hSU, G, hG.of_le (by norm_num), hHG⟩
  have hlin := hlin_of_C1 hreg1
  refine ⟨κ, ?_, c1, c2, h1, h2, ?_⟩
  · -- κ > 0 from strict monotonicity of D_ij along e_ij
    by_contra hκ
    push Not at hκ
    have hn1 : 1 ≤ n := by omega
    have hx : nrm (1 : Fin n → ℝ) ∈ S n := nrm_mem hn1 (fun _ => one_pos)
    set x := nrm (1 : Fin n → ℝ)
    have hxij : x i = x j := by simp [x, nrm]
    have hxj := hx.1 j
    set s := x j / 3
    have hx2 : x + s • e i j ∈ S n := by
      refine ⟨fun u => ?_, ?_⟩
      · by_cases hu : u = i
        · subst hu; simp [e_apply, hij, s]; have := hx.1 u; positivity
        · by_cases hu' : u = j
          · subst hu'; simp [e_apply, Ne.symm hij, s]; linarith
          · simp [e_apply, hu, hu']; exact hx.1 u
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_e, hx.2]
    have hx1 : x + (0:ℝ) • e i j ∈ S n := by simpa using hx
    have hlt := D_strictMono hconv hreg1 hij hx1 hx2 (by positivity)
    rw [hφ _ hx1, hφ _ hx2] at hlt
    have r1 : (x + (0:ℝ) • e i j) i / (x + (0:ℝ) • e i j) j = 1 := by
      simp [hxij, hxj.ne']
    have r2 : (x + s • e i j) i / (x + s • e i j) j = 2 := by
      simp [e_apply, hij, Ne.symm hij, s, hxij]
      field_simp; ring
    rw [r1, r2, h1 1 one_pos, h1 2 two_pos, Real.log_one] at hlt
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  · intro x hx
    have hxi := hx.1 i; have hxj := hx.1 j; have hxk := hx.1 k
    rw [hlin x hx i k j, D_anti hlin hx j k, hφ x hx, hψ x hx, h1 _ (div_pos hxi hxj),
      h2 _ (div_pos hxj hxk)]
    rw [Real.log_div hxi.ne' hxj.ne', Real.log_div hxj.ne' hxk.ne', Real.log_div hxi.ne' hxk.ne']
    ring


/-- entropy-type term of Theorem 2.15 (2): `s · Ent(γ(·|C)) = ∑_{w∈C} γ_w log γ_w − s log s`, `s = γ(C)` -/
def entC (C : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ∑ w ∈ C, x w * Real.log (x w) - (∑ w ∈ C, x w) * Real.log (∑ w ∈ C, x w)

lemma sum_C_eq_univ {C : Finset (Fin n)} {h : Fin n → ℝ} (hh : ∀ w, w ∉ C → h w = 0) (f : Fin n → ℝ) :
    ∑ w, h w * f w = ∑ w ∈ C, h w * f w := by
  rw [← Finset.sum_subset (Finset.subset_univ C)]
  intro w _ hw; rw [hh w hw, zero_mul]

/-- **Theorem 2.15 (2), analytic form, `C^2`, on the open simplex.** -/
theorem T215_part2 (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) (C : Finset (Fin n)) (hC : 3 ≤ C.card)
    (hpair : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∃ φ : ℝ → ℝ, ∀ x ∈ S n, D H i j x = φ (x i / x j)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ b : Fin n → ℝ, ∃ GC : (Fin n → ℝ) → ℝ,
      (∀ x y : Fin n → ℝ, (∀ w, w ∉ C → x w = y w) → GC x = GC y) ∧
      ∀ x ∈ S n, H x = κ * entC C x + ∑ w ∈ C, b w * x w + GC x := by
  have hreg1 : CkOnS 1 H := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    exact ⟨U, hU, hSU, G, hG.of_le (by norm_num), hHG⟩
  have hlin := hlin_of_C1 hreg1
  have hn2 : 2 ≤ n := by omega
  obtain ⟨i0, hi0⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  have hother : ∀ w ∈ C, ∃ w' ∈ C, w' ≠ i0 ∧ w' ≠ w := by
    intro w _
    by_contra h
    push Not at h
    have : C ⊆ {i0, w} := by
      intro u hu; by_cases h1 : u = i0
      · simp [h1]
      · simp [h u hu h1]
    have := Finset.card_le_card this
    have := Finset.card_le_two (a := i0) (b := w)
    omega
  -- log form of D_{w i0} with a common κ
  have hform : ∀ w ∈ C, w ≠ i0 → ∃ κw, 0 < κw ∧ ∃ cw, ∀ x ∈ S n,
      D H w i0 x = κw * Real.log (x w / x i0) + cw := by
    intro w hw hwi0
    obtain ⟨w', hw', hw'i0, hw'w⟩ := hother w hw
    obtain ⟨φ, hφ⟩ := hpair w hw i0 hi0 hwi0
    obtain ⟨ψ, hψ⟩ := hpair i0 hi0 w' hw' (Ne.symm hw'i0)
    obtain ⟨κ, hκ, c1, c2, h1, -, -⟩ := T215_part1 hn H hconv hreg hwi0 (Ne.symm hw'i0) (Ne.symm hw'w) hφ hψ
    exact ⟨κ, hκ, c1, fun x hx => by rw [hφ x hx, h1 _ (div_pos (hx.1 w) (hx.1 i0))]⟩
  have hcons : ∀ w1 ∈ C, ∀ w2 ∈ C, w1 ≠ i0 → w2 ≠ i0 → w1 ≠ w2 → ∀ κ1 c1 κ2 c2 : ℝ,
      (∀ x ∈ S n, D H w1 i0 x = κ1 * Real.log (x w1 / x i0) + c1) →
      (∀ x ∈ S n, D H w2 i0 x = κ2 * Real.log (x w2 / x i0) + c2) → κ1 = κ2 := by
    intro w1 hw1 w2 hw2 h1i0 h2i0 h12 κ1 c1 κ2 c2 hk1 hk2
    obtain ⟨φ, hφ⟩ := hpair w1 hw1 i0 hi0 h1i0
    obtain ⟨ψ, hψ⟩ := hpair i0 hi0 w2 hw2 (Ne.symm h2i0)
    obtain ⟨κ, -, d1, d2, e1, e2, -⟩ := T215_part1 hn H hconv hreg h1i0 (Ne.symm h2i0) h12 hφ hψ
    have u1 : κ1 = κ ∧ c1 = d1 := by
      apply logaffine_unique hn2 h1i0
      intro x hx; rw [← hk1 x hx, hφ x hx, e1 _ (div_pos (hx.1 w1) (hx.1 i0))]
    have u2 : κ2 = κ ∧ c2 = -d2 := by
      apply logaffine_unique hn2 h2i0
      intro x hx
      rw [← hk2 x hx, D_anti hlin hx i0 w2, hψ x hx, e2 _ (div_pos (hx.1 i0) (hx.1 w2)),
        Real.log_div (hx.1 i0).ne' (hx.1 w2).ne', Real.log_div (hx.1 w2).ne' (hx.1 i0).ne']
      ring
    rw [u1.1, u2.1]
  obtain ⟨w1, hw1, hw1i0, -⟩ := hother i0 hi0
  obtain ⟨κ, hκ, c1, hc1⟩ := hform w1 hw1 hw1i0
  have hall : ∀ w, w ∈ C ∧ w ≠ i0 → ∃ c, ∀ x ∈ S n, D H w i0 x = κ * Real.log (x w / x i0) + c := by
    rintro w ⟨hw, hwi0⟩
    by_cases hww1 : w = w1
    · subst hww1; exact ⟨c1, hc1⟩
    · obtain ⟨κw, -, cw, hcw⟩ := hform w hw hwi0
      have := hcons w hw w1 hw1 hwi0 hw1i0 hww1 κw cw κ c1 hcw hc1
      exact ⟨cw, fun x hx => by rw [hcw x hx, this]⟩
  choose! cf hcf using hall
  let b : Fin n → ℝ := fun w => if w = i0 then 0 else cf w
  have hDform : ∀ w ∈ C, ∀ x ∈ S n, D H w i0 x = κ * (Real.log (x w) - Real.log (x i0)) + b w := by
    intro w hw x hx
    by_cases hwi0 : w = i0
    · subst hwi0; simp [D_self, b]
    · rw [hcf w ⟨hw, hwi0⟩ x hx, Real.log_div (hx.1 w).ne' (hx.1 i0).ne']
      simp [b, hwi0]
  -- the remainder is constant on fibres
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := (hG.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).differentiableOn (by norm_num)
  have hD : ∀ w v, ∀ x ∈ S n, D H w v x = fderiv ℝ G x (e w v) :=
    fun w v x hx => D_eq_fderiv hU hSU hGd hHG w v hx
  let R : (Fin n → ℝ) → ℝ := fun z => H z - κ * entC C z - ∑ w ∈ C, b w * z w
  have hRconst : ∀ x ∈ S n, ∀ y ∈ S n, (∀ w, w ∉ C → x w = y w) → R x = R y := by
    intro x hx y hy hxy
    have hout : ∀ w, w ∉ C → (y - x) w = 0 := by
      intro w hw; simp [hxy w hw]
    have hzero : ∑ u, (y - x) u = 0 := by simp [Finset.sum_sub_distrib, hx.2, hy.2]
    have hzeroC : ∑ u ∈ C, (y - x) u = 0 := by
      have := sum_C_eq_univ hout (fun _ => (1:ℝ))
      simp only [mul_one] at this
      rw [← this, hzero]
    let c : ℝ → (Fin n → ℝ) := fun t => x + t • (y - x)
    have hsC : ∀ t, ∑ u ∈ C, c t u = ∑ u ∈ C, x u := by
      intro t
      simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hzeroC, mul_zero, add_zero]
    let f : ℝ → ℝ := fun t => G (c t) - κ * ∑ w ∈ C, c t w * Real.log (c t w) - ∑ w ∈ C, b w * c t w
    have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f 0 t := by
      intro t ht
      have hp : c t ∈ S n := segment_mem hx hy ht
      have hline : HasDerivAt c (y - x) t := by
        have := ((hasDerivAt_id t).smul_const (y - x)).const_add x
        simpa only [id, one_smul] using this
      have hcw : ∀ w, HasDerivAt (fun t => c t w) ((y - x) w) t := by
        intro w
        have : HasDerivAt (fun t : ℝ => x w + t * (y w - x w)) (y w - x w) t := by
          simpa using ((hasDerivAt_id t).mul_const (y w - x w)).const_add (x w)
        simpa [c] using this
      have h1 : HasDerivAt (fun t => G (c t)) (fderiv ℝ G (c t) (y - x)) t :=
        ((hGd.differentiableAt (hU.mem_nhds (hSU hp))).hasFDerivAt).comp_hasDerivAt t hline
      have h2 : HasDerivAt (fun t => ∑ w ∈ C, c t w * Real.log (c t w))
          (∑ w ∈ C, (Real.log (c t w) + 1) * (y - x) w) t := by
        apply HasDerivAt.fun_sum
        intro w _
        exact (Real.hasDerivAt_mul_log (hp.1 w).ne').comp t (hcw w)
      have h3 : HasDerivAt (fun t => ∑ w ∈ C, b w * c t w) (∑ w ∈ C, b w * (y - x) w) t := by
        apply HasDerivAt.fun_sum
        intro w _
        exact (hcw w).const_mul (b w)
      have h4 := (h1.sub (h2.const_mul κ)).sub h3
      convert h4 using 1
      rw [clm_decomp _ (y - x) hzero i0, sum_C_eq_univ hout]
      have hterm : ∀ w ∈ C, (y - x) w * fderiv ℝ G (c t) (e w i0) =
          κ * ((Real.log (c t w) + 1) * (y - x) w) + b w * (y - x) w
            - (κ * (Real.log (c t i0) + 1)) * (y - x) w := by
        intro w hw
        rw [← hD w i0 _ hp, hDform w hw _ hp]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hzeroC, mul_zero, sub_zero]
      ring
    have hc := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 ⟨by norm_num, le_rfl⟩
    have hc1 : c 1 = y := by simp [c]
    have hc0 : c 0 = x := by simp [c]
    simp only [f, hc1, hc0] at hc
    simp only [R, entC]
    rw [hHG hx, hHG hy]
    have hs := hsC 1
    rw [hc1] at hs
    rw [hs]
    linarith
  -- the function of the outside coordinates
  let tl : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z w => if w ∈ C then (1 - ∑ u ∈ Cᶜ, z u) / C.card else z w
  have htl_out : ∀ z w, w ∉ C → tl z w = z w := by intro z w hw; simp [tl, hw]
  have htl_mem : ∀ z ∈ S n, tl z ∈ S n := by
    intro z hz
    have hcardC : (0:ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
    have hlt : ∑ u ∈ Cᶜ, z u < 1 := by
      apply sum_lt_one hz
      rw [Finset.card_compl, Fintype.card_fin]; omega
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hw : w ∈ C
      · simp only [tl, hw, if_true]; exact div_pos (by linarith) hcardC
      · rw [htl_out z w hw]; exact hz.1 w
    · rw [← Finset.sum_add_sum_compl C]
      have e1 : ∑ i ∈ C, tl z i = ∑ i ∈ C, (1 - ∑ u ∈ Cᶜ, z u) / C.card :=
        Finset.sum_congr rfl (fun i hi => by simp [tl, hi])
      have e2 : ∑ i ∈ Cᶜ, tl z i = ∑ i ∈ Cᶜ, z i :=
        Finset.sum_congr rfl (fun i hi => htl_out z i (Finset.mem_compl.mp hi))
      rw [e1, e2, Finset.sum_const, nsmul_eq_mul]
      field_simp
      ring
  have htl_dep : ∀ x y : Fin n → ℝ, (∀ w, w ∉ C → x w = y w) → tl x = tl y := by
    intro x y hxy
    have hs : ∑ u ∈ Cᶜ, x u = ∑ u ∈ Cᶜ, y u :=
      Finset.sum_congr rfl (fun u hu => hxy u (Finset.mem_compl.mp hu))
    funext w
    by_cases hw : w ∈ C
    · simp [tl, hw, hs]
    · rw [htl_out x w hw, htl_out y w hw, hxy w hw]
  refine ⟨κ, hκ, b, fun z => R (tl z), fun x y hxy => by simp only []; rw [htl_dep x y hxy], fun x hx => ?_⟩
  have := hRconst x hx (tl x) (htl_mem x hx) (fun w hw => (htl_out x w hw).symm)
  simp only [R] at this ⊢
  linarith


/-! ### Corollary 2.19 -/

/-- (iii) of Theorem 2.23 / Corollary 2.19: Shannon up to affine on the open simplex -/
def ShannonUpToAffine (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ c : Fin n → ℝ, ∀ x ∈ S n, H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w

/-- `D_{wv}` of a Shannon generator (no regularity hypothesis on `H` beyond the formula on `S`). -/
lemma D_of_shannon {H : (Fin n → ℝ) → ℝ} {κ : ℝ} {c : Fin n → ℝ}
    (hH : ∀ x ∈ S n, H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w) {x : Fin n → ℝ}
    (hx : x ∈ S n) (w v : Fin n) : D H w v x = κ * (Real.log (x w) - Real.log (x v)) + (c w - c v) := by
  have hev : (fun t : ℝ => H (x + t • e w v)) =ᶠ[nhds 0]
      (fun t => κ * ∑ u, (x u + t * e w v u) * Real.log (x u + t * e w v u)
        + ∑ u, c u * (x u + t * e w v u)) := by
    filter_upwards [mem_S_line hx (e w v) (sum_e w v)] with t ht
    rw [hH _ ht]; simp
  have hder : HasDerivAt (fun t => κ * ∑ u, (x u + t * e w v u) * Real.log (x u + t * e w v u)
        + ∑ u, c u * (x u + t * e w v u))
      (κ * ∑ u, (Real.log (x u) + 1) * e w v u + ∑ u, c u * e w v u) 0 := by
    apply HasDerivAt.add
    · apply HasDerivAt.const_mul
      apply HasDerivAt.fun_sum
      intro u _
      have hl : HasDerivAt (fun t : ℝ => x u + t * e w v u) (e w v u) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e w v u)).const_add (x u)
      have hm := Real.hasDerivAt_mul_log (hx.1 u).ne'
      have hm' : HasDerivAt (fun y => y * Real.log y) (Real.log (x u) + 1) (x u + 0 * e w v u) := by
        simpa using hm
      exact hm'.comp (0:ℝ) hl
    · apply HasDerivAt.fun_sum
      intro u _
      have hl : HasDerivAt (fun t : ℝ => x u + t * e w v u) (e w v u) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e w v u)).const_add (x u)
      exact hl.const_mul (c u)
  unfold D
  rw [hev.deriv_eq, hder.deriv, sum_mul_e, sum_mul_e]; ring

/-- the pair `{i,j}` has the ratio form (ii) of Theorem 2.14 -/
def RatioForm (H : (Fin n → ℝ) → ℝ) (i j : Fin n) : Prop :=
  ∃ φ : ℝ → ℝ, ∀ x ∈ S n, D H i j x = φ (x i / x j)

/-- converse of Corollary 2.19 (analytic form): Shannon gives the ratio form for every pair. -/
theorem ratioForm_of_shannon {H : (Fin n → ℝ) → ℝ} (h : ShannonUpToAffine H) (i j : Fin n) :
    RatioForm H i j := by
  obtain ⟨κ, -, c, hH⟩ := h
  refine ⟨fun r => κ * Real.log r + (c i - c j), fun x hx => ?_⟩
  rw [D_of_shannon hH hx]
  show _ = κ * Real.log (x i / x j) + (c i - c j)
  rw [Real.log_div (hx.1 i).ne' (hx.1 j).ne']

/-- **Corollary 2.19, analytic form, `C^2`.** If the pairs with the ratio form contain a connected graph,
`H` is Shannon up to affine on the open simplex. -/
theorem T219_core (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) (Adj : Fin n → Fin n → Prop) (hconn : ∀ i j, Relation.ReflTransGen Adj i j)
    (hform : ∀ i j, Adj i j → i ≠ j → RatioForm H i j) : ShannonUpToAffine H := by
  have hreg1 : CkOnS 1 H := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    exact ⟨U, hU, hSU, G, hG.of_le (by norm_num), hHG⟩
  have hlin := hlin_of_C1 hreg1
  let Inv : Fin n → Fin n → Prop := fun i j => i = j ∨ RatioForm H i j
  have hsymm : ∀ i j, RatioForm H i j → RatioForm H j i := by
    rintro i j ⟨φ, hφ⟩
    refine ⟨fun r => - φ (1 / r), fun x hx => ?_⟩
    rw [D_anti hlin hx i j, hφ x hx]
    show _ = - φ (1 / (x j / x i))
    rw [one_div_div]
  have htrans : ∀ i j k, Inv i j → Inv j k → Inv i k := by
    intro i j k hij hjk
    by_cases h1 : i = j
    · subst h1; exact hjk
    by_cases h2 : j = k
    · subst h2; exact hij
    by_cases h3 : i = k
    · exact Or.inl h3
    obtain ⟨φ, hφ⟩ := hij.resolve_left h1
    obtain ⟨ψ, hψ⟩ := hjk.resolve_left h2
    obtain ⟨κ, -, c1, c2, -, -, hik⟩ := T215_part1 hn H hconv hreg h1 h2 h3 hφ hψ
    exact Or.inr ⟨fun r => κ * Real.log r + (c1 + c2), hik⟩
  have hinv : ∀ i j, Inv i j := by
    intro i j
    induction hconn i j with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rename_i b c _
      apply htrans _ _ _ ih
      by_cases hb : b = c
      · exact Or.inl hb
      · exact Or.inr (hform b c hbc hb)
  have hC : 3 ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨κ, hκ, b, GC, hGC, hH⟩ := T215_part2 hn H hconv hreg Finset.univ hC
    (fun i _ j _ hij => (hinv i j).resolve_left hij)
  have hGCc : ∀ x, GC x = GC 0 := fun x => hGC x 0 (fun w hw => absurd (Finset.mem_univ w) hw)
  refine ⟨κ, hκ, fun w => b w + GC 0, fun x hx => ?_⟩
  rw [hH x hx, hGCc x]
  simp only [entC, hx.2, Real.log_one, mul_zero, sub_zero, add_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rw [← Finset.mul_sum, hx.2]; ring

/-- the path graph `{w, w+1}` -/
def PathAdj (i j : Fin n) : Prop := j.val = i.val + 1 ∨ i.val = j.val + 1

theorem path_connected : ∀ i j : Fin n, Relation.ReflTransGen PathAdj i j := by
  have hadj : ∀ a b : Fin n, PathAdj a b → PathAdj b a := by
    intro a b h; rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hsymm : ∀ a b : Fin n, Relation.ReflTransGen PathAdj a b → Relation.ReflTransGen PathAdj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hadj _ _ hbc) ih
  have h0 : ∀ (m : ℕ) (hm : m < n), Relation.ReflTransGen PathAdj (⟨0, by omega⟩ : Fin n) ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hm
      exact (ih (by omega)).tail (Or.inl rfl)
  intro i j
  have hn : 0 < n := Fin.pos i
  exact (hsymm _ _ (h0 i.val i.isLt)).trans (h0 j.val j.isLt)

/-- **Corollary 2.19 for the path graph `{w, w+1}`** (the example in the statement). -/
theorem T219_path (hn : 3 ≤ n) (H : (Fin n → ℝ) → ℝ) (hconv : StrictConvexOn ℝ (Δ n) H)
    (hreg : CkOnS 2 H) (hform : ∀ i j : Fin n, j.val = i.val + 1 → RatioForm H i j) :
    ShannonUpToAffine H := by
  have hreg1 : CkOnS 1 H := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    exact ⟨U, hU, hSU, G, hG.of_le (by norm_num), hHG⟩
  have hlin := hlin_of_C1 hreg1
  apply T219_core hn H hconv hreg PathAdj path_connected
  intro i j hij _
  rcases hij with h | h
  · exact hform i j h
  · obtain ⟨φ, hφ⟩ := hform j i h
    refine ⟨fun r => - φ (1 / r), fun x hx => ?_⟩
    rw [D_anti hlin hx j i, hφ x hx]
    show _ = - φ (1 / (x i / x j))
    rw [one_div_div]

end LPB2
