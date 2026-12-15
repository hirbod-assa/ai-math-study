/-
RiCore: library module for the ri2 Lean checks (ri:T1a raised to FULL, ri:Hr).
Verbatim copy of PROOF/LEAN/LP-B2/T214_one_pair.lean (Lean check of Theorem ri:T1a, by the earlier
LP-B2 team), with three blocks that this module does not need removed (the algebraic core `sincov`, the
separability theorem `separable_of_D_separable`, and the C^2 log-form lemma and Theorem 2.15 material).
No statement was changed. Definitions and their fidelity are documented in that file's header.
-/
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

/-! ### Behavioural framework: supporting inequality -/

/-- `F_w(x) = H(x) + ∑_v x_v D_{wv}H(x)`: the value at the vertex `e_w` of the tangent affine
function of `H` at `x`; equal to `∂_w Ĥ(x)` for the homogeneous extension `Ĥ` (see `F_eq_partial_Hhat`). -/
def F (H : (Fin n → ℝ) → ℝ) (w : Fin n) (x : Fin n → ℝ) : ℝ := H x + ∑ v, x v * D H w v x

lemma F_sub {H : (Fin n → ℝ) → ℝ} (hlin : ∀ x ∈ S n, ∀ w v z, D H w v x = D H w z x - D H v z x)
    {x : Fin n → ℝ} (hx : x ∈ S n) (w v : Fin n) : F H w x - F H v x = D H w v x := by
  simp only [F]
  have : ∀ u, x u * D H w u x - x u * D H v u x = x u * D H w v x := by
    intro u; rw [hlin x hx w v u]; ring
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun u _ => this u),
    ← Finset.sum_mul, hx.2, one_mul]

lemma euler {H : (Fin n → ℝ) → ℝ} (hlin : ∀ x ∈ S n, ∀ w v z, D H w v x = D H w z x - D H v z x)
    {x : Fin n → ℝ} (hx : x ∈ S n) : H x = ∑ w, x w * F H w x := by
  have hanti : ∀ w v, D H v w x = - D H w v x := by
    intro w v; have := hlin x hx v w v; rw [D_self] at this; linarith
  have hdouble : ∑ w, ∑ v, x w * x v * D H w v x = 0 := by
    have h1 : ∑ w, ∑ v, x w * x v * D H w v x = ∑ v, ∑ w, x w * x v * D H w v x :=
      Finset.sum_comm
    have h2 : ∑ v, ∑ w, x w * x v * D H w v x = - ∑ v, ∑ w, x v * x w * D H v w x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [hanti w v]; ring
    linarith
  simp only [F, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx.2, one_mul, Finset.mul_sum]
  simp only [← mul_assoc]
  linarith


/-- the tangent affine function of `H` at `x`, evaluated at `γ`: `T_x(γ) = ∑_w γ_w F_w(x)` -/
def Tg (H : (Fin n → ℝ) → ℝ) (x γ : Fin n → ℝ) : ℝ := ∑ w, γ w * F H w x

lemma Tg_eq {H G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hG : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) {x : Fin n → ℝ} (hx : x ∈ S n)
    {γ : Fin n → ℝ} (hγ : ∑ w, γ w = 1) : Tg H x γ = H x + fderiv ℝ G x (γ - x) := by
  have hd : ∑ u, (γ - x) u = 0 := by simp [Finset.sum_sub_distrib, hγ, hx.2]
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hγ
    · exact h
  let z : Fin n := ⟨0, hn⟩
  rw [clm_decomp _ _ hd z]
  simp only [Tg, F, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hγ, one_mul]
  congr 1
  have hD : ∀ w v, D H w v x = fderiv ℝ G x (e w z) - fderiv ℝ G x (e v z) := by
    intro w v
    rw [D_eq_fderiv hU hSU hG hHG w v hx, e_sub w v z, map_sub]
  simp only [hD, Finset.mul_sum]
  have : ∀ w v, γ w * (x v * (fderiv ℝ G x (e w z) - fderiv ℝ G x (e v z))) =
      x v * (γ w * fderiv ℝ G x (e w z)) - γ w * (x v * fderiv ℝ G x (e v z)) := by intro w v; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hx.2, hγ, one_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp; ring

lemma S_sub_Δ {x : Fin n → ℝ} (hx : x ∈ S n) : x ∈ Δ n := ⟨fun w => (hx.1 w).le, hx.2⟩

lemma seg_mem_S {x γ : Fin n → ℝ} (hx : x ∈ S n) (hγ : γ ∈ Δ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    x + t • (γ - x) ∈ S n := by
  refine ⟨fun u => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h1 := hx.1 u; have h2 := hγ.1 u
    have : x u + t * (γ u - x u) = (1 - t) * x u + t * γ u := by ring
    rw [this]
    have : 0 < (1 - t) * x u := mul_pos (by linarith) h1
    have : 0 ≤ t * γ u := mul_nonneg ht0 h2
    linarith
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx.2, hγ.2]

/-- **Supporting inequality**: for `x` in the open simplex and `γ` in the closed simplex,
`T_x(γ) ≤ H(γ)` (convexity on `Δ` and differentiability at `x`). -/
lemma support_le {H : (Fin n → ℝ) → ℝ} (hconv : ConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    {x : Fin n → ℝ} (hx : x ∈ S n) {γ : Fin n → ℝ} (hγ : γ ∈ Δ n) : Tg H x γ ≤ H γ := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  rw [Tg_eq hU hSU hGd hHG hx hγ.2]
  set d := γ - x
  have hder : HasDerivAt (fun t : ℝ => G (x + t • d)) (fderiv ℝ G x d) 0 := by
    have hGx : DifferentiableAt ℝ G x := hGd.differentiableAt (hU.mem_nhds (hSU hx))
    have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
    have hx0 : x + (0:ℝ) • d = x := by simp
    have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • d) := by rw [hx0]; exact hGx.hasFDerivAt
    exact hG0.comp_hasDerivAt (0:ℝ) hline
  have ht := hder.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0),
      t⁻¹ • (G (x + (0 + t) • d) - G (x + (0:ℝ) • d)) ≤ H γ - H x := by
    have : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with t ht
    have hmem := seg_mem_S hx hγ ht.1.le ht.2
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [← hHG hmem, ← hHG hx]
    have hc := hconv.2 (S_sub_Δ hx) hγ (by linarith [ht.2] : (0:ℝ) ≤ 1 - t) ht.1.le (by ring)
    have heq : (1 - t) • x + t • γ = x + t • d := by
      funext u; simp [d]; ring
    rw [heq] at hc
    simp only [smul_eq_mul] at hc
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  have := le_of_tendsto ht hev
  linarith

/-- equality in the supporting inequality only at `x` (strict convexity) -/
lemma support_eq {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    {x : Fin n → ℝ} (hx : x ∈ S n) {γ : Fin n → ℝ} (hγ : γ ∈ Δ n) (heq : Tg H x γ = H γ) : γ = x := by
  by_contra hne
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  set m := (1/2:ℝ) • x + (1/2:ℝ) • γ
  have hm : m ∈ S n := by
    have := seg_mem_S hx hγ (t := 1/2) (by norm_num) (by norm_num)
    convert this using 1; funext u; simp [m]; ring
  have hlt := hconv.2 (S_sub_Δ hx) hγ (Ne.symm hne) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hsup := support_le hconv.convexOn ⟨U, hU, hSU, G, hG, hHG⟩ hx (S_sub_Δ hm)
  rw [Tg_eq hU hSU hGd hHG hx hγ.2] at heq
  rw [Tg_eq hU hSU hGd hHG hx hm.2] at hsup
  have hmx : m - x = (1/2:ℝ) • (γ - x) := by funext u; simp [m]; ring
  rw [hmx, map_smul] at hsup
  simp only [smul_eq_mul] at hlt hsup
  linarith


/-! ### Decision problems, policies, choice rules -/

/-- a policy for a problem with action set `Fin m`, as a finite family of
(weight, posterior, action) triples -/
structure Policy (n m : ℕ) where
  K : ℕ
  p : Fin K → ℝ
  γ : Fin K → (Fin n → ℝ)
  act : Fin K → Fin m

variable {m : ℕ}

/-- Bayes plausibility: weights form a probability vector, posteriors are beliefs, mean is the prior -/
def Feasible (μ : Fin n → ℝ) (π : Policy n m) : Prop :=
  (∀ k, 0 ≤ π.p k) ∧ ∑ k, π.p k = 1 ∧ (∀ k, π.γ k ∈ Δ n) ∧ ∑ k, π.p k • π.γ k = μ

def dot (a b : Fin n → ℝ) : ℝ := ∑ w, a w * b w

/-- expected payoff minus the UPS cost `K_H(π) = ∑ π H − H(μ)` -/
def val (H : (Fin n → ℝ) → ℝ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) : ℝ :=
  ∑ k, π.p k * dot (π.γ k) (u (π.act k)) - (∑ k, π.p k * H (π.γ k) - H μ)

def Optimal (H : (Fin n → ℝ) → ℝ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) : Prop :=
  Feasible μ π ∧ ∀ π' : Policy n m, Feasible μ π' → val H μ u π' ≤ val H μ u π

/-- the state-dependent choice rule `P(a|w) = μ_w⁻¹ ∑ π(γ,a) γ_w` -/
def Pr (μ : Fin n → ℝ) (π : Policy n m) (a : Fin m) (w : Fin n) : ℝ :=
  (∑ k, if π.act k = a then π.p k * π.γ k w else 0) / μ w

/-- the unconditional choice probability `P(a)` -/
def Pa (π : Policy n m) (a : Fin m) : ℝ := ∑ k, if π.act k = a then π.p k else 0

/-- the revealed posterior `γ^a(w) = μ_w P(a|w) / P(a)` -/
def rev (μ : Fin n → ℝ) (π : Policy n m) (a : Fin m) (w : Fin n) : ℝ := μ w * Pr μ π a w / Pa π a

lemma Pa_eq (μ : Fin n → ℝ) {π : Policy n m} (hπ : Feasible μ π) (a : Fin m) (hμ : μ ∈ S n) :
    Pa π a = ∑ w, μ w * Pr μ π a w := by
  simp only [Pr, Pa]
  have : ∀ w, μ w * ((∑ k, if π.act k = a then π.p k * π.γ k w else 0) / μ w) =
      ∑ k, if π.act k = a then π.p k * π.γ k w else 0 := by
    intro w; field_simp [(hμ.1 w).ne']
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs
  · rw [← Finset.mul_sum, (hπ.2.2.1 k).2, mul_one]
  · simp

/-! ### Tangent (test) problems -/

section tangent
variable {H : (Fin n → ℝ) → ℝ}

/-- value decomposition in a tangent problem `u_a = F(x^a) + η` -/
lemma val_tangent (xs : Fin m → (Fin n → ℝ)) (η : Fin n → ℝ) {μ : Fin n → ℝ} {π : Policy n m}
    (hπ : Feasible μ π) :
    val H μ (fun a w => F H w (xs a) + η w) π =
      ∑ k, π.p k * (Tg H (xs (π.act k)) (π.γ k) - H (π.γ k)) + dot μ η + H μ := by
  have h1 : ∀ k, dot (π.γ k) (fun w => F H w (xs (π.act k)) + η w) =
      Tg H (xs (π.act k)) (π.γ k) + dot (π.γ k) η := by
    intro k; simp only [dot, Tg, mul_add, Finset.sum_add_distrib]
  have h2 : ∑ k, π.p k * dot (π.γ k) η = dot μ η := by
    rw [← hπ.2.2.2]
    simp only [dot, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun k _ => by ring))
  simp only [val, h1, mul_add, Finset.sum_add_distrib, h2, mul_sub, Finset.sum_sub_distrib]
  ring

lemma Tg_self (hreg : CkOnS 1 H) {x : Fin n → ℝ} (hx : x ∈ S n) : Tg H x x = H x := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  rw [Tg_eq hU hSU (hG.differentiableOn (by norm_num)) hHG hx hx.2, sub_self, map_zero, add_zero]

/-- the canonical policy of a tangent problem -/
def canon (q : Fin m → ℝ) (xs : Fin m → (Fin n → ℝ)) : Policy n m := ⟨m, q, xs, id⟩

lemma canon_feasible {q : Fin m → ℝ} {xs : Fin m → (Fin n → ℝ)} (hq : ∀ a, 0 < q a)
    (hq1 : ∑ a, q a = 1) (hxs : ∀ a, xs a ∈ S n) :
    Feasible (∑ a, q a • xs a) (canon q xs) :=
  ⟨fun a => (hq a).le, hq1, fun a => S_sub_Δ (hxs a), rfl⟩

/-- **Lemma L:real / lem:foc3 (2)**: in the tangent problem the canonical policy is optimal, and a feasible
policy is optimal iff every posterior with positive weight is the tangency point of its action. -/
theorem tangent_optimal (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H)
    {q : Fin m → ℝ} {xs : Fin m → (Fin n → ℝ)} (hq : ∀ a, 0 < q a) (hq1 : ∑ a, q a = 1)
    (hxs : ∀ a, xs a ∈ S n) (η : Fin n → ℝ) :
    Optimal H (∑ a, q a • xs a) (fun a w => F H w (xs a) + η w) (canon q xs) ∧
    ∀ π : Policy n m, Optimal H (∑ a, q a • xs a) (fun a w => F H w (xs a) + η w) π ↔
      (Feasible (∑ a, q a • xs a) π ∧ ∀ k, 0 < π.p k → π.γ k = xs (π.act k)) := by
  set μ := ∑ a, q a • xs a
  have hle : ∀ π : Policy n m, Feasible μ π →
      ∑ k, π.p k * (Tg H (xs (π.act k)) (π.γ k) - H (π.γ k)) ≤ 0 := by
    intro π hπ
    apply Finset.sum_nonpos
    intro k _
    have := support_le hconv.convexOn hreg (hxs (π.act k)) (hπ.2.2.1 k)
    exact mul_nonpos_of_nonneg_of_nonpos (hπ.1 k) (by linarith)
  have hcanon : ∑ k, (canon q xs).p k * (Tg H (xs ((canon q xs).act k)) ((canon q xs).γ k)
      - H ((canon q xs).γ k)) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp only [canon, id]
    rw [Tg_self hreg (hxs a), sub_self, mul_zero]
  have hopt : Optimal H μ (fun a w => F H w (xs a) + η w) (canon q xs) := by
    refine ⟨canon_feasible hq hq1 hxs, fun π' hπ' => ?_⟩
    rw [val_tangent xs η hπ', val_tangent xs η (canon_feasible hq hq1 hxs), hcanon]
    linarith [hle π' hπ']
  refine ⟨hopt, fun π => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun π' hπ' => ?_⟩⟩⟩
  · have h1 := h.2 _ hopt.1
    rw [val_tangent xs η hopt.1, val_tangent xs η h.1, hcanon] at h1
    have hsum0 : ∑ k, π.p k * (Tg H (xs (π.act k)) (π.γ k) - H (π.γ k)) = 0 :=
      le_antisymm (hle π h.1) (by linarith)
    have hterm := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos (h.1.1 k)
      (by linarith [support_le hconv.convexOn hreg (hxs (π.act k)) (h.1.2.2.1 k)]))).mp hsum0
    intro k hk
    have := hterm k (Finset.mem_univ k)
    have h0 : Tg H (xs (π.act k)) (π.γ k) - H (π.γ k) = 0 := by
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hk.ne'
      · exact h'
    exact support_eq hconv hreg (hxs _) (h.1.2.2.1 k) (by linarith)
  · rw [val_tangent xs η hπ', val_tangent xs η h.1]
    have : ∑ k, π.p k * (Tg H (xs (π.act k)) (π.γ k) - H (π.γ k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rcases (h.1.1 k).lt_or_eq with hk | hk
      · rw [h.2 k hk, Tg_self hreg (hxs _), sub_self, mul_zero]
      · rw [← hk, zero_mul]
    rw [this]; linarith [hle π' hπ']

end tangent


/-! ### First-order condition (note Lemma lem:foc3 (1)) -/

section foc
variable {H : (Fin n → ℝ) → ℝ}

/-- net utility `N_a(γ) = γ·u_a − H(γ)` -/
def Nf (H : (Fin n → ℝ) → ℝ) (u : Fin m → Fin n → ℝ) (a : Fin m) (γ : Fin n → ℝ) : ℝ := dot γ (u a) - H γ

lemma val_eq_N (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) :
    val H μ u π = ∑ j, π.p j * Nf H u (π.act j) (π.γ j) + H μ := by
  simp only [val, Nf, mul_sub, Finset.sum_sub_distrib]; ring

/-- changing a policy at two indices -/
def upd2 (π : Policy n m) (k l : Fin π.K) (pk pl : ℝ) (gk gl : Fin n → ℝ) : Policy n m :=
  ⟨π.K, fun j => if j = k then pk else if j = l then pl else π.p j,
    fun j => if j = k then gk else if j = l then gl else π.γ j, π.act⟩

lemma val_upd2 (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m) {k l : Fin π.K} (hkl : k ≠ l)
    (pk pl : ℝ) (gk gl : Fin n → ℝ) :
    val H μ u (upd2 π k l pk pl gk gl) - val H μ u π =
      (pk * Nf H u (π.act k) gk - π.p k * Nf H u (π.act k) (π.γ k)) +
      (pl * Nf H u (π.act l) gl - π.p l * Nf H u (π.act l) (π.γ l)) := by
  rw [val_eq_N, val_eq_N]
  show (∑ j : Fin π.K, (if j = k then pk else if j = l then pl else π.p j) *
      Nf H u (π.act j) (if j = k then gk else if j = l then gl else π.γ j)) + H μ
      - (∑ j, π.p j * Nf H u (π.act j) (π.γ j) + H μ) = _
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_add k l hkl]
  · simp [Ne.symm hkl]
  · intro c _ hc; simp [hc.1, hc.2]
  · simp
  · simp

lemma upd2_feasible_mean (π : Policy n m) {k l : Fin π.K} (hkl : k ≠ l) (pk pl : ℝ) (gk gl : Fin n → ℝ)
    (hmean : pk • gk + pl • gl = π.p k • π.γ k + π.p l • π.γ l) :
    ∑ j, (upd2 π k l pk pl gk gl).p j • (upd2 π k l pk pl gk gl).γ j = ∑ j, π.p j • π.γ j := by
  show ∑ j : Fin π.K, (if j = k then pk else if j = l then pl else π.p j) •
      (if j = k then gk else if j = l then gl else π.γ j) = _
  have h : ∑ j : Fin π.K, ((if j = k then pk else if j = l then pl else π.p j) •
      (if j = k then gk else if j = l then gl else π.γ j) - π.p j • π.γ j) = 0 := by
    rw [Finset.sum_eq_add k l hkl]
    · simp only [if_true, Ne.symm hkl, if_false]
      rw [show ∀ a b c d : Fin n → ℝ, a - c + (b - d) = (a + b) - (c + d) by intros; abel, hmean, sub_self]
    · intro c _ hc; simp [hc.1, hc.2]
    · simp
    · simp
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h
  exact h

lemma dirF {G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hG : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) {x : Fin n → ℝ} (hx : x ∈ S n)
    {d : Fin n → ℝ} (hd : ∑ u, d u = 0) : ∑ w, d w * F H w x = fderiv ℝ G x d := by
  have h1 := Tg_eq hU hSU hG hHG hx (γ := x + d) (by simp [Finset.sum_add_distrib, hx.2, hd])
  have h2 := Tg_eq hU hSU hG hHG hx hx.2
  simp only [Tg, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_sub_cancel_left] at h1 h2
  rw [sub_self, map_zero, add_zero] at h2
  linarith

/-- **First-order condition** (note Lemma lem:foc3 (1)): at an optimal policy whose positive-weight
posteriors are interior, `u_a − ∇Ĥ(γ) = θ` with one vector `θ` for all used (posterior, action) pairs. -/
theorem foc (hreg : CkOnS 1 H) {μ : Fin n → ℝ} (hμ : μ ∈ S n) {u : Fin m → Fin n → ℝ} {π : Policy n m}
    (hopt : Optimal H μ u π) (hint : ∀ k, 0 < π.p k → π.γ k ∈ S n) :
    ∃ θ : Fin n → ℝ, ∀ k, 0 < π.p k → ∀ w, u (π.act k) w - F H w (π.γ k) = θ w := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  have hfeas := hopt.1
  let θk : Fin π.K → Fin n → ℝ := fun k w => u (π.act k) w - F H w (π.γ k)
  -- local maximum principle
  have locmax : ∀ (f : ℝ → ℝ) (f' : ℝ), HasDerivAt f f' 0 → f 0 = 0 →
      (∀ᶠ ε in nhds (0:ℝ), f ε ≤ 0) → f' = 0 := by
    intro f f' hf h0 hle
    apply IsLocalMax.hasDerivAt_eq_zero _ hf
    filter_upwards [hle] with ε hε
    rw [h0]; exact hε
  -- derivative of N along a line at an interior point
  have hN : ∀ (a : Fin m) (x d : Fin n → ℝ), x ∈ S n → ∑ w, d w = 0 →
      HasDerivAt (fun t : ℝ => Nf H u a (x + t • d)) (∑ w, d w * (u a w - F H w x)) 0 := by
    intro a x d hx hd
    have h1 : HasDerivAt (fun t : ℝ => dot (x + t • d) (u a)) (dot d (u a)) 0 := by
      have : (fun t : ℝ => dot (x + t • d) (u a)) = fun t => dot x (u a) + t * dot d (u a) := by
        funext t; simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [this]
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (dot d (u a))).const_add (dot x (u a))
    have h2 := hasDerivAt_line hU hSU hGd hHG hx hd
    have h3 := h1.sub h2
    rw [← dirF hU hSU hGd hHG hx hd] at h3
    convert h3 using 1
    · funext t; simp [Nf]
    · simp only [dot, mul_sub, Finset.sum_sub_distrib]
  -- Step 1: posterior perturbation
  have step1 : ∀ k l, k ≠ l → 0 < π.p k → 0 < π.p l → ∀ d : Fin n → ℝ, ∑ w, d w = 0 →
      ∑ w, d w * (θk k w - θk l w) = 0 := by
    intro k l hkl hk hl d hd
    have hk' := hint k hk; have hl' := hint l hl
    set dk := (π.p k)⁻¹ • d
    set dl := -((π.p l)⁻¹ • d)
    have hdk : ∑ w, dk w = 0 := by simp [dk, ← Finset.mul_sum, hd]
    have hdl : ∑ w, dl w = 0 := by simp [dl, ← Finset.mul_sum, hd]
    let f : ℝ → ℝ := fun ε => val H μ u (upd2 π k l (π.p k) (π.p l) (π.γ k + ε • dk) (π.γ l + ε • dl))
      - val H μ u π
    have hf : ∀ ε, f ε = π.p k * (Nf H u (π.act k) (π.γ k + ε • dk) - Nf H u (π.act k) (π.γ k))
        + π.p l * (Nf H u (π.act l) (π.γ l + ε • dl) - Nf H u (π.act l) (π.γ l)) := by
      intro ε; simp only [f]; rw [val_upd2 μ u π hkl]; ring
    have hfd : HasDerivAt f (π.p k * ∑ w, dk w * θk k w + π.p l * ∑ w, dl w * θk l w) 0 := by
      have e1 := (hN (π.act k) (π.γ k) dk hk' hdk).sub_const (Nf H u (π.act k) (π.γ k))
      have e2 := (hN (π.act l) (π.γ l) dl hl' hdl).sub_const (Nf H u (π.act l) (π.γ l))
      have := (e1.const_mul (π.p k)).add (e2.const_mul (π.p l))
      convert this using 1
      funext ε; exact hf ε
    have hf0 : f 0 = 0 := by rw [hf]; simp
    have hle : ∀ᶠ ε in nhds (0:ℝ), f ε ≤ 0 := by
      filter_upwards [mem_S_line hk' dk hdk, mem_S_line hl' dl hdl] with ε h1 h2
      simp only [f, sub_nonpos]
      apply hopt.2
      refine ⟨fun j => ?_, ?_, fun j => ?_, ?_⟩
      · simp only [upd2]; split_ifs <;> first | exact hk.le | exact hl.le | exact hfeas.1 j
      · rw [← hfeas.2.1]
        show ∑ j : Fin π.K, (if j = k then π.p k else if j = l then π.p l else π.p j) = _
        apply Finset.sum_congr rfl; intro j _
        by_cases h1 : j = k
        · subst h1; simp
        · by_cases h2 : j = l
          · subst h2; simp [h1]
          · simp [h1, h2]
      · simp only [upd2]; split_ifs
        · exact S_sub_Δ h1
        · exact S_sub_Δ h2
        · exact hfeas.2.2.1 j
      · rw [upd2_feasible_mean π hkl]
        · exact hfeas.2.2.2
        simp only [dk, dl, smul_add, smul_smul, smul_neg]
        have e1 : π.p k * (ε * (π.p k)⁻¹) = ε := by field_simp
        have e2 : π.p l * (ε * (π.p l)⁻¹) = ε := by field_simp
        rw [e1, e2]
        abel
    have := locmax f _ hfd hf0 hle
    simp only [dk, dl, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Finset.mul_sum] at this
    have e : ∀ w, π.p k * ((π.p k)⁻¹ * d w * θk k w) + π.p l * (-((π.p l)⁻¹ * d w) * θk l w)
        = d w * (θk k w - θk l w) := by
      intro w; field_simp; ring
    rw [← Finset.sum_add_distrib] at this
    rw [← this]
    exact Finset.sum_congr rfl (fun w _ => (e w).symm)
  -- Step 2: weight perturbation
  have step2 : ∀ k l, k ≠ l → 0 < π.p k → 0 < π.p l → ∑ w, π.γ k w * (θk k w - θk l w) = 0 := by
    intro k l hkl hk hl
    have hk' := hint k hk; have hl' := hint l hl
    set dd := π.γ l - π.γ k
    have hdd : ∑ w, dd w = 0 := by simp [dd, Finset.sum_sub_distrib, hk'.2, hl'.2]
    let σ : ℝ → ℝ := fun ε => ε / (π.p l - ε)
    have hσ : HasDerivAt σ (π.p l)⁻¹ 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => π.p l - ε) (-1) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_sub (π.p l)
      have := (hasDerivAt_id (0:ℝ)).div h1 (by simp; exact hl.ne')
      convert this using 1
      · funext ε; simp [σ]
      · simp only [id, sub_zero, one_mul, mul_neg, mul_one, sub_neg_eq_add, add_zero]; field_simp
    have hσ0 : σ 0 = 0 := by simp [σ]
    let f : ℝ → ℝ := fun ε => val H μ u (upd2 π k l (π.p k + ε) (π.p l - ε) (π.γ k) (π.γ l + σ ε • dd))
      - val H μ u π
    have hf : ∀ ε, f ε = (ε * Nf H u (π.act k) (π.γ k))
        + ((π.p l - ε) * Nf H u (π.act l) (π.γ l + σ ε • dd) - π.p l * Nf H u (π.act l) (π.γ l)) := by
      intro ε; simp only [f]; rw [val_upd2 μ u π hkl]; ring
    have hNl := hN (π.act l) (π.γ l) dd hl' hdd
    have hNl' : HasDerivAt (fun t : ℝ => Nf H u (π.act l) (π.γ l + t • dd))
        (∑ w, dd w * θk l w) (σ 0) := by rw [hσ0]; exact hNl
    have hcomp := hNl'.comp (0:ℝ) hσ
    have hfd : HasDerivAt f (Nf H u (π.act k) (π.γ k) + ((-1) * Nf H u (π.act l) (π.γ l + σ 0 • dd)
        + (π.p l - 0) * ((∑ w, dd w * θk l w) * (π.p l)⁻¹))) 0 := by
      have e1 : HasDerivAt (fun ε : ℝ => ε * Nf H u (π.act k) (π.γ k)) (Nf H u (π.act k) (π.γ k)) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).mul_const (Nf H u (π.act k) (π.γ k))
      have e2 : HasDerivAt (fun ε : ℝ => π.p l - ε) (-1) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_sub (π.p l)
      have e3 := (e2.mul hcomp).sub_const (π.p l * Nf H u (π.act l) (π.γ l))
      have := e1.add e3
      convert this using 1
      · funext ε; rw [hf ε]; rfl
      · rfl
    have hf0 : f 0 = 0 := by rw [hf]; simp [hσ0]
    have hle : ∀ᶠ ε in nhds (0:ℝ), f ε ≤ 0 := by
      have hσt : Filter.Tendsto σ (nhds 0) (nhds 0) := by
        have := hσ.continuousAt.tendsto; rwa [hσ0] at this
      have hS : ∀ᶠ ε in nhds (0:ℝ), π.γ l + σ ε • dd ∈ S n := hσt.eventually (mem_S_line hl' dd hdd)
      have hpk : ∀ᶠ ε in nhds (0:ℝ), 0 < π.p k + ε := by
        have : Filter.Tendsto (fun ε : ℝ => π.p k + ε) (nhds 0) (nhds (π.p k + 0)) :=
          (continuous_const.add continuous_id).continuousAt
        exact this.eventually (lt_mem_nhds (by simpa using hk))
      have hpl : ∀ᶠ ε in nhds (0:ℝ), 0 < π.p l - ε := by
        have : Filter.Tendsto (fun ε : ℝ => π.p l - ε) (nhds 0) (nhds (π.p l - 0)) :=
          (continuous_const.sub continuous_id).continuousAt
        exact this.eventually (lt_mem_nhds (by simpa using hl))
      filter_upwards [hS, hpk, hpl] with ε h1 h2 h3
      simp only [f, sub_nonpos]
      apply hopt.2
      refine ⟨fun j => ?_, ?_, fun j => ?_, ?_⟩
      · simp only [upd2]; split_ifs
        · exact h2.le
        · exact h3.le
        · exact hfeas.1 j
      · show ∑ j : Fin π.K, (if j = k then π.p k + ε else if j = l then π.p l - ε else π.p j) = 1
        have := Finset.sum_eq_add (s := Finset.univ)
          (f := fun j : Fin π.K => (if j = k then π.p k + ε else if j = l then π.p l - ε else π.p j) - π.p j)
          k l hkl (fun c _ hc => by simp [hc.1, hc.2]) (by simp) (by simp)
        simp only [if_true, Ne.symm hkl, if_false] at this
        rw [Finset.sum_sub_distrib] at this
        linarith [hfeas.2.1]
      · simp only [upd2]; split_ifs
        · exact hfeas.2.2.1 k
        · exact S_sub_Δ h1
        · exact hfeas.2.2.1 j
      · rw [upd2_feasible_mean π hkl]
        · exact hfeas.2.2.2
        have hne : π.p l - ε ≠ 0 := h3.ne'
        funext w
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, σ, dd, Pi.sub_apply]
        field_simp
        ring
    have := locmax f _ hfd hf0 hle
    rw [hσ0, zero_smul, add_zero, sub_zero] at this
    have hl0 : π.p l ≠ 0 := hl.ne'
    have hNk : Nf H u (π.act k) (π.γ k) = ∑ w, π.γ k w * θk k w := by
      simp only [Nf, dot, θk, mul_sub, Finset.sum_sub_distrib]
      rw [← Tg_self ⟨U, hU, hSU, G, hG, hHG⟩ hk']; rfl
    have hNl2 : Nf H u (π.act l) (π.γ l) = ∑ w, π.γ l w * θk l w := by
      simp only [Nf, dot, θk, mul_sub, Finset.sum_sub_distrib]
      rw [← Tg_self ⟨U, hU, hSU, G, hG, hHG⟩ hl']; rfl
    rw [hNk, hNl2] at this
    have e : π.p l * ((∑ w, dd w * θk l w) * (π.p l)⁻¹) = ∑ w, dd w * θk l w := by field_simp
    rw [e] at this
    simp only [dd, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub] at this ⊢
    linarith
  -- conclusion
  obtain ⟨k0, hk0⟩ : ∃ k0, 0 < π.p k0 := by
    by_contra h
    push Not at h
    have : ∑ k, π.p k ≤ 0 := Finset.sum_nonpos (fun k _ => h k)
    linarith [hfeas.2.1]
  refine ⟨θk k0, fun k hk w => ?_⟩
  by_cases hkk : k = k0
  · rw [hkk]
  have hconst : ∀ v, θk k v - θk k0 v = θk k w - θk k0 w := by
    intro v
    have := step1 k k0 hkk hk hk0 (e v w) (sum_e v w)
    rw [show ∑ u, e v w u * (θk k u - θk k0 u) = ∑ u, (θk k u - θk k0 u) * e v w u from
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _), sum_mul_e] at this
    linarith
  have h2 := step2 k k0 hkk hk hk0
  have : ∑ v, π.γ k v * (θk k v - θk k0 v) = θk k w - θk k0 w := by
    simp only [hconst, ← Finset.sum_mul, (hint k hk).2, one_mul]
  have h0 : θk k w - θk k0 w = 0 := by linarith
  show θk k w = θk k0 w
  linarith

end foc


/-! ### Revealed posteriors at an interior optimum; canonical policies -/

section revealed
variable {H : (Fin n → ℝ) → ℝ}

/-- same supporting function at two points of `S` forces equality (strict convexity) -/
lemma F_inj (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {x y : Fin n → ℝ} (hx : x ∈ S n)
    (hy : y ∈ S n) (h : ∀ w, F H w x = F H w y) : x = y := by
  have : Tg H x y = H y := by
    rw [← Tg_self hreg hy]; simp only [Tg, h]
  exact (support_eq hconv hreg hx (S_sub_Δ hy) this).symm

/-- at an optimum with interior posteriors, each chosen action has one posterior, which is the revealed
posterior, and `u_a − ∇Ĥ(γ^a) = θ` -/
theorem foc_rev (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {μ : Fin n → ℝ} (hμ : μ ∈ S n)
    {u : Fin m → Fin n → ℝ} {π : Policy n m} (hopt : Optimal H μ u π)
    (hint : ∀ k, 0 < π.p k → π.γ k ∈ S n) :
    ∃ θ : Fin n → ℝ, ∀ a, 0 < Pa π a → rev μ π a ∈ S n ∧ ∀ w, u a w - F H w (rev μ π a) = θ w := by
  obtain ⟨θ, hθ⟩ := foc hreg hμ hopt hint
  refine ⟨θ, fun a ha => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, π.act j = a ∧ 0 < π.p j := by
    by_contra h
    push Not at h
    have : Pa π a ≤ 0 := by
      apply Finset.sum_nonpos; intro k _
      split_ifs with hk
      · exact h k hk
      · exact le_refl 0
    linarith
  have hsame : ∀ k, π.act k = a → 0 < π.p k → π.γ k = π.γ j := by
    intro k hk hkp
    apply F_inj hconv hreg (hint k hkp) (hint j hj.2)
    intro w
    have h1 := hθ k hkp w; have h2 := hθ j hj.2 w
    rw [hk] at h1; rw [hj.1] at h2
    linarith
  have hnum : ∀ w, (∑ k, if π.act k = a then π.p k * π.γ k w else 0) = Pa π a * π.γ j w := by
    intro w
    simp only [Pa, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs with hk
    · rcases (hopt.1.1 k).lt_or_eq with hkp | hkp
      · rw [hsame k hk hkp]
      · rw [← hkp]; ring
    · ring
  have hrev : rev μ π a = π.γ j := by
    funext w
    simp only [rev, Pr, hnum w]
    field_simp [(hμ.1 w).ne', ha.ne']
  refine ⟨hrev ▸ hint j hj.2, fun w => ?_⟩
  rw [hrev, ← hj.1]; exact hθ j hj.2 w

lemma sum_ite_single (f : Fin m → ℝ) (a : Fin m) : (∑ k : Fin m, if k = a then f k else 0) = f a := by
  simp

lemma canon_Pa (q : Fin m → ℝ) (xs : Fin m → (Fin n → ℝ)) (a : Fin m) : Pa (canon q xs) a = q a :=
  sum_ite_single q a

lemma canon_Pr (q : Fin m → ℝ) (xs : Fin m → (Fin n → ℝ)) (μ : Fin n → ℝ) (a : Fin m) (w : Fin n) :
    Pr μ (canon q xs) a w = q a * xs a w / μ w := by
  show (∑ k : Fin m, if k = a then q k * xs k w else 0) / μ w = _
  rw [sum_ite_single (fun k => q k * xs k w) a]

lemma canon_rev {q : Fin m → ℝ} {xs : Fin m → (Fin n → ℝ)} (hq : ∀ a, 0 < q a) {μ : Fin n → ℝ}
    (hμ : μ ∈ S n) (a : Fin m) : rev μ (canon q xs) a = xs a := by
  funext w
  simp only [rev, canon_Pr, canon_Pa]
  field_simp [(hμ.1 w).ne', (hq a).ne']

/-- two-point test problems: for `x ≠ y` in `S`, prior `(x+y)/2`, actions `F(x) + η`, `F(y) + η` -/
lemma two_point (x y : Fin n → ℝ) :
    (∑ a, (![1/2, 1/2] : Fin 2 → ℝ) a • (![x, y] : Fin 2 → (Fin n → ℝ)) a) = (1/2:ℝ) • x + (1/2:ℝ) • y := by
  simp [Fin.sum_univ_two]

lemma mid_mem {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n) : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ S n :=
  convex_S n hx hy (by norm_num) (by norm_num) (by norm_num)

end revealed


/-! ### Behavioural form of Theorem 2.25 -/

section beh225
variable {H : (Fin n → ℝ) → ℝ}

/-- analytic pairwise property (i′): `D_{wv}H(x)` depends only on `(x_w, x_v)` -/
def Pairwise' (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ w v, w ≠ v → ∀ x ∈ S n, ∀ y ∈ S n, x w = y w → x v = y v → D H w v x = D H w v y

/-- behavioural pairwise-state property (i) of Theorem 2.25: for each pair `w ≠ v` one function
`k_{wv}` such that in every decision problem (any finite action set `Fin m`, prior in the open simplex)
and every optimal policy whose positive-weight posteriors are interior, for all chosen `a, b`,
`[u(a,w)−u(b,w)] − [u(a,v)−u(b,v)] = k_{wv}(γ^a_w, γ^a_v, γ^b_w, γ^b_v)` with revealed posteriors `γ^a`. -/
def BehPairwise (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ w v : Fin n, w ≠ v → ∃ k : ℝ → ℝ → ℝ → ℝ → ℝ, ∀ (m : ℕ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ)
    (π : Policy n m), μ ∈ S n → Optimal H μ u π → (∀ j, 0 < π.p j → π.γ j ∈ S n) →
    ∀ a b, 0 < Pa π a → 0 < Pa π b →
      (u a w - u b w) - (u a v - u b v) = k (rev μ π a w) (rev μ π a v) (rev μ π b w) (rev μ π b v)

/-- the two-point tangent problem for posteriors `x, z`: prior `(x+z)/2`, actions `F(x)`, `F(z)`;
the canonical policy is optimal, interior, both actions chosen, revealed posteriors `x, z`. -/
lemma two_point_problem (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {x z : Fin n → ℝ}
    (hx : x ∈ S n) (hz : z ∈ S n) :
    let q : Fin 2 → ℝ := ![1/2, 1/2]
    let xs : Fin 2 → (Fin n → ℝ) := ![x, z]
    (∑ a, q a • xs a) ∈ S n ∧
    Optimal H (∑ a, q a • xs a) (fun a w => F H w (xs a) + (0 : Fin n → ℝ) w) (canon q xs) ∧
    (∀ j, 0 < (canon q xs).p j → (canon q xs).γ j ∈ S n) ∧
    (∀ a, 0 < Pa (canon q xs) a) ∧ (∀ a, rev (∑ a, q a • xs a) (canon q xs) a = xs a) := by
  intro q xs
  have hq : ∀ a, 0 < q a := by intro a; fin_cases a <;> simp [q]
  have hq1 : ∑ a, q a = 1 := by simp [q, Fin.sum_univ_two]; norm_num
  have hxs : ∀ a, xs a ∈ S n := by intro a; fin_cases a <;> simp [xs, hx, hz]
  have hμ : (∑ a, q a • xs a) ∈ S n := by
    have : (∑ a, q a • xs a) = (1/2:ℝ) • x + (1/2:ℝ) • z := by simp [q, xs, Fin.sum_univ_two]
    rw [this]; exact mid_mem hx hz
  refine ⟨hμ, (tangent_optimal hconv hreg hq hq1 hxs 0).1, fun j _ => hxs j,
    fun a => by rw [canon_Pa]; exact hq a, fun a => canon_rev hq hμ a⟩

theorem pairwise_of_beh (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) :
    BehPairwise H → Pairwise' H := by
  intro hB w v hwv x hx y hy hw hv
  obtain ⟨k, hk⟩ := hB w v hwv
  have hlin := hlin_of_C1 hreg
  have key : ∀ x ∈ S n, ∀ z ∈ S n, D H w v x - D H w v z = k (x w) (x v) (z w) (z v) := by
    intro x hx z hz
    obtain ⟨hμ, hopt, hint, hPa, hrev⟩ := two_point_problem hconv hreg hx hz
    have := hk 2 _ _ _ hμ hopt hint 0 1 (hPa 0) (hPa 1)
    simp only [hrev, Pi.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [← this, ← F_sub hlin hx, ← F_sub hlin hz]; ring
  have h1 := key x hx y hy
  have h2 := key y hy y hy
  rw [hw, hv] at h1
  linarith

theorem beh_of_pairwise (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) :
    Pairwise' H → BehPairwise H := by
  intro hP w v hwv
  have hlin := hlin_of_C1 hreg
  classical
  let g : ℝ → ℝ → ℝ := fun s t =>
    if h : ∃ x ∈ S n, x w = s ∧ x v = t then D H w v (Classical.choose h) else 0
  have hg : ∀ x ∈ S n, g (x w) (x v) = D H w v x := by
    intro x hx
    have h : ∃ y ∈ S n, y w = x w ∧ y v = x v := ⟨x, hx, rfl, rfl⟩
    simp only [g, dif_pos h]
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
    exact hP w v hwv _ h1 x hx h2 h3
  refine ⟨fun a1 a2 b1 b2 => g a1 a2 - g b1 b2, ?_⟩
  intro m μ u π hμ hopt hint a b ha hb
  obtain ⟨θ, hθ⟩ := foc_rev hconv hreg hμ hopt hint
  obtain ⟨hSa, hθa⟩ := hθ a ha
  obtain ⟨hSb, hθb⟩ := hθ b hb
  simp only
  rw [hg _ hSa, hg _ hSb, ← F_sub hlin hSa, ← F_sub hlin hSb]
  have := hθa w; have := hθa v; have := hθb w; have := hθb v
  linarith

end beh225


/-! ### Theorem 2.14: definitions and (iii) ⇒ (i) -/

section t214
variable {H : (Fin n → ℝ) → ℝ}

/-- `(γ_w)_{w ≠ i,j}`, as a vector with zeros at `i, j` -/
def outside (i j : Fin n) (x : Fin n → ℝ) : Fin n → ℝ := fun w => if w = i ∨ w = j then 0 else x w

/-- invariance of the pair `{i,j}` (partB.tex line 127): in every problem (prior in the open simplex,
any action set `Fin m`) with `u(a,i) = u(a,j)` for all `a`, every optimal policy has `P(a|i) = P(a|j)`. -/
def Invariant (H : (Fin n → ℝ) → ℝ) (i j : Fin n) : Prop :=
  ∀ (m : ℕ) (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ) (π : Policy n m), μ ∈ S n →
    (∀ a, u a i = u a j) → Optimal H μ u π → ∀ a, Pr μ π a i = Pr μ π a j

/-- weak invariance: in every such problem (nonempty action set `Fin m`, `m ≥ 1`) some optimal policy
has `P(a|i) = P(a|j)`. -/
def WeakInvariant (H : (Fin n → ℝ) → ℝ) (i j : Fin n) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (μ : Fin n → ℝ) (u : Fin m → Fin n → ℝ), μ ∈ S n → (∀ a, u a i = u a j) →
    ∃ π : Policy n m, Optimal H μ u π ∧ ∀ a, Pr μ π a i = Pr μ π a j

/-- the form (iii): `H(γ) = σ Φ(γ_i/σ) + G(σ, (γ_w)_{w≠i,j})`, `σ = γ_i + γ_j`, on the set `X`, with `Φ`
strictly convex on `I` (for `σ = 0` the first term is `0`, as `0 * Φ(0) = 0`). -/
def PairForm (H : (Fin n → ℝ) → ℝ) (i j : Fin n) (I : Set ℝ) (X : Set (Fin n → ℝ)) : Prop :=
  ∃ Φ : ℝ → ℝ, ∃ G : ℝ → (Fin n → ℝ) → ℝ, StrictConvexOn ℝ I Φ ∧
    ∀ x ∈ X, H x = (x i + x j) * Φ (x i / (x i + x j)) + G (x i + x j) (outside i j x)

/-- the form (ii): `D_{ij}H(γ) = φ(γ_i/γ_j)` on the open simplex -/
def RatioForm (H : (Fin n → ℝ) → ℝ) (i j : Fin n) : Prop :=
  ∃ φ : ℝ → ℝ, ∀ x ∈ S n, D H i j x = φ (x i / x j)

lemma e_i (i j : Fin n) (hij : i ≠ j) : e i j i = 1 := by simp [e_apply, hij]
lemma e_j (i j : Fin n) (hij : i ≠ j) : e i j j = -1 := by simp [e_apply, Ne.symm hij]
lemma e_o {i j w : Fin n} (hi : w ≠ i) (hj : w ≠ j) : e i j w = 0 := by simp [e_apply, hi, hj]

lemma outside_add_e (i j : Fin n) (x : Fin n → ℝ) (c : ℝ) :
    outside i j (x + c • e i j) = outside i j x := by
  funext w
  simp only [outside]
  split_ifs with h
  · rfl
  · push Not at h
    simp [e_o h.1 h.2]

/-- **(iii) ⇒ (i)** of Theorem 2.14, without any differentiability: the form (iii) on the closed
simplex, with `Φ` strictly convex on `[0,1]`, makes `{i,j}` invariant (compression and Jensen). -/
theorem invariant_of_pairForm {i j : Fin n} (hij : i ≠ j) (hF : PairForm H i j (Set.Icc 0 1) (Δ n)) :
    Invariant H i j := by
  obtain ⟨Φ, G, hΦ, hH⟩ := hF
  intro m μ u π hμ hu hopt a
  have hfeas := hopt.1
  have hμi := hμ.1 i; have hμj := hμ.1 j
  set s := μ i + μ j with hs_def
  have hs : 0 < s := by linarith
  set ρ := μ i / s with hρ_def
  have hρ0 : 0 ≤ ρ := div_nonneg hμi.le hs.le
  have hρ1 : ρ ≤ 1 := by rw [hρ_def, div_le_one hs]; linarith
  have hρs : ρ * s = μ i := by rw [hρ_def]; field_simp
  let σ : Fin π.K → ℝ := fun k => π.γ k i + π.γ k j
  have hγnn : ∀ k w, 0 ≤ π.γ k w := fun k w => (hfeas.2.2.1 k).1 w
  have hσnn : ∀ k, 0 ≤ σ k := fun k => add_nonneg (hγnn k i) (hγnn k j)
  let γ' : Fin π.K → (Fin n → ℝ) := fun k => π.γ k + (σ k * ρ - π.γ k i) • e i j
  have hγ'i : ∀ k, γ' k i = σ k * ρ := fun k => by simp [γ', e_i i j hij]
  have hγ'j : ∀ k, γ' k j = σ k * (1 - ρ) := fun k => by simp [γ', e_j i j hij, σ]; ring
  have hγ'o : ∀ k w, w ≠ i → w ≠ j → γ' k w = π.γ k w := fun k w hi hj => by simp [γ', e_o hi hj]
  have hmean : ∀ w, ∑ k, π.p k * π.γ k w = μ w := by
    intro w; have := congrFun hfeas.2.2.2 w; simpa [Finset.sum_apply] using this
  have hsumσ : ∑ k, π.p k * σ k = s := by
    simp only [σ, mul_add, Finset.sum_add_distrib, hmean]
    exact hs_def.symm
  let π' : Policy n m := ⟨π.K, π.p, γ', π.act⟩
  have hfeas' : Feasible μ π' := by
    refine ⟨hfeas.1, hfeas.2.1, fun k => ⟨fun w => ?_, ?_⟩, ?_⟩
    · show 0 ≤ γ' k w
      by_cases hi : w = i
      · subst hi; rw [hγ'i]; exact mul_nonneg (hσnn k) hρ0
      · by_cases hj : w = j
        · subst hj; rw [hγ'j]; exact mul_nonneg (hσnn k) (by linarith)
        · rw [hγ'o k w hi hj]; exact hγnn k w
    · show ∑ w, γ' k w = 1
      simp only [γ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_e, mul_zero, add_zero]
      exact (hfeas.2.2.1 k).2
    · show ∑ k, π.p k • γ' k = μ
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, γ', Pi.add_apply, mul_add,
        Finset.sum_add_distrib, hmean]
      have : ∑ k, π.p k * ((σ k * ρ - π.γ k i) * e i j w) = (ρ * s - μ i) * e i j w := by
        simp only [← hsumσ, ← hmean i, Finset.mul_sum,
          ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [this, hρs, sub_self, zero_mul, add_zero]
  -- the cost comparison
  let t : Fin π.K → ℝ := fun k => π.γ k i / σ k
  have hσt : ∀ k, σ k * t k = π.γ k i := by
    intro k
    by_cases h0 : σ k = 0
    · have : π.γ k i = 0 := by have := hγnn k i; have := hγnn k j; simp only [σ] at h0; linarith
      rw [h0, this, zero_mul]
    · simp only [t]; field_simp
  have ht01 : ∀ k, t k ∈ Set.Icc (0:ℝ) 1 := by
    intro k
    refine ⟨div_nonneg (hγnn k i) (hσnn k), div_le_one_of_le₀ ?_ (hσnn k)⟩
    simp only [σ]; linarith [hγnn k j]
  have hHγ : ∀ k, H (π.γ k) = σ k * Φ (t k) + G (σ k) (outside i j (π.γ k)) :=
    fun k => hH _ (hfeas.2.2.1 k)
  have hHγ' : ∀ k, H (γ' k) = σ k * Φ ρ + G (σ k) (outside i j (π.γ k)) := by
    intro k
    rw [hH _ (hfeas'.2.2.1 k)]
    have h1 : γ' k i + γ' k j = σ k := by rw [hγ'i, hγ'j]; ring
    have h2 : outside i j (γ' k) = outside i j (π.γ k) := outside_add_e i j _ _
    rw [h1, h2]
    show σ k * Φ (γ' k i / σ k) + _ = _
    rw [hγ'i]
    by_cases h0 : σ k = 0
    · rw [h0]; simp
    · congr 2; field_simp
  have hdot : ∀ k, dot (γ' k) (u (π.act k)) = dot (π.γ k) (u (π.act k)) := by
    intro k
    simp only [dot, γ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have : ∑ w, (σ k * ρ - π.γ k i) * e i j w * u (π.act k) w = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [show ∑ w, e i j w * u (π.act k) w = u (π.act k) i - u (π.act k) j by
        simp only [mul_comm (e i j _)]; exact sum_mul_e _ i j]
      rw [hu, sub_self, mul_zero]
    rw [this, add_zero]
  have hval : val H μ u π' - val H μ u π = ∑ k, π.p k * σ k * (Φ (t k) - Φ ρ) := by
    show (∑ k, π.p k * dot (γ' k) (u (π.act k)) - (∑ k, π.p k * H (γ' k) - H μ)) -
      (∑ k, π.p k * dot (π.γ k) (u (π.act k)) - (∑ k, π.p k * H (π.γ k) - H μ)) = _
    calc _ = ∑ k, π.p k * H (π.γ k) - ∑ k, π.p k * H (γ' k) := by simp only [hdot]; ring
      _ = ∑ k, (π.p k * H (π.γ k) - π.p k * H (γ' k)) := (Finset.sum_sub_distrib _ _).symm
      _ = _ := Finset.sum_congr rfl (fun k _ => by rw [hHγ k, hHγ' k]; ring)
  have hle := hopt.2 π' hfeas'
  -- Jensen
  let wt : Fin π.K → ℝ := fun k => π.p k * σ k / s
  have hwt0 : ∀ k ∈ Finset.univ, 0 ≤ wt k := fun k _ => div_nonneg (mul_nonneg (hfeas.1 k) (hσnn k)) hs.le
  have hwt1 : ∑ k ∈ Finset.univ, wt k = 1 := by
    simp only [wt, ← Finset.sum_div, hsumσ]; field_simp
  have hwtt : ∑ k ∈ Finset.univ, wt k • t k = ρ := by
    simp only [wt, smul_eq_mul]
    have : ∀ k, π.p k * σ k / s * t k = π.p k * π.γ k i / s := fun k => by
      rw [← hσt k]; ring
    simp only [this, ← Finset.sum_div, hmean i]
    exact hρ_def.symm
  have hJ : Φ (∑ k ∈ Finset.univ, wt k • t k) ≤ ∑ k ∈ Finset.univ, wt k • Φ (t k) :=
    hΦ.convexOn.map_sum_le hwt0 hwt1 (fun k _ => ht01 k)
  have hJeq : Φ (∑ k ∈ Finset.univ, wt k • t k) = ∑ k ∈ Finset.univ, wt k • Φ (t k) := by
    refine le_antisymm hJ ?_
    rw [hwtt]
    have h1 : ∑ k ∈ Finset.univ, wt k • Φ (t k) = (∑ k, π.p k * σ k * Φ (t k)) / s := by
      simp only [wt, smul_eq_mul, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have h2 : ∑ k, π.p k * σ k * (Φ (t k) - Φ ρ) = ∑ k, π.p k * σ k * Φ (t k) - s * Φ ρ := by
      rw [← hsumσ, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1, div_le_iff₀ hs]
    linarith
  have hall := (hΦ.map_sum_eq_iff_of_nonneg hwt0 hwt1 (fun k _ => ht01 k)).1 hJeq
  have htρ : ∀ k, wt k ≠ 0 → t k = ρ := by
    intro k hk
    rw [← hwtt]
    have : ∀ l ∈ Finset.univ, wt l • t l = wt l • t k := by
      intro l _
      by_cases hl : wt l = 0
      · simp [hl]
      · rw [hall (Finset.mem_univ l) hl (Finset.mem_univ k) hk]
    rw [Finset.sum_congr rfl this, ← Finset.sum_smul, hwt1, one_smul]
  -- conclusion, termwise
  simp only [Pr]
  rw [div_eq_div_iff hμi.ne' hμj.ne', Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs
  · by_cases hk : wt k = 0
    · have h0 : π.p k * σ k = 0 := by
        simp only [wt, div_eq_zero_iff, hs.ne', or_false] at hk; exact hk
      have hsum0 : π.p k * π.γ k i + π.p k * π.γ k j = 0 := by rw [← mul_add]; exact h0
      have n1 := mul_nonneg (hfeas.1 k) (hγnn k i)
      have n2 := mul_nonneg (hfeas.1 k) (hγnn k j)
      have hpi : π.p k * π.γ k i = 0 := by linarith
      have hpj : π.p k * π.γ k j = 0 := by linarith
      rw [hpi, hpj]; ring
    · have h1 := htρ k hk
      have hi : π.γ k i = σ k * ρ := by rw [← h1, hσt k]
      have hj : π.γ k j = σ k * (1 - ρ) := by simp only [σ] at hi ⊢; linarith
      rw [hi, hj, hρ_def]
      field_simp
      ring
  · ring

end t214

/-! ### Theorem 2.14: (i), (i′) ⇒ (ii) ⇒ (iii) on the open simplex -/

section t214b
variable {H : (Fin n → ℝ) → ℝ}

lemma sum_Pa (π : Policy n m) : ∑ a, Pa π a = ∑ k, π.p k := by
  simp only [Pa]; rw [Finset.sum_comm]; simp

lemma Pr_of_support {μ : Fin n → ℝ} {π : Policy n m} {xs : Fin m → (Fin n → ℝ)}
    (hp0 : ∀ k, 0 ≤ π.p k) (hchar : ∀ k, 0 < π.p k → π.γ k = xs (π.act k)) (a : Fin m) (w : Fin n) :
    Pr μ π a w = Pa π a * xs a w / μ w := by
  simp only [Pr, Pa, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs with h
  · rcases (hp0 k).lt_or_eq with hk | hk
    · rw [hchar k hk, h]
    · rw [← hk]; ring
  · ring

lemma mean_of_support {μ : Fin n → ℝ} {π : Policy n m} {xs : Fin m → (Fin n → ℝ)}
    (hπ : Feasible μ π) (hchar : ∀ k, 0 < π.p k → π.γ k = xs (π.act k)) :
    ∑ a, Pa π a • xs a = μ := by
  funext w
  have hm := congrFun hπ.2.2.2 w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢
  rw [← hm]
  simp only [Pa, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rcases (hπ.1 k).lt_or_eq with hk | hk
  · rw [hchar k hk]; simp
  · rw [← hk]; simp

lemma ratio_alg {xi xj yi yj mi mj c : ℝ} (hc : c ≠ 0) (hmi : 0 < mi) (hmj : 0 < mj) (hxj : 0 < xj)
    (hyj : 0 < yj) (h0 : c * xi / mi = c * xj / mj) (h1 : c * yi / mi = c * yj / mj) :
    xi / xj = yi / yj := by
  rw [div_eq_div_iff hmi.ne' hmj.ne'] at h0 h1
  rw [div_eq_div_iff hxj.ne' hyj.ne']
  have : c * mj * (xi * yj - yi * xj) = 0 := by linear_combination yj * h0 - xj * h1
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hc hmj.ne')
  · linarith

/-- the two-point problem with `u(a,i) = u(a,j)` (the note's Lemma L:real(b), "if" part) -/
lemma two_point_inv (hreg : CkOnS 1 H) {i j : Fin n} (hij : i ≠ j) {x y : Fin n → ℝ}
    (hx : x ∈ S n) (hy : y ∈ S n) (hD : D H i j x = D H i j y) :
    ∀ a : Fin 2, (fun a w => F H w ((![x, y] : Fin 2 → (Fin n → ℝ)) a) +
      (Pi.single i (- D H i j x) : Fin n → ℝ) w) a i =
      (fun a w => F H w ((![x, y] : Fin 2 → (Fin n → ℝ)) a) +
      (Pi.single i (- D H i j x) : Fin n → ℝ) w) a j := by
  have hlin := hlin_of_C1 hreg
  intro a
  have hxs : (![x, y] : Fin 2 → (Fin n → ℝ)) a ∈ S n := by fin_cases a <;> simp [hx, hy]
  have h1 := F_sub hlin hxs i j
  have h2 : D H i j ((![x, y] : Fin 2 → (Fin n → ℝ)) a) = D H i j x := by
    fin_cases a
    · rfl
    · exact hD.symm
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)]
  linarith

/-- (i) ⇒ property (P) of the note (Lemma L:conn): equal `D_{ij}H` forces equal ratio `γ_i/γ_j` -/
lemma P_of_inv (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {i j : Fin n} (hij : i ≠ j)
    (hI : Invariant H i j) {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n)
    (hD : D H i j x = D H i j y) : x i / x j = y i / y j := by
  let q : Fin 2 → ℝ := ![1/2, 1/2]
  let xs : Fin 2 → (Fin n → ℝ) := ![x, y]
  have hq : ∀ a, 0 < q a := by intro a; fin_cases a <;> simp [q]
  have hq1 : ∑ a, q a = 1 := by simp [q, Fin.sum_univ_two]; norm_num
  have hxs : ∀ a, xs a ∈ S n := by intro a; fin_cases a <;> simp [xs, hx, hy]
  have hμ : ∑ a, q a • xs a ∈ S n := by
    have : ∑ a, q a • xs a = (1/2:ℝ) • x + (1/2:ℝ) • y := by simp [q, xs, Fin.sum_univ_two]
    rw [this]; exact mid_mem hx hy
  have hopt := (tangent_optimal hconv hreg hq hq1 hxs (Pi.single i (- D H i j x))).1
  have hu := two_point_inv hreg hij hx hy hD
  have h0 := hI 2 _ _ _ hμ hu hopt 0
  have h1 := hI 2 _ _ _ hμ hu hopt 1
  rw [canon_Pr, canon_Pr] at h0 h1
  exact ratio_alg (c := 1/2) (by norm_num) (hμ.1 i) (hμ.1 j) (hx.1 j) (hy.1 j) h0 h1

/-- (i′) ⇒ property (P) -/
lemma P_of_winv (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {i j : Fin n} (hij : i ≠ j)
    (hW : WeakInvariant H i j) {x y : Fin n → ℝ} (hx : x ∈ S n) (hy : y ∈ S n)
    (hD : D H i j x = D H i j y) : x i / x j = y i / y j := by
  by_cases hxy : x = y
  · rw [hxy]
  let q : Fin 2 → ℝ := ![1/2, 1/2]
  let xs : Fin 2 → (Fin n → ℝ) := ![x, y]
  have hq : ∀ a, 0 < q a := by intro a; fin_cases a <;> simp [q]
  have hq1 : ∑ a, q a = 1 := by simp [q, Fin.sum_univ_two]; norm_num
  have hxs : ∀ a, xs a ∈ S n := by intro a; fin_cases a <;> simp [xs, hx, hy]
  have hs : ∑ a, q a • xs a = (1/2:ℝ) • x + (1/2:ℝ) • y := by simp [q, xs, Fin.sum_univ_two]
  have hμ : ∑ a, q a • xs a ∈ S n := by rw [hs]; exact mid_mem hx hy
  have hu := two_point_inv hreg hij hx hy hD
  obtain ⟨π, hopt, hPr⟩ := hW 2 (by norm_num) _ (fun a w => F H w ((![x, y] : Fin 2 → (Fin n → ℝ)) a) +
    (Pi.single i (- D H i j x) : Fin n → ℝ) w) hμ hu
  have hchar := (((tangent_optimal hconv hreg hq hq1 hxs (Pi.single i (- D H i j x))).2 π).1 hopt).2
  have hmean := mean_of_support hopt.1 hchar
  have hsum : Pa π 0 + Pa π 1 = 1 := by
    have := sum_Pa π; rw [Fin.sum_univ_two, hopt.1.2.1] at this; exact this
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hxy
  have hPa0 : Pa π 0 = 1/2 := by
    have := congrFun hmean w
    rw [hs] at this
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have h' : (Pa π 0 - 1/2) * (x w - y w) = 0 := by
      have h1 : Pa π 1 = 1 - Pa π 0 := by linarith
      have hm' : Pa π 0 * x w + Pa π 1 * y w = 1 / 2 * x w + 1 / 2 * y w := this
      rw [h1] at hm'; linear_combination hm'
    rcases mul_eq_zero.1 h' with h | h
    · linarith
    · exact absurd (sub_eq_zero.1 h) hw
  have h0 := hPr 0
  rw [Pr_of_support hopt.1.1 hchar, Pr_of_support hopt.1.1 hchar, hPa0] at h0
  have h1 := hPr 1
  rw [Pr_of_support hopt.1.1 hchar, Pr_of_support hopt.1.1 hchar,
    show Pa π 1 = 1/2 by linarith] at h1
  exact ratio_alg (c := 1/2) (by norm_num) (hμ.1 i) (hμ.1 j) (hx.1 j) (hy.1 j) h0 h1

/-- the note's Lemma L:conn, in the form: property (P) gives the ratio form (ii). Proved by the
intermediate value theorem on a segment of a ratio level set and on its image under a small
ratio-changing map (no use of Lemma L:mono). -/
theorem ratioForm_of_P (hreg : CkOnS 1 H) {i j : Fin n} (hij : i ≠ j)
    (hP : ∀ x ∈ S n, ∀ y ∈ S n, D H i j x = D H i j y → x i / x j = y i / y j) :
    RatioForm H i j := by
  have key : ∀ a ∈ S n, ∀ b ∈ S n, a i / a j = b i / b j → D H i j a = D H i j b := by
    obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
    have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
    let Dg : (Fin n → ℝ) → ℝ := fun z => fderiv ℝ G z (e i j)
    have hDg : ∀ z ∈ S n, D H i j z = Dg z := fun z hz => D_eq_fderiv hU hSU hGd hHG i j hz
    have hDc : ContinuousOn Dg U :=
      (hG.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const
    have hseg : ∀ a ∈ S n, ∀ b ∈ S n, a i / a j = b i / b j → ∀ t ∈ Set.Icc (0:ℝ) 1,
        (1 - t) • a + t • b ∈ S n ∧ ((1 - t) • a + t • b) i / ((1 - t) • a + t • b) j = a i / a j := by
      intro a ha b hb hab t ht
      have hm : (1 - t) • a + t • b ∈ S n := convex_S n ha hb (by linarith [ht.2]) ht.1 (by ring)
      refine ⟨hm, ?_⟩
      rw [div_eq_div_iff (hm.1 j).ne' (ha.1 j).ne']
      rw [div_eq_div_iff (ha.1 j).ne' (hb.1 j).ne'] at hab
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-t) * hab
    have hivt : ∀ a ∈ S n, ∀ b ∈ S n, a i / a j = b i / b j → ∀ r, Dg a ≤ r → r ≤ Dg b →
        ∃ t ∈ Set.Icc (0:ℝ) 1, Dg ((1 - t) • a + t • b) = r := by
      intro a ha b hb hab r h1 h2
      have hcont : ContinuousOn (fun t : ℝ => Dg ((1 - t) • a + t • b)) (Set.Icc 0 1) :=
        hDc.comp (by fun_prop) (fun t ht => hSU (hseg a ha b hb hab t ht).1)
      have hr : r ∈ Set.Icc ((fun t : ℝ => Dg ((1 - t) • a + t • b)) 0)
          ((fun t : ℝ => Dg ((1 - t) • a + t • b)) 1) := by
        simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]; exact ⟨h1, h2⟩
      obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc zero_le_one hcont hr
      exact ⟨t, ht, hteq⟩
    -- the ratio-changing perturbation `z ↦ z + δ z_j (e_i − e_j)`
    let P : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun δ z => z + δ • (z j • e i j)
    have hPi : ∀ δ z, P δ z i = z i + δ * z j := fun δ z => by simp [P, e_i i j hij]
    have hPj : ∀ δ z, P δ z j = z j - δ * z j := fun δ z => by simp [P, e_j i j hij]; ring
    have hPS : ∀ z ∈ S n, ∀ᶠ δ in nhds (0:ℝ), P δ z ∈ S n := fun z hz =>
      mem_S_line hz (z j • e i j)
        (by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_e, mul_zero])
    have hPc : ∀ z ∈ S n, ContinuousAt (fun δ : ℝ => Dg (P δ z)) 0 := fun z hz =>
      (hDc.continuousAt (hU.mem_nhds (hSU hz))).comp_of_eq (by fun_prop) (by simp [P])
    have hPrat : ∀ δ, ∀ z ∈ S n, ∀ z' ∈ S n, P δ z ∈ S n → P δ z' ∈ S n → z i / z j = z' i / z' j →
        P δ z i / P δ z j = P δ z' i / P δ z' j := by
      intro δ z hz z' hz' hPz hPz' hzz
      rw [div_eq_div_iff (hPz.1 j).ne' (hPz'.1 j).ne', hPi, hPj, hPi, hPj]
      rw [div_eq_div_iff (hz.1 j).ne' (hz'.1 j).ne'] at hzz
      linear_combination (1 - δ) * hzz
    have hPne : ∀ δ, δ ≠ 0 → ∀ z ∈ S n, P δ z ∈ S n → P δ z i / P δ z j ≠ z i / z j := by
      intro δ hδ z hz hPz h
      rw [div_eq_div_iff (hPz.1 j).ne' (hz.1 j).ne', hPi, hPj] at h
      have : δ * (z j * (z j + z i)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h1 | h1
      · exact hδ h1
      · have := mul_pos (hz.1 j) (add_pos (hz.1 j) (hz.1 i)); linarith
    have hcontra : ∀ a ∈ S n, ∀ b ∈ S n, a i / a j = b i / b j → Dg a < Dg b → False := by
      intro a ha b hb hab hlt
      obtain ⟨t, ht, hta⟩ := hivt a ha b hb hab ((Dg a + Dg b) / 2) (by linarith) (by linarith)
      have hevA : ∀ᶠ δ in nhds (0:ℝ), Dg (P δ a) < (Dg a + Dg b) / 2 :=
        (hPc a ha).eventually_lt continuousAt_const (by simp [P]; linarith)
      have hevB : ∀ᶠ δ in nhds (0:ℝ), (Dg a + Dg b) / 2 < Dg (P δ b) :=
        continuousAt_const.eventually_lt (hPc b hb) (by simp [P]; linarith)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
        (((hPS a ha).and hevA).and ((hPS b hb).and hevB))
      have hδ : dist (ε / 2) 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
      obtain ⟨⟨hA1, hA3⟩, ⟨hB1, hB3⟩⟩ := hball hδ
      have hPab := hPrat (ε / 2) a ha b hb hA1 hB1 hab
      obtain ⟨t', ht', ht'eq⟩ := hivt _ hA1 _ hB1 hPab _ hA3.le hB3.le
      have hP1 := hseg a ha b hb hab t ht
      have hP2 := hseg _ hA1 _ hB1 hPab t' ht'
      have h := hP (_) hP1.1 (_) hP2.1 (by rw [hDg _ hP1.1, hDg _ hP2.1, hta, ht'eq])
      rw [hP1.2, hP2.2] at h
      exact hPne (ε / 2) (by linarith) a ha hA1 h.symm
    intro a ha b hb hab
    rw [hDg a ha, hDg b hb]
    rcases lt_trichotomy (Dg a) (Dg b) with h | h | h
    · exact (hcontra a ha b hb hab h).elim
    · exact h
    · exact (hcontra b hb a ha hab.symm h).elim
  classical
  refine ⟨fun r => if h : ∃ x ∈ S n, x i / x j = r then D H i j (Classical.choose h) else 0,
    fun x hx => ?_⟩
  have h : ∃ y ∈ S n, y i / y j = x i / x j := ⟨x, hx, rfl⟩
  simp only [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact key x hx _ h1 h2.symm

/-- derivative of `H` along an affinely parametrised line -/
lemma line_hasDeriv {G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hSU : S n ⊆ U)
    (hGd : DifferentiableOn ℝ G U) (hHG : Set.EqOn H G (S n)) {z d : Fin n → ℝ} (hd : ∑ u, d u = 0)
    (α β τ0 : ℝ) (hp : z + (α * τ0 + β) • d ∈ S n) :
    HasDerivAt (fun τ => H (z + (α * τ + β) • d)) (fderiv ℝ G (z + (α * τ0 + β) • d) d * α) τ0 := by
  have h1 := hasDerivAt_line hU hSU hGd hHG hp hd
  have h2 : HasDerivAt (fun τ : ℝ => α * (τ - τ0)) α τ0 := by
    simpa using ((hasDerivAt_id τ0).sub_const τ0).const_mul α
  have h3 := h1.comp_of_eq τ0 h2 (by ring)
  have heq : (fun τ => H (z + (α * τ + β) • d)) =
      (fun t => H ((z + (α * τ0 + β) • d) + t • d)) ∘ (fun τ => α * (τ - τ0)) := by
    funext τ; simp only [Function.comp]; congr 1; funext u; simp; ring
  rw [heq]; exact h3

/-- **(ii) ⇒ (iii) on the open simplex** (Theorem 2.14), under `C^1`: the ratio form gives
`H = σ Φ(γ_i/σ) + G(σ, (γ_w)_{w≠i,j})` on `S`, with `Φ` strictly convex on `(0,1)`. -/
theorem pairForm_of_ratioForm (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {i j : Fin n}
    (hij : i ≠ j) (hR : RatioForm H i j) : PairForm H i j (Set.Ioo 0 1) (S n) := by
  obtain ⟨φ, hφ⟩ := hR
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hreg
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by norm_num)
  have hDφ : ∀ z ∈ S n, fderiv ℝ G z (e i j) = φ (z i / z j) := fun z hz => by
    rw [← D_eq_fderiv hU hSU hGd hHG i j hz, hφ z hz]
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  let x0 : Fin n → ℝ := fun _ => 1 / n
  have hx0 : x0 ∈ S n := ⟨fun _ => by positivity, by simp [x0]; field_simp⟩
  set σ0 := x0 i + x0 j with hσ0_def
  have hσ0 : 0 < σ0 := add_pos (hx0.1 i) (hx0.1 j)
  let A : ℝ → (Fin n → ℝ) := fun s => x0 + (σ0 * s + -x0 i) • e i j
  have hAi : ∀ s, A s i = σ0 * s := fun s => by simp [A, e_i i j hij]
  have hAj : ∀ s, A s j = σ0 * (1 - s) := fun s => by simp [A, e_j i j hij, hσ0_def]; ring
  have hA : ∀ s ∈ Set.Ioo (0:ℝ) 1, A s ∈ S n := by
    intro s hs
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hi : w = i
      · subst hi; rw [hAi]; exact mul_pos hσ0 hs.1
      · by_cases hj : w = j
        · subst hj; rw [hAj]; exact mul_pos hσ0 (by linarith [hs.2])
        · simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_o hi hj, mul_zero, add_zero]
          exact hx0.1 w
    · simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_e, mul_zero, add_zero]
      exact hx0.2
  let Φ : ℝ → ℝ := fun s => H (A s) / σ0
  have hΦd : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt Φ (φ (s / (1 - s))) s := by
    intro s hs
    have h := (line_hasDeriv hU hSU hGd hHG (sum_e i j) σ0 (-x0 i) s (hA s hs)).div_const σ0
    rw [hDφ _ (hA s hs), hAi, hAj] at h
    convert h using 1
    have h1 : (1 - s) ≠ 0 := by linarith [hs.2]
    rw [mul_div_assoc, div_self hσ0.ne', mul_one]
    congr 1; field_simp
  let Gf : ℝ → (Fin n → ℝ) → ℝ := fun σ o =>
    H (o + (σ / 2) • (Pi.single i 1 + Pi.single j 1)) - σ * Φ (1 / 2)
  refine ⟨Φ, Gf, ⟨convex_Ioo 0 1, ?_⟩, ?_⟩
  · intro s1 hs1 s2 hs2 hne a b ha hb hab
    have hAne : A s1 ≠ A s2 := by
      intro h; have := congrFun h i; rw [hAi, hAi] at this
      exact hne (mul_left_cancel₀ hσ0.ne' this)
    have hAc : A (a • s1 + b • s2) = a • A s1 + b • A s2 := by
      funext u; simp only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : b = 1 - a := by linarith
      subst this; ring
    have hlt := hconv.2 (S_sub_Δ (hA s1 hs1)) (S_sub_Δ (hA s2 hs2)) hAne ha hb hab
    show H (A (a • s1 + b • s2)) / σ0 < a • (H (A s1) / σ0) + b • (H (A s2) / σ0)
    rw [hAc, smul_eq_mul, smul_eq_mul, mul_div_assoc', mul_div_assoc', ← add_div,
      div_lt_div_iff_of_pos_right hσ0]
    simpa only [smul_eq_mul] using hlt
  · intro x hx
    set σ := x i + x j with hσ_def
    have hσ : 0 < σ := add_pos (hx.1 i) (hx.1 j)
    let g : ℝ → ℝ := fun τ => H (x + (1 * τ + 0) • e i j) - σ * Φ ((x i + τ) / σ)
    have hgd : ∀ τ ∈ Set.Ioo (-x i) (x j), HasDerivAt g 0 τ := by
      intro τ hτ
      have hp : x + (1 * τ + 0) • e i j ∈ S n := by
        refine ⟨fun w => ?_, ?_⟩
        · by_cases hi : w = i
          · subst hi; simp [e_i w j hij]; linarith [hτ.1]
          · by_cases hj : w = j
            · subst hj; simp [e_j i w hij]; linarith [hτ.2]
            · simp [e_o hi hj]; exact hx.1 w
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, sum_e, mul_zero, add_zero]
          exact hx.2
      have hs : (x i + τ) / σ ∈ Set.Ioo (0:ℝ) 1 := by
        constructor
        · exact div_pos (by linarith [hτ.1]) hσ
        · rw [div_lt_one hσ]; linarith [hτ.2]
      have h1 := line_hasDeriv hU hSU hGd hHG (sum_e i j) 1 0 τ hp
      have h2 : HasDerivAt (fun τ : ℝ => (x i + τ) / σ) (1 / σ) τ := by
        simpa using ((hasDerivAt_id τ).const_add (x i)).div_const σ
      have h3 := ((hΦd _ hs).comp τ h2).const_mul σ
      have h4 := h1.sub h3
      rw [hDφ _ hp] at h4
      have h5 : HasDerivAt g _ τ := h4
      convert h5 using 1
      have hpi : (x + (1 * τ + 0) • e i j) i = x i + τ := by simp [e_i i j hij]
      have hpj : (x + (1 * τ + 0) • e i j) j = x j - τ := by simp [e_j i j hij]; ring
      rw [hpi, hpj]
      have hxj : x j - τ ≠ 0 := by linarith [hτ.2]
      have hrat : (x i + τ) / σ / (1 - (x i + τ) / σ) = (x i + τ) / (x j - τ) := by
        have h1 : 1 - (x i + τ) / σ = (x j - τ) / σ := by
          field_simp; rw [hσ_def]; ring
        rw [h1, div_div_div_cancel_right₀ hσ.ne']
      rw [hrat]; field_simp; ring
    have hconst : ∀ τ1 ∈ Set.Ioo (-x i) (x j), ∀ τ2 ∈ Set.Ioo (-x i) (x j), g τ1 = g τ2 := by
      intro τ1 h1 τ2 h2
      exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
        (fun τ hτ => (hgd τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => (hgd τ hτ).deriv) h1 h2
    have h0 : (0:ℝ) ∈ Set.Ioo (-x i) (x j) := ⟨by linarith [hx.1 i], hx.1 j⟩
    have hm : σ / 2 - x i ∈ Set.Ioo (-x i) (x j) := ⟨by linarith, by linarith⟩
    have := hconst 0 h0 _ hm
    simp only [g, mul_zero, add_zero, zero_smul, one_mul] at this
    have hy : outside i j x + (σ / 2) • (Pi.single i 1 + Pi.single j 1) = x + (σ / 2 - x i) • e i j := by
      funext w
      simp only [outside, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_apply, Pi.single_apply]
      by_cases hi : w = i
      · subst hi; simp [hij]
      · by_cases hj : w = j
        · subst hj; simp [hi, Ne.symm hij]; rw [hσ_def]; ring
        · simp [hi, hj]
    show H x = σ * Φ (x i / σ) + Gf σ (outside i j x)
    simp only [Gf, hy]
    have hhalf : (x i + (σ / 2 - x i)) / σ = 1 / 2 := by field_simp; ring
    rw [hhalf] at this
    linarith

end t214b

/-! ### Theorem 2.14: summary theorem -/

/-- **Theorem 2.14** (specialised: interior form of (iii); see the header). Under strict convexity and `C^1`:
(i) ⇒ (ii), (i′) ⇒ (ii), (ii) ⇒ (iii) on the open simplex, and (iii) on the closed simplex ⇒ (i). -/
theorem T214 {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H) (hreg : CkOnS 1 H) {i j : Fin n}
    (hij : i ≠ j) :
    (Invariant H i j → RatioForm H i j) ∧ (WeakInvariant H i j → RatioForm H i j) ∧
    (RatioForm H i j → PairForm H i j (Set.Ioo 0 1) (S n)) ∧
    (PairForm H i j (Set.Icc 0 1) (Δ n) → Invariant H i j) :=
  ⟨fun hI => ratioForm_of_P hreg hij (fun _ hx _ hy hD => P_of_inv hconv hreg hij hI hx hy hD),
   fun hW => ratioForm_of_P hreg hij (fun _ hx _ hy hD => P_of_winv hconv hreg hij hW hx hy hD),
   pairForm_of_ratioForm hconv hreg hij,
   invariant_of_pairForm hij⟩

end LPB2

