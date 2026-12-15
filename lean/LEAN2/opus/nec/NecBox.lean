/-
eq:layer:nec (APPROACH/claims/eq.tex, Theorem eq:layer:nec), file NecBox (opus/nec):
elementary facts on g_n = □^n h for every n (the document's Lemma eqP:layer:facts and the
"two positive parts" step of Step 2 in the proof of Theorem eq:layer:nec).

`boxn n h s` (LayerShape, unchanged) is the document's □^n h(s) = inf{Σ h(x_i) : x_i ∈ [0,1], Σ x_i = s}.

Proved here:
* `boxn_le`, `le_boxn`, `boxn_le_self`, `boxn_le_pair` : the infimum against single splits.
* `boxn_mono`   : g_n is nondecreasing on [0,1] (h ∈ H, n ≥ 1).
* `subadd`, `subadd_sum` : a concave h on [0,t] with h(0)=0 is subadditive there.
* `boxn_eq_of_conc` : Lemma eqP:layer:facts (b): g_n = h on [0,t] when h is concave on [0,t].
* `three_two`, `reduce2` : with 2s ≤ 3t, any split of s is no cheaper than some split into two parts
  (merge two parts whose sum is ≤ 2s/3 ≤ t; this replaces "the optimal split with fewest positive parts").
* `box_two_parts` : g_n(s) ≥ h(s-y) + h(y) for some 0 ≤ y ≤ s/2 (continuity of h gives a minimiser).
-/
import LayerShape
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ContinuousOn

open Set

namespace LayerNec
open EqBase LayerOpus

variable {h : ℝ → ℝ}

lemma weight_nonneg (hw : IsWeight h) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ h x := by
  have := hw.mono ⟨le_rfl, zero_le_one⟩ hx hx.1
  rwa [hw.zero] at this

lemma boxn_bdd (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) (n : ℕ) (s : ℝ) :
    BddBelow {v | ∃ x : Fin n → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ ∑ i, x i = s ∧ v = ∑ i, h (x i)} :=
  ⟨0, by rintro v ⟨x, hx, -, rfl⟩; exact Finset.sum_nonneg fun i _ => hnn _ (hx i)⟩

lemma boxn_le (hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) : boxn n h (∑ i, x i) ≤ ∑ i, h (x i) :=
  csInf_le (boxn_bdd hnn n _) ⟨x, hx, rfl, rfl⟩

lemma le_boxn {n : ℕ} (hn : 1 ≤ n) {s c : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (H : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) → ∑ i, x i = s → c ≤ ∑ i, h (x i)) :
    c ≤ boxn n h s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine le_csInf ⟨_, Fin.cons s (fun _ => 0), ?_, ?_, rfl⟩ ?_
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hs
    · simp
  · simp [Fin.sum_univ_succ]
  · rintro v ⟨x, hx, hsum, rfl⟩
    exact H x hx hsum

lemma boxn_le_self (hw : IsWeight h) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    boxn n h s ≤ h s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hx : ∀ i, (Fin.cons s (fun _ => 0) : Fin (m+1) → ℝ) i ∈ Icc (0:ℝ) 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hs
    · simp
  have := boxn_le (fun x hx => weight_nonneg hw hx) hx
  simpa [Fin.sum_univ_succ, hw.zero] using this

lemma boxn_le_pair (hw : IsWeight h) {n : ℕ} (hn : 2 ≤ n) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) : boxn n h (u + v) ≤ h u + h v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hx : ∀ i, (Fin.cons u (Fin.cons v (fun _ => 0)) : Fin (m+2) → ℝ) i ∈ Icc (0:ℝ) 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hu
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hv
      · simp
  have := boxn_le (fun x hx => weight_nonneg hw hx) hx
  simpa [Fin.sum_univ_succ, hw.zero] using this

/-- g_n is nondecreasing on [0,1] -/
lemma boxn_mono (hw : IsWeight h) {n : ℕ} (hn : 1 ≤ n) : MonotoneOn (boxn n h) (Icc 0 1) := by
  have hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x := fun x hx => weight_nonneg hw hx
  intro s hs s' hs' hss'
  refine le_boxn hn hs' (fun x' hx' hsum => ?_)
  rcases hs'.1.eq_or_lt with h0 | hpos
  · have hss : s = ∑ i, x' i := by rw [hsum]; linarith [hs.1]
    rw [hss]
    exact boxn_le hnn hx'
  · set r := s / s' with hr
    have hr0 : 0 ≤ r := div_nonneg hs.1 hpos.le
    have hr1 : r ≤ 1 := (div_le_one hpos).2 hss'
    have hx : ∀ i, (fun i => r * x' i) i ∈ Icc (0:ℝ) 1 := fun i =>
      ⟨mul_nonneg hr0 (hx' i).1, (mul_le_of_le_one_left (hx' i).1 hr1).trans (hx' i).2⟩
    have hs_eq : ∑ i, r * x' i = s := by
      rw [← Finset.mul_sum, hsum, hr]; field_simp
    calc boxn n h s = boxn n h (∑ i, r * x' i) := by rw [hs_eq]
      _ ≤ ∑ i, h (r * x' i) := boxn_le hnn hx
      _ ≤ ∑ i, h (x' i) := Finset.sum_le_sum fun i _ =>
          hw.mono (hx i) (hx' i) (mul_le_of_le_one_left (hx' i).1 hr1)

lemma boxn_zero (hw : IsWeight h) {n : ℕ} (hn : 1 ≤ n) : boxn n h 0 = 0 := by
  have hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x := fun x hx => weight_nonneg hw hx
  refine le_antisymm ?_ ?_
  · have := boxn_le_self hw hn (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1)
    rwa [hw.zero] at this
  · exact le_boxn hn ⟨le_rfl, zero_le_one⟩ (fun x hx _ => Finset.sum_nonneg fun i _ => hnn _ (hx i))

/-! ## Subadditivity of a concave piece -/

lemma subadd {t : ℝ} (hcc : ConcaveOn ℝ (Icc 0 t) h) (h0 : h 0 = 0) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ t) : h (a + b) ≤ h a + h b := by
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp [h0]
  set s := a + b with hsdef
  have h0m : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl, by linarith⟩
  have hsm : s ∈ Icc 0 t := ⟨hs.le, hab⟩
  have k1 := hcc.2 h0m hsm (div_nonneg hb hs.le) (div_nonneg ha hs.le)
    (by rw [← add_div, div_eq_one_iff_eq hs.ne'] <;> linarith)
  have k2 := hcc.2 h0m hsm (div_nonneg ha hs.le) (div_nonneg hb hs.le)
    (by rw [← add_div, div_eq_one_iff_eq hs.ne'] <;> linarith)
  simp only [smul_eq_mul, mul_zero, zero_add, h0] at k1 k2
  have e1 : a / s * s = a := by field_simp
  have e2 : b / s * s = b := by field_simp
  rw [e1] at k1
  rw [e2] at k2
  have e3 : a / s * h s + b / s * h s = h s := by
    rw [← add_mul, ← add_div, (div_eq_one_iff_eq hs.ne').2 hsdef.symm, one_mul]
  linarith

lemma subadd_sum {t : ℝ} (hcc : ConcaveOn ℝ (Icc 0 t) h) (h0 : h 0 = 0) :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, 0 ≤ x i) → ∑ i, x i ≤ t → h (∑ i, x i) ≤ ∑ i, h (x i)
  | 0, x, _, _ => by simp [h0]
  | n+1, x, hx, hs => by
    rw [Fin.sum_univ_succ] at hs ⊢
    rw [Fin.sum_univ_succ]
    have hr : 0 ≤ ∑ i : Fin n, x i.succ := Finset.sum_nonneg fun i _ => hx _
    have ih := subadd_sum hcc h0 n (fun i => x i.succ) (fun i => hx _) (by linarith [hx 0])
    have := subadd hcc h0 (hx 0) hr hs
    linarith

/-- Lemma eqP:layer:facts (b): g_n = h on [0,t] when h is concave on [0,t] -/
lemma boxn_eq_of_conc (hw : IsWeight h) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht1 : t ≤ 1)
    (hcc : ConcaveOn ℝ (Icc 0 t) h) {s : ℝ} (hs : s ∈ Icc 0 t) : boxn n h s = h s := by
  have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans ht1⟩
  refine le_antisymm (boxn_le_self hw hn hs1) (le_boxn hn hs1 (fun x hx hsum => ?_))
  have := subadd_sum hcc hw.zero n x (fun i => (hx i).1) (by rw [hsum]; exact hs.2)
  rwa [hsum] at this

/-! ## Reduction to two parts -/

lemma three_two {t : ℝ} (hcc : ConcaveOn ℝ (Icc 0 t) h) (h0 : h 0 = 0) {p q r s : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : p + q + r = s) (hst : 2 * s ≤ 3 * t) :
    ∃ u ∈ Icc 0 s, h u + h (s - u) ≤ h p + h q + h r := by
  by_cases h1 : p + q ≤ t
  · refine ⟨p + q, ⟨by linarith, by linarith⟩, ?_⟩
    have e : s - (p + q) = r := by linarith
    rw [e]; linarith [subadd hcc h0 hp hq h1]
  by_cases h2 : p + r ≤ t
  · refine ⟨p + r, ⟨by linarith, by linarith⟩, ?_⟩
    have e : s - (p + r) = q := by linarith
    rw [e]; linarith [subadd hcc h0 hp hr h2]
  have h3 : q + r ≤ t := by linarith
  refine ⟨q + r, ⟨by linarith, by linarith⟩, ?_⟩
  have e : s - (q + r) = p := by linarith
  rw [e]; linarith [subadd hcc h0 hq hr h3]

lemma reduce2 {t : ℝ} (hcc : ConcaveOn ℝ (Icc 0 t) h) (h0 : h 0 = 0) :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, 0 ≤ x i) → 2 * (∑ i, x i) ≤ 3 * t →
      ∃ u ∈ Icc 0 (∑ i, x i), h u + h (∑ i, x i - u) ≤ ∑ i, h (x i)
  | 0, x, _, _ => ⟨0, by simp, by simp [h0]⟩
  | n+1, x, hx, hs => by
    have hsum : ∑ i, x i = x 0 + ∑ i : Fin n, x i.succ := Fin.sum_univ_succ _
    have hr : 0 ≤ ∑ i : Fin n, x i.succ := Finset.sum_nonneg fun i _ => hx _
    obtain ⟨u, hu, hle⟩ := reduce2 hcc h0 n (fun i => x i.succ) (fun i => hx _)
      (by rw [hsum] at hs; linarith [hx 0])
    obtain ⟨v, hv, hle2⟩ := three_two hcc h0 (hx 0) hu.1 (sub_nonneg.2 hu.2)
      (s := ∑ i, x i) (by rw [hsum]; ring) hs
    refine ⟨v, hv, ?_⟩
    rw [Fin.sum_univ_succ (f := fun i => h (x i))]
    linarith

/-- g_n(s) ≥ h(s-y) + h(y) for some 0 ≤ y ≤ s/2, when h is concave on [0,t] and 2s ≤ 3t -/
lemma box_two_parts (hw : IsWeight h) (hc : ContinuousOn h (Icc 0 1)) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (hcc : ConcaveOn ℝ (Icc 0 t) h) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hst : 2 * s ≤ 3 * t) :
    ∃ y, 0 ≤ y ∧ 2 * y ≤ s ∧ h (s - y) + h y ≤ boxn n h s := by
  have hcont : ContinuousOn (fun u => h u + h (s - u)) (Icc 0 s) := by
    apply ContinuousOn.add
    · exact hc.mono (Icc_subset_Icc le_rfl hs.2)
    · exact hc.comp (continuousOn_const.sub continuousOn_id)
        (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1, hs.2]⟩)
  obtain ⟨y, hy, hmin⟩ := (isCompact_Icc : IsCompact (Icc 0 s)).exists_isMinOn
    (nonempty_Icc.2 hs.1) hcont
  have hlow : h y + h (s - y) ≤ boxn n h s := by
    refine le_boxn hn hs (fun x hx hsum => ?_)
    obtain ⟨u, hu, hle⟩ := reduce2 hcc hw.zero n x (fun i => (hx i).1) (by rw [hsum]; exact hst)
    rw [hsum] at hu hle
    have := isMinOn_iff.1 hmin u hu
    linarith
  rcases le_total (2 * y) s with h1 | h1
  · exact ⟨y, hy.1, h1, by linarith⟩
  · refine ⟨s - y, by linarith [hy.2], by linarith [hy.1], ?_⟩
    have e : s - (s - y) = y := by ring
    rw [e]; linarith

end LayerNec
