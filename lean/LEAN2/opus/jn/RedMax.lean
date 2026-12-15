/-
eq:ups:red (opus/red): structure of the maximisers of `p ↦ Σ λ_i w(p_i)` on `Δ_n` for a strictly
increasing, strictly cavex `w` (strictly concave on `[0,p0]`, strictly convex on `[p0,1]`), and the
nested realisation of mixtures of co-maximising jackpots (Lemma "nested realisation of
co-maximising jackpots" of the proofs file, proved here without derivatives).

* `maxim_zero`    : `λ_j = 0` forces `p_j = 0`
* `maxim_one_big` : at most one coordinate of a maximiser exceeds `p0`
* `level`         : the coordinates `≤ p0` of a maximiser that are not all zero share a level `ν`:
                    each maximises `y ↦ λ_i w(y) - ν y` on `[0,p0]`
* `am_uniq`, `am_anti` : such maximisers are unique and decrease in `ν`
* `chain`         : finitely many co-maximisers `p^k` give valid slot data (RedBase.Valid) whose
                    winning probabilities are exactly the `p^k_i`.
-/
import RedBase

open Set

namespace EqUpsRedOpus

/-- objective `Σ λ_i w(q_i)` -/
noncomputable def Fobj {n : ℕ} (w : ℝ → ℝ) (lam q : Fin n → ℝ) : ℝ := ∑ i, lam i * w (q i)

/-- `p` maximises `Fobj w lam` on `Δ_n` -/
def IsMaxim {n : ℕ} (w : ℝ → ℝ) (lam p : Fin n → ℝ) : Prop :=
  p ∈ Dn n ∧ ∀ q ∈ Dn n, Fobj w lam q ≤ Fobj w lam p

/-- `q` maximises `y ↦ l w(y) - ν y` on `[0,p0]` -/
def Am (p0 : ℝ) (w : ℝ → ℝ) (l ν q : ℝ) : Prop :=
  q ∈ Icc 0 p0 ∧ ∀ y ∈ Icc 0 p0, l * w y - ν * y ≤ l * w q - ν * q

section two
variable {n : ℕ}

lemma sum_two (f : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∑ k, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  ring

/-- move: set coordinate `i` to `a` and coordinate `j` to `c` -/
def mv (p : Fin n → ℝ) (i j : Fin n) (a c : ℝ) : Fin n → ℝ :=
  Function.update (Function.update p i a) j c

lemma mv_i (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (a c : ℝ) : mv p i j a c i = a := by
  simp [mv, Function.update_apply, hij]

lemma mv_j (p : Fin n → ℝ) (i j : Fin n) (a c : ℝ) : mv p i j a c j = c := by
  simp [mv]

lemma mv_k (p : Fin n → ℝ) {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) (a c : ℝ) :
    mv p i j a c k = p k := by
  simp [mv, Function.update_apply, hki, hkj]

lemma sum_mv (f : Fin n → ℝ → ℝ) (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (a c : ℝ) :
    ∑ k, f k (mv p i j a c k) = ∑ k, f k (p k) - f i (p i) - f j (p j) + f i a + f j c := by
  rw [sum_two (fun k => f k (mv p i j a c k)) hij, sum_two (fun k => f k (p k)) hij]
  simp only [mv_i p hij, mv_j]
  have : ∑ k ∈ (Finset.univ.erase i).erase j, f k (mv p i j a c k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, f k (p k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkj := Finset.ne_of_mem_erase hk
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [mv_k p hki hkj]
  rw [this]; ring

lemma mv_mem {p : Fin n → ℝ} (hp : p ∈ Dn n) {i j : Fin n} (hij : i ≠ j) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = p i + p j) : mv p i j a c ∈ Dn n := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hkj : k = j
    · rw [hkj, mv_j]; exact hc
    · by_cases hki : k = i
      · rw [hki, mv_i p hij]; exact ha
      · rw [mv_k p hki hkj]; exact hp.1 k
  · have := sum_mv (fun _ x => x) p hij a c
    rw [this, hp.2]; linarith

lemma Fobj_mv (w : ℝ → ℝ) (lam p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (a c : ℝ) :
    Fobj w lam (mv p i j a c) = Fobj w lam p - lam i * w (p i) - lam j * w (p j) +
      lam i * w a + lam j * w c :=
  sum_mv (fun k x => lam k * w x) p hij a c

lemma pair_le {p : Fin n → ℝ} (hp : p ∈ Dn n) {i j : Fin n} (hij : i ≠ j) : p i + p j ≤ 1 := by
  have h := sum_two p hij
  rw [hp.2] at h
  have : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, p k := Finset.sum_nonneg (fun k _ => hp.1 k)
  linarith

end two

section concave
variable {S : Set ℝ} {f : ℝ → ℝ}

lemma chord_gen (hf : ConcaveOn ℝ S f) {x y s : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y)
    (hs1 : x ≤ s) (hs2 : s ≤ y) : (y - s) * f x + (s - x) * f y ≤ (y - x) * f s := by
  have hyx : 0 < y - x := by linarith
  have key := hf.2 hx hy (div_nonneg (by linarith : (0:ℝ) ≤ y - s) hyx.le)
    (div_nonneg (by linarith : (0:ℝ) ≤ s - x) hyx.le) (by field_simp; ring)
  simp only [smul_eq_mul] at key
  have e : (y - s) / (y - x) * x + (s - x) / (y - x) * y = s := by field_simp; ring
  rw [e] at key
  have := mul_le_mul_of_nonneg_left key hyx.le
  have e2 : (y - x) * ((y - s) / (y - x) * f x + (s - x) / (y - x) * f y) =
      (y - s) * f x + (s - x) * f y := by field_simp
  linarith

/-- left slopes into `x` decrease as the left point moves right -/
lemma slope_left_anti (hf : ConcaveOn ℝ S f) {y1 y x : ℝ} (hy1 : y1 ∈ S) (hx : x ∈ S)
    (h1 : y1 ≤ y) (h2 : y < x) :
    (f x - f y) / (x - y) ≤ (f x - f y1) / (x - y1) := by
  have hc := chord_gen hf hy1 hx (by linarith) h1 h2.le
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hc]

/-- right slopes from `x` decrease as the right point moves right -/
lemma slope_right_anti (hf : ConcaveOn ℝ S f) {x z z2 : ℝ} (hx : x ∈ S) (hz2 : z2 ∈ S)
    (h1 : x < z) (h2 : z ≤ z2) :
    (f z2 - f x) / (z2 - x) ≤ (f z - f x) / (z - x) := by
  have hc := chord_gen hf hx hz2 (by linarith) h1.le h2
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hc]

/-- three-point slope inequality -/
lemma slope_mid (hf : ConcaveOn ℝ S f) {y x z : ℝ} (hy : y ∈ S) (hz : z ∈ S)
    (h1 : y < x) (h2 : x < z) :
    (f z - f x) / (z - x) ≤ (f x - f y) / (x - y) := by
  have hc := chord_gen hf hy hz (by linarith) h1.le h2.le
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hc]

end concave

section maxim
variable {n : ℕ} {w : ℝ → ℝ} {lam : Fin n → ℝ} {p0 : ℝ}

lemma maxim_zero {p : Fin n → ℝ} (hmax : IsMaxim w lam p) (hmono : StrictMonoOn w (Icc 0 1))
    {i0 : Fin n} (hi0 : 0 < lam i0) {j : Fin n} (hj : lam j = 0) : p j = 0 := by
  by_contra hne
  have hp := hmax.1
  have hpos : 0 < p j := lt_of_le_of_ne (hp.1 j) (Ne.symm hne)
  have hij : i0 ≠ j := by intro h; rw [h, hj] at hi0; exact lt_irrefl _ hi0
  have hq := mv_mem hp hij (add_nonneg (hp.1 i0) (hp.1 j)) le_rfl (by ring : p i0 + p j + 0 = _)
  have h1 := hmax.2 _ hq
  rw [Fobj_mv w lam p hij, hj] at h1
  have hlt : w (p i0) < w (p i0 + p j) :=
    hmono (Dn_mem_Icc hp i0) ⟨by linarith [hp.1 i0], pair_le hp hij⟩ (by linarith)
  nlinarith [mul_lt_mul_of_pos_left hlt hi0]

lemma lam_pos_of {p : Fin n → ℝ} (hmax : IsMaxim w lam p) (hmono : StrictMonoOn w (Icc 0 1))
    (hl : ∀ i, 0 ≤ lam i) {i0 : Fin n} (hi0 : 0 < lam i0) {j : Fin n} (hj : 0 < p j) :
    0 < lam j := by
  rcases lt_or_eq_of_le (hl j) with h | h
  · exact h
  · exact absurd (maxim_zero hmax hmono hi0 h.symm) (ne_of_gt hj)

lemma maxim_one_big {p : Fin n → ℝ} (hmax : IsMaxim w lam p) (hp0 : p0 ∈ Icc (0:ℝ) 1)
    (hmono : StrictMonoOn w (Icc 0 1)) (hcvx : StrictConvexOn ℝ (Icc p0 1) w)
    (hl : ∀ i, 0 ≤ lam i) {i0 : Fin n} (hi0 : 0 < lam i0) {i j : Fin n} (hij : i ≠ j)
    (hi : p0 < p i) (hj : p0 < p j) : False := by
  have hp := hmax.1
  have hli := lam_pos_of hmax hmono hl hi0 (lt_of_le_of_lt hp0.1 hi)
  have hlj := lam_pos_of hmax hmono hl hi0 (lt_of_le_of_lt hp0.1 hj)
  set δ := min (p i - p0) (p j - p0) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδi : δ ≤ p i - p0 := min_le_left _ _
  have hδj : δ ≤ p j - p0 := min_le_right _ _
  have hpair := pair_le hp hij
  have hq1 := mv_mem hp hij (a := p i + δ) (c := p j - δ) (by linarith [hp.1 i])
    (by linarith [hp0.1]) (by ring)
  have hq2 := mv_mem hp hij (a := p i - δ) (c := p j + δ) (by linarith [hp0.1])
    (by linarith [hp.1 j]) (by ring)
  have h1 := hmax.2 _ hq1
  have h2 := hmax.2 _ hq2
  rw [Fobj_mv w lam p hij] at h1 h2
  have conv : ∀ x : ℝ, p0 ≤ x - δ → x + δ ≤ 1 → 2 * w x < w (x - δ) + w (x + δ) := by
    intro x h1 h2
    have := hcvx.2 (show x - δ ∈ Icc p0 1 from ⟨h1, by linarith⟩)
      (show x + δ ∈ Icc p0 1 from ⟨by linarith, h2⟩)
      (by linarith) (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : 1 / 2 * (x - δ) + 1 / 2 * (x + δ) = x := by ring
    rw [e] at this
    linarith
  have ci := conv (p i) (by linarith) (by linarith [hp0.1])
  have cj := conv (p j) (by linarith) (by linarith [hp0.1])
  nlinarith [mul_lt_mul_of_pos_left ci hli, mul_lt_mul_of_pos_left cj hlj]

/-- the level `ν` shared by the small coordinates of a maximiser -/
lemma level {p : Fin n → ℝ} (hmax : IsMaxim w lam p) (hp0 : p0 ∈ Icc (0:ℝ) 1)
    (hwm : MonotoneOn w (Icc 0 1)) (hcav : ConcaveOn ℝ (Icc 0 p0) w) (hl : ∀ i, 0 ≤ lam i)
    (hne : ∃ i, p i ≤ p0 ∧ 0 < p i) :
    ∃ ν : ℝ, ∀ i, p i ≤ p0 → Am p0 w (lam i) ν (p i) := by
  have hp := hmax.1
  set L : Set ℝ := {r | ∃ i y, p i ≤ p0 ∧ 0 ≤ y ∧ y < p i ∧
    r = lam i * ((w (p i) - w y) / (p i - y))} with hL
  set R : Set ℝ := {r | ∃ j z, p j ≤ p0 ∧ p j < z ∧ z ≤ p0 ∧
    r = lam j * ((w z - w (p j)) / (z - p j))} with hR
  have mem01 : ∀ x, 0 ≤ x → x ≤ p0 → x ∈ Icc (0:ℝ) p0 := fun x h1 h2 => ⟨h1, h2⟩
  -- every right slope is below every left slope
  have hRL : ∀ r ∈ R, ∀ l ∈ L, r ≤ l := by
    rintro r ⟨j, z, hj, hjz, hz, rfl⟩ l ⟨i, y, hi, hy0, hyi, rfl⟩
    by_cases hij : i = j
    · subst hij
      exact mul_le_mul_of_nonneg_left (slope_mid hcav (mem01 y hy0 (by linarith))
        (mem01 z (by linarith [hp.1 i]) hz) hyi hjz) (hl i)
    · set d := min (p i - y) (z - p j) with hd
      have hdpos : 0 < d := lt_min (by linarith) (by linarith)
      have hd1 : d ≤ p i - y := min_le_left _ _
      have hd2 : d ≤ z - p j := min_le_right _ _
      have hq := mv_mem hp hij (a := p i - d) (c := p j + d) (by linarith)
        (by linarith [hp.1 j]) (by ring)
      have hF := hmax.2 _ hq
      rw [Fobj_mv w lam p hij] at hF
      -- exchange inequality divided by d
      have hex : lam j * ((w (p j + d) - w (p j)) / (p j + d - p j)) ≤
          lam i * ((w (p i) - w (p i - d)) / (p i - (p i - d))) := by
        have e1 : p j + d - p j = d := by ring
        have e2 : p i - (p i - d) = d := by ring
        rw [e1, e2, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hdpos]
        linarith
      have s1 : (w (p i) - w (p i - d)) / (p i - (p i - d)) ≤ (w (p i) - w y) / (p i - y) :=
        slope_left_anti hcav (mem01 y hy0 (by linarith)) (mem01 (p i) (hp.1 i) hi)
          (by linarith) (by linarith)
      have s2 : (w z - w (p j)) / (z - p j) ≤ (w (p j + d) - w (p j)) / (p j + d - p j) :=
        slope_right_anti hcav (mem01 (p j) (hp.1 j) hj) (mem01 z (by linarith [hp.1 j]) hz)
          (by linarith) (by linarith)
      calc lam j * ((w z - w (p j)) / (z - p j))
          ≤ lam j * ((w (p j + d) - w (p j)) / (p j + d - p j)) :=
            mul_le_mul_of_nonneg_left s2 (hl j)
        _ ≤ lam i * ((w (p i) - w (p i - d)) / (p i - (p i - d))) := hex
        _ ≤ lam i * ((w (p i) - w y) / (p i - y)) := mul_le_mul_of_nonneg_left s1 (hl i)
  obtain ⟨i1, hi1, hi1pos⟩ := hne
  have hLne : L.Nonempty := ⟨_, i1, 0, hi1, le_rfl, hi1pos, rfl⟩
  have hLbdd : BddBelow L := by
    refine ⟨0, ?_⟩
    rintro r ⟨i, y, hi, hy0, hyi, rfl⟩
    refine mul_nonneg (hl i) (div_nonneg ?_ (by linarith))
    have := hwm ⟨hy0, by linarith [(Dn_mem_Icc hp i).2]⟩ (Dn_mem_Icc hp i) hyi.le
    linarith
  refine ⟨sInf L, fun i hi => ⟨mem01 (p i) (hp.1 i) hi, fun y hy => ?_⟩⟩
  rcases lt_trichotomy y (p i) with hyi | hyi | hyi
  · have hle : sInf L ≤ lam i * ((w (p i) - w y) / (p i - y)) :=
      csInf_le hLbdd ⟨i, y, hi, hy.1, hyi, rfl⟩
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)] at hle
    nlinarith
  · rw [hyi]
  · have hle : lam i * ((w y - w (p i)) / (y - p i)) ≤ sInf L :=
      le_csInf hLne (fun l hlL => hRL _ ⟨i, y, hi, hyi, hy.2, rfl⟩ l hlL)
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at hle
    nlinarith

lemma am_exists (hcont : ContinuousOn w (Icc 0 1)) (hp0 : p0 ∈ Icc (0:ℝ) 1) (l ν : ℝ) :
    ∃ q, Am p0 w l ν q := by
  have hc : ContinuousOn (fun y => l * w y - ν * y) (Icc 0 p0) :=
    ((continuousOn_const.mul (hcont.mono (Icc_subset_Icc le_rfl hp0.2))).sub
      (continuousOn_const.mul continuousOn_id))
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hp0.1⟩ hc
  exact ⟨q, hq, fun y hy => hmax hy⟩

lemma am_uniq (hcav : StrictConcaveOn ℝ (Icc 0 p0) w) {l ν q q' : ℝ} (hl : 0 < l)
    (h1 : Am p0 w l ν q) (h2 : Am p0 w l ν q') : q = q' := by
  by_contra hne
  have hm : (1/2 : ℝ) * q + 1/2 * q' ∈ Icc 0 p0 :=
    ⟨by linarith [h1.1.1, h2.1.1], by linarith [h1.1.2, h2.1.2]⟩
  have hs := hcav.2 h1.1 h2.1 hne (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at hs
  have a1 := h1.2 _ hm
  have a2 := h1.2 _ h2.1
  have a3 := h2.2 _ h1.1
  nlinarith [mul_lt_mul_of_pos_left hs hl]

lemma am_anti (hcav : StrictConcaveOn ℝ (Icc 0 p0) w) {l ν ν' q q' : ℝ} (hl : 0 < l)
    (hνν : ν ≤ ν') (h1 : Am p0 w l ν q) (h2 : Am p0 w l ν' q') : q' ≤ q := by
  rcases lt_or_eq_of_le hνν with h | h
  · have a1 := h1.2 _ h2.1
    have a2 := h2.2 _ h1.1
    have : (ν' - ν) * q' ≤ (ν' - ν) * q := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  · subst h
    exact (am_uniq hcav hl h1 h2).symm.le

end maxim

/-- Nested realisation of co-maximising jackpots: finitely many maximisers `p^k` of
`Σ λ_i w(p_i)` on `Δ_n` (`w` strictly increasing, strictly concave on `[0,p0]`, strictly convex
on `[p0,1]`) and weights `θ ∈ Δ_K` give valid slot data whose winning probabilities are the
`p^k_i`. -/
theorem chain {n K : ℕ} (hK : 0 < K) {w : ℝ → ℝ} {p0 : ℝ} (hp0 : p0 ∈ Icc (0:ℝ) 1)
    (hmono : StrictMonoOn w (Icc 0 1)) (hcont : ContinuousOn w (Icc 0 1))
    (hcav : StrictConcaveOn ℝ (Icc 0 p0) w) (hcvx : StrictConvexOn ℝ (Icc p0 1) w)
    {lam : Fin n → ℝ} (hl : ∀ i, 0 ≤ lam i) (hl0 : ∃ i, 0 < lam i)
    {θ : Fin K → ℝ} (hθ : ∀ k, 0 ≤ θ k) (hθ1 : ∑ k, θ k = 1)
    {p : Fin K → Fin n → ℝ} (hmax : ∀ k, IsMaxim w lam (p k)) :
    ∃ (b : Fin K → Fin n) (G : Fin n → ℝ), Valid b θ p G ∧ ∀ k i, Qv b p k i = p k i := by
  classical
  obtain ⟨i0, hi0⟩ := hl0
  have hwm : MonotoneOn w (Icc 0 1) := hmono.monotoneOn
  have hp : ∀ k, p k ∈ Dn n := fun k => (hmax k).1
  -- designated agent: the big coordinate if any
  set bsel : Fin K → Fin n := fun k => if h : ∃ i, p0 < p k i then Classical.choose h else i0
    with hbsel
  have hsmall : ∀ k i, i ≠ bsel k → p k i ≤ p0 := by
    intro k i hi
    by_contra hbig
    push_neg at hbig
    have hex : ∃ i, p0 < p k i := ⟨i, hbig⟩
    have hb : p0 < p k (bsel k) := by
      simp only [hbsel, dif_pos hex]; exact Classical.choose_spec hex
    exact maxim_one_big (hmax k) hp0 hmono hcvx hl hi0 hi hbig hb
  -- levels
  have hlev : ∀ k, (∃ i, p k i ≤ p0 ∧ 0 < p k i) →
      ∃ ν : ℝ, ∀ i, p k i ≤ p0 → Am p0 w (lam i) ν (p k i) :=
    fun k h => level (hmax k) hp0 hwm hcav.concaveOn hl h
  choose! νf hνf using hlev
  set SP : Fin K → Prop := fun k => ∃ i, p k i ≤ p0 ∧ 0 < p k i with hSP
  set lev : Fin K → WithTop ℝ := fun k => if SP k then ((νf k : ℝ) : WithTop ℝ) else ⊤ with hlevdef
  have zero_of_not : ∀ k i, ¬ SP k → p k i ≤ p0 → p k i = 0 := by
    intro k i hk hi
    by_contra hne
    exact hk ⟨i, hi, lt_of_le_of_ne ((hp k).1 i) (Ne.symm hne)⟩
  have KP : ∀ k k' i, p k i ≤ p0 → p k' i ≤ p0 → lev k ≤ lev k' → p k' i ≤ p k i := by
    intro k k' i hi hi' hle
    by_cases hk' : SP k'
    · have hk : SP k := by
        by_contra hk
        have h1 : lev k = ⊤ := by simp only [hlevdef, if_neg hk]
        have h2 : lev k' = ((νf k' : ℝ) : WithTop ℝ) := by simp only [hlevdef, if_pos hk']
        rw [h1, h2] at hle
        exact WithTop.coe_ne_top (top_le_iff.1 hle)
      have hνν : νf k ≤ νf k' := by
        have h1 : lev k = ((νf k : ℝ) : WithTop ℝ) := by simp only [hlevdef, if_pos hk]
        have h2 : lev k' = ((νf k' : ℝ) : WithTop ℝ) := by simp only [hlevdef, if_pos hk']
        rw [h1, h2] at hle
        exact WithTop.coe_le_coe.1 hle
      rcases lt_or_eq_of_le (hl i) with hli | hli
      · exact am_anti hcav hli hνν (hνf k hk i hi) (hνf k' hk' i hi')
      · rw [maxim_zero (hmax k') hmono hi0 hli.symm]; exact (hp k).1 i
    · rw [zero_of_not k' i hk' hi']; exact (hp k).1 i
  -- the layer with the lowest level
  obtain ⟨ks, -, hks⟩ := Finset.exists_min_image Finset.univ lev
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩)
  have qaex : ∀ i : Fin n, ∀ ν : ℝ, ∃ q, Am p0 w (lam i) ν q :=
    fun i ν => am_exists hcont hp0 (lam i) ν
  choose qa hqa using qaex
  set G : Fin n → ℝ := fun i =>
    if SP ks then (if p ks i ≤ p0 then p ks i else qa i (νf ks)) else 0 with hGdef
  have hG0 : ∀ i, 0 ≤ G i := by
    intro i
    simp only [hGdef]
    split_ifs
    · exact (hp ks).1 i
    · exact (hqa i _).1.1
    · exact le_rfl
  have hGle : ∀ i, G i ≤ p ks i := by
    intro i
    simp only [hGdef]
    split_ifs with h1 h2
    · exact le_rfl
    · push_neg at h2; exact le_trans (hqa i _).1.2 h2.le
    · exact (hp ks).1 i
  refine ⟨bsel, G, ⟨hθ, hθ1, fun k i => (hp k).1 i, fun k i => (Dn_mem_Icc (hp k) i).2,
    ?_, hG0, ?_, ?_⟩, ?_⟩
  · -- small probabilities fit in the slots
    intro k i hik
    have hki := hsmall k i hik
    have hlevk : lev ks ≤ lev k := hks k (Finset.mem_univ k)
    by_cases hs : SP ks
    · by_cases hsi : p ks i ≤ p0
      · simp only [hGdef, if_pos hs, if_pos hsi]
        exact KP ks k i hsi hki hlevk
      · simp only [hGdef, if_pos hs, if_neg hsi]
        push_neg at hsi
        by_cases hk : SP k
        · have hli := lam_pos_of (hmax ks) hmono hl hi0 (lt_of_le_of_lt hp0.1 hsi)
          have hνν : νf ks ≤ νf k := by
            have h1 : lev ks = ((νf ks : ℝ) : WithTop ℝ) := by simp only [hlevdef, if_pos hs]
            have h2 : lev k = ((νf k : ℝ) : WithTop ℝ) := by simp only [hlevdef, if_pos hk]
            rw [h1, h2] at hlevk
            exact WithTop.coe_le_coe.1 hlevk
          exact am_anti hcav hli hνν (hqa i _) (hνf k hk i hki)
        · rw [zero_of_not k i hk hki]; exact (hqa i _).1.1
    · have hk : ¬ SP k := by
        intro hk
        have h1 : lev ks = ⊤ := by simp only [hlevdef, if_neg hs]
        have h2 : lev k = ((νf k : ℝ) : WithTop ℝ) := by simp only [hlevdef, if_pos hk]
        rw [h1, h2] at hlevk
        exact WithTop.coe_ne_top (top_le_iff.1 hlevk)
      rw [zero_of_not k i hk hki]; exact hG0 i
  · calc ∑ i, G i ≤ ∑ i, p ks i := Finset.sum_le_sum (fun i _ => hGle i)
      _ = 1 := (hp ks).2
  · intro k k' hkk
    rcases le_total (lev k) (lev k') with h | h
    · right
      intro i hi
      exact KP k k' i (hsmall k i hi) (hsmall k' i (by rw [← hkk]; exact hi)) h
    · left
      intro i hi
      exact KP k' k i (hsmall k' i (by rw [← hkk]; exact hi)) (hsmall k i hi) h
  · intro k i
    unfold Qv
    split_ifs with h
    · have := (hp k).2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (bsel k))] at this
      rw [h]; linarith
    · rfl

end EqUpsRedOpus
