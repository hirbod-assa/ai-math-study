/-
# rm:pool:thm — convexity along contact segments, finite-atom form

Lemma rmP:pool:pair of the document for two simple random variables `X, Z`, written directly on
their finitely many atoms.  An atom is a value pair `p = (x_p, z_p)` with scenario weights
`π p = (P_1(E_p), …, P_s(E_p))`.  Along the segment `W_λ = λX + (1-λ)Z` the atom `p` has value
`wv λ p = λ x_p + (1-λ) z_p`, the survival vector at level `t` is
`Sv λ t = ∑_{p : t < wv λ p} π p`, and `ρ_g(W_λ) = Fv λ = ∫_[0,1) g(Sv λ t) dt`.

`Atoms R π` records: values in `[0,1]`, nonnegative weights summing to `1` in each scenario,
and joint contact: for each scenario `j` there are `m ≤ M` with every charged atom in
`[m,M]²` and the diagonal atoms `(m,m)`, `(M,M)` charged.

Proof (no derivatives): at an interior `λ₀` and for small `u`, the integrand of
`F(λ₀+u)+F(λ₀-u)-2F(λ₀)` vanishes outside small windows around the values of moving atoms;
inside the window of a value `v`, reflecting `v+y ↔ v-y` pairs the integrand into two
instances of the four-point inequality (Lemma rmP:pool:four, `cstar_four_point`), whose
hypothesis is the document's key observation (`key_obs`).  With continuity (Lipschitz bound
`Fv_le`) the chord lemma `chord_of_local` gives `F(λ) ≤ λF(1)+(1-λ)F(0)` (`pair_finite`).
-/
import PoolRho

open MeasureTheory Set Filter Topology

noncomputable section

namespace RMPoolSuff

open RMPoolReal RMPoolProb

variable {s : ℕ}

/-- value of the atom `p = (x,z)` at weight `l` -/
def wv (l : ℝ) (p : ℝ × ℝ) : ℝ := l * p.1 + (1 - l) * p.2

/-- survival vector along the segment -/
def Sv (R : Finset (ℝ × ℝ)) (π : ℝ × ℝ → Fin s → ℝ) (l t : ℝ) : Fin s → ℝ :=
  ∑ p ∈ R.filter (fun p => t < wv l p), π p

/-- `ρ_g` along the segment -/
def Fv (g : (Fin s → ℝ) → ℝ) (R : Finset (ℝ × ℝ)) (π : ℝ × ℝ → Fin s → ℝ) (l : ℝ) : ℝ :=
  ∫ t in Ico (0:ℝ) 1, g (Sv R π l t)

/-- Finite atoms with joint contact. -/
structure Atoms (R : Finset (ℝ × ℝ)) (π : ℝ × ℝ → Fin s → ℝ) : Prop where
  mem01 : ∀ p ∈ R, p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc (0:ℝ) 1
  nonneg : ∀ p ∈ R, ∀ j, 0 ≤ π p j
  total : ∀ j, ∑ p ∈ R, π p j = 1
  contact : ∀ j, ∃ m M : ℝ, (∀ p ∈ R, 0 < π p j → m ≤ p.1 ∧ p.1 ≤ M ∧ m ≤ p.2 ∧ p.2 ≤ M) ∧
    (m, m) ∈ R ∧ 0 < π (m, m) j ∧ (M, M) ∈ R ∧ 0 < π (M, M) j

variable {R : Finset (ℝ × ℝ)} {π : ℝ × ℝ → Fin s → ℝ}

lemma subsum_nonneg (hA : Atoms R π) (P : ℝ × ℝ → Prop) [DecidablePred P] (j : Fin s) :
    0 ≤ (∑ p ∈ R.filter P, π p) j := by
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg (fun p hp => hA.nonneg p (Finset.mem_filter.1 hp).1 j)

lemma subsum_le_one (hA : Atoms R π) (P : ℝ × ℝ → Prop) [DecidablePred P] (j : Fin s) :
    (∑ p ∈ R.filter P, π p) j ≤ 1 := by
  rw [Finset.sum_apply, ← hA.total j]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p hp _ => hA.nonneg p hp j)

lemma subsum_mono (hA : Atoms R π) {P Q : ℝ × ℝ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ p ∈ R, P p → Q p) : (∑ p ∈ R.filter P, π p) ≤ ∑ p ∈ R.filter Q, π p := by
  intro j
  rw [Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2⟩
  · intro p hp _
    exact hA.nonneg p (Finset.mem_filter.1 hp).1 j

lemma Sv_inCube (hA : Atoms R π) (l t : ℝ) : InCube (Sv R π l t) :=
  fun j => ⟨subsum_nonneg hA _ j, subsum_le_one hA _ j⟩

lemma gSv_anti (hA : Atoms R π) {g : (Fin s → ℝ) → ℝ} (hg : SDist g) (l : ℝ) :
    Antitone (fun t => g (Sv R π l t)) :=
  fun t t' h => hg.1 _ _ (Sv_inCube hA l t') (Sv_inCube hA l t)
    (subsum_mono hA (fun p _ hp => lt_of_le_of_lt h hp))

lemma wv_add (l u : ℝ) (p : ℝ × ℝ) : wv (l + u) p = wv l p + u * (p.1 - p.2) := by
  unfold wv; ring

lemma abs_kappa (hA : Atoms R π) {p : ℝ × ℝ} (hp : p ∈ R) : |p.1 - p.2| ≤ 1 := by
  have h := hA.mem01 p hp
  exact abs_le.2 ⟨by linarith [h.1.1, h.2.2], by linarith [h.1.2, h.2.1]⟩

lemma abs_ukappa (hA : Atoms R π) {p : ℝ × ℝ} (hp : p ∈ R) (u : ℝ) :
    |u * (p.1 - p.2)| ≤ |u| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_kappa hA hp)

/-- Lipschitz bound (Lemma rmP:pool:lip(b) for the segment). -/
lemma Fv_le (hA : Atoms R π) {g : (Fin s → ℝ) → ℝ} (hg : SDist g) (l l' : ℝ) :
    Fv g R π l ≤ Fv g R π l' + |l - l'| := by
  unfold Fv
  apply shift_le (gSv_anti hA hg l) (gSv_anti hA hg l')
    (fun t => (g_bounds hg (Sv_inCube hA l t)).2) (fun t => (g_bounds hg (Sv_inCube hA l' t)).1)
    (fun t => (g_bounds hg (Sv_inCube hA l' t)).2) (abs_nonneg _)
  intro t
  apply hg.1 _ _ (Sv_inCube hA l t) (Sv_inCube hA l' _)
  apply subsum_mono hA
  intro p hp hlt
  have e : wv l p - wv l' p = (l - l') * (p.1 - p.2) := by unfold wv; ring
  have hb : |wv l p - wv l' p| ≤ |l - l'| := by
    rw [e, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_kappa hA hp)
  have := (abs_le.1 hb).2
  linarith

lemma Fv_continuousOn (hA : Atoms R π) {g : (Fin s → ℝ) → ℝ} (hg : SDist g) :
    ContinuousOn (Fv g R π) (Icc 0 1) := by
  have hL : LipschitzWith 1 (Fv g R π) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have h1 := Fv_le hA hg a b
    have h2 := Fv_le hA hg b a
    rw [abs_sub_comm b a] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact hL.continuous.continuousOn

/-! ### Key observation -/

lemma key_obs (hA : Atoms R π) {l0 : ℝ} (hl0 : l0 ∈ Ioo (0:ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ R)
    {j : Fin s} (hpj : 0 < π p j) (hk : p.1 ≠ p.2) :
    0 < (∑ q ∈ R.filter (fun q => wv l0 p < wv l0 q), π q) j ∧
    (∑ q ∈ R.filter (fun q => wv l0 p < wv l0 q), π q) j +
      (∑ q ∈ R.filter (fun q => wv l0 q = wv l0 p), π q) j < 1 := by
  obtain ⟨m, M, hb, hmR, hm, hMR, hM⟩ := hA.contact j
  obtain ⟨h1, h2, h3, h4⟩ := hb p hp hpj
  have hv : wv l0 p < M ∧ m < wv l0 p := by
    unfold wv
    rcases lt_or_gt_of_ne hk with h | h
    · have a1 := mul_pos hl0.1 (sub_pos.2 h)
      have a2 := mul_pos (sub_pos.2 hl0.2) (sub_pos.2 h)
      constructor <;> nlinarith
    · have a1 := mul_pos hl0.1 (sub_pos.2 h)
      have a2 := mul_pos (sub_pos.2 hl0.2) (sub_pos.2 h)
      constructor <;> nlinarith
  have wM : wv l0 (M, M) = M := by unfold wv; ring
  have wm : wv l0 (m, m) = m := by unfold wv; ring
  constructor
  · rw [Finset.sum_apply]
    have hmem : (M, M) ∈ R.filter (fun q => wv l0 p < wv l0 q) :=
      Finset.mem_filter.2 ⟨hMR, by rw [wM]; exact hv.1⟩
    calc (0:ℝ) < π (M, M) j := hM
      _ ≤ ∑ q ∈ R.filter (fun q => wv l0 p < wv l0 q), π q j :=
        Finset.single_le_sum (f := fun q => π q j)
          (fun q hq => hA.nonneg q (Finset.mem_filter.1 hq).1 j) hmem
  · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    have hmm : π (m, m) j = ∑ q ∈ R, if q = (m, m) then π q j else 0 := by
      rw [Finset.sum_ite_eq' R (m, m) (fun q => π q j), if_pos hmR]
    have hle : ∑ q ∈ R, ((if wv l0 p < wv l0 q then π q j else 0) +
        (if wv l0 q = wv l0 p then π q j else 0)) + π (m, m) j ≤ ∑ q ∈ R, π q j := by
      rw [hmm, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q hq
      have hq0 := hA.nonneg q hq j
      by_cases hqm : q = (m, m)
      · subst hqm
        rw [wm, if_neg (not_lt.2 hv.2.le), if_neg (ne_of_lt hv.2), if_pos rfl]
        linarith
      · rw [if_neg hqm]
        split_ifs with c1 c2 <;> linarith
    rw [hA.total j] at hle
    linarith

lemma ct_le_one (hA : Atoms R π) (l0 v : ℝ) (j : Fin s) :
    (∑ q ∈ R.filter (fun q => v < wv l0 q), π q) j +
      (∑ q ∈ R.filter (fun q => wv l0 q = v), π q) j ≤ 1 := by
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← hA.total j]
  apply Finset.sum_le_sum
  intro q hq
  have hq0 := hA.nonneg q hq j
  split_ifs with c1 c2 <;> linarith

/-! ### Window formula and the outside of the windows -/

lemma window_formula (hA : Atoms R π) {l0 ε r : ℝ}
    (hgap : ∀ p ∈ R, ∀ q ∈ R, wv l0 p ≠ wv l0 q → ε ≤ |wv l0 p - wv l0 q|)
    (hεr : 3 * r ≤ ε) {p0 : ℝ × ℝ} (hp0 : p0 ∈ R) {u y : ℝ} (hu : |u| < r) (hy : |y| < r) :
    Sv R π (l0 + u) (wv l0 p0 + y) =
      (∑ q ∈ R.filter (fun q => wv l0 p0 < wv l0 q), π q) +
        ∑ q ∈ R.filter (fun q => wv l0 q = wv l0 p0 ∧ y < u * (q.1 - q.2)), π q := by
  unfold Sv
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [wv_add]
  have hk : |u * (q.1 - q.2)| < r := lt_of_le_of_lt (abs_ukappa hA hq u) hu
  obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  rcases lt_trichotomy (wv l0 q) (wv l0 p0) with h | h | h
  · have hg := hgap q hq p0 hp0 (ne_of_lt h)
    rw [abs_of_neg (by linarith)] at hg
    rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith)),
      if_neg (fun hc => by linarith [hc.1])]
    simp
  · rw [h]
    by_cases hc : y < u * (q.1 - q.2)
    · rw [if_pos (by linarith), if_neg (lt_irrefl _), if_pos ⟨rfl, hc⟩, zero_add]
    · rw [if_neg (fun h' => hc (by linarith)), if_neg (lt_irrefl _),
        if_neg (fun h' => hc h'.2), add_zero]
  · have hg := hgap q hq p0 hp0 (ne_of_gt h)
    rw [abs_of_pos (by linarith)] at hg
    rw [if_pos (by linarith), if_pos h, if_neg (fun hc => by linarith [hc.1])]
    simp

lemma outside_eq (hA : Atoms R π) {l0 r u t : ℝ} (hu : |u| < r)
    (ht : ∀ q ∈ R, q.1 ≠ q.2 → r ≤ |t - wv l0 q|) : Sv R π (l0 + u) t = Sv R π l0 t := by
  unfold Sv
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro q hq
  rw [wv_add]
  by_cases hk : q.1 = q.2
  · rw [hk, sub_self, mul_zero, add_zero]
  · have h1 := ht q hq hk
    have hk' : |u * (q.1 - q.2)| < r := lt_of_le_of_lt (abs_ukappa hA hq u) hu
    obtain ⟨a1, a2⟩ := abs_lt.1 hk'
    constructor
    · intro h
      by_contra hc
      push Not at hc
      rw [abs_of_nonneg (by linarith)] at h1
      linarith
    · intro h
      rw [abs_of_neg (by linarith)] at h1
      linarith

/-! ### The paired integrand is nonnegative (two four-point inequalities) -/

lemma pair_part (hA : Atoms R π) {l0 v u y : ℝ} (hyE : ∀ q ∈ R, y ≠ u * (q.1 - q.2)) :
    (∑ q ∈ R.filter (fun q => wv l0 q = v ∧ -y < -u * (q.1 - q.2)), π q) +
      (∑ q ∈ R.filter (fun q => wv l0 q = v ∧ y < u * (q.1 - q.2)), π q) =
      ∑ q ∈ R.filter (fun q => wv l0 q = v), π q := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have hne := hyE q hq
  by_cases h1 : wv l0 q = v
  · by_cases h2 : y < u * (q.1 - q.2)
    · rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨h1, h2⟩, if_pos h1, zero_add]
    · have h3 : u * (q.1 - q.2) < y := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hne)
      rw [if_pos ⟨h1, by linarith⟩, if_neg (fun h => h2 h.2), if_pos h1, add_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), if_neg h1, add_zero]

lemma claimC (hA : Atoms R π) {g : (Fin s → ℝ) → ℝ} (hC : CStar g) {l0 : ℝ}
    (hl0 : l0 ∈ Ioo (0:ℝ) 1) {ε r : ℝ}
    (hgap : ∀ p ∈ R, ∀ q ∈ R, wv l0 p ≠ wv l0 q → ε ≤ |wv l0 p - wv l0 q|)
    (hεr : 3 * r ≤ ε) {p0 : ℝ × ℝ} (hp0 : p0 ∈ R) {u : ℝ} (hu : 0 < u) (hur : u < r)
    {y : ℝ} (hy0 : 0 < y) (hyr : y < r)
    (hyE : ∀ q ∈ R, y ≠ u * (q.1 - q.2) ∧ y ≠ -u * (q.1 - q.2)) :
    0 ≤ (g (Sv R π (l0 + u) (wv l0 p0 + y)) + g (Sv R π (l0 + -u) (wv l0 p0 + y))
          - 2 * g (Sv R π l0 (wv l0 p0 + y)))
      + (g (Sv R π (l0 + u) (wv l0 p0 + -y)) + g (Sv R π (l0 + -u) (wv l0 p0 + -y))
          - 2 * g (Sv R π l0 (wv l0 p0 + -y))) := by
  have hau : |u| < r := by rw [abs_of_pos hu]; exact hur
  have hanu : |-u| < r := by rw [abs_neg, abs_of_pos hu]; exact hur
  have ha0 : |(0:ℝ)| < r := by rw [abs_zero]; linarith
  have hay : |y| < r := by rw [abs_of_pos hy0]; exact hyr
  have hany : |-y| < r := by rw [abs_neg, abs_of_pos hy0]; exact hyr
  rw [window_formula hA hgap hεr hp0 hau hay, window_formula hA hgap hεr hp0 hanu hay,
    window_formula hA hgap hεr hp0 hau hany, window_formula hA hgap hεr hp0 hanu hany]
  have e1 : Sv R π l0 (wv l0 p0 + y) = ∑ q ∈ R.filter (fun q => wv l0 p0 < wv l0 q), π q := by
    have h := window_formula hA hgap hεr hp0 ha0 hay
    rw [add_zero] at h
    rw [h]
    have hz : (∑ q ∈ R.filter (fun q => wv l0 q = wv l0 p0 ∧ y < 0 * (q.1 - q.2)), π q) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have h2 := (Finset.mem_filter.1 hq).2.2
      rw [zero_mul] at h2
      exact absurd h2 (not_lt.2 hy0.le)
    rw [hz, add_zero]
  have e2 : Sv R π l0 (wv l0 p0 + -y) =
      (∑ q ∈ R.filter (fun q => wv l0 p0 < wv l0 q), π q) +
        ∑ q ∈ R.filter (fun q => wv l0 q = wv l0 p0), π q := by
    have h := window_formula hA hgap hεr hp0 ha0 hany
    rw [add_zero] at h
    rw [h]
    congr 1
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro q _
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by rw [zero_mul]; linarith⟩
  rw [e1, e2]
  set v := wv l0 p0 with hv
  set c := ∑ q ∈ R.filter (fun q => v < wv l0 q), π q with hc
  set τ := ∑ q ∈ R.filter (fun q => wv l0 q = v), π q with hτ
  have hc0 : 0 ≤ c := fun j => subsum_nonneg hA _ j
  have hnn : ∀ (P : ℝ × ℝ → Prop) [DecidablePred P], 0 ≤ ∑ q ∈ R.filter P, π q :=
    fun P _ j => subsum_nonneg hA P j
  have hct1 : ∀ j, (c + τ) j ≤ 1 := fun j => by
    rw [Pi.add_apply]; exact ct_le_one hA l0 v j
  -- the free-coordinate hypothesis, from the key observation
  have hfree : ∀ (P : ℝ × ℝ → Prop) [DecidablePred P],
      (∀ q ∈ R, P q → wv l0 q = v ∧ q.1 ≠ q.2) →
      ∀ j, (∑ q ∈ R.filter P, π q) j ≠ 0 → 0 < c j ∧ (c + τ) j < 1 := by
    intro P _ hP j hj
    rw [Finset.sum_apply] at hj
    obtain ⟨q, hq, hqj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have hqR := (Finset.mem_filter.1 hq).1
    obtain ⟨hqv, hqk⟩ := hP q hqR (Finset.mem_filter.1 hq).2
    have hpos : 0 < π q j := lt_of_le_of_ne (hA.nonneg q hqR j) (Ne.symm hqj)
    have ko := key_obs hA hl0 hqR hpos hqk
    rw [hqv] at ko
    rw [Pi.add_apply]
    exact ko
  -- four-point inequality, first pairing
  have f1 := cstar_four_point g hC c
    (∑ q ∈ R.filter (fun q => wv l0 q = v ∧ -y < -u * (q.1 - q.2)), π q)
    (∑ q ∈ R.filter (fun q => wv l0 q = v ∧ y < u * (q.1 - q.2)), π q) _ hc0 (hnn _) (hnn _)
    rfl
    (by intro j; rw [add_assoc, pair_part hA (fun q hq => (hyE q hq).1)]; exact hct1 j)
    (by
      rw [add_assoc, pair_part hA (fun q hq => (hyE q hq).1)]
      apply hfree
      intro q _ hq
      refine ⟨hq.1, fun he => ?_⟩
      have : u * (q.1 - q.2) = 0 := by rw [he, sub_self, mul_zero]
      linarith [hq.2])
  rw [add_assoc, pair_part hA (fun q hq => (hyE q hq).1)] at f1
  -- second pairing (the roles of `u` and `-u` exchanged)
  have hyE2 : ∀ q ∈ R, y ≠ (-u) * (q.1 - q.2) := fun q hq => (hyE q hq).2
  have f2 := cstar_four_point g hC c
    (∑ q ∈ R.filter (fun q => wv l0 q = v ∧ -y < -(-u) * (q.1 - q.2)), π q)
    (∑ q ∈ R.filter (fun q => wv l0 q = v ∧ y < (-u) * (q.1 - q.2)), π q) _ hc0 (hnn _)
    (hnn _) rfl
    (by intro j; rw [add_assoc, pair_part hA hyE2]; exact hct1 j)
    (by
      rw [add_assoc, pair_part hA hyE2]
      apply hfree
      intro q _ hq
      refine ⟨hq.1, fun he => ?_⟩
      have : (-u) * (q.1 - q.2) = 0 := by rw [he, sub_self, mul_zero]
      linarith [hq.2])
  rw [add_assoc, pair_part hA hyE2] at f2
  have g2 : (∑ q ∈ R.filter (fun q => wv l0 q = v ∧ -y < -(-u) * (q.1 - q.2)), π q) =
      ∑ q ∈ R.filter (fun q => wv l0 q = v ∧ -y < u * (q.1 - q.2)), π q := by
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  rw [g2] at f2
  rw [← hτ] at f1 f2
  linarith

/-! ### Local symmetric inequality -/

theorem local_ineq (hA : Atoms R π) {g : (Fin s → ℝ) → ℝ} (hg : SDist g) (hC : CStar g)
    {l0 : ℝ} (hl0 : l0 ∈ Ioo (0:ℝ) 1) :
    ∃ r > 0, ∀ u, 0 < u → u < r →
      2 * Fv g R π l0 ≤ Fv g R π (l0 + u) + Fv g R π (l0 - u) := by
  set vals : Finset ℝ := insert 0 (insert 1 (R.image (wv l0))) with hvals
  obtain ⟨ε, hε, hgapv⟩ := finset_gap vals
  have memv : ∀ p ∈ R, wv l0 p ∈ vals := fun p hp =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
  have hgap : ∀ p ∈ R, ∀ q ∈ R, wv l0 p ≠ wv l0 q → ε ≤ |wv l0 p - wv l0 q| :=
    fun p hp q hq h => hgapv _ (memv p hp) _ (memv q hq) h
  have hmov : ∀ p ∈ R, p.1 ≠ p.2 → ε ≤ wv l0 p ∧ ε ≤ 1 - wv l0 p := by
    intro p hp hk
    have h01 := hA.mem01 p hp
    have hv : 0 < wv l0 p ∧ wv l0 p < 1 := by
      unfold wv
      rcases lt_or_gt_of_ne hk with h | h
      · have a1 := mul_pos hl0.1 (sub_pos.2 h)
        have a2 := mul_pos (sub_pos.2 hl0.2) (sub_pos.2 h)
        constructor <;> nlinarith [h01.1.1, h01.1.2, h01.2.1, h01.2.2]
      · have a1 := mul_pos hl0.1 (sub_pos.2 h)
        have a2 := mul_pos (sub_pos.2 hl0.2) (sub_pos.2 h)
        constructor <;> nlinarith [h01.1.1, h01.1.2, h01.2.1, h01.2.2]
    have g0 := hgapv _ (memv p hp) 0 (Finset.mem_insert_self _ _) (ne_of_gt hv.1)
    have g1 := hgapv _ (memv p hp) 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (ne_of_lt hv.2)
    rw [sub_zero, abs_of_pos hv.1] at g0
    rw [abs_of_neg (by linarith)] at g1
    exact ⟨g0, by linarith⟩
  set r := ε / 3 with hr
  have hr0 : 0 < r := by positivity
  have hεr : 3 * r ≤ ε := by rw [hr]; linarith
  refine ⟨r, hr0, fun u hu hur => ?_⟩
  have hau : |u| < r := by rw [abs_of_pos hu]; exact hur
  have hanu : |-u| < r := by rw [abs_neg, abs_of_pos hu]; exact hur
  set φ : ℝ → ℝ → ℝ := fun l t => g (Sv R π l t) with hφ
  have hanti : ∀ l, Antitone (φ l) := fun l => gSv_anti hA hg l
  set H : ℝ → ℝ := fun t => φ (l0 + u) t + φ (l0 + -u) t - 2 * φ l0 t with hH
  have hint : ∀ l, IntegrableOn (φ l) (Ico (0:ℝ) 1) := fun l => antitone_integrableOn (hanti l)
  have hHint : IntegrableOn H (Ico (0:ℝ) 1) :=
    (((hint _).add (hint _)).sub ((hint _).const_mul 2))
  have hdiff : (∫ t in Ico (0:ℝ) 1, H t) =
      Fv g R π (l0 + u) + Fv g R π (l0 + -u) - 2 * Fv g R π l0 := by
    have i1 := hint (l0 + u)
    have i2 := hint (l0 + -u)
    have i3 := hint l0
    have := integral_sub (i1.add i2) (i3.const_mul 2)
    rw [integral_add' i1 i2, integral_const_mul] at this
    exact this
  -- windows around the moving values
  set MV : Finset ℝ := (R.filter (fun p => p.1 ≠ p.2)).image (wv l0) with hMV
  have hMVmem : ∀ v ∈ MV, ∃ p0 ∈ R, p0.1 ≠ p0.2 ∧ wv l0 p0 = v := by
    intro v hv
    obtain ⟨p, hp, hpv⟩ := Finset.mem_image.1 hv
    exact ⟨p, (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2, hpv⟩
  have hdecomp : ∀ t, H t = ∑ v ∈ MV, (Ioo (v - r) (v + r)).indicator H t := by
    intro t
    by_cases hin : ∃ v ∈ MV, t ∈ Ioo (v - r) (v + r)
    · obtain ⟨v0, hv0, ht0⟩ := hin
      rw [Finset.sum_eq_single v0]
      · rw [indicator_of_mem ht0]
      · intro b hb hb0
        apply indicator_of_notMem
        intro htb
        obtain ⟨p, hp, _, hpv⟩ := hMVmem b hb
        obtain ⟨p', hp', _, hpv'⟩ := hMVmem v0 hv0
        have := hgap p hp p' hp' (by rw [hpv, hpv']; exact hb0)
        rw [hpv, hpv'] at this
        obtain ⟨a1, a2⟩ := htb
        obtain ⟨b1, b2⟩ := ht0
        rcases le_or_gt b v0 with h | h
        · rw [abs_of_nonpos (by linarith)] at this; linarith
        · rw [abs_of_pos (by linarith)] at this; linarith
      · intro h; exact absurd hv0 h
    · push Not at hin
      rw [Finset.sum_eq_zero (fun v hv => indicator_of_notMem (hin v hv) _)]
      have hout : ∀ q ∈ R, q.1 ≠ q.2 → r ≤ |t - wv l0 q| := by
        intro q hq hk
        have hmem : wv l0 q ∈ MV := Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hk⟩, rfl⟩
        have := hin _ hmem
        rw [mem_Ioo] at this
        by_contra hc
        push Not at hc
        obtain ⟨c1, c2⟩ := abs_lt.1 hc
        exact this ⟨by linarith, by linarith⟩
      simp only [hH, hφ]
      rw [outside_eq hA hau hout, outside_eq hA hanu hout]
      ring
  have hwin_sub : ∀ v ∈ MV, Ioo (v - r) (v + r) ⊆ Ico (0:ℝ) 1 := by
    intro v hv x hx
    obtain ⟨p, hp, hk, hpv⟩ := hMVmem v hv
    have := hmov p hp hk
    rw [hpv] at this
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- interval integrability of the translated pieces
  have hIa : ∀ (l c a b : ℝ), IntervalIntegrable (fun y => φ l (c + y)) volume a b :=
    fun l c a b => Antitone.intervalIntegrable (fun x y h => hanti l (by linarith))
  have hIb : ∀ (l c a b : ℝ), IntervalIntegrable (fun y => φ l (c + -y)) volume a b :=
    fun l c a b => Monotone.intervalIntegrable (fun x y h => hanti l (by linarith))
  have hGa : ∀ (c a b : ℝ), IntervalIntegrable (fun y => H (c + y)) volume a b :=
    fun c a b => ((hIa _ c a b).add (hIa _ c a b)).sub ((hIa _ c a b).const_mul 2)
  have hGb : ∀ (c a b : ℝ), IntervalIntegrable (fun y => H (c + -y)) volume a b :=
    fun c a b => ((hIb _ c a b).add (hIb _ c a b)).sub ((hIb _ c a b).const_mul 2)
  have hwin : ∀ v ∈ MV, 0 ≤ ∫ t in Ioo (v - r) (v + r), H t := by
    intro v hv
    obtain ⟨p0, hp0, _, hpv⟩ := hMVmem v hv
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have e1 : ∫ t in (v - r)..(v + r), H t = ∫ y in (-r)..r, H (v + y) := by
      rw [intervalIntegral.integral_comp_add_left H v, sub_eq_add_neg]
    have e2 : ∫ y in (-r)..r, H (v + y) =
        (∫ y in (-r)..0, H (v + y)) + ∫ y in (0:ℝ)..r, H (v + y) :=
      (intervalIntegral.integral_add_adjacent_intervals (hGa v _ _) (hGa v _ _)).symm
    have e3 : ∫ y in (-r)..0, H (v + y) = ∫ y in (0:ℝ)..r, H (v + -y) := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := r) (fun y => H (v + y))
      rw [neg_zero] at this
      exact this.symm
    rw [e1, e2, e3, ← intervalIntegral.integral_add (hGb v _ _) (hGa v _ _)]
    apply intervalIntegral.integral_nonneg_of_ae_restrict hr0.le
    set E : Finset ℝ := insert 0 (insert r ((R.image (fun q => u * (q.1 - q.2))) ∪
      (R.image (fun q => -u * (q.1 - q.2))))) with hE
    have hEnull : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ (E : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (E.finite_toSet.measure_zero volume)
    refine (ae_restrict_iff' measurableSet_Icc).2 (hEnull.mono fun y hyE hyI => ?_)
    have hy0 : 0 < y := lt_of_le_of_ne hyI.1 (fun h => hyE (by rw [← h]; simp [hE]))
    have hyr : y < r := lt_of_le_of_ne hyI.2 (fun h => hyE (by rw [h]; simp [hE]))
    have hyq : ∀ q ∈ R, y ≠ u * (q.1 - q.2) ∧ y ≠ -u * (q.1 - q.2) := by
      intro q hq
      constructor
      · intro h; apply hyE; rw [h]; simp only [hE, Finset.coe_insert, Finset.coe_union,
          Finset.coe_image, mem_insert_iff, mem_union, mem_image, Finset.mem_coe]
        exact Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩))
      · intro h; apply hyE; rw [h]; simp only [hE, Finset.coe_insert, Finset.coe_union,
          Finset.coe_image, mem_insert_iff, mem_union, mem_image, Finset.mem_coe]
        exact Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩))
    have := claimC hA hC hl0 hgap hεr hp0 hu hur hy0 hyr hyq
    rw [hpv] at this
    simp only [Pi.zero_apply, hH, hφ]
    linarith
  have htot : 0 ≤ ∫ t in Ico (0:ℝ) 1, H t := by
    rw [show H = fun t => ∑ v ∈ MV, (Ioo (v - r) (v + r)).indicator H t from funext hdecomp]
    rw [integral_finset_sum _ (fun v _ => hHint.indicator measurableSet_Ioo)]
    apply Finset.sum_nonneg
    intro v hv
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 (hwin_sub v hv)]
    exact hwin v hv
  rw [sub_eq_add_neg l0 u]
  linarith

/-- Lemma rmP:pool:pair in finite-atom form: `F(λ) ≤ λ F(1) + (1-λ) F(0)`. -/
theorem pair_finite (hA : Atoms R π) {g : (Fin s → ℝ) → ℝ} (hg : SDist g) (hC : CStar g)
    {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    Fv g R π l ≤ l * Fv g R π 1 + (1 - l) * Fv g R π 0 :=
  chord_of_local (Fv g R π) (Fv_continuousOn hA hg)
    (fun _ hl0 => local_ineq hA hg hC hl0) l hl

end RMPoolSuff
