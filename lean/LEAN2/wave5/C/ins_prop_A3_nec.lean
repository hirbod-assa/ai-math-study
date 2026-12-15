/-
ins:prop:A3 (gradient rule without affinity), the NECESSITY half ("only if"), claims/ins.tex
l.203-211.  Together with `InsA3.J_convex` and `InsA3.A3_suff` (ins_prop_A3.lean, copied
unchanged from codex2/C) this gives the whole first sentence: J convex, and a MIF (increment
vector d*) is optimal iff there is Q in the convex hull of the Choquet weight vectors of the
orderings sorting Z(d*) decreasingly with m_Q <= 0 where the cession is full, >= 0 where it is
zero, = 0 at interior increments.

(b) Lean objects: as in ins_prop_A3.lean (see its docstring): atoms Fin n with law nu, losses xi,
recoveries y, segments Fin L with endpoints x and lengths D, increments d in `box D`,
`Zd` retained loss, `Jd` cost, `wvec ν f σ` the Choquet weight vector of the ordering σ,
`mQ` the slope m_Q.  "Q in the convex hull of the weight vectors of the sorting orderings" is
Q = sum_σ lam_σ w^σ with lam a probability vector on the permutations, lam_σ > 0 only for σ
sorting Z(d*) decreasingly (exactly the form used by `A3_suff`).  The sign condition is
(0 < d*_j -> m_Q j <= 0) and (d*_j < D_j -> 0 <= m_Q j): "<= 0 where the cession is positive,
>= 0 where it is not full", which gives "= 0 at interior increments".
`A3_iff` states the equivalence.

Infrastructure (new, generic): `tiebreak` (an ordering that sorts Z and keeps sorting Z + s v
for all small s > 0), the exact one-sided directional derivative of rho_f along a direction
(rho(Z + s v) = <w^tau, Z> + s <w^tau, v> for small s), and LP duality in finite dimension via
the Hahn-Banach separation of a compact convex polytope from a closed convex cone
(`geometric_hahn_banach_compact_closed`).

Stronger than stated: the necessity half (`A3_nec`) does not use concavity of f (only that a
decreasing ordering realises rho_f, `wdot_eq`); concavity is used for sufficiency and convexity.
(c) Differences: as in ins_prop_A3.lean (posed in the increments; Z(d) in [0,M] on the box is a
hypothesis).  The second sentence is `A3_vertex`: for any distortion f, J attains its global minimum over the
box at an extreme point of a cell {d in box : sigma sorts Z(d) decreasingly}; such points are the
vertices of the arrangement formed by the tie hyperplanes Z_a = Z_b together with the box
facets (the reading of "vertex of the arrangement" inside the box of increments; D_j >= 0).
-/
import ins_prop_A3

open MeasureTheory Set Finset Filter Topology
namespace InsA3
open InsA

/-! ## a tie-breaking ordering -/

lemma exists_gap {n : ℕ} (Z : Fin n → ℝ) : ∃ g > 0, ∀ a b, Z a ≠ Z b → g ≤ |Z a - Z b| := by
  classical
  set S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => Z p.1 ≠ Z p.2) with hS
  by_cases hne : S.Nonempty
  · refine ⟨S.inf' hne (fun p => |Z p.1 - Z p.2|), ?_, fun a b hab => ?_⟩
    · show 0 < _
      rw [Finset.lt_inf'_iff]
      intro p hp
      simp only [hS, Finset.mem_filter] at hp
      exact abs_pos.2 (sub_ne_zero.2 hp.2)
    · exact Finset.inf'_le (fun p : Fin n × Fin n => |Z p.1 - Z p.2|) (Finset.mem_filter.2 ⟨Finset.mem_univ (a, b), hab⟩)
  · refine ⟨1, one_pos, fun a b hab => ?_⟩
    exact absurd ⟨(a, b), by simp [hS, hab]⟩ hne

lemma tiebreak {n : ℕ} (Z v : Fin n → ℝ) : ∃ τ : Equiv.Perm (Fin n), Antitone (Z ∘ τ) ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), Antitone ((fun a => Z a + s * v a) ∘ τ) := by
  obtain ⟨g, hg, hgap⟩ := exists_gap Z
  set V := ∑ a, |v a| + 1 with hV
  have hVa : ∀ a, |v a| ≤ V := fun a => by
    have := Finset.single_le_sum (f := fun a => |v a|) (fun b _ => abs_nonneg (v b)) (Finset.mem_univ a)
    linarith
  have hVpos : 0 < V := by
    have := Finset.sum_nonneg (fun b (_ : b ∈ (Finset.univ : Finset (Fin n))) => abs_nonneg (v b))
    linarith
  set t0 := g / (4 * V) with ht0
  have ht0pos : 0 < t0 := by positivity
  have hsmall : ∀ s, 0 < s → s ≤ t0 → ∀ a b, s * |v a - v b| < g := by
    intro s hs hst a b
    have h1 : |v a - v b| ≤ 2 * V := by
      calc |v a - v b| ≤ |v a| + |v b| := abs_sub _ _
        _ ≤ 2 * V := by linarith [hVa a, hVa b]
    calc s * |v a - v b| ≤ t0 * (2 * V) := mul_le_mul hst h1 (abs_nonneg _) ht0pos.le
      _ = g / 2 := by rw [ht0]; field_simp; ring
      _ < g := by linarith
  obtain ⟨τ, hτ⟩ := exists_sort (fun a => Z a + t0 * v a)
  have hZ : Antitone (Z ∘ τ) := by
    intro k l hkl
    simp only [Function.comp]
    by_contra h
    push Not at h
    have h1 := hτ hkl
    simp only [Function.comp] at h1
    have hgk := hgap (τ l) (τ k) (by intro he; rw [he] at h; exact lt_irrefl _ h)
    rw [abs_of_pos (by linarith)] at hgk
    have hs := hsmall t0 ht0pos le_rfl (τ k) (τ l)
    have : t0 * (v (τ k) - v (τ l)) ≤ t0 * |v (τ k) - v (τ l)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ht0pos.le
    nlinarith
  refine ⟨τ, hZ, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT ht0pos] with s hs
  intro k l hkl
  simp only [Function.comp]
  have hzk := hZ hkl
  simp only [Function.comp] at hzk
  rcases hzk.lt_or_eq with h | h
  · have hgk := hgap (τ k) (τ l) (by intro he; rw [he] at h; exact lt_irrefl _ h)
    rw [abs_of_pos (by linarith)] at hgk
    have hsm := hsmall s hs.1 hs.2 (τ l) (τ k)
    have : s * (v (τ l) - v (τ k)) ≤ s * |v (τ l) - v (τ k)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hs.1.le
    nlinarith
  · have h1 := hτ hkl
    simp only [Function.comp] at h1
    have hv : v (τ l) ≤ v (τ k) := by
      have : t0 * v (τ l) ≤ t0 * v (τ k) := by linarith
      exact le_of_mul_le_mul_left this ht0pos
    have := mul_le_mul_of_nonneg_left hv hs.1.le
    linarith

variable {n L : ℕ} (ν : Measure (Fin n)) [IsProbabilityMeasure ν]

/-! ## the directional inequality at an optimum -/

lemma Zd_dir (ξ y : Fin n → ℝ) (x : Fin L → ℝ) (d e : Fin L → ℝ) (s : ℝ) (a : Fin n) :
    Zd ξ y x (d + s • e) a = Zd ξ y x d a + s * (-(y a * ∑ j, (if x j ≤ ξ a then e j else 0))) := by
  simp only [Zd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : ∑ j, (if x j ≤ ξ a then d j + s * e j else 0)
      = ∑ j, (if x j ≤ ξ a then d j else 0) + s * ∑ j, (if x j ≤ ξ a then e j else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_); split_ifs <;> ring
  rw [this]; ring

/-- `E_Q[v(e)] + premium(e) = Σ_j m_Q(j) e_j` -/
lemma slope_identity (g : Dist) (ρ : ℝ) (ξ y : Fin n → ℝ) (x : Fin L → ℝ) (Q : Fin n → ℝ)
    (e : Fin L → ℝ) :
    ∑ a, Q a * (-(y a * ∑ j, (if x j ≤ ξ a then e j else 0))) + (1 + ρ) * ∑ j, g.φ (Sx ν ξ x j) * e j
      = ∑ j, mQ ν g ρ ξ y x Q j * e j := by
  simp only [mQ, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_neg,
    Finset.sum_neg_distrib]
  have : ∑ a, ∑ j, Q a * (y a * (if x j ≤ ξ a then e j else 0))
      = ∑ j, ∑ a, Q a * (y a * (if x j ≤ ξ a then 1 else 0)) * e j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => ?_))
    split_ifs <;> ring
  rw [this]
  have : ∑ j, (1 + ρ) * (g.φ (Sx ν ξ x j) * e j) = ∑ j, (1 + ρ) * g.φ (Sx ν ξ x j) * e j :=
    Finset.sum_congr rfl (fun j _ => by ring)
  rw [this]; ring

lemma box_eventually {D ds e : Fin L → ℝ} (hds : ds ∈ box D)
    (he : ∀ j, (ds j = 0 → 0 ≤ e j) ∧ (ds j = D j → e j ≤ 0)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ds + s • e ∈ box D := by
  have hj : ∀ j, ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ ds j + s * e j ∧ ds j + s * e j ≤ D j := by
    intro j
    have hc : Tendsto (fun s : ℝ => ds j + s * e j) (𝓝[>] 0) (𝓝 (ds j)) := by
      have : Continuous (fun s : ℝ => ds j + s * e j) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨h0, hD⟩ := hds j
    refine Filter.Eventually.and ?_ ?_
    · rcases h0.lt_or_eq with h | h
      · filter_upwards [hc.eventually (lt_mem_nhds h)] with s hs using hs.le
      · filter_upwards [hpos] with s hs
        rw [← h]; have := (he j).1 h.symm; nlinarith
    · rcases hD.lt_or_eq with h | h
      · filter_upwards [hc.eventually (gt_mem_nhds h)] with s hs using hs.le
      · filter_upwards [hpos] with s hs
        rw [h]; have := (he j).2 h; nlinarith
  filter_upwards [Filter.eventually_all.2 hj] with s hs
  intro j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact hs j

/-- at an optimum, every feasible direction has a sorting ordering with nonnegative slope -/
lemma dir_nonneg (f g : Dist) (ρ : ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (ξ y : Fin n → ℝ) (x D : Fin L → ℝ)
    (hZ : ∀ d ∈ box D, ∀ a, Zd ξ y x d a ∈ Icc 0 M)
    (ds : Fin L → ℝ) (hds : ds ∈ box D)
    (hopt : ∀ d ∈ box D, Jd ν f g ρ M ξ y x ds ≤ Jd ν f g ρ M ξ y x d)
    (e : Fin L → ℝ) (he : ∀ j, (ds j = 0 → 0 ≤ e j) ∧ (ds j = D j → e j ≤ 0)) :
    ∃ τ : Equiv.Perm (Fin n), Antitone (Zd ξ y x ds ∘ τ) ∧
      0 ≤ ∑ j, mQ ν g ρ ξ y x (wvec ν f τ) j * e j := by
  set v : Fin n → ℝ := fun a => -(y a * ∑ j, (if x j ≤ ξ a then e j else 0)) with hv
  obtain ⟨τ, hτ, hτev⟩ := tiebreak (Zd ξ y x ds) v
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
    ((hτev.and (box_eventually hds he)).and self_mem_nhdsWithin).exists
  have hs0 : (0:ℝ) < s := hs0
  have hZs : Zd ξ y x (ds + s • e) = fun a => Zd ξ y x ds a + s * v a := by
    funext a; rw [Zd_dir]
  have hr1 := wdot_eq ν f τ hM0 _ (hZ ds hds) hτ
  have hr2 := wdot_eq ν f τ hM0 _ (hZ _ hs2) (by rw [hZs]; exact hs1)
  have hJ := hopt _ hs2
  simp only [Jd] at hJ
  rw [← hr1, ← hr2, hZs] at hJ
  have hprem : ∑ j, g.φ (Sx ν ξ x j) * (ds + s • e) j
      = ∑ j, g.φ (Sx ν ξ x j) * ds j + s * ∑ j, g.φ (Sx ν ξ x j) * e j := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hdot : ∑ a, wvec ν f τ a * (Zd ξ y x ds a + s * v a)
      = ∑ a, wvec ν f τ a * Zd ξ y x ds a + s * ∑ a, wvec ν f τ a * v a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [hprem, hdot] at hJ
  have key := slope_identity ν g ρ ξ y x (wvec ν f τ) e
  have h0 : 0 ≤ s * (∑ a, wvec ν f τ a * v a + (1 + ρ) * ∑ j, g.φ (Sx ν ξ x j) * e j) := by
    nlinarith
  rw [← key]
  exact (mul_nonneg_iff_of_pos_left hs0).1 h0

/-! ## LP duality: the multiplier vector exists -/

lemma mQ_mix (g : Dist) (ρ : ℝ) (ξ y : Fin n → ℝ) (x : Fin L → ℝ) (f : Dist)
    (lam : Equiv.Perm (Fin n) → ℝ) (hlam1 : ∑ σ, lam σ = 1) (j : Fin L) :
    mQ ν g ρ ξ y x (fun a => ∑ σ, lam σ * wvec ν f σ a) j
      = ∑ σ, lam σ * mQ ν g ρ ξ y x (wvec ν f σ) j := by
  simp only [mQ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_mul, hlam1, one_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun a _ => by ring))

/-- **ins:prop:A3, necessity**: at an optimum `d*` of `J` over the box there is a probability
vector `λ` on the orderings sorting `Z(d*)` decreasingly such that `Q = Σ λ_σ w^σ` satisfies the
sign conditions. -/
theorem A3_nec (f g : Dist) (ρ : ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (ξ y : Fin n → ℝ) (x D : Fin L → ℝ)
    (hZ : ∀ d ∈ box D, ∀ a, Zd ξ y x d a ∈ Icc 0 M)
    (ds : Fin L → ℝ) (hds : ds ∈ box D)
    (hopt : ∀ d ∈ box D, Jd ν f g ρ M ξ y x ds ≤ Jd ν f g ρ M ξ y x d) :
    ∃ lam : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ lam σ) ∧ (∑ σ, lam σ = 1) ∧
      (∀ σ, 0 < lam σ → Antitone (Zd ξ y x ds ∘ σ)) ∧
      ∀ j, (0 < ds j → mQ ν g ρ ξ y x (fun a => ∑ σ, lam σ * wvec ν f σ a) j ≤ 0) ∧
        (ds j < D j → 0 ≤ mQ ν g ρ ξ y x (fun a => ∑ σ, lam σ * wvec ν f σ a) j) := by
  classical
  set c : Equiv.Perm (Fin n) → (Fin L → ℝ) := fun σ j => mQ ν g ρ ξ y x (wvec ν f σ) j with hc
  set P : Set (Equiv.Perm (Fin n) → ℝ) :=
    stdSimplex ℝ (Equiv.Perm (Fin n)) ∩ {lam | ∀ σ : Equiv.Perm (Fin n), ¬ Antitone (Zd ξ y x ds ∘ σ) → lam σ = 0}
    with hP
  set Φ : (Equiv.Perm (Fin n) → ℝ) → (Fin L → ℝ) := fun lam => ∑ σ, lam σ • c σ with hΦ
  set Kset := Φ '' P with hK
  set Cst : Set (Fin L → ℝ) := {q | ∀ j, (0 < ds j → q j ≤ 0) ∧ (ds j < D j → 0 ≤ q j)} with hC
  have hPc : IsCompact P := by
    refine (isCompact_stdSimplex ℝ (Equiv.Perm (Fin n))).inter_right ?_
    have : {lam : Equiv.Perm (Fin n) → ℝ | ∀ σ : Equiv.Perm (Fin n), ¬ Antitone (Zd ξ y x ds ∘ σ) → lam σ = 0}
        = ⋂ σ : Equiv.Perm (Fin n), {lam : Equiv.Perm (Fin n) → ℝ | ¬ Antitone (Zd ξ y x ds ∘ σ) → lam σ = 0} := by ext; simp
    rw [this]
    refine isClosed_iInter (fun σ => ?_)
    by_cases h : Antitone (Zd ξ y x ds ∘ σ)
    · simp [h]
    · simp only [h, not_false_eq_true, forall_const]
      exact isClosed_eq (continuous_apply σ) continuous_const
  have hΦc : Continuous Φ := by
    rw [hΦ]; exact continuous_finset_sum _ (fun σ _ => (continuous_apply σ).smul continuous_const)
  have hKc : IsCompact Kset := hPc.image hΦc
  have hKconv : Convex ℝ Kset := by
    rintro _ ⟨l1, hl1, rfl⟩ _ ⟨l2, hl2, rfl⟩ a b ha hb hab
    refine ⟨a • l1 + b • l2, ⟨(convex_stdSimplex ℝ (Equiv.Perm (Fin n))) hl1.1 hl2.1 ha hb hab, fun σ hσ => ?_⟩, ?_⟩
    · simp [hl1.2 σ hσ, hl2.2 σ hσ]
    · simp only [hΦ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        Finset.smul_sum, mul_smul]
  have hCconv : Convex ℝ Cst := by
    intro q1 hq1 q2 hq2 a b ha hb hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h; nlinarith [(hq1 j).1 h, (hq2 j).1 h]
    · intro h; nlinarith [(hq1 j).2 h, (hq2 j).2 h]
  have hCclosed : IsClosed Cst := by
    have : Cst = ⋂ j, ({q : Fin L → ℝ | 0 < ds j → q j ≤ 0} ∩ {q | ds j < D j → 0 ≤ q j}) := by
      ext q; simp [hC, forall_and]
    rw [this]
    refine isClosed_iInter (fun j => IsClosed.inter ?_ ?_)
    · by_cases h : 0 < ds j
      · simp only [h, forall_const]; exact isClosed_le (continuous_apply j) continuous_const
      · simp [h]
    · by_cases h : ds j < D j
      · simp only [h, forall_const]; exact isClosed_le continuous_const (continuous_apply j)
      · simp [h]
  by_cases hint : (Kset ∩ Cst).Nonempty
  · obtain ⟨_, ⟨lam, hlam, rfl⟩, hlC⟩ := hint
    refine ⟨lam, hlam.1.1, hlam.1.2, fun σ hσ => ?_, fun j => ?_⟩
    · by_contra h; exact (ne_of_gt hσ) (hlam.2 σ h)
    · rw [mQ_mix ν g ρ ξ y x f lam hlam.1.2 j]
      have := hlC j
      simpa [hΦ, hc, Finset.sum_apply, smul_eq_mul] using this
  · exfalso
    have hdisj : Disjoint Kset Cst := Set.not_nonempty_iff_eq_empty.1 hint |> Set.disjoint_iff_inter_eq_empty.2
    obtain ⟨φ, u, w, hu, huw, hw⟩ := geometric_hahn_banach_compact_closed hKconv hKc hCconv hCclosed hdisj
    set e : Fin L → ℝ := fun j => φ (Pi.single j 1) with he
    have hφ : ∀ q : Fin L → ℝ, φ q = ∑ j, q j * e j := by
      intro q
      conv_lhs => rw [show q = ∑ j, q j • (Pi.single j 1 : Fin L → ℝ) by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, he]
    have h0C : (0 : Fin L → ℝ) ∈ Cst := fun j => ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    have hw0 : w < 0 := by have := hw 0 h0C; simpa using this
    -- e is a feasible direction
    have heC : ∀ j, (ds j = 0 → 0 ≤ e j) ∧ (ds j = D j → e j ≤ 0) := by
      intro j
      constructor
      · intro h0
        by_contra hneg
        push Not at hneg
        set R := (|w| + 1) / (-e j) with hR
        have hRpos : 0 < R := div_pos (by positivity) (by linarith)
        have hmem : R • (Pi.single j 1 : Fin L → ℝ) ∈ Cst := by
          intro i
          by_cases hij : i = j
          · subst hij; simp [h0, hRpos.le]
          · simp [Pi.single_apply, hij]
        have := hw _ hmem
        rw [hφ] at this
        have hs : ∑ i, (R • (Pi.single j 1 : Fin L → ℝ)) i * e i = R * e j := by
          simp [Pi.single_apply]
        rw [hs, hR, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self (ne_of_lt hneg)] at this
        have := neg_abs_le w
        linarith
      · intro hD
        by_contra hpos
        push Not at hpos
        set R := (|w| + 1) / e j with hR
        have hRpos : 0 < R := div_pos (by positivity) hpos
        have hmem : (-R) • (Pi.single j 1 : Fin L → ℝ) ∈ Cst := by
          intro i
          by_cases hij : i = j
          · subst hij; simp [hD, hRpos.le]
          · simp [Pi.single_apply, hij]
        have := hw _ hmem
        rw [hφ] at this
        have hs : ∑ i, ((-R) • (Pi.single j 1 : Fin L → ℝ)) i * e i = -(R * e j) := by
          simp [Pi.single_apply]
        rw [hs, hR, div_mul_cancel₀ _ (ne_of_gt hpos)] at this
        have := neg_abs_le w
        linarith
    obtain ⟨τ, hτ, hτn⟩ := dir_nonneg ν f g ρ hM0 ξ y x D hZ ds hds hopt e heC
    -- the vertex λ = δ_τ lies in P, so φ(c τ) < u < 0
    have hδ : (Pi.single τ 1 : Equiv.Perm (Fin n) → ℝ) ∈ P := by
      refine ⟨⟨fun σ => ?_, by simp⟩, fun σ hσ => ?_⟩
      · by_cases h : σ = τ
        · subst h; simp
        · simp [Pi.single_apply, h]
      · have : σ ≠ τ := fun h => hσ (h ▸ hτ)
        simp [Pi.single_apply, this]
    have hval : Φ (Pi.single τ 1) = c τ := by
      simp only [hΦ]
      rw [Finset.sum_eq_single τ (fun σ _ h => by simp [Pi.single_apply, h]) (by simp)]
      simp
    have := hu _ ⟨_, hδ, rfl⟩
    rw [hval, hφ] at this
    have : ∑ j, c τ j * e j = ∑ j, mQ ν g ρ ξ y x (wvec ν f τ) j * e j := rfl
    linarith

/-- **ins:prop:A3** (first sentence): optimality iff the gradient rule. -/
theorem A3_iff (f g : Dist) (hf : ConcaveOn ℝ (Icc 0 1) f.φ) (ρ : ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (ξ y : Fin n → ℝ) (x D : Fin L → ℝ)
    (hZ : ∀ d ∈ box D, ∀ a, Zd ξ y x d a ∈ Icc 0 M)
    (ds : Fin L → ℝ) (hds : ds ∈ box D) :
    (∀ d ∈ box D, Jd ν f g ρ M ξ y x ds ≤ Jd ν f g ρ M ξ y x d) ↔
    ∃ lam : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ lam σ) ∧ (∑ σ, lam σ = 1) ∧
      (∀ σ, 0 < lam σ → Antitone (Zd ξ y x ds ∘ σ)) ∧
      ∀ j, (0 < ds j → mQ ν g ρ ξ y x (fun a => ∑ σ, lam σ * wvec ν f σ a) j ≤ 0) ∧
        (ds j < D j → 0 ≤ mQ ν g ρ ξ y x (fun a => ∑ σ, lam σ * wvec ν f σ a) j) := by
  constructor
  · exact A3_nec ν f g ρ hM0 ξ y x D hZ ds hds
  · rintro ⟨lam, h0, h1, hs, hsign⟩
    exact A3_suff ν f g hf ρ hM0 ξ y x D hZ ds hds lam h0 h1 hs hsign

/-! ## second sentence: a minimiser at a vertex of the tie arrangement -/

lemma Zd_cont (ξ y : Fin n → ℝ) (x : Fin L → ℝ) (a : Fin n) :
    Continuous (fun d : Fin L → ℝ => Zd ξ y x d a) := by
  unfold Zd
  refine continuous_const.sub (continuous_const.mul (continuous_finset_sum _ (fun j _ => ?_)))
  split_ifs
  · exact continuous_apply j
  · exact continuous_const

/-- the cell of the tie arrangement (inside the box) on which `σ` sorts `Z(d)` decreasingly -/
def cell (ξ y : Fin n → ℝ) (x D : Fin L → ℝ) (σ : Equiv.Perm (Fin n)) : Set (Fin L → ℝ) :=
  {d | d ∈ box D ∧ Antitone (Zd ξ y x d ∘ σ)}

omit [IsProbabilityMeasure ν] in
/-- on a cell, `J` is the affine function `Σ_a w^σ_a ξ_a + Σ_j m_{w^σ}(j) d_j` -/
lemma J_on_cell (f g : Dist) (ρ : ℝ) {M : ℝ} (hM0 : 0 ≤ M) [IsProbabilityMeasure ν]
    (ξ y : Fin n → ℝ) (x D : Fin L → ℝ) (hZ : ∀ d ∈ box D, ∀ a, Zd ξ y x d a ∈ Icc 0 M)
    (σ : Equiv.Perm (Fin n)) {d : Fin L → ℝ} (hd : d ∈ cell ξ y x D σ) :
    Jd ν f g ρ M ξ y x d = ∑ a, wvec ν f σ a * ξ a + ∑ j, mQ ν g ρ ξ y x (wvec ν f σ) j * d j := by
  have h1 := wdot_eq ν f σ hM0 _ (hZ d hd.1) hd.2
  have hZd : ∀ a, Zd ξ y x d a = ξ a + (-(y a * ∑ j, (if x j ≤ ξ a then d j else 0))) := by
    intro a; simp only [Zd]; ring
  have key := slope_identity ν g ρ ξ y x (wvec ν f σ) d
  simp only [Jd]
  rw [← h1, ← key]
  simp only [hZd, mul_add, Finset.sum_add_distrib]
  ring

/-- **ins:prop:A3**, second sentence: for ANY distortion `f`, `J` attains its global minimum over
the box at an extreme point of one of the cells of the tie arrangement (a vertex of the
arrangement of the tie hyperplanes `Z_a = Z_b` and the box facets). -/
theorem A3_vertex (f g : Dist) (ρ : ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (ξ y : Fin n → ℝ) (x D : Fin L → ℝ) (hD : ∀ j, 0 ≤ D j)
    (hZ : ∀ d ∈ box D, ∀ a, Zd ξ y x d a ∈ Icc 0 M) :
    ∃ σ : Equiv.Perm (Fin n), ∃ ds ∈ (cell ξ y x D σ).extremePoints ℝ,
      ∀ d ∈ box D, Jd ν f g ρ M ξ y x ds ≤ Jd ν f g ρ M ξ y x d := by
  classical
  set ℓ : Equiv.Perm (Fin n) → (Fin L → ℝ) → ℝ :=
    fun σ d => ∑ a, wvec ν f σ a * ξ a + ∑ j, mQ ν g ρ ξ y x (wvec ν f σ) j * d j with hℓ
  have hℓc : ∀ σ, Continuous (ℓ σ) := fun σ => by
    simp only [hℓ]
    exact continuous_const.add (continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j)))
  have hℓaff : ∀ σ (d1 d2 : Fin L → ℝ) (a b : ℝ), a + b = 1 →
      ℓ σ (a • d1 + b • d2) = a * ℓ σ d1 + b * ℓ σ d2 := by
    intro σ d1 d2 a b hab
    simp only [hℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : ∑ j, mQ ν g ρ ξ y x (wvec ν f σ) j * (a * d1 j + b * d2 j)
        = a * ∑ j, mQ ν g ρ ξ y x (wvec ν f σ) j * d1 j + b * ∑ j, mQ ν g ρ ξ y x (wvec ν f σ) j * d2 j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e1]
    have : ∑ a', wvec ν f σ a' * ξ a' = (a + b) * ∑ a', wvec ν f σ a' * ξ a' := by rw [hab, one_mul]
    linarith
  have hbox_c : IsCompact (box D) := by
    have : box D = Set.pi univ (fun j => Icc 0 (D j)) := by
      ext d; exact ⟨fun h j _ => h j, fun h j => h j (mem_univ j)⟩
    rw [this]; exact isCompact_univ_pi (fun j => isCompact_Icc)
  have hcell_closed : ∀ σ, IsClosed (cell ξ y x D σ) := by
    intro σ
    have : cell ξ y x D σ = box D ∩ ⋂ k : Fin n, ⋂ l : Fin n,
        {d : Fin L → ℝ | k ≤ l → Zd ξ y x d (σ l) ≤ Zd ξ y x d (σ k)} := by
      ext d; simp [cell, Antitone, Function.comp]
    rw [this]
    refine hbox_c.isClosed.inter (isClosed_iInter (fun k => isClosed_iInter (fun l => ?_)))
    by_cases hkl : k ≤ l
    · simp only [hkl, forall_const]
      exact isClosed_le (Zd_cont ξ y x _) (Zd_cont ξ y x _)
    · simp [hkl]
  have hcell_conv : ∀ σ, Convex ℝ (cell ξ y x D σ) := by
    intro σ d1 hd1 d2 hd2 a b ha hb hab
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hd1.1 j; have h2 := hd2.1 j
      constructor <;> nlinarith
    · rw [Zd_affine ξ y x d1 d2 a b hab]
      intro k l hkl
      simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hd1.2 hkl; have h2 := hd2.2 hkl
      simp only [Function.comp] at h1 h2
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  -- for each nonempty cell, an extreme minimiser of ℓ σ
  have hext : ∀ σ, (cell ξ y x D σ).Nonempty → ∃ ds ∈ (cell ξ y x D σ).extremePoints ℝ,
      ∀ d ∈ cell ξ y x D σ, ℓ σ ds ≤ ℓ σ d := by
    intro σ hne
    have hcc : IsCompact (cell ξ y x D σ) := hbox_c.of_isClosed_subset (hcell_closed σ) (fun d hd => hd.1)
    obtain ⟨d0, hd0, hmin⟩ := hcc.exists_isMinOn hne (hℓc σ).continuousOn
    set B := {d ∈ cell ξ y x D σ | ∀ d' ∈ cell ξ y x D σ, ℓ σ d ≤ ℓ σ d'} with hB
    have hBne : B.Nonempty := ⟨d0, hd0, fun d' hd' => hmin hd'⟩
    have hBc : IsCompact B := by
      refine hcc.of_isClosed_subset ?_ (fun d hd => hd.1)
      have : B = cell ξ y x D σ ∩ ⋂ d' ∈ cell ξ y x D σ, {d | ℓ σ d ≤ ℓ σ d'} := by
        ext d; simp [hB]
      rw [this]
      exact (hcell_closed σ).inter (isClosed_biInter (fun d' _ => isClosed_le (hℓc σ) continuous_const))
    have hBext : IsExtreme ℝ (cell ξ y x D σ) B := by
      refine ⟨fun d hd => hd.1, fun x1 hx1 x2 hx2 z hz hseg => ?_⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
      have e := hℓaff σ x1 x2 a b hab
      have h1 := hz.2 x1 hx1
      have h2 := hz.2 x2 hx2
      have hsum : a * (ℓ σ x1 - ℓ σ (a • x1 + b • x2)) + b * (ℓ σ x2 - ℓ σ (a • x1 + b • x2)) = 0 := by
        have hh : ℓ σ (a • x1 + b • x2) = (a + b) * ℓ σ (a • x1 + b • x2) := by rw [hab, one_mul]
        linear_combination (-1:ℝ) * e + hh
      have t1 := mul_nonneg ha.le (sub_nonneg.2 h1)
      have t2 := mul_nonneg hb.le (sub_nonneg.2 h2)
      have z1 : a * (ℓ σ x1 - ℓ σ (a • x1 + b • x2)) = 0 := by linarith
      have z2 : b * (ℓ σ x2 - ℓ σ (a • x1 + b • x2)) = 0 := by linarith
      have hx1' : ℓ σ x1 = ℓ σ (a • x1 + b • x2) := by
        have := (mul_eq_zero.1 z1).resolve_left ha.ne'; linarith
      have hx2' : ℓ σ x2 = ℓ σ (a • x1 + b • x2) := by
        have := (mul_eq_zero.1 z2).resolve_left hb.ne'; linarith
      exact And.intro hx1 (fun d' hd' => by rw [hx1']; exact hz.2 d' hd')
    obtain ⟨ds, hds⟩ := hBc.extremePoints_nonempty hBne
    exact ⟨ds, hBext.extremePoints_subset_extremePoints hds, (extremePoints_subset hds).2⟩
  -- the best cell
  have hne0 : (cell ξ y x D (exists_sort (Zd ξ y x 0)).choose).Nonempty :=
    ⟨0, fun j => ⟨le_rfl, hD j⟩, (exists_sort (Zd ξ y x 0)).choose_spec⟩
  set Sne := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => (cell ξ y x D σ).Nonempty)
  have hSne : Sne.Nonempty := ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne0⟩⟩
  choose! dsel hdsel hdmin using hext
  obtain ⟨σs, hσs, hbest⟩ := Sne.exists_min_image (fun σ => ℓ σ (dsel σ)) hSne
  have hσne : (cell ξ y x D σs).Nonempty := (Finset.mem_filter.1 hσs).2
  refine ⟨σs, dsel σs, hdsel σs hσne, fun d hd => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_sort (Zd ξ y x d)
  have hdτ : d ∈ cell ξ y x D τ := ⟨hd, hτ⟩
  have hτne : (cell ξ y x D τ).Nonempty := ⟨d, hdτ⟩
  have hsσ : dsel σs ∈ cell ξ y x D σs := (hdsel σs hσne).1
  rw [J_on_cell ν f g ρ hM0 ξ y x D hZ σs hsσ, J_on_cell ν f g ρ hM0 ξ y x D hZ τ hdτ]
  calc ℓ σs (dsel σs) ≤ ℓ τ (dsel τ) := hbest τ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hτne⟩)
    _ ≤ ℓ τ d := hdmin τ hτne d hdτ

end InsA3

#print axioms InsA3.tiebreak
#print axioms InsA3.A3_nec
#print axioms InsA3.A3_iff
#print axioms InsA3.A3_vertex
