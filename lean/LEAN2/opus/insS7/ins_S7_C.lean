/-
ins:thm:S, open points P2 and P3: the sentences are TRUE under the extra hypothesis that
`D = A_u(W_Δ - G*) m - A_T` is continuous on `(0,1)` (e.g. `m` and `T''` continuous; `u ∈ C²` is
assumed by the claim).  The counterexamples of ins_S7_T0.lean (discontinuous `m`) show that the
hypothesis cannot simply be dropped.

Key lemma `Z_piece`: if `{z ∈ (α,β) : N(z) = 0, D(z) > 0}` has positive measure and `D` is
continuous, then `Z = {N = 0}` contains a whole interval inside `[α,β]` (with `G*' < m` a.e. on it).
Proof: pick a point `z0` of that set which is not isolated from the right in `Z` (the right-isolated
points form a countable set); `D > 0` near `z0`; a zero `z'` of `N` just right of `z0` exists; by
`InsS6.Z_interval` (no no-cover component where `D ≥ 0`) `N = 0` on `[z0, z']`.
-/
import ins_S7_gen

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsS7
open InsB InsS InsS6

variable {S : Setup} (K : KKT S) (R : Std S)

/-- `D` is continuous on `(0,1)` if `m` and `T''` are (and `u ∈ C²`) -/
lemma Dfun_cont (hu2c : ContinuousOn R.u2 (Ioi 0)) (hmc : ContinuousOn S.m (Ioo 0 1))
    (hTc : ContinuousOn R.Tpp (Ioo 0 1)) : ContinuousOn (Dfun K R) (Ioo 0 1) := by
  have hg : ContinuousOn (fun z => S.w - K.G z) (Ioo 0 1) :=
    continuousOn_const.sub ((K.adm.contOn S).mono Ioo_subset_Icc_self)
  have hmap : MapsTo (fun z => S.w - K.G z) (Ioo 0 1) (Ioi 0) :=
    fun z hz => wealth_pos K ⟨hz.1.le, hz.2.le⟩
  have h1 : ContinuousOn (fun z => R.u2 (S.w - K.G z)) (Ioo 0 1) := hu2c.comp hg hmap
  have h2 : ContinuousOn (fun z => S.u' (S.w - K.G z)) (Ioo 0 1) := S.u'_cont.comp hg hmap
  have h3 := (h1.neg.div h2 (fun z hz => (S.u'_pos _ (hmap hz)).ne')).mul hmc
  have h4 := hTc.neg.div S.Tp_cont (fun z hz => (S.Tp_pos z hz).ne')
  exact h3.sub h4

/-- a Z-interval is an interval with `N = 0` and `G*' < m` almost everywhere -/
lemma ZIv_iff {x y : ℝ} : ZIv K x y ↔
    AeIv 1 (fun z => Nf S K.G K.lam z = 0 ∧ deriv K.G z < S.m z) x y := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    filter_upwards [h.2.2.2.2] with z hz hzI
    exact ⟨h.2.2.2.1 z hzI, hz hzI⟩
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, fun t ht => ?_, ?_⟩
    · by_contra hne
      have htI : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.1, ht.1], by linarith [h.2.2.1, ht.2]⟩
      have hNc := (N_hasDeriv K htI).continuousAt
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((hNc.eventually (isOpen_ne.mem_nhds hne)).and (isOpen_Ioo.mem_nhds ht))
      refine ae_false (x := t - ε) (y := t + ε) (by linarith) ?_
      filter_upwards [h.2.2.2] with s hs hsI
      have hd : dist s t < ε := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hsI.1, hsI.2]
      exact (hball hd).1 (hs (hball hd).2).1
    · filter_upwards [h.2.2.2] with z hz hzI
      exact (hz hzI).2

lemma ZBand_eq : ZBand K = MaxIv (AeIv 1 (fun z => Nf S K.G K.lam z = 0 ∧ deriv K.G z < S.m z)) := by
  have : ZIv K = AeIv 1 (fun z => Nf S K.G K.lam z = 0 ∧ deriv K.G z < S.m z) := by
    funext x y; exact propext (ZIv_iff K)
  unfold ZBand; rw [this]

/-- every Z-interval lies in a Z-band -/
lemma exists_ZBand {x y : ℝ} (h : ZIv K x y) : ∃ x' y', ZBand K x' y' ∧ x' ≤ x ∧ y ≤ y' := by
  rw [ZBand_eq]
  exact exists_maxIv ((ZIv_iff K).1 h)

/-- **Key lemma**: with `D` continuous, a positive-measure part of `Z ∩ {D > 0}` inside `(α,β)`
forces a whole Z-interval inside `[α,β]` -/
theorem Z_piece (hu2c : ContinuousOn R.u2 (Ioi 0)) (hDc : ContinuousOn (Dfun K R) (Ioo 0 1))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1)
    (hP : 0 < volume {z | z ∈ Ioo α β ∧ Nf S K.G K.lam z = 0 ∧ 0 < Dfun K R z}) :
    ∃ x y, α ≤ x ∧ x < y ∧ y ≤ β ∧ ZIv K x y := by
  obtain ⟨s0, z1, -, -, hZ, hnn⟩ := shape K R
  set Zs := {z ∈ Ioo (0:ℝ) 1 | Nf S K.G K.lam z = 0} with hZs
  set E1 := {x ∈ Zs | 𝓝[Zs ∩ Ioi x] x = ⊥} with hE1d
  have hE1 : E1.Countable := countable_setOfPred_isolated_right_within
  set P := {z | z ∈ Ioo α β ∧ Nf S K.G K.lam z = 0 ∧ 0 < Dfun K R z}
  have hnull : volume (E1 ∪ {R.a, z1}) = 0 :=
    measure_union_null (hE1.measure_zero volume) ((Set.toFinite _).measure_zero volume)
  have hpos : 0 < volume (P \ (E1 ∪ {R.a, z1})) := by
    rw [measure_diff_null hnull]; exact hP
  obtain ⟨z0, ⟨hz0P, hz0E⟩⟩ := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨hz0ab, hN0, hD0⟩ := hz0P
  have hz0I : z0 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz0ab.1], by linarith [hz0ab.2]⟩
  have hz0Z : z0 ∈ Zs := ⟨hz0I, hN0⟩
  have hnotE : z0 ∉ E1 := fun h => hz0E (Or.inl h)
  have hne_a : z0 ≠ R.a := fun h => hz0E (Or.inr (Or.inl h))
  have hne_z1 : z0 ≠ z1 := fun h => hz0E (Or.inr (Or.inr h))
  have hz0sa : s0 ≤ z0 ∧ z0 < R.a := by
    rcases hZ z0 hz0I hN0 with h | h
    · exact ⟨h.1, lt_of_le_of_ne h.2 hne_a⟩
    · exact absurd h hne_z1
  -- `D > 0` near `z0`
  have hDca : ContinuousAt (Dfun K R) z0 := hDc.continuousAt (isOpen_Ioo.mem_nhds hz0I)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hDca.eventually (lt_mem_nhds hD0))
  set δ := min ε (min (R.a - z0) (β - z0)) with hδ
  have hδ0 : 0 < δ := lt_min hε (lt_min (by linarith [hz0sa.2]) (by linarith [hz0ab.2]))
  -- a zero of `N` just right of `z0`
  have hnb : (𝓝[Zs ∩ Ioi z0] z0).NeBot := Filter.neBot_iff.2 (fun h => hnotE ⟨hz0Z, h⟩)
  have hU : Ioo (z0 - δ) (z0 + δ) ∈ 𝓝[Zs ∩ Ioi z0] z0 :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  obtain ⟨z', hz'U, hz'Z, hz'gt⟩ := hnb.nonempty_of_mem (Filter.inter_mem hU self_mem_nhdsWithin)
  have hz'gt' : z0 < z' := hz'gt
  have hδε : δ ≤ ε := min_le_left _ _
  have hδa : δ ≤ R.a - z0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδb : δ ≤ β - z0 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hDpos : ∀ z ∈ Ioo z0 z', 0 < Dfun K R z := by
    intro z hz
    refine hball ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2, hz'U.2]
  have hN : ∀ t ∈ Icc z0 z', Nf S K.G K.lam t = 0 :=
    Z_interval K R hu2c hz0I.1 hz'Z.1.2 hN0 hz'Z.2
      (fun t ht => hnn t ⟨hz0sa.1.trans ht.1, by linarith [ht.2, hz'U.2]⟩)
      (Filter.Eventually.of_forall (fun z hz => (hDpos z hz).le))
  have hz'1 : z' ≤ 1 := hz'Z.1.2.le
  refine ⟨z0, z', hz0ab.1.le, hz'gt', by linarith [hz'U.2], ?_⟩
  have hNo : ∀ z ∈ Ioo z0 z', Nf S K.G K.lam z = 0 := fun z hz => hN z ⟨hz.1.le, hz.2.le⟩
  exact ⟨hz0I.1.le, hz'gt', hz'1, hNo,
    lt_m_of_Z K R hz0I.1.le hz'1 hNo (Filter.Eventually.of_forall hDpos)⟩

/-- **P3 under continuity of `D`**: an optimum that is neither a deductible nor a threefold contract
has a Z-band; if moreover `T'' < 0` a.e. on `(0,a)`, it has a coinsurance band in the proof's
sense. -/
theorem band_of_not_threefold (hu2c : ContinuousOn R.u2 (Ioi 0))
    (hDc : ContinuousOn (Dfun K R) (Ioo 0 1))
    (hnot : ¬ ∃ s z1 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 →
      deriv K.G z = if s < z ∧ z < z1 then S.m z else 0) :
    (∃ x y, ZBand K x y) ∧
    ((∀ᵐ z, z ∈ Ioo (0:ℝ) R.a → R.Tpp z < 0) → ∃ x y, Band K x y) := by
  obtain ⟨-, -, -, s0, z2, z1, hs0, hs0z2, hz2a, -, hz11, -, -, hmid, -, hoff, -, -, hneg⟩ :=
    thm_S K R
  have hcoins : ¬ ∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z = 0 → deriv K.G z = S.m z := by
    intro hnoc
    exact hnot ⟨s0, z1, threefold_of_no_coins K hneg hmid hoff hnoc⟩
  rw [ae_iff] at hcoins
  have hP : 0 < volume {z | z ∈ Ioo (0:ℝ) 1 ∧ Nf S K.G K.lam z = 0 ∧ 0 < Dfun K R z} := by
    refine vol_pos_of_ae (pos_iff_ne_zero.2 hcoins) ?_
    filter_upwards [K.adm.2.2, coins_only_where K R] with z hadm hco hz
    simp only [mem_ofPred_eq, not_imp] at hz
    obtain ⟨hzI, hN, hne⟩ := hz
    have hz01 : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hzI.1], by linarith [hzI.2, R.hab, S.hb1]⟩
    have hlt : deriv K.G z < S.m z := lt_of_le_of_ne (hadm ⟨hz01.1, hz01.2.le⟩).2 hne
    refine ⟨hz01, hN, ?_⟩
    have := hco hz01 hN hlt
    unfold Dfun; linarith
  obtain ⟨x, y, -, -, -, hxy⟩ := Z_piece K R hu2c hDc le_rfl le_rfl hP
  obtain ⟨x', y', hb, -, -⟩ := exists_ZBand K hxy
  refine ⟨⟨x', y', hb⟩, fun hTpp => ?_⟩
  obtain ⟨x'', y'', hb', -, -⟩ := exists_maxIv (ZIv.cIv K R hTpp hxy)
  exact ⟨x'', y'', hb'⟩

/-- **P2 under continuity of `D`**: two Z-bands with no Z-band between them are separated by a gap
on which there is no cover at all (`G*' = m` a.e. on the whole gap); together with
`InsS6.ZBand_separation`, `A_u m - A_T ≤ 0` on a subset of the gap of positive measure. -/
theorem separation_nocover (hu2c : ContinuousOn R.u2 (Ioi 0))
    (hDc : ContinuousOn (Dfun K R) (Ioo 0 1)) {x1 y1 x2 y2 : ℝ}
    (h1 : ZBand K x1 y1) (h2 : ZBand K x2 y2) (hle : y1 ≤ x2)
    (hcons : ∀ x y, ZBand K x y → ¬ (y1 ≤ x ∧ y ≤ x2)) :
    ∀ᵐ z, z ∈ Ioo y1 x2 → deriv K.G z = S.m z := by
  obtain ⟨s0, z1, -, -, hZ, hnn⟩ := shape K R
  have hl1 := Z_in K R hZ h1.1.1 h1.1.2.1 h1.1.2.2.1 h1.1.2.2.2.1
  have hl2 := Z_in K R hZ h2.1.1 h2.1.2.1 h2.1.2.2.1 h2.1.2.2.2.1
  have hy1 : 0 ≤ y1 := by linarith [h1.1.1, h1.1.2.1]
  have hx2 : x2 ≤ 1 := by linarith [h2.1.2.1, h2.1.2.2.1]
  by_contra hcon
  rw [ae_iff] at hcon
  have hP : 0 < volume {z | z ∈ Ioo y1 x2 ∧ Nf S K.G K.lam z = 0 ∧ 0 < Dfun K R z} := by
    refine vol_pos_of_ae (pos_iff_ne_zero.2 hcon) ?_
    filter_upwards [K.adm.2.2, coins_only_where K R, K.SR] with z hadm hco hsr hz
    simp only [mem_ofPred_eq, not_imp] at hz
    obtain ⟨hzI, hne⟩ := hz
    have hz01 : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
    have hNnn : 0 ≤ Nf S K.G K.lam z :=
      hnn z ⟨by linarith [hzI.1, hl1.1, h1.1.2.1], by linarith [hzI.2, hl2.2, h2.1.2.1]⟩
    have hN : Nf S K.G K.lam z = 0 := by
      by_contra hN
      exact hne ((hsr ⟨hz01.1, hz01.2.le⟩).2 (lt_of_le_of_ne hNnn (Ne.symm hN)))
    have hlt : deriv K.G z < S.m z := lt_of_le_of_ne (hadm ⟨hz01.1, hz01.2.le⟩).2 hne
    refine ⟨hzI, hN, ?_⟩
    have := hco hz01 hN hlt
    unfold Dfun; linarith
  obtain ⟨x, y, hx, hxy, hy, hZI⟩ := Z_piece K R hu2c hDc hy1 hx2 hP
  obtain ⟨x', y', hb, hx', hy'⟩ := exists_ZBand K hZI
  -- the new Z-band lies between the two given ones
  have hleft : y1 ≤ x' := by
    by_cases he : (x', y') = (x1, y1)
    · simp only [Prod.mk.injEq] at he; linarith [he.2]
    · rcases ZBand.disjoint K hb h1 he with h | h
      · linarith [h1.1.2.1]
      · exact h
  have hright : y' ≤ x2 := by
    by_cases he : (x', y') = (x2, y2)
    · simp only [Prod.mk.injEq] at he; linarith [he.1]
    · rcases ZBand.disjoint K hb h2 he with h | h
      · exact h
      · linarith [h2.1.2.1]
  exact hcons x' y' hb ⟨hleft, hright⟩

end InsS7
