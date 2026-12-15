/-
eq:ups:red (opus/red): Theorem eq:ups:hull (every jackpot-hull point is attainable up to
domination) for every continuous cavex weighting function, under ER, constant wealth 1.

Route: for `w_ε = (1-ε) w + ε v` (RedApprox) a point of `conv ŵ_ε(Δ_n)` is dominated by a
combination of `n+1` co-maximisers (RedConv.face), which is realised by valid slot data
(RedMax.chain). The same slot data give `w`-utilities within `2ε` of the target. The set of
`w`-utility vectors of valid slot data with `n+1` layers is compact (finitely many designated-agent
patterns, closed bounded parameter sets), so a limit point dominates the target exactly, and it is
realised by an allocation (RedNest.realise).
-/
import RedNest
import RedApprox
import RedConv

open MeasureTheory Set Filter Topology

namespace EqUpsRedOpus
open EqBase

section compact
variable {K n : ℕ}

/-- valid slot data with designated-agent pattern `b` -/
def Tset (b : Fin K → Fin n) : Set ((Fin K → ℝ) × (Fin K → Fin n → ℝ) × (Fin n → ℝ)) :=
  {x | Valid b x.1 x.2.1 x.2.2}

lemma isClosed_imp {X : Type*} [TopologicalSpace X] (c : Prop) {P : X → Prop}
    (h : IsClosed {x | P x}) : IsClosed {x | c → P x} := by
  by_cases hc : c
  · simpa [hc] using h
  · simp [hc]

lemma Tset_closed (b : Fin K → Fin n) : IsClosed (Tset b) := by
  have e : Tset b = {x : (Fin K → ℝ) × (Fin K → Fin n → ℝ) × (Fin n → ℝ) | ∀ k, 0 ≤ x.1 k} ∩
      ({x | ∑ k, x.1 k = 1} ∩ ({x | ∀ k i, 0 ≤ x.2.1 k i} ∩ ({x | ∀ k i, x.2.1 k i ≤ 1} ∩
      ({x | ∀ k i, i ≠ b k → x.2.1 k i ≤ x.2.2 i} ∩ ({x | ∀ i, 0 ≤ x.2.2 i} ∩
      ({x | ∑ i, x.2.2 i ≤ 1} ∩ {x | ∀ k k', b k = b k' →
        (∀ i, i ≠ b k → x.2.1 k i ≤ x.2.1 k' i) ∨ (∀ i, i ≠ b k → x.2.1 k' i ≤ x.2.1 k i)})))))) :=
    Set.ext fun x => Iff.rfl
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le (by fun_prop) continuous_const
  · simp only [Set.setOf_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun k' => isClosed_iInter fun _ => ?_
    simp only [Set.setOf_or]
    refine IsClosed.union ?_ ?_
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

lemma Tset_compact (b : Fin K → Fin n) : IsCompact (Tset b) := by
  have hbox : IsCompact ((univ.pi fun _ : Fin K => Icc (0:ℝ) 1) ×ˢ
      ((univ.pi fun _ : Fin K => univ.pi fun _ : Fin n => Icc (0:ℝ) 1) ×ˢ
        (univ.pi fun _ : Fin n => Icc (0:ℝ) 1))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_Icc))
  refine hbox.of_isClosed_subset (Tset_closed b) ?_
  intro x hx
  obtain ⟨hθ0, hθ1, hs0, hs1, -, hG0, hG1, -⟩ := hx
  refine ⟨mem_univ_pi.2 fun k => ⟨hθ0 k, ?_⟩, mem_univ_pi.2 fun k => mem_univ_pi.2 fun i =>
    ⟨hs0 k i, hs1 k i⟩, mem_univ_pi.2 fun i => ⟨hG0 i, ?_⟩⟩
  · rw [← hθ1]; exact Finset.single_le_sum (fun j _ => hθ0 j) (Finset.mem_univ k)
  · exact le_trans (Finset.single_le_sum (fun j _ => hG0 j) (Finset.mem_univ i)) hG1

/-- `w`-utility vectors of valid slot data with `K` layers -/
def Zset (w : ℝ → ℝ) (K n : ℕ) : Set (Fin n → ℝ) :=
  ⋃ b : Fin K → Fin n, (fun x : (Fin K → ℝ) × (Fin K → Fin n → ℝ) × (Fin n → ℝ) =>
    util (wc w) b x.1 x.2.1) '' Tset b

lemma Zset_compact {w : ℝ → ℝ} (hc : ContinuousOn w (Icc 0 1)) : IsCompact (Zset w K n) := by
  refine isCompact_iUnion fun b => (Tset_compact b).image ?_
  refine continuous_pi fun i => continuous_finset_sum _ fun k _ => ?_
  have hQ : Continuous fun x : (Fin K → ℝ) × (Fin K → Fin n → ℝ) × (Fin n → ℝ) =>
      Qv b x.2.1 k i := by
    by_cases h : i = b k
    · have : (fun x : (Fin K → ℝ) × (Fin K → Fin n → ℝ) × (Fin n → ℝ) => Qv b x.2.1 k i) =
          fun x => 1 - ∑ j ∈ Finset.univ.erase (b k), x.2.1 k j := by
        funext x; simp [Qv, h]
      rw [this]; fun_prop
    · have : (fun x : (Fin K → ℝ) × (Fin K → Fin n → ℝ) × (Fin n → ℝ) => Qv b x.2.1 k i) =
          fun x => x.2.1 k i := by
        funext x; simp [Qv, h]
      rw [this]; fun_prop
  exact ((continuous_apply k).comp continuous_fst).mul ((wc_cont hc).comp hQ)

end compact

lemma limit_dom {n : ℕ} {Z : Set (Fin n → ℝ)} (hZ : IsCompact Z) {c : Fin n → ℝ}
    (h : ∀ δ > 0, ∃ z ∈ Z, ∀ i, c i - δ ≤ z i) : ∃ z ∈ Z, c ≤ z := by
  choose z hz hzc using fun m : ℕ => h (1 / ((m:ℝ) + 1)) (by positivity)
  obtain ⟨z0, hz0, φ, hφ, hlim⟩ := hZ.tendsto_subseq hz
  refine ⟨z0, hz0, fun i => ?_⟩
  have hlow : Tendsto (fun m => c i - 1 / ((φ m : ℝ) + 1)) atTop (𝓝 (c i)) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    simpa using (tendsto_const_nhds (x := c i)).sub this
  have hzi : Tendsto (fun m => z (φ m) i) atTop (𝓝 (z0 i)) :=
    ((continuous_apply i).tendsto z0).comp hlim
  exact le_of_tendsto_of_tendsto' hlow hzi (fun m => hzc (φ m) i)

/-- Theorem eq:ups:hull at wealth 1: under ER, every point of `conv ŵ(Δ_n) - ℝ^n_+` is dominated
by the utility vector of an allocation of `1`, for every continuous cavex weighting function. -/
theorem hull_attain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hER : ER μ) {n : ℕ} (hn : 0 < n) {w : ℝ → ℝ} (hw : IsWeight w) (hcav : IsCavex w)
    {c : Fin n → ℝ} (hc : c ∈ Cset w n) :
    ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ c ≤ fun i => rho μ w (Y i) := by
  obtain ⟨hcont, p0, hp0, hconc, hconv⟩ := hcav
  obtain ⟨h, hh, hch⟩ := hc
  obtain ⟨θ, z, hθ, hθ1, hz, hze⟩ := hull_param hh
  choose p hp hpz using hz
  have hhi : ∀ i, h i = ∑ k, θ k * w (p k i) := by
    intro i
    rw [hze, sum_smul_apply]
    exact Finset.sum_congr rfl (fun k _ => by rw [← hpz k]; rfl)
  have key : ∀ δ > 0, ∃ z ∈ Zset w (n+1) n, ∀ i, c i - δ ≤ z i := by
    intro δ hδ
    set ε := min (δ / 2) (1 / 2) with hεdef
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hεδ : ε ≤ δ / 2 := min_le_left _ _
    set we := wEps w p0 ε
    have hwe := wEps_weight hw hp0 hε hε1
    have hwec : ContinuousOn we (Icc 0 1) := wEps_cont hp0 hcont
    have hce : (∑ k, θ k • what we (p k)) ∈ convexHull ℝ ((what we) '' Dn n) :=
      param_mem_hull hθ hθ1 (fun k => ⟨p k, hp k, rfl⟩)
    obtain ⟨lam, θ', p', hlam, hθ', hθ'1, hmax', hdom⟩ := face hn hwe hwec hce
    have hl0 : ∃ i, 0 < lam i := by
      by_contra hno
      push_neg at hno
      have : ∑ i, lam i ≤ 0 := Finset.sum_nonpos (fun i _ => hno i)
      linarith [hlam.2]
    obtain ⟨b, G, hV, hQ⟩ := chain (Nat.succ_pos n) hp0 (wEps_strictMono hw hp0 hε hε1) hwec
      (wEps_strictConcave hp0 hε hε1 hconc) (wEps_strictConvex hp0 hε hε1 hconv) hlam.1 hl0
      hθ' hθ'1 hmax'
    refine ⟨util (wc w) b θ' p', mem_iUnion.2 ⟨b, (θ', p', G), hV, rfl⟩, fun i => ?_⟩
    have hp'mem : ∀ k, p' k ∈ Dn n := fun k => (hmax' k).1
    have hzi : util (wc w) b θ' p' i = ∑ k, θ' k * w (p' k i) := by
      unfold util
      exact Finset.sum_congr rfl (fun k _ => by rw [hQ k i, wc_eq (Dn_mem_Icc (hp'mem k) i)])
    have hlow1 : ∑ k, θ' k * we (p' k i) - ε ≤ ∑ k, θ' k * w (p' k i) := by
      have : ∑ k, θ' k * (we (p' k i) - ε) ≤ ∑ k, θ' k * w (p' k i) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (by
          linarith [(wEps_close hw hp0 hε.le (Dn_mem_Icc (hp'mem k) i)).2]) (hθ' k))
      simp only [mul_sub] at this
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hθ'1, one_mul] at this
      exact this
    have hlow2 : ∑ k, θ k * w (p k i) - ε ≤ ∑ k, θ k * we (p k i) := by
      have : ∑ k, θ k * (w (p k i) - ε) ≤ ∑ k, θ k * we (p k i) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (by
          linarith [(wEps_close hw hp0 hε.le (Dn_mem_Icc (hp k) i)).1]) (hθ k))
      simp only [mul_sub] at this
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hθ1, one_mul] at this
      exact this
    have hce_i : (∑ k, θ k • what we (p k)) i = ∑ k, θ k * we (p k i) := by
      rw [sum_smul_apply]; rfl
    have hd := hdom i
    rw [hce_i] at hd
    rw [hzi]
    have := hch i
    rw [hhi i] at this
    linarith
  obtain ⟨z0, hz0, hcz⟩ := limit_dom (Zset_compact hcont) key
  obtain ⟨b, x, hx, rfl⟩ := mem_iUnion.1 hz0
  obtain ⟨Y, hY, hYu⟩ := realise hER hw hx
  refine ⟨Y, hY, fun i => ?_⟩
  have := hcz i
  have e : util (wc w) b x.1 x.2.1 i = util w b x.1 x.2.1 i := by
    unfold util
    exact Finset.sum_congr rfl (fun k _ => by rw [wc_eq (Qv_mem hx k i)])
  simp only at this
  rw [e, ← hYu i] at this
  exact this

end EqUpsRedOpus
