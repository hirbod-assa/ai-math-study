/-
Claims ins:thm:A1 (when is the problem linear in the MIF) and ins:thm:A2 (sign rule under
affinity), claims/ins.tex l.177-197.
(a) Statements in words.
  A1: (i) X, W=X(1-Y) comonotone => h ↦ J(h) affine on all MIFs, for every pair of distortions;
  (ii) if h ↦ rho_f(Z_h) is affine on the constant MIFs for every distortion f then X, W are
  comonotone; (iii) finite support and f strictly concave (or convex): J affine iff comonotone;
  (iv) X atomless: comonotone iff Y = phi(X) a.s. on {X>0} with x(1-phi x) nondecreasing on the
  support of X; "phi nonincreasing" sufficient, not necessary; random recovery given X is
  compatible with affinity only on atoms of X.
  A2: comonotone, f continuous (finite support: any distortion): (a) if Y = phi(X), phi
  left-continuous on the support, then J(h) = rho_f(X) + ∫ h m with
  m(t) = (1+rho) g(S(t)) - ∫_{(F(t),1]} phi(q_X u) dPi_f(u); (b) finite support: m_j = (1+rho) g(S_j)
  - Σ_{atoms with loss >= x_j} y_a w_a, w_a the Choquet weights of f in the lexicographic order;
  h* minimises J iff h* = 1 a.e. on {m<0}, 0 a.e. on {m>0}; min J = rho_f(X) - ∫ m^-.
(b) Definitions (all as in the document):
  * probability space (Ω, μ); X, Y measurable, 0<=X<=M, 0<=Y<=1; `Ww` = X(1-Y).
  * `Dist`: distortion (nondecreasing on [0,1], 0↦0, 1↦1).
  * `rho f M Z` = ∫_0^M f(P(Z>s)) ds (for 0<=Z<=M the integrand vanishes beyond M).
  * `IsMIF h`: measurable with values in [0,1]; `Ih h x` = ∫_0^x h.
  * `Zh` = X - Y I_h(X);  `J` = rho_f(Z_h) + (1+r) ∫_0^M g(P(X>t)) h(t) dt.
  * `Como X W`: (X-X')(W-W') >= 0 for μ×μ-a.e. pair (an independent copy).
  * `Affine`: J(c h1 + (1-c) h2) = c J h1 + (1-c) J h2 for MIFs h1,h2 and c ∈ [0,1].
  * finite support (A1(iii), A2(b)): Ω = Fin n with point masses p (rho and J depend only on the
    law of (X,Y), so a finitely supported law is exactly this).
(c) Differences.
  * (ii) is proved from affinity at the three constants 0, 1/2, 1 for the SINGLE distortion
    f(s) = 2s - s^2 (stronger than "for every distortion"), and for arbitrary laws.
  * A2(a): left-continuity of phi is used exactly as stated (relative to the support of the law of X).
    phi is taken Borel measurable.
-/
import Mathlib

namespace InsA

open MeasureTheory Set Filter Topology

structure Dist where
  φ : ℝ → ℝ
  mono : MonotoneOn φ (Icc 0 1)
  zero : φ 0 = 0
  one : φ 1 = 1

lemma Dist.nonneg (f : Dist) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ f.φ u := by
  have := f.mono (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1) hu hu.1
  rwa [f.zero] at this

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma prob_mem (E : Set Ω) : μ.real E ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

noncomputable def rho (f : Dist) (M : ℝ) (Z : Ω → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..M, f.φ (μ.real {ω | s < Z ω})

lemma integrand_anti (f : Dist) (Z : Ω → ℝ) :
    Antitone (fun s => f.φ (μ.real {ω | s < Z ω})) := by
  intro s t h
  refine f.mono (prob_mem μ _) (prob_mem μ _) (measureReal_mono ?_)
  intro ω hω
  exact lt_of_le_of_lt h hω

/-- Beyond an a.s. bound of `Z` the upper limit of the integral is irrelevant. -/
lemma rho_cut (f : Dist) {Z : Ω → ℝ} {N M : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M)
    (hZ : ∀ᵐ ω ∂μ, Z ω ≤ N) : rho μ f M Z = rho μ f N Z := by
  unfold rho
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s => f.φ (μ.real {ω | s < Z ω})) volume a b :=
    fun a b => (integrand_anti μ f Z).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 N) (hi N M)]
  have : ∫ s in N..M, f.φ (μ.real {ω | s < Z ω}) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le hNM] at hs
      have : μ {ω | s < Z ω} = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hZ)
        intro ω hω h
        exact absurd (lt_of_le_of_lt hs.1 hω) (not_lt.mpr h)
      simp [measureReal_def, this, f.zero]
  rw [this, add_zero]

/-! ## The Stieltjes representation `rho(c(V)) = ∫ f(P(V>v)) dc(v)` -/

def st (c : ℝ → ℝ) (hm : Monotone c) (hc : Continuous c) : StieltjesFunction ℝ :=
  ⟨c, hm, fun _ => hc.continuousWithinAt⟩

lemma countable_flat {c : ℝ → ℝ} (hm : Monotone c) :
    (c '' {v | ∃ w, v < w ∧ c w = c v}).Countable := by
  have key : ∀ y ∈ c '' {v | ∃ w, v < w ∧ c w = c v}, ∃ q : ℚ, c q = y := by
    rintro y ⟨v, ⟨w, hvw, h⟩, rfl⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hvw
    exact ⟨q, le_antisymm (h ▸ hm h2.le) (hm h1.le)⟩
  choose q hq using key
  have : Countable (c '' {v | ∃ w, v < w ∧ c w = c v}) :=
    Function.Injective.countable (f := fun y => q y.1 y.2) (fun a b hab => by
      apply Subtype.ext
      rw [← hq a.1 a.2, ← hq b.1 b.2]
      exact congrArg (fun r : ℚ => c r) hab)
  exact this

lemma push_st {c : ℝ → ℝ} (hm : Monotone c) (hc : Continuous c) {B : ℝ} (hB : 0 ≤ B) :
    Measure.map c ((st c hm hc).measure.restrict (Ioc 0 B))
      = volume.restrict (Ioc (c 0) (c B)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (c 0) (c B))) := inferInstance
  refine (Measure.ext_of_Iic _ _ (fun s => ?_)).symm
  rw [Measure.map_apply hc.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic,
    Measure.restrict_apply (hc.measurable measurableSet_Iic)]
  rcases lt_or_ge s (c 0) with h0 | h0
  · have e1 : Iic s ∩ Ioc (c 0) (c B) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    have e2 : c ⁻¹' Iic s ∩ Ioc 0 B = ∅ := by
      ext v; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2, _⟩
      have := hm h2.le; linarith
    simp [e1, e2]
  -- the largest point of [0,B] with c v ≤ s
  set T := Icc 0 B ∩ c ⁻¹' Iic s with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  have hTne : T.Nonempty := ⟨0, ⟨le_rfl, hB⟩, h0⟩
  obtain ⟨t, ht⟩ := hTc.exists_isGreatest hTne
  have ht0 : 0 ≤ t := ht.1.1.1
  have htB : t ≤ B := ht.1.1.2
  have hts : c t ≤ s := ht.1.2
  have hct : c t = min s (c B) := by
    refine le_antisymm (le_min hts (hm htB)) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv, hcv⟩ := intermediate_value_Icc htB hc.continuousOn
      ⟨hlt.le, min_le_right _ _⟩
    have : v ∈ T := ⟨⟨le_trans ht0 hv.1, hv.2⟩, show c v ≤ s from hcv ▸ min_le_left _ _⟩
    have hvt : v = t := le_antisymm (ht.2 this) hv.1
    rw [hvt] at hcv
    exact absurd hcv hlt.ne
  have e1 : Iic s ∩ Ioc (c 0) (c B) = Ioc (c 0) (c t) := by
    rw [hct]; ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  have e2 : c ⁻¹' Iic s ∩ Ioc 0 B = Ioc 0 t := by
    ext v; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, ht.2 ⟨⟨h2.le, h3⟩, h1⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨le_trans (hm h2) hts, h1, le_trans h2 htB⟩
  rw [e1, e2, Real.volume_Ioc, StieltjesFunction.measure_Ioc]
  rfl

noncomputable def Tc (f : Dist) (V : Ω → ℝ) (B : ℝ) (c : ℝ → ℝ) (hm : Monotone c)
    (hc : Continuous c) : ℝ :=
  ∫ v in Ioc 0 B, f.φ (μ.real {ω | v < V ω}) ∂(st c hm hc).measure

lemma rho_comp (f : Dist) (V : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B) {c : ℝ → ℝ} (hm : Monotone c)
    (hc : Continuous c) (h0 : c 0 = 0) :
    rho μ f (c B) (fun ω => c (V ω)) = Tc μ f V B c hm hc := by
  have hcB : 0 ≤ c B := h0 ▸ hm hB
  unfold rho Tc
  rw [intervalIntegral.integral_of_le hcB]
  have hp := push_st hm hc hB
  rw [h0] at hp
  rw [← hp, integral_map hc.measurable.aemeasurable
    ((integrand_anti μ f _).measurable.aestronglyMeasurable)]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  set E := {v : ℝ | ∃ w, v < w ∧ c w = c v} with hE
  have hnull : (st c hm hc).measure E = 0 := by
    have hcount := countable_flat hm
    rw [← hE] at hcount
    have : (st c hm hc).measure (c ⁻¹' (c '' E)) = 0 := by
      have hz : ∀ y : ℝ, (st c hm hc).measure (c ⁻¹' {y}) = 0 := by
        intro y
        -- every compact piece of a level set has measure zero
        have : ∀ n : ℕ, (st c hm hc).measure (c ⁻¹' {y} ∩ Icc (-(n:ℝ)) n) = 0 := by
          intro n
          set L := c ⁻¹' {y} ∩ Icc (-(n:ℝ)) n with hL
          rcases L.eq_empty_or_nonempty with he | hne
          · rw [he, measure_empty]
          have hLc : IsCompact L := isCompact_Icc.inter_left (isClosed_singleton.preimage hc)
          obtain ⟨a, ha⟩ := hLc.exists_isLeast hne
          obtain ⟨b, hb⟩ := hLc.exists_isGreatest hne
          have hsub : L ⊆ Icc a b := fun v hv => ⟨ha.2 hv, hb.2 hv⟩
          refine measure_mono_null hsub ?_
          rw [StieltjesFunction.measure_Icc]
          have h1 : (st c hm hc : ℝ → ℝ) b = y := hb.1.1
          have h2 : Function.leftLim (st c hm hc) a = y := by
            rw [ContinuousWithinAt.leftLim_eq]
            · exact ha.1.1
            · exact hc.continuousWithinAt
          rw [h1, h2, sub_self, ENNReal.ofReal_zero]
        have hU : c ⁻¹' {y} = ⋃ n : ℕ, c ⁻¹' {y} ∩ Icc (-(n:ℝ)) n := by
          ext v
          simp only [mem_iUnion, mem_inter_iff]
          constructor
          · intro hv
            obtain ⟨n, hn⟩ := exists_nat_ge |v|
            exact ⟨n, hv, abs_le.mp hn⟩
          · rintro ⟨_, hv, _⟩; exact hv
        rw [hU]
        exact measure_iUnion_null this
      have : c ⁻¹' (c '' E) = ⋃ y ∈ c '' E, c ⁻¹' {y} := by
        ext v
        simp only [mem_preimage, mem_image, mem_iUnion, mem_singleton_iff, exists_prop]
        constructor
        · rintro ⟨x, h1, h2⟩; exact ⟨_, ⟨x, h1, rfl⟩, h2.symm⟩
        · rintro ⟨y, ⟨x, h1, h2⟩, h3⟩; exact ⟨x, h1, h2.trans h3.symm⟩
      rw [this]
      exact (measure_biUnion_null_iff hcount).mpr (fun y _ => hz y)
    exact measure_mono_null (subset_preimage_image c E) this
  have : ∀ᵐ v ∂(st c hm hc).measure, v ∉ E := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [this] with v hv
  congr 2
  ext ω
  simp only [mem_ofPred_eq]
  constructor
  · intro h
    by_contra hle
    exact absurd (hm (not_lt.mp hle)) (not_le.mpr h)
  · intro h
    rcases (hm h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd ⟨V ω, h, h'.symm⟩ hv

lemma Tc_add (f : Dist) (V : Ω → ℝ) (B : ℝ) {c1 c2 : ℝ → ℝ} (m1 : Monotone c1) (k1 : Continuous c1)
    (m2 : Monotone c2) (k2 : Continuous c2) (a b : NNReal)
    (m : Monotone (fun v => a * c1 v + b * c2 v)) (k : Continuous (fun v => a * c1 v + b * c2 v)) :
    Tc μ f V B _ m k = a * Tc μ f V B c1 m1 k1 + b * Tc μ f V B c2 m2 k2 := by
  have e : st _ m k = a • st c1 m1 k1 + b • st c2 m2 k2 := by
    refine StieltjesFunction.ext (fun x => ?_)
    rfl
  unfold Tc
  rw [e, StieltjesFunction.measure_add, StieltjesFunction.measure_smul,
    StieltjesFunction.measure_smul, Measure.restrict_add, Measure.restrict_smul,
    Measure.restrict_smul]
  have hint : ∀ (c : ℝ → ℝ) (m : Monotone c) (k : Continuous c),
      Integrable (fun v => f.φ (μ.real {ω | v < V ω})) ((st c m k).measure.restrict (Ioc 0 B)) := by
    intro c m k
    haveI : IsFiniteMeasure ((st c m k).measure.restrict (Ioc 0 B)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound (integrand_anti μ f V).measurable.aestronglyMeasurable 1
      (Eventually.of_forall (fun v => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (f.nonneg (prob_mem μ _))]
    have := f.mono (prob_mem μ {ω | v < V ω}) (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1)
      (prob_mem μ _).2
    rwa [f.one] at this
  rw [integral_add_measure ((hint c1 m1 k1).smul_measure_nnreal)
    ((hint c2 m2 k2).smul_measure_nnreal)]
  have h1 : ∀ (r : NNReal) (ν : Measure ℝ) (g : ℝ → ℝ), ∫ x, g x ∂(r • ν) = r * ∫ x, g x ∂ν := by
    intro r ν g
    rw [integral_smul_nnreal_measure]
    rfl
  rw [h1, h1]

/-! ## MIFs, indemnities, comonotonicity -/

def IsMIF (h : ℝ → ℝ) : Prop := Measurable h ∧ ∀ t, h t ∈ Icc (0:ℝ) 1

noncomputable def Ih (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, h t

lemma MIF_int {h : ℝ → ℝ} (hh : IsMIF h) (a b : ℝ) : IntervalIntegrable h volume a b := by
  refine intervalIntegrable_iff.mpr ?_
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound hh.1.aestronglyMeasurable 1 (Eventually.of_forall (fun t => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (hh.2 t).1]
  exact (hh.2 t).2

lemma Ih_zero (h : ℝ → ℝ) : Ih h 0 = 0 := intervalIntegral.integral_same

lemma Ih_incr {h : ℝ → ℝ} (hh : IsMIF h) {x y : ℝ} (hxy : x ≤ y) :
    Ih h y - Ih h x ∈ Icc 0 (y - x) := by
  have e : Ih h y - Ih h x = ∫ t in x..y, h t := by
    unfold Ih
    rw [intervalIntegral.integral_interval_sub_left (MIF_int hh 0 y) (MIF_int hh 0 x)]
  rw [e]
  constructor
  · exact intervalIntegral.integral_nonneg hxy (fun t _ => (hh.2 t).1)
  · have := intervalIntegral.integral_mono_on hxy (MIF_int hh x y)
      (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => (hh.2 t).2)
    simpa using this

lemma Ih_bounds {h : ℝ → ℝ} (hh : IsMIF h) {x : ℝ} (hx : 0 ≤ x) : Ih h x ∈ Icc 0 x := by
  have := Ih_incr hh hx
  rwa [Ih_zero, sub_zero, sub_zero] at this

lemma Ih_cont {h : ℝ → ℝ} (hh : IsMIF h) : Continuous (Ih h) :=
  intervalIntegral.continuous_primitive (fun a b => MIF_int hh a b) 0

def Como (μ : Measure Ω) (X W : Ω → ℝ) : Prop :=
  ∀ᵐ p ∂(μ.prod μ), 0 ≤ (X p.1 - X p.2) * (W p.1 - W p.2)

/-! ## The comonotone representation -/

/-- A set of points of the wedge `0 ≤ w ≤ x`, pairwise comonotone. -/
structure Chain (K : Set (ℝ × ℝ)) : Prop where
  wedge : ∀ p ∈ K, 0 ≤ p.2 ∧ p.2 ≤ p.1
  como : ∀ p ∈ K, ∀ q ∈ K, 0 ≤ (p.1 - q.1) * (p.2 - q.2)

noncomputable def aF (K : Set (ℝ × ℝ)) (v : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ => p.1 + max (v - (p.1 + p.2)) 0) '' insert (0,0) K)

variable {K : Set (ℝ × ℝ)}

lemma Chain.insert0 (hK : Chain K) : Chain (insert (0,0) K) := by
  constructor
  · rintro p (rfl | hp)
    · simp
    · exact hK.wedge p hp
  · rintro p (rfl | hp) q (rfl | hq)
    · simp
    · have := hK.wedge q hq
      simp only [zero_sub, neg_mul_neg]
      exact mul_nonneg (le_trans this.1 this.2) this.1
    · have := hK.wedge p hp
      simp only [sub_zero]
      exact mul_nonneg (le_trans this.1 this.2) this.1
    · exact hK.como p hp q hq

lemma aF_bdd (hK : Chain K) (v : ℝ) :
    BddBelow ((fun p : ℝ × ℝ => p.1 + max (v - (p.1 + p.2)) 0) '' insert (0,0) K) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have := hK.insert0.wedge p hp
  exact add_nonneg (le_trans this.1 this.2) (le_max_right _ _)

lemma aF_ne (v : ℝ) :
    ((fun p : ℝ × ℝ => p.1 + max (v - (p.1 + p.2)) 0) '' insert (0,0) K).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_insert _ _)⟩

lemma aF_nonneg (hK : Chain K) (v : ℝ) : 0 ≤ aF K v := by
  refine le_csInf (aF_ne v) ?_
  rintro _ ⟨p, hp, rfl⟩
  have := hK.insert0.wedge p hp
  exact add_nonneg (le_trans this.1 this.2) (le_max_right _ _)

lemma aF_mono (hK : Chain K) : Monotone (aF K) := by
  intro v w h
  refine le_csInf (aF_ne w) ?_
  rintro _ ⟨p, hp, rfl⟩
  refine le_trans (csInf_le (aF_bdd hK v) (mem_image_of_mem _ hp)) ?_
  exact add_le_add le_rfl (max_le_max (by linarith) le_rfl)

lemma aF_lip (hK : Chain K) {v w : ℝ} (h : v ≤ w) : aF K w - aF K v ≤ w - v := by
  have : aF K w - (w - v) ≤ aF K v := by
    refine le_csInf (aF_ne v) ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 : aF K w ≤ p.1 + max (w - (p.1+p.2)) 0 :=
      csInf_le (aF_bdd hK w) (mem_image_of_mem _ hp)
    have h2 : max (w - (p.1+p.2)) 0 ≤ max (v - (p.1+p.2)) 0 + (w - v) := by
      refine max_le ?_ ?_
      · have := le_max_left (v - (p.1+p.2)) 0; linarith
      · have := le_max_right (v - (p.1+p.2)) 0; linarith
    change aF K w - (w - v) ≤ p.1 + max (v - (p.1+p.2)) 0
    linarith
  linarith

lemma aF_val (hK : Chain K) {q : ℝ × ℝ} (hq : q ∈ insert (0,0) K) : aF K (q.1+q.2) = q.1 := by
  refine le_antisymm ?_ ?_
  · refine le_trans (csInf_le (aF_bdd hK _) (mem_image_of_mem _ hq)) ?_
    simp
  · refine le_csInf (aF_ne _) ?_
    rintro _ ⟨p, hp, rfl⟩
    change q.1 ≤ p.1 + max (q.1+q.2 - (p.1+p.2)) 0
    have hc := hK.insert0.como q hq p hp
    rcases le_or_gt q.1 p.1 with h | h
    · exact le_trans h (le_add_of_nonneg_right (le_max_right _ _))
    · have : 0 ≤ q.2 - p.2 := nonneg_of_mul_nonneg_right hc (by linarith)
      have := le_max_left (q.1+q.2 - (p.1+p.2)) 0
      linarith

lemma aF_half (hK : Chain K) {v : ℝ} (hv : 0 ≤ v) : v - aF K v ≤ aF K v := by
  have : v / 2 ≤ aF K v := by
    refine le_csInf (aF_ne v) ?_
    rintro _ ⟨p, hp, rfl⟩
    change v/2 ≤ p.1 + max (v - (p.1+p.2)) 0
    have w := hK.insert0.wedge p hp
    have h1 := le_max_left (v - (p.1+p.2)) 0
    have h2 := le_max_right (v - (p.1+p.2)) 0
    rcases le_or_gt v (p.1+p.2) with h | h
    · linarith [w.2]
    · linarith [w.1, w.2]
  linarith

lemma aF_le (hK : Chain K) {v : ℝ} (hv : 0 ≤ v) : aF K v ≤ v := by
  refine le_trans (csInf_le (aF_bdd hK v) (mem_image_of_mem _ (mem_insert _ _))) ?_
  simp [max_eq_left hv]

lemma aF_zero (hK : Chain K) : aF K 0 = 0 :=
  le_antisymm (aF_le hK le_rfl) (aF_nonneg hK 0)

lemma aF_cont (hK : Chain K) : Continuous (aF K) := by
  have : LipschitzWith 1 (aF K) := by
    refine LipschitzWith.of_dist_le_mul (fun v w => ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total v w with h | h
    · rw [abs_sub_comm, abs_sub_comm v, abs_of_nonneg (by linarith [aF_mono hK h]),
        abs_of_nonneg (by linarith)]
      exact aF_lip hK h
    · rw [abs_of_nonneg (by linarith [aF_mono hK h]), abs_of_nonneg (by linarith)]
      exact aF_lip hK h
  exact this.continuous

/-- the retained loss as a function of `v = x + w` -/
noncomputable def cF (K : Set (ℝ × ℝ)) (h : ℝ → ℝ) (v : ℝ) : ℝ :=
  aF K (max v 0) - Ih h (aF K (max v 0))
    + (max v 0 - aF K (max v 0)) * (Ih h (aF K (max v 0)) / aF K (max v 0))

lemma cF_zero (hK : Chain K) (h : ℝ → ℝ) : cF K h 0 = 0 := by
  simp [cF, aF_zero hK, Ih_zero]

lemma cF_incr (hK : Chain K) {h : ℝ → ℝ} (hh : IsMIF h) {v w : ℝ} (hvw : v ≤ w) :
    cF K h w - cF K h v ∈ Icc 0 (w - v) := by
  have key : ∀ v w : ℝ, 0 ≤ v → v ≤ w → cF K h w - cF K h v ∈ Icc 0 (w - v) := by
    intro v w hv hvw
    have hw : 0 ≤ w := le_trans hv hvw
    unfold cF
    rw [max_eq_left hv, max_eq_left hw]
    have a12 := aF_mono hK hvw
    have al := aF_lip hK hvw
    have h1v := aF_half hK hv
    have h1w := aF_half hK hw
    have levv := aF_le hK hv
    have levw := aF_le hK hw
    have a1n := aF_nonneg hK v
    set a1 := aF K v with ha1
    set a2 := aF K w with ha2
    have I1 := Ih_bounds hh a1n
    have I2 := Ih_bounds hh (le_trans a1n a12)
    have Id := Ih_incr hh a12
    set J1 := Ih h a1 with hJ1
    set J2 := Ih h a2 with hJ2
    rcases a1n.lt_or_eq with ha | ha
    swap
    · have z1 : J1 = 0 := by rw [hJ1, ← ha, Ih_zero]
      have v0 : v = 0 := by linarith
      rw [z1, ← ha, v0]
      simp only [sub_self, zero_add, div_zero, mul_zero, sub_zero]
      have b2 : 0 ≤ w - a2 := by linarith
      rcases (le_trans a1n a12).lt_or_eq with ha2p | ha2p
      · have r1 : 0 ≤ J2 / a2 := div_nonneg I2.1 ha2p.le
        have r2 : J2 / a2 ≤ 1 := (div_le_one ha2p).mpr I2.2
        constructor
        · exact add_nonneg (by linarith [I2.2]) (mul_nonneg b2 r1)
        · have := mul_le_mul_of_nonneg_left r2 b2
          linarith [I2.1]
      · have z2 : J2 = 0 := by rw [hJ2, ← ha2p, Ih_zero]
        rw [z2, ← ha2p]
        simp [hw]
    have ha2p : 0 < a2 := lt_of_lt_of_le ha a12
    set y1 := 1 - (v - a1)/a1 with hy1
    set y2 := 1 - (w - a2)/a2 with hy2
    have e1 : a1 - J1 + (v - a1) * (J1/a1) = a1 - y1 * J1 := by
      rw [hy1]; field_simp; ring
    have e2 : a2 - J2 + (w - a2) * (J2/a2) = a2 - y2 * J2 := by
      rw [hy2]; field_simp; ring
    rw [e1, e2]
    have b1y : y1 * a1 = a1 - (v - a1) := by rw [hy1]; field_simp
    have b2y : y2 * a2 = a2 - (w - a2) := by rw [hy2]; field_simp
    have y2n : 0 ≤ y2 := by
      rw [hy2, sub_nonneg, div_le_one ha2p]; exact h1w
    have y2le : y2 ≤ 1 := by
      rw [hy2]
      have : 0 ≤ (w - a2)/a2 := div_nonneg (by linarith) ha2p.le
      linarith
    have y1le : y1 ≤ 1 := by
      rw [hy1]
      have : 0 ≤ (v - a1)/a1 := div_nonneg (by linarith) ha.le
      linarith
    have eq : (a2 - y2 * J2) - (a1 - y1 * J1)
        = (a2 - a1) - y2 * (J2 - J1) - (y2 - y1) * J1 := by ring
    rw [eq]
    have d0 := Id.1
    have d1 := Id.2
    have bmono : v - a1 ≤ w - a2 := by linarith
    have p1 : 0 ≤ y2 * (J2 - J1) := mul_nonneg y2n d0
    have p2 : y2 * (J2 - J1) ≤ y2 * (a2 - a1) := mul_le_mul_of_nonneg_left d1 y2n
    constructor
    · rcases le_total y2 y1 with hy | hy
      · have p3 : (y2 - y1) * J1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) I1.1
        have p4 : y2 * (a2 - a1) ≤ 1 * (a2 - a1) :=
          mul_le_mul_of_nonneg_right y2le (by linarith)
        linarith
      · have p3 : (y2 - y1) * J1 ≤ (y2 - y1) * a1 := mul_le_mul_of_nonneg_left I1.2 (by linarith)
        have : (a2 - a1) - y2 * (a2 - a1) - (y2 - y1) * a1 = (w - a2) - (v - a1) := by
          linear_combination b1y - b2y
        linarith
    · rcases le_total y2 y1 with hy | hy
      · have p3 : (y1 - y2) * J1 ≤ (y1 - y2) * a1 := mul_le_mul_of_nonneg_left I1.2 (by linarith)
        have p5 : y2 * a1 ≥ a1 - (w - a2) := by
          have : (a2 - (w - a2)) * a1 ≥ (a1 - (w - a2)) * a2 := by
            have := mul_nonneg (show 0 ≤ w - a2 by linarith) (show 0 ≤ a2 - a1 by linarith)
            nlinarith only [this]
          rw [← b2y] at this
          have : (y2 * a1) * a2 ≥ (a1 - (w - a2)) * a2 := by linarith only [this]
          exact le_of_mul_le_mul_right this ha2p
        linarith
      · have p3 : 0 ≤ (y2 - y1) * J1 := mul_nonneg (by linarith) I1.1
        linarith
  have flat : ∀ x : ℝ, x ≤ 0 → cF K h x = 0 := by
    intro x hx
    simp [cF, max_eq_right hx, aF_zero hK, Ih_zero]
  rcases le_total 0 v with hv | hv
  · exact key v w hv hvw
  rcases le_total w 0 with hw | hw
  · rw [flat v hv, flat w hw, sub_self]; exact ⟨le_rfl, by linarith⟩
  · have := key 0 w le_rfl hw
    rw [cF_zero hK] at this
    rw [flat v hv]
    exact ⟨this.1, le_trans this.2 (by linarith)⟩

lemma cF_mono (hK : Chain K) {h : ℝ → ℝ} (hh : IsMIF h) : Monotone (cF K h) :=
  fun _ _ hvw => sub_nonneg.mp (cF_incr hK hh hvw).1

lemma cF_cont (hK : Chain K) {h : ℝ → ℝ} (hh : IsMIF h) : Continuous (cF K h) := by
  have : LipschitzWith 1 (cF K h) := by
    refine LipschitzWith.of_dist_le_mul (fun v w => ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total v w with hvw | hvw
    · have := cF_incr hK hh hvw
      rw [abs_sub_comm, abs_sub_comm v, abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
    · have := cF_incr hK hh hvw
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
  exact this.continuous

/-- on the chain, `c_h(x+w)` is the retained loss -/
lemma cF_val (hK : Chain K) (h : ℝ → ℝ) {x y : ℝ} (hx : 0 ≤ x)
    (hq : (x, x*(1-y)) ∈ insert (0,0) K) :
    cF K h (x + x*(1-y)) = x - y * Ih h x := by
  have w := hK.insert0.wedge _ hq
  have ha : aF K (x + x*(1-y)) = x := aF_val hK hq
  have hv : 0 ≤ x + x*(1-y) := add_nonneg hx w.1
  unfold cF
  rw [max_eq_left hv, ha]
  rcases hx.lt_or_eq with hx' | hx'
  · field_simp; ring
  · rw [← hx']; simp [Ih_zero]

/-! ## The law of `(X, W)` and its support -/

variable (X Y : Ω → ℝ) (M : ℝ)

def Ww : Ω → ℝ := fun ω => X ω * (1 - Y ω)

structure Data (X Y : Ω → ℝ) (M : ℝ) : Prop where
  mX : Measurable X
  mY : Measurable Y
  M0 : 0 ≤ M
  X0 : ∀ ω, 0 ≤ X ω
  XM : ∀ ω, X ω ≤ M
  Y0 : ∀ ω, 0 ≤ Y ω
  Y1 : ∀ ω, Y ω ≤ 1

variable {X Y M}

lemma Data.W0 (d : Data X Y M) (ω : Ω) : 0 ≤ Ww X Y ω :=
  mul_nonneg (d.X0 ω) (by linarith [d.Y1 ω])
lemma Data.WX (d : Data X Y M) (ω : Ω) : Ww X Y ω ≤ X ω := by
  unfold Ww; nlinarith only [d.X0 ω, d.Y0 ω]
lemma Data.mW (d : Data X Y M) : Measurable (Ww X Y) := d.mX.mul (measurable_const.sub d.mY)

noncomputable def lawXW (μ : Measure Ω) (X Y : Ω → ℝ) : Measure (ℝ × ℝ) :=
  μ.map (fun ω => (X ω, Ww X Y ω))

lemma chain_support (d : Data X Y M) (hco : Como μ X (Ww X Y)) :
    Chain (lawXW μ X Y).support := by
  have mpair : Measurable (fun ω => (X ω, Ww X Y ω)) := d.mX.prodMk d.mW
  have : IsProbabilityMeasure (lawXW μ X Y) :=
    ⟨by unfold lawXW; rw [Measure.map_apply mpair MeasurableSet.univ]; simp⟩
  constructor
  · intro p hp
    have hcl : IsClosed {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1} :=
      (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_fst)
    refine Measure.support_subset_of_isClosed hcl ?_ hp
    unfold lawXW
    rw [mem_ae_iff, Measure.map_apply mpair hcl.isOpen_compl.measurableSet]
    have : (fun ω => (X ω, Ww X Y ω)) ⁻¹' {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1}ᶜ = ∅ := by
      ext ω
      simp [d.W0 ω, d.WX ω]
    rw [this, measure_empty]
  · intro p hp q hq
    by_contra hneg
    push Not at hneg
    set U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | (z.1.1 - z.2.1) * (z.1.2 - z.2.2) < 0} with hU
    have hUo : IsOpen U := by
      refine isOpen_lt ?_ continuous_const
      fun_prop
    have hmem : U ∈ 𝓝 (p, q) := hUo.mem_nhds hneg
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hmem
    obtain ⟨A', hA'A, hA'o, hpA⟩ := mem_nhds_iff.mp hA
    obtain ⟨B', hB'B, hB'o, hqB⟩ := mem_nhds_iff.mp hB
    have pa : 0 < lawXW μ X Y A' :=
      (Measure.mem_support_iff_forall p).mp hp A' (hA'o.mem_nhds hpA)
    have pb : 0 < lawXW μ X Y B' :=
      (Measure.mem_support_iff_forall q).mp hq B' (hB'o.mem_nhds hqB)
    unfold lawXW at pa pb
    rw [Measure.map_apply mpair hA'o.measurableSet] at pa
    rw [Measure.map_apply mpair hB'o.measurableSet] at pb
    have hnull : (μ.prod μ) (((fun ω => (X ω, Ww X Y ω)) ⁻¹' A') ×ˢ
        ((fun ω => (X ω, Ww X Y ω)) ⁻¹' B')) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hco)
      rintro ⟨ω, ω'⟩ ⟨h1, h2⟩ h
      have : ((X ω, Ww X Y ω), (X ω', Ww X Y ω')) ∈ U := hAB ⟨hA'A h1, hB'B h2⟩
      exact absurd h (not_le.mpr this)
    rw [Measure.prod_prod] at hnull
    rcases mul_eq_zero.mp hnull with h | h
    · exact pa.ne' h
    · exact pb.ne' h

lemma ae_mem_support (d : Data X Y M) :
    ∀ᵐ ω ∂μ, (X ω, Ww X Y ω) ∈ (lawXW μ X Y).support := by
  have mpair : Measurable (fun ω => (X ω, Ww X Y ω)) := d.mX.prodMk d.mW
  exact ae_of_ae_map mpair.aemeasurable (Measure.support_mem_ae (μ := lawXW μ X Y))

/-! ## A1(i) -/

noncomputable def Zh (X Y : Ω → ℝ) (h : ℝ → ℝ) : Ω → ℝ := fun ω => X ω - Y ω * Ih h (X ω)

noncomputable def J (μ : Measure Ω) (X Y : Ω → ℝ) (M r : ℝ) (f g : Dist) (h : ℝ → ℝ) : ℝ :=
  rho μ f M (Zh X Y h) + (1+r) * ∫ t in (0:ℝ)..M, g.φ (μ.real {ω | t < X ω}) * h t

def comb (c : ℝ) (h1 h2 : ℝ → ℝ) : ℝ → ℝ := fun t => c * h1 t + (1-c) * h2 t

def Affine (μ : Measure Ω) (X Y : Ω → ℝ) (M r : ℝ) (f g : Dist) : Prop :=
  ∀ h1 h2, IsMIF h1 → IsMIF h2 → ∀ c ∈ Icc (0:ℝ) 1,
    J μ X Y M r f g (comb c h1 h2) = c * J μ X Y M r f g h1 + (1-c) * J μ X Y M r f g h2

lemma comb_MIF {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) {h1 h2 : ℝ → ℝ} (m1 : IsMIF h1) (m2 : IsMIF h2) :
    IsMIF (comb c h1 h2) := by
  have h1c : 0 ≤ 1 - c := by linarith [hc.2]
  refine ⟨(m1.1.const_mul c).add (m2.1.const_mul (1-c)), fun t => ⟨?_, ?_⟩⟩
  · exact add_nonneg (mul_nonneg hc.1 (m1.2 t).1) (mul_nonneg h1c (m2.2 t).1)
  · have a := mul_le_mul_of_nonneg_left (m1.2 t).2 hc.1
    have b := mul_le_mul_of_nonneg_left (m2.2 t).2 h1c
    unfold comb; linarith

lemma Ih_comb {c : ℝ} {h1 h2 : ℝ → ℝ} (m1 : IsMIF h1) (m2 : IsMIF h2) (x : ℝ) :
    Ih (comb c h1 h2) x = c * Ih h1 x + (1-c) * Ih h2 x := by
  unfold Ih comb
  rw [intervalIntegral.integral_add ((MIF_int m1 0 x).const_mul c)
    ((MIF_int m2 0 x).const_mul (1-c)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

lemma prem_int (g : Dist) {h : ℝ → ℝ} (hh : IsMIF h) (a b : ℝ) :
    IntervalIntegrable (fun t => g.φ (μ.real {ω | t < X ω}) * h t) volume a b := by
  refine intervalIntegrable_iff.mpr ?_
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound ((integrand_anti μ g X).measurable.mul hh.1).aestronglyMeasurable 1
    (Eventually.of_forall (fun t => ?_))
  have h1 := g.nonneg (prob_mem μ {ω | t < X ω})
  have h2 : g.φ (μ.real {ω | t < X ω}) ≤ 1 := by
    have := g.mono (prob_mem μ {ω | t < X ω}) (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1)
      (prob_mem μ _).2
    rwa [g.one] at this
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (hh.2 t).1)]
  exact mul_le_one₀ h2 (hh.2 t).1 (hh.2 t).2

lemma Zh_le (d : Data X Y M) {h : ℝ → ℝ} (hh : IsMIF h) (ω : Ω) : Zh X Y h ω ≤ M := by
  unfold Zh
  have := mul_nonneg (d.Y0 ω) (Ih_bounds hh (d.X0 ω)).1
  linarith [d.XM ω]

lemma rho_Zh (d : Data X Y M) (hco : Como μ X (Ww X Y)) (f : Dist) {h : ℝ → ℝ} (hh : IsMIF h) :
    let K := (lawXW μ X Y).support
    ∀ hK : Chain K, rho μ f M (Zh X Y h)
      = Tc μ f (fun ω => X ω + Ww X Y ω) (2*M) (cF K h) (cF_mono hK hh) (cF_cont hK hh) := by
  intro K hK
  have h2M : 0 ≤ 2*M := by linarith [d.M0]
  have hae : ∀ᵐ ω ∂μ, cF K h (X ω + Ww X Y ω) = Zh X Y h ω := by
    filter_upwards [ae_mem_support μ d] with ω hω
    exact cF_val hK h (d.X0 ω) (mem_insert_of_mem _ hω)
  have e1 : rho μ f (cF K h (2*M)) (fun ω => cF K h (X ω + Ww X Y ω))
      = rho μ f (cF K h (2*M)) (Zh X Y h) := by
    unfold rho
    congr 1; funext s; congr 1
    refine measureReal_congr (eventuallyEq_set.mpr ?_)
    filter_upwards [hae] with ω hω
    show s < cF K h (X ω + Ww X Y ω) ↔ s < Zh X Y h ω
    rw [hω]
  have hb1 : ∀ᵐ ω ∂μ, Zh X Y h ω ≤ cF K h (2*M) := by
    filter_upwards [hae] with ω hω
    rw [← hω]
    exact cF_mono hK hh (by linarith [d.XM ω, d.WX ω])
  have hb2 : ∀ᵐ ω ∂μ, Zh X Y h ω ≤ M := Eventually.of_forall (Zh_le d hh)
  have hc0 : 0 ≤ cF K h (2*M) := by
    rw [← cF_zero hK h]; exact cF_mono hK hh h2M
  rw [← rho_comp μ f _ h2M (cF_mono hK hh) (cF_cont hK hh) (cF_zero hK h), e1]
  have hmin : ∀ᵐ ω ∂μ, Zh X Y h ω ≤ min M (cF K h (2*M)) := by
    filter_upwards [hb1, hb2] with ω a b using le_min b a
  rw [rho_cut μ f (le_min d.M0 hc0) (min_le_left _ _) hmin,
    rho_cut μ f (le_min d.M0 hc0) (min_le_right _ _) hmin]

theorem A1_i (d : Data X Y M) (hco : Como μ X (Ww X Y)) (r : ℝ) (f g : Dist) :
    Affine μ X Y M r f g := by
  intro h1 h2 m1 m2 c hc
  have mc := comb_MIF hc m1 m2
  have hK := chain_support μ d hco
  set K := (lawXW μ X Y).support with hKdef
  have e : cF K (comb c h1 h2) = fun v => (c.toNNReal : ℝ) * cF K h1 v
      + ((1-c).toNNReal : ℝ) * cF K h2 v := by
    funext v
    rw [Real.coe_toNNReal _ hc.1, Real.coe_toNNReal _ (by linarith [hc.2] : (0:ℝ) ≤ 1 - c)]
    unfold cF
    rw [Ih_comb m1 m2]
    ring
  have hrho : rho μ f M (Zh X Y (comb c h1 h2))
      = c * rho μ f M (Zh X Y h1) + (1-c) * rho μ f M (Zh X Y h2) := by
    rw [rho_Zh μ d hco f mc hK, rho_Zh μ d hco f m1 hK, rho_Zh μ d hco f m2 hK]
    have m : Monotone (fun v => (c.toNNReal : ℝ) * cF K h1 v + ((1-c).toNNReal : ℝ) * cF K h2 v) :=
      e ▸ cF_mono hK mc
    have k : Continuous (fun v => (c.toNNReal : ℝ) * cF K h1 v + ((1-c).toNNReal : ℝ) * cF K h2 v) :=
      e ▸ cF_cont hK mc
    have hT : Tc μ f (fun ω => X ω + Ww X Y ω) (2*M) (cF K (comb c h1 h2))
        (cF_mono hK mc) (cF_cont hK mc) = Tc μ f (fun ω => X ω + Ww X Y ω) (2*M) _ m k := by
      unfold Tc
      have : st (cF K (comb c h1 h2)) (cF_mono hK mc) (cF_cont hK mc) = st _ m k := by
        refine StieltjesFunction.ext (fun x => ?_)
        exact congrFun e x
      rw [this]
    rw [hT, Tc_add μ f _ _ (cF_mono hK m1) (cF_cont hK m1) (cF_mono hK m2) (cF_cont hK m2),
      Real.coe_toNNReal _ hc.1, Real.coe_toNNReal _ (by linarith [hc.2] : (0:ℝ) ≤ 1 - c)]
  have hprem : ∫ t in (0:ℝ)..M, g.φ (μ.real {ω | t < X ω}) * comb c h1 h2 t
      = c * (∫ t in (0:ℝ)..M, g.φ (μ.real {ω | t < X ω}) * h1 t)
        + (1-c) * ∫ t in (0:ℝ)..M, g.φ (μ.real {ω | t < X ω}) * h2 t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((prem_int μ g m1 _ _).const_mul c)
        ((prem_int μ g m2 _ _).const_mul (1-c))]
    congr 1; funext t; unfold comb; ring
  unfold J
  rw [hrho, hprem]; ring

/-! ## A1(ii): one distortion suffices -/

def fSq : Dist where
  φ s := 2*s - s^2
  mono := fun a ha b hb h => by
    have := ha.2; have := hb.2
    nlinarith
  zero := by norm_num
  one := by norm_num

/-- `rho` for `2s - s²` is the expected maximum of two independent copies. -/
lemma rho_fSq {Z : Ω → ℝ} {N : ℝ} (hZm : Measurable Z) (h0 : ∀ ω, 0 ≤ Z ω)
    (hN : ∀ ω, Z ω ≤ N) (hN0 : 0 ≤ N) :
    rho μ fSq N Z = ∫ p, max (Z p.1) (Z p.2) ∂(μ.prod μ) := by
  have hmm : Measurable (fun p : Ω × Ω => max (Z p.1) (Z p.2)) :=
    (hZm.comp measurable_fst).max (hZm.comp measurable_snd)
  have hint : Integrable (fun p : Ω × Ω => max (Z p.1) (Z p.2)) (μ.prod μ) := by
    refine Integrable.of_bound hmm.aestronglyMeasurable N (Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (h0 p.1) (le_max_left _ _))]
    exact max_le (hN _) (hN _)
  rw [hint.integral_eq_integral_meas_lt
    (Eventually.of_forall (fun p => le_trans (h0 p.1) (le_max_left _ _)))]
  unfold rho
  rw [intervalIntegral.integral_of_le hN0]
  have : ∀ s : ℝ, (μ.prod μ).real {p | s < max (Z p.1) (Z p.2)}
      = fSq.φ (μ.real {ω | s < Z ω}) := by
    intro s
    set A := {ω | s < Z ω} with hA
    have hAm : MeasurableSet A := measurableSet_lt measurable_const hZm
    have e : {p : Ω × Ω | s < max (Z p.1) (Z p.2)} = (Aᶜ ×ˢ Aᶜ)ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_compl_iff, mem_prod, hA, lt_max_iff]
      tauto
    rw [e, probReal_compl_eq_one_sub (hAm.compl.prod hAm.compl), measureReal_prod_prod,
      probReal_compl_eq_one_sub hAm]
    simp only [fSq]; ring
  simp_rw [this]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun s hs => hs.1) (fun s hs => ?_)
  have hsN : N < s := by
    by_contra h
    exact hs.2 ⟨hs.1, not_lt.mp h⟩
  have : {ω | s < Z ω} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact le_trans (hN ω) hsN.le
  rw [this]
  simp [fSq.zero]

lemma max_add_le (a b c e : ℝ) : max (a+b) (c+e) ≤ max a c + max b e :=
  max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma como_of_max_eq (a b c e : ℝ) (h : max (a+b) (c+e) = max a c + max b e) :
    0 ≤ (a - c) * (b - e) := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b e with h2 | h2
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · rw [max_eq_right h1, max_eq_left h2] at h
    rcases max_choice (a+b) (c+e) with h3 | h3 <;> rw [h3] at h
    · have : a = c := by linarith
      simp [this]
    · have : b = e := by linarith
      simp [this]
  · rw [max_eq_left h1, max_eq_right h2] at h
    rcases max_choice (a+b) (c+e) with h3 | h3 <;> rw [h3] at h
    · have : b = e := by linarith
      simp [this]
    · have : a = c := by linarith
      simp [this]
  · exact mul_nonneg (by linarith) (by linarith)

def hconst (c : ℝ) : ℝ → ℝ := fun _ => c

lemma hconst_MIF {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : IsMIF (hconst c) := ⟨measurable_const, fun _ => hc⟩

lemma Ih_const (c x : ℝ) : Ih (hconst c) x = c * x := by
  simp [Ih, hconst, mul_comm]

/-- (ii): affinity at the constants 0, 1/2, 1 for `f = 2s - s²` forces comonotonicity. -/
theorem A1_ii (d : Data X Y M)
    (haff : rho μ fSq M (Zh X Y (hconst (1/2)))
      = (rho μ fSq M (Zh X Y (hconst 0)) + rho μ fSq M (Zh X Y (hconst 1))) / 2) :
    Como μ X (Ww X Y) := by
  set W := Ww X Y with hW
  have z0 : Zh X Y (hconst 0) = X := by
    funext ω; simp [Zh, Ih_const]
  have z1 : Zh X Y (hconst 1) = W := by
    funext ω; simp only [Zh, Ih_const, hW, Ww]; ring
  have zh : Zh X Y (hconst (1/2)) = fun ω => (X ω + W ω)/2 := by
    funext ω; simp only [Zh, Ih_const, hW, Ww]; ring
  rw [z0, z1, zh] at haff
  have WM : ∀ ω, W ω ≤ M := fun ω => le_trans (d.WX ω) (d.XM ω)
  have mW : Measurable W := d.mW
  rw [rho_fSq μ d.mX d.X0 d.XM d.M0, rho_fSq μ mW d.W0 WM d.M0,
    rho_fSq μ (Z := fun ω => (X ω + W ω)/2) ((d.mX.add mW).div_const 2)
      (fun ω => div_nonneg (add_nonneg (d.X0 ω) (d.W0 ω)) zero_le_two)
      (fun ω => by rw [div_le_iff₀ two_pos]; linarith [d.XM ω, WM ω]) d.M0] at haff
  have hint : ∀ (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ M) →
      Integrable (fun p : Ω × Ω => max (Z p.1) (Z p.2)) (μ.prod μ) := by
    intro Z hZm h0 hN
    refine Integrable.of_bound ((hZm.comp measurable_fst).max
      (hZm.comp measurable_snd)).aestronglyMeasurable M (Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (h0 p.1) (le_max_left _ _))]
    exact max_le (hN _) (hN _)
  have iX := hint X d.mX d.X0 d.XM
  have iW := hint W mW d.W0 WM
  have iS : Integrable (fun p : Ω × Ω => max (X p.1 + W p.1) (X p.2 + W p.2)) (μ.prod μ) := by
    refine Integrable.of_bound (((d.mX.add mW).comp measurable_fst).max
      ((d.mX.add mW).comp measurable_snd)).aestronglyMeasurable (2*M)
      (Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg
      (le_trans (add_nonneg (d.X0 p.1) (d.W0 p.1)) (le_max_left _ _))]
    exact max_le (by linarith [d.XM p.1, WM p.1]) (by linarith [d.XM p.2, WM p.2])
  have ehalf : (fun p : Ω × Ω => max ((X p.1 + W p.1)/2) ((X p.2 + W p.2)/2))
      = fun p => max (X p.1 + W p.1) (X p.2 + W p.2) / 2 := by
    funext p
    exact max_div_div_right zero_le_two _ _
  rw [ehalf, integral_div] at haff
  have hsum : ∫ p, (max (X p.1) (X p.2) + max (W p.1) (W p.2)
      - max (X p.1 + W p.1) (X p.2 + W p.2)) ∂(μ.prod μ) = 0 := by
    have iXW : Integrable (fun p : Ω × Ω => max (X p.1) (X p.2) + max (W p.1) (W p.2))
        (μ.prod μ) := iX.add iW
    rw [integral_sub iXW iS, integral_add iX iW]
    linarith only [haff]
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun p => by
      have := max_add_le (X p.1) (W p.1) (X p.2) (W p.2)
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply]
      linarith)) ((iX.add iW).sub iS)).mp hsum
  unfold Como
  filter_upwards [hz] with p hp
  refine como_of_max_eq _ _ _ _ ?_
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at hp
  linarith only [hp]

/-- (ii) as stated: affinity for every distortion implies comonotonicity. -/
theorem A1_ii' (d : Data X Y M)
    (haff : ∀ f : Dist, ∀ h1 h2, h1 ∈ {h | ∃ c ∈ Icc (0:ℝ) 1, h = hconst c} →
      h2 ∈ {h | ∃ c ∈ Icc (0:ℝ) 1, h = hconst c} → ∀ c ∈ Icc (0:ℝ) 1,
      rho μ f M (Zh X Y (comb c h1 h2))
        = c * rho μ f M (Zh X Y h1) + (1-c) * rho μ f M (Zh X Y h2)) :
    Como μ X (Ww X Y) := by
  refine A1_ii μ d ?_
  have := haff fSq (hconst 0) (hconst 1) ⟨0, by norm_num, rfl⟩ ⟨1, by norm_num, rfl⟩ (1/2)
    (by norm_num)
  have e : comb (1/2) (hconst 0) (hconst 1) = hconst (1/2) := by
    funext t; simp only [comb, hconst]; norm_num
  rw [e] at this
  rw [this]; ring


/-! ## Choquet weights on a finite space (used for A1(iii) and A2(b)) -/

lemma incr_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) {u v e : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (he : 0 ≤ e) (hv : v + e ≤ 1) : g (v+e) + g u ≤ g (u+e) + g v := by
  rcases eq_or_lt_of_le he with h | h
  · rw [← h, add_zero, add_zero, add_comm]
  have hL : 0 < v + e - u := by linarith
  set t := e / (v + e - u) with ht
  have t0 : 0 ≤ t := div_nonneg he hL.le
  have t1 : t ≤ 1 := (div_le_one hL).mpr (by linarith)
  have e1 : (1-t) * u + t * (v+e) = u + e := by rw [ht]; field_simp; ring
  have e2 : t * u + (1-t) * (v+e) = v := by rw [ht]; field_simp; ring
  have m1 : u ∈ Icc (0:ℝ) 1 := ⟨hu, by linarith⟩
  have m2 : v + e ∈ Icc (0:ℝ) 1 := ⟨by linarith, hv⟩
  have c1 := hg.2 m1 m2 (show 0 ≤ 1-t by linarith) t0 (by ring)
  have c2 := hg.2 m1 m2 t0 (show 0 ≤ 1-t by linarith) (by ring)
  simp only [smul_eq_mul] at c1 c2
  rw [e1] at c1
  rw [e2] at c2
  linarith

lemma incr_lt {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ (Icc 0 1) g) {u v e : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (he : 0 < e) (hv : v + e ≤ 1) : g (v+e) + g u < g (u+e) + g v := by
  have hL : 0 < v + e - u := by linarith
  set t := e / (v + e - u) with ht
  have t0 : 0 < t := div_pos he hL
  have t1 : t < 1 := (div_lt_one hL).mpr (by linarith)
  have e1 : (1-t) * u + t * (v+e) = u + e := by rw [ht]; field_simp; ring
  have e2 : t * u + (1-t) * (v+e) = v := by rw [ht]; field_simp; ring
  have m1 : u ∈ Icc (0:ℝ) 1 := ⟨hu, by linarith⟩
  have m2 : v + e ∈ Icc (0:ℝ) 1 := ⟨by linarith, hv⟩
  have ne : u ≠ v + e := by linarith
  have c1 := hg.2 m1 m2 ne (show 0 < 1-t by linarith) t0 (by ring)
  have c2 := hg.2 m1 m2 ne t0 (show 0 < 1-t by linarith) (by ring)
  simp only [smul_eq_mul] at c1 c2
  rw [e1] at c1
  rw [e2] at c2
  linarith

open Finset in
/-- Choquet weights along the order `0,1,2,...`. -/
def S_ (g : ℝ → ℝ) (q : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ j ∈ A, (g (∑ i ∈ Finset.range (j+1), q i) - g (∑ i ∈ Finset.range j, q i))

lemma S_range (g : ℝ → ℝ) (q : ℕ → ℝ) (h0 : g 0 = 0) (k : ℕ) :
    S_ g q (Finset.range k) = g (∑ i ∈ Finset.range k, q i) := by
  unfold S_
  rw [Finset.sum_range_sub (fun j => g (∑ i ∈ Finset.range j, q i))]
  simp [h0]

lemma core {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) (h0 : g 0 = 0) {q : ℕ → ℝ} {n : ℕ}
    (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i ∈ Finset.range n, q i ≤ 1) :
    ∀ m ≤ n, ∀ A ⊆ Finset.range m, S_ g q A ≤ g (∑ i ∈ A, q i) ∧
      (StrictConcaveOn ℝ (Icc 0 1) g → (∀ i < n, 0 < q i) → A ≠ Finset.range A.card →
        S_ g q A < g (∑ i ∈ A, q i)) := by
  intro m
  induction m with
  | zero =>
    intro _ A hA
    have : A = ∅ := by simpa using hA
    subst this
    simp [S_, h0]
  | succ m ih =>
    intro hm A hA
    by_cases hmA : m ∈ A
    swap
    · refine ih (by omega) A (fun x hx => ?_)
      have := Finset.mem_range.mp (hA hx)
      have : x ≠ m := fun h => hmA (h ▸ hx)
      exact Finset.mem_range.mpr (by omega)
    set B := A.erase m with hB
    have hBm : B ⊆ Finset.range m := by
      intro x hx
      rw [hB, Finset.mem_erase] at hx
      have := Finset.mem_range.mp (hA hx.2)
      exact Finset.mem_range.mpr (by omega)
    have hAB : A = insert m B := (Finset.insert_erase hmA).symm
    have hmB : m ∉ B := Finset.notMem_erase _ _
    obtain ⟨ih1, ih2⟩ := ih (by omega) B hBm
    have eS : S_ g q A = S_ g q B + (g (∑ i ∈ Finset.range m, q i + q m)
        - g (∑ i ∈ Finset.range m, q i)) := by
      rw [hAB]
      unfold S_
      rw [Finset.sum_insert hmB, Finset.sum_range_succ]
      ring
    have eP : ∑ i ∈ A, q i = ∑ i ∈ B, q i + q m := by
      rw [hAB, Finset.sum_insert hmB, add_comm]
    have PB0 : 0 ≤ ∑ i ∈ B, q i := Finset.sum_nonneg (fun i _ => hq i)
    have PBm : ∑ i ∈ B, q i ≤ ∑ i ∈ Finset.range m, q i :=
      Finset.sum_le_sum_of_subset_of_nonneg hBm (fun i _ _ => hq i)
    have Fm1 : ∑ i ∈ Finset.range m, q i + q m ≤ 1 := by
      rw [← Finset.sum_range_succ]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
        (fun i _ _ => hq i)) h1
    refine ⟨?_, ?_⟩
    · have := incr_le hg PB0 PBm (hq m) Fm1
      rw [eS, eP]; linarith
    · intro hs hpos hne
      rw [eS, eP]
      by_cases hBi : B = Finset.range B.card
      · have hcard : B.card ≤ m := by
          have := Finset.card_le_card hBm
          simpa using this
        have hlt : B.card < m := by
          refine lt_of_le_of_ne hcard (fun h => hne ?_)
          have hBr : B = Finset.range m := by rw [hBi, h]
          rw [hAB, hBr, Finset.card_insert_of_notMem Finset.notMem_range_self,
            Finset.card_range, Finset.range_add_one]
        have PBlt : ∑ i ∈ B, q i < ∑ i ∈ Finset.range m, q i := by
          refine Finset.sum_lt_sum_of_subset hBm (i := B.card) (Finset.mem_range.mpr hlt) ?_
            (hpos _ (by omega)) (fun j _ _ => hq j)
          intro h
          have : B.card ∈ Finset.range B.card := hBi ▸ h
          exact Finset.notMem_range_self this
        have := incr_lt hs PB0 PBlt (hpos m (by omega)) Fm1
        linarith
      · have := ih2 hs hpos hBi
        have := incr_le hg PB0 PBm (hq m) Fm1
        linarith

section finite

variable {n : ℕ} (ν : Measure (Fin n)) [IsProbabilityMeasure ν]

/-- masses along an order `σ` -/
noncomputable def qs (σ : Equiv.Perm (Fin n)) : ℕ → ℝ :=
  fun i => if h : i < n then ν.real {σ ⟨i, h⟩} else 0

noncomputable def wts (g : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℝ :=
  g (∑ i ∈ Finset.range (j.val+1), qs ν σ i) - g (∑ i ∈ Finset.range j.val, qs ν σ i)

noncomputable def pos (σ : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) (s : ℝ) : Finset ℕ :=
  (Finset.univ.filter (fun j : Fin n => s < Z (σ j))).map Fin.valEmbedding

lemma qs_nonneg (σ : Equiv.Perm (Fin n)) (i : ℕ) : 0 ≤ qs ν σ i := by
  unfold qs; split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

lemma sum_val (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    ∑ i ∈ B.map Fin.valEmbedding, qs ν σ i = ν.real (σ '' B) := by
  rw [Finset.sum_map]
  have : ∀ j : Fin n, qs ν σ (Fin.valEmbedding j) = ν.real {σ j} := by
    intro j; simp [qs]
  simp_rw [this]
  have e : (σ '' (B : Set (Fin n))) = ((B.map σ.toEmbedding : Finset (Fin n)) : Set (Fin n)) := by
    simp
  rw [e, ← sum_measureReal_singleton, Finset.sum_map]
  rfl

lemma sum_all (σ : Equiv.Perm (Fin n)) : ∑ i ∈ Finset.range n, qs ν σ i = 1 := by
  have : Finset.range n = Finset.univ.map (Fin.valEmbedding (n := n)) := by
    rw [Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [this, sum_val]
  simp

lemma pos_sum (σ : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) (s : ℝ) :
    ∑ i ∈ pos σ Z s, qs ν σ i = ν.real {k | s < Z k} := by
  rw [pos, sum_val]
  congr 1
  ext k
  simp only [mem_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro h; exact ⟨σ.symm k, by simpa using h, by simp⟩

lemma pos_sub (σ : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) (s : ℝ) : pos σ Z s ⊆ Finset.range n := by
  intro i hi
  simp only [pos, Finset.mem_map] at hi
  obtain ⟨j, _, rfl⟩ := hi
  exact Finset.mem_range.mpr j.isLt

lemma mem_pos (σ : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) (s : ℝ) (j : Fin n) :
    j.val ∈ pos σ Z s ↔ s < Z (σ j) := by
  simp only [pos, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, h⟩
    rwa [Fin.val_injective h] at hi
  · intro h; exact ⟨j, h, rfl⟩

lemma S_pos (g : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) (s : ℝ) :
    S_ g (qs ν σ) (pos σ Z s) = ∑ j : Fin n, if s < Z (σ j) then wts ν g σ j else 0 := by
  unfold S_ pos wts
  rw [Finset.sum_map, Finset.sum_filter]
  rfl

/-- the layer-cake form of the weighted sum -/
lemma sum_wts (g : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) {M : ℝ} (h0 : ∀ k, 0 ≤ Z k)
    (hM : ∀ k, Z k ≤ M) :
    IntervalIntegrable (fun s => S_ g (qs ν σ) (pos σ Z s)) volume 0 M ∧
    ∫ s in (0:ℝ)..M, S_ g (qs ν σ) (pos σ Z s) = ∑ j, wts ν g σ j * Z (σ j) := by
  have e : (fun s => S_ g (qs ν σ) (pos σ Z s))
      = fun s => ∑ j : Fin n, (Iio (Z (σ j))).indicator (fun _ => wts ν g σ j) s := by
    funext s
    rw [S_pos]
    simp [indicator_apply]
  have hi : ∀ j : Fin n, IntervalIntegrable
      ((Iio (Z (σ j))).indicator (fun _ => wts ν g σ j)) volume 0 M := by
    intro j
    refine ⟨?_, ?_⟩ <;>
      exact (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator
        measurableSet_Iio
  have hv : ∀ j : Fin n, ∫ s in (0:ℝ)..M, (Iio (Z (σ j))).indicator (fun _ => wts ν g σ j) s
      = wts ν g σ j * Z (σ j) := by
    intro j
    have hM0 : 0 ≤ M := le_trans (h0 (σ j)) (hM (σ j))
    rw [intervalIntegral.integral_of_le hM0, setIntegral_indicator measurableSet_Iio]
    have : Ioc 0 M ∩ Iio (Z (σ j)) = Ioo 0 (Z (σ j)) := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, le_trans b.le (hM _)⟩, b⟩
    rw [this, setIntegral_const, Real.volume_real_Ioo_of_le (h0 _), smul_eq_mul, sub_zero,
      mul_comm]
  rw [e]
  constructor
  · have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := M) Finset.univ
      (f := fun j : Fin n => (Iio (Z (σ j))).indicator (fun _ => wts ν g σ j)) (fun j _ => hi j)
    simpa [Finset.sum_fn] using this
  · rw [intervalIntegral.integral_finset_sum (fun j _ => hi j)]
    exact Finset.sum_congr rfl (fun j _ => hv j)

/-- If `Z` is nonincreasing along `σ`, the Choquet integral is the weighted sum. -/
lemma rho_sorted (f : Dist) (σ : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (h0 : ∀ k, 0 ≤ Z k) (hM : ∀ k, Z k ≤ M) (hs : Antitone (Z ∘ σ)) :
    rho ν f M Z = ∑ j, wts ν f.φ σ j * Z (σ j) := by
  rw [← (sum_wts ν f.φ σ Z h0 hM).2]
  unfold rho
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  have hr : pos σ Z s = Finset.range (pos σ Z s).card := by
    -- an initial segment: downward closed
    have down : ∀ a ∈ pos σ Z s, ∀ b < a, b ∈ pos σ Z s := by
      intro a ha b hb
      have han : a < n := Finset.mem_range.mp (pos_sub σ Z s ha)
      have hbn : b < n := lt_trans hb han
      have h1 := (mem_pos σ Z s ⟨a, han⟩).mp ha
      have h2 : Z (σ ⟨a, han⟩) ≤ Z (σ ⟨b, hbn⟩) := hs (show (⟨b, hbn⟩ : Fin n) ≤ ⟨a, han⟩ from hb.le)
      exact (mem_pos σ Z s ⟨b, hbn⟩).mpr (lt_of_lt_of_le h1 h2)
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by simp)
    refine Finset.mem_range.mpr ?_
    have : Finset.range (a+1) ⊆ pos σ Z s := by
      intro b hb
      rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)).lt_or_eq with h | h
      · exact down a ha b h
      · exact h ▸ ha
    simpa using Finset.card_le_card this
  show f.φ (ν.real {ω | s < Z ω}) = S_ f.φ (qs ν σ) (pos σ Z s)
  conv_rhs => rw [hr]
  rw [S_range _ _ f.zero, ← hr, pos_sum]

/-- For a concave `g` the weighted sum is below the Choquet integral, strictly if `g` is strictly
concave and `Z` is not sorted. -/
lemma sum_le_choquet {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) (g0 : g 0 = 0)
    (σ : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (h0 : ∀ k, 0 ≤ Z k)
    (hM : ∀ k, Z k ≤ M)
    (hint : IntervalIntegrable (fun s => g (ν.real {k | s < Z k})) volume 0 M) :
    ∑ j, wts ν g σ j * Z (σ j) ≤ ∫ s in (0:ℝ)..M, g (ν.real {k | s < Z k}) ∧
    (StrictConcaveOn ℝ (Icc 0 1) g → (∀ k, 0 < ν.real {k}) → ¬ Antitone (Z ∘ σ) →
      ∑ j, wts ν g σ j * Z (σ j) < ∫ s in (0:ℝ)..M, g (ν.real {k | s < Z k})) := by
  obtain ⟨hi, hv⟩ := sum_wts ν g σ Z h0 hM
  have c := fun s => core hg g0 (qs_nonneg ν σ) (sum_all ν σ).le n le_rfl (pos σ Z s)
    (pos_sub σ Z s)
  have hle : ∀ s, S_ g (qs ν σ) (pos σ Z s) ≤ g (ν.real {k | s < Z k}) := fun s =>
    pos_sum ν σ Z s ▸ (c s).1
  refine ⟨hv ▸ intervalIntegral.integral_mono_on hM0 hi hint (fun s _ => hle s), ?_⟩
  intro hsc hp hns
  rw [Antitone] at hns
  push Not at hns
  obtain ⟨i, j, hij, hlt⟩ := hns
  simp only [Function.comp] at hlt
  have hij' : i < j := lt_of_le_of_ne hij (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt)
  have hstrict : ∀ s ∈ Ioo (Z (σ i)) (Z (σ j)),
      S_ g (qs ν σ) (pos σ Z s) < g (ν.real {k | s < Z k}) := by
    intro s hs
    rw [← pos_sum ν σ Z s]
    refine (c s).2 hsc (fun a ha => ?_) (fun h => ?_)
    · simp only [qs, dif_pos ha]; exact hp _
    · have hj : j.val ∈ pos σ Z s := (mem_pos σ Z s j).mpr hs.2
      rw [h] at hj
      have : i.val ∈ pos σ Z s := by
        rw [h]
        exact Finset.mem_range.mpr (lt_trans hij' (Finset.mem_range.mp hj))
      exact absurd ((mem_pos σ Z s i).mp this) (not_lt.mpr hs.1.le)
  rw [← hv, ← sub_pos, ← intervalIntegral.integral_sub hint hi]
  have hsub : Ioo (Z (σ i)) (Z (σ j)) ⊆ Ioc 0 M := fun x hx =>
    ⟨lt_of_le_of_lt (h0 _) hx.1, le_trans hx.2.le (hM _)⟩
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun s => sub_nonneg.mpr (hle s))) (hint.sub hi)]
  refine ⟨lt_of_lt_of_le (lt_of_le_of_lt (h0 (σ i)) hlt) (hM _), ?_⟩
  refine lt_of_lt_of_le ?_ (measure_mono (fun x hx => ⟨?_, hsub hx⟩ :
    Ioo (Z (σ i)) (Z (σ j)) ⊆ Function.support
      (fun s => g (ν.real {k | s < Z k}) - S_ g (qs ν σ) (pos σ Z s)) ∩ Ioc 0 M))
  · rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  · exact (sub_pos.mpr (hstrict x hx)).ne'

end finite

/-! ## A1(iii) -/

lemma rho_half {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Dist) (Z : Ω → ℝ) (M : ℝ) :
    rho μ f M (fun ω => Z ω / 2) = rho μ f (2*M) Z / 2 := by
  unfold rho
  have : (fun s => f.φ (μ.real {ω | s < Z ω / 2}))
      = fun s => (fun t => f.φ (μ.real {ω | t < Z ω})) (2*s) := by
    funext s
    show f.φ (μ.real {ω | s < Z ω / 2}) = f.φ (μ.real {ω | 2*s < Z ω})
    congr 2
    ext ω
    show s < Z ω / 2 ↔ 2 * s < Z ω
    constructor <;> intro h <;> linarith
  rw [this, intervalIntegral.integral_comp_mul_left
    (fun t => f.φ (μ.real {ω | t < Z ω})) two_ne_zero, mul_zero, smul_eq_mul]
  ring

theorem A1_iii {n : ℕ} (ν : Measure (Fin n)) [IsProbabilityMeasure ν] (hp : ∀ k, 0 < ν.real {k})
    {X Y : Fin n → ℝ} {M : ℝ} (d : Data X Y M) (r : ℝ) (f g : Dist)
    (hf : StrictConcaveOn ℝ (Icc 0 1) f.φ ∨ StrictConvexOn ℝ (Icc 0 1) f.φ) :
    Affine ν X Y M r f g ↔ Como ν X (Ww X Y) := by
  refine ⟨fun haff => ?_, fun h => A1_i ν d h r f g⟩
  set W := Ww X Y with hW
  have m0 := hconst_MIF (c := 0) (by norm_num)
  have m1 := hconst_MIF (c := 1) (by norm_num)
  have mh : (1/2 : ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h := haff _ _ m0 m1 (1/2) mh
  have ec : comb (1/2) (hconst 0) (hconst 1) = hconst (1/2) := by
    funext t; simp only [comb, hconst]; norm_num
  rw [ec] at h
  have z0 : Zh X Y (hconst 0) = X := by funext ω; simp [Zh, Ih_const]
  have z1 : Zh X Y (hconst 1) = W := by
    funext ω; simp only [Zh, Ih_const, hW, Ww]; ring
  have zh : Zh X Y (hconst (1/2)) = fun ω => (X ω + W ω)/2 := by
    funext ω; simp only [Zh, Ih_const, hW, Ww]; ring
  have prem : ∫ t in (0:ℝ)..M, g.φ (ν.real {ω | t < X ω}) * hconst (1/2) t
      = ((∫ t in (0:ℝ)..M, g.φ (ν.real {ω | t < X ω}) * hconst 0 t)
        + ∫ t in (0:ℝ)..M, g.φ (ν.real {ω | t < X ω}) * hconst 1 t) / 2 := by
    simp only [hconst, mul_zero, intervalIntegral.integral_zero, mul_one, zero_add]
    rw [intervalIntegral.integral_mul_const]
    ring
  unfold J at h
  rw [prem, z0, z1, zh, rho_half ν f (fun ω => X ω + W ω) M] at h
  have key : rho ν f (2*M) (fun ω => X ω + W ω) = rho ν f M X + rho ν f M W := by
    linear_combination 2 * h
  have X0 := d.X0
  have XM := d.XM
  have W0 := d.W0
  have WM : ∀ k, W k ≤ M := fun k => le_trans (d.WX k) (d.XM k)
  have M0 := d.M0
  have M2 : 0 ≤ 2*M := by linarith
  have S0 : ∀ k, 0 ≤ X k + W k := fun k => add_nonneg (X0 k) (W0 k)
  have SM : ∀ k, X k + W k ≤ 2*M := fun k => by linarith [XM k, WM k]
  have eX : rho ν f (2*M) X = rho ν f M X :=
    rho_cut ν f M0 (by linarith) (Eventually.of_forall XM)
  have eW : rho ν f (2*M) W = rho ν f M W :=
    rho_cut ν f M0 (by linarith) (Eventually.of_forall WM)
  set σ := Tuple.sort (fun k => -(X k + W k)) with hσ
  have hsort : Antitone ((fun k => X k + W k) ∘ σ) := by
    intro a b hab
    have := Tuple.monotone_sort (fun k => -(X k + W k)) hab
    simp only [Function.comp, ← hσ] at this ⊢
    linarith
  have hS := rho_sorted ν f σ _ M2 S0 SM hsort
  have hsplit : ∑ j, wts ν f.φ σ j * (X (σ j) + W (σ j))
      = ∑ j, wts ν f.φ σ j * X (σ j) + ∑ j, wts ν f.φ σ j * W (σ j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have tot : ∑ j, wts ν f.φ σ j * X (σ j) + ∑ j, wts ν f.φ σ j * W (σ j)
      = rho ν f (2*M) X + rho ν f (2*M) W := by
    rw [← hsplit, ← hS, key, eX, eW]
  have hint : ∀ Z : Fin n → ℝ,
      IntervalIntegrable (fun s => f.φ (ν.real {k | s < Z k})) volume 0 (2*M) :=
    fun Z => (integrand_anti ν f Z).intervalIntegrable
  have anti : Antitone (X ∘ σ) ∧ Antitone (W ∘ σ) := by
    rcases hf with hf | hf
    · have a := sum_le_choquet ν hf.concaveOn f.zero σ X M2 X0 (fun k => by linarith [XM k]) (hint X)
      have b := sum_le_choquet ν hf.concaveOn f.zero σ W M2 W0 (fun k => by linarith [WM k]) (hint W)
      constructor
      · by_contra hc
        have h1 := a.2 hf hp hc
        have h2 := b.1
        unfold rho at tot
        linarith
      · by_contra hc
        have h1 := b.2 hf hp hc
        have h2 := a.1
        unfold rho at tot
        linarith
    · have gc : StrictConcaveOn ℝ (Icc 0 1) (-f.φ) := hf.neg
      have g0 : (-f.φ) 0 = 0 := by simp [f.zero]
      have hint' : ∀ Z : Fin n → ℝ,
          IntervalIntegrable (fun s => (-f.φ) (ν.real {k | s < Z k})) volume 0 (2*M) :=
        fun Z => (hint Z).neg
      have wn : ∀ j, wts ν (-f.φ) σ j = - wts ν f.φ σ j := by
        intro j; simp only [wts, Pi.neg_apply]; ring
      have a := sum_le_choquet ν gc.concaveOn g0 σ X M2 X0 (fun k => by linarith [XM k]) (hint' X)
      have b := sum_le_choquet ν gc.concaveOn g0 σ W M2 W0 (fun k => by linarith [WM k]) (hint' W)
      simp only [wn, neg_mul, Finset.sum_neg_distrib, Pi.neg_apply,
        intervalIntegral.integral_neg, neg_le_neg_iff, neg_lt_neg_iff] at a b
      constructor
      · by_contra hc
        have h1 := a.2 gc hp hc
        have h2 := b.1
        unfold rho at tot
        linarith
      · by_contra hc
        have h1 := b.2 gc hp hc
        have h2 := a.1
        unfold rho at tot
        linarith
  refine Eventually.of_forall (fun z => ?_)
  have como : ∀ a b : Fin n, 0 ≤ (X (σ a) - X (σ b)) * (W (σ a) - W (σ b)) := by
    intro a b
    rcases le_total a b with hab | hab
    · exact mul_nonneg (sub_nonneg.mpr (anti.1 hab)) (sub_nonneg.mpr (anti.2 hab))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (anti.1 hab))
        (sub_nonpos.mpr (anti.2 hab))
  have := como (σ.symm z.1) (σ.symm z.2)
  simpa using this

/-! ## A1(iv) -/

noncomputable def kF (K : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sSup (insert 0 {w | ∃ p ∈ K, p.1 ≤ x ∧ p.2 = w})

lemma kF_bdd (hK : Chain K) (x : ℝ) :
    ∀ w ∈ insert 0 {w | ∃ p ∈ K, p.1 ≤ x ∧ p.2 = w}, w ≤ max x 0 := by
  rintro w (rfl | ⟨p, hp, h1, rfl⟩)
  · exact le_max_right _ _
  · exact le_trans (le_trans (hK.wedge p hp).2 h1) (le_max_left _ _)

lemma kF_mono (hK : Chain K) : Monotone (kF K) := by
  intro x y h
  refine csSup_le_csSup ⟨_, kF_bdd hK y⟩ (insert_nonempty _ _) (insert_subset_insert ?_)
  rintro w ⟨p, hp, h1, rfl⟩
  exact ⟨p, hp, le_trans h1 h, rfl⟩

lemma kF_nonneg (hK : Chain K) (x : ℝ) : 0 ≤ kF K x :=
  le_csSup ⟨_, kF_bdd hK x⟩ (mem_insert _ _)

def multi (K : Set (ℝ × ℝ)) : Set ℝ := {x | ∃ a b : ℝ, a < b ∧ (x, a) ∈ K ∧ (x, b) ∈ K}

lemma multi_countable (hK : Chain K) : (multi K).Countable := by
  have key : ∀ x ∈ multi K, ∃ q : ℚ, ∃ a b : ℝ, a < q ∧ (q:ℝ) < b ∧ (x,a) ∈ K ∧ (x,b) ∈ K := by
    rintro x ⟨a, b, hab, ha, hb⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hab
    exact ⟨q, a, b, h1, h2, ha, hb⟩
  choose q hq using key
  have hlt : ∀ x y (hx : x ∈ multi K) (hy : y ∈ multi K), x < y → q x hx ≠ q y hy := by
    intro x y hx hy hxy h
    obtain ⟨a, b, _, h2, _, hb⟩ := hq x hx
    obtain ⟨a', b', h1', _, ha', _⟩ := hq y hy
    have := hK.como _ ha' _ hb
    simp only at this
    have h3 : 0 ≤ a' - b := nonneg_of_mul_nonneg_right this (by linarith)
    rw [h] at h2
    linarith
  have : Countable (multi K) :=
    Function.Injective.countable (f := fun x => q x.1 x.2) (fun x y h => by
      apply Subtype.ext
      rcases lt_trichotomy x.1 y.1 with h' | h' | h'
      · exact absurd h (hlt _ _ x.2 y.2 h')
      · exact h'
      · exact absurd h.symm (hlt _ _ y.2 x.2 h'))
  exact this

lemma kF_val (hK : Chain K) {x w : ℝ} (hm : (x,w) ∈ K) (hx : x ∉ multi K) : kF K x = w := by
  refine le_antisymm (csSup_le (insert_nonempty _ _) ?_)
    (le_csSup ⟨_, kF_bdd hK x⟩ (mem_insert_of_mem _ ⟨_, hm, le_rfl, rfl⟩))
  rintro v (rfl | ⟨p, hp, h1, rfl⟩)
  · exact (hK.wedge _ hm).1
  rcases h1.lt_or_eq with h | h
  · have := hK.como _ hm _ hp
    simp only at this
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right this (by linarith))
  · by_contra hne
    have hp' : (x, p.2) ∈ K := by rw [← h]; exact hp
    exact hx ⟨w, p.2, not_le.mp hne, hm, hp'⟩

/-- Comonotonicity makes the recovery a deterministic function of the loss outside the atoms. -/
theorem A1_iv_atoms (d : Data X Y M) (hco : Como μ X (Ww X Y)) :
    ∃ k : ℝ → ℝ, Monotone k ∧ (∀ x, 0 ≤ k x) ∧
      ∀ᵐ ω ∂μ, μ {ω' | X ω' = X ω} = 0 → Ww X Y ω = k (X ω) := by
  have hK := chain_support μ d hco
  set K := (lawXW μ X Y).support
  refine ⟨kF K, kF_mono hK, kF_nonneg hK, ?_⟩
  have hnull : μ (⋃ x ∈ {x | x ∈ multi K ∧ μ {ω' | X ω' = x} = 0}, {ω' | X ω' = x}) = 0 :=
    (measure_biUnion_null_iff ((multi_countable hK).mono (fun x hx => hx.1))).mpr (fun x hx => hx.2)
  filter_upwards [ae_mem_support μ d, measure_eq_zero_iff_ae_notMem.mp hnull] with ω h1 h2 h0
  refine (kF_val hK h1 (fun hm => h2 ?_)).symm
  exact mem_iUnion₂.mpr ⟨X ω, ⟨hm, h0⟩, rfl⟩

theorem A1_iv (d : Data X Y M) (hatom : ∀ x, μ {ω | X ω = x} = 0) :
    Como μ X (Ww X Y) ↔
      ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ᵐ ω ∂μ, 0 < X ω → Y ω = φ (X ω)) ∧
        MonotoneOn (fun x => x * (1 - φ x)) (μ.map X).support := by
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply d.mX MeasurableSet.univ]; simp⟩
  have supp0 : (μ.map X).support ⊆ Ici 0 := by
    refine Measure.support_subset_of_isClosed isClosed_Ici ?_
    rw [mem_ae_iff, Measure.map_apply d.mX isClosed_Ici.isOpen_compl.measurableSet]
    have : X ⁻¹' (Ici 0)ᶜ = ∅ := by ext ω; simp [d.X0 ω]
    rw [this, measure_empty]
  constructor
  · intro hco
    obtain ⟨k, km, k0, hk⟩ := A1_iv_atoms μ d hco
    refine ⟨fun x => 1 - k x / x, measurable_const.sub (km.measurable.div measurable_id), ?_, ?_⟩
    · filter_upwards [hk] with ω h hx
      have := h (hatom _)
      unfold Ww at this
      show Y ω = 1 - k (X ω) / X ω
      rw [← this]; field_simp; ring
    · have e : ∀ x : ℝ, 0 ≤ x → x * (1 - (1 - k x / x)) = if x = 0 then 0 else k x := by
        intro x _
        split_ifs with h
        · simp [h]
        · field_simp; ring
      intro a ha b hb hab
      have a0 : 0 ≤ a := supp0 ha
      have b0 : 0 ≤ b := supp0 hb
      show a * (1 - (1 - k a / a)) ≤ b * (1 - (1 - k b / b))
      rw [e a a0, e b b0]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact k0 b
      · exact absurd (le_antisymm (h2 ▸ hab) a0) h1
      · exact km hab
  · rintro ⟨φ, hφ, hY, hmono⟩
    have good : ∀ᵐ ω ∂μ, X ω ∈ (μ.map X).support ∧ Ww X Y ω = X ω * (1 - φ (X ω)) := by
      filter_upwards [ae_of_ae_map d.mX.aemeasurable (Measure.support_mem_ae (μ := μ.map X)), hY]
        with ω h1 h2
      refine ⟨h1, ?_⟩
      unfold Ww
      rcases (d.X0 ω).lt_or_eq with h | h
      · rw [h2 h]
      · rw [← h]; simp
    have p1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae good
    have p2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae good
    filter_upwards [p1, p2] with z h1 h2
    rw [h1.2, h2.2]
    rcases le_total (X z.1) (X z.2) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (hmono h1.1 h2.1 h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hmono h2.1 h1.1 h))

/-- "phi nonincreasing" is sufficient ... -/
theorem A1_iv_sufficient (φ : ℝ → ℝ) (h1 : ∀ x, φ x ≤ 1) (ha : Antitone φ) :
    MonotoneOn (fun x => x * (1 - φ x)) (Ici 0) := by
  intro a ha0 b _ hab
  have h0 : (0:ℝ) ≤ a := ha0
  exact mul_le_mul hab (by linarith [ha hab]) (by linarith [h1 a]) (le_trans h0 hab)

/-- ... but not necessary. -/
theorem A1_iv_not_necessary :
    MonotoneOn (fun x : ℝ => x * (1 - x)) (Icc 0 (1/2)) ∧ ¬ AntitoneOn (fun x : ℝ => x) (Icc 0 (1/2)) := by
  constructor
  · intro a ha b hb hab
    have h1 := ha.2
    have h2 := hb.2
    have : 0 ≤ (b - a) * (1 - a - b) := mul_nonneg (by linarith) (by linarith)
    simp only
    nlinarith only [this]
  · intro h
    have := h (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) (1/2)) (by norm_num : (1/2:ℝ) ∈ Icc (0:ℝ) (1/2))
      (by norm_num)
    norm_num at this

#print axioms A1_iii
#print axioms A1_iv_atoms
#print axioms A1_iv
#print axioms A1_iv_sufficient
#print axioms A1_iv_not_necessary


/-! ## A2: the sign rule -/

/-- Sufficiency and necessity of the sign rule for any functional `C + ∫ h m`. -/
theorem sign_rule {M : ℝ} (hM : 0 ≤ M) (m : ℝ → ℝ) (hm : Measurable m)
    (hint : IntervalIntegrable m volume 0 M) (C : ℝ) (Jf : (ℝ → ℝ) → ℝ)
    (hJ : ∀ h, IsMIF h → Jf h = C + ∫ t in (0:ℝ)..M, h t * m t) :
    (∀ h, IsMIF h → C + ∫ t in (0:ℝ)..M, min (m t) 0 ≤ Jf h) ∧
    (∀ hs, IsMIF hs → ((∀ h, IsMIF h → Jf hs ≤ Jf h) ↔
      ∀ᵐ t ∂(volume.restrict (Ioc 0 M)), (m t < 0 → hs t = 1) ∧ (0 < m t → hs t = 0))) ∧
    (∃ hs, IsMIF hs ∧ Jf hs = C + ∫ t in (0:ℝ)..M, min (m t) 0) := by
  have imin : IntervalIntegrable (fun t => min (m t) 0) volume 0 M := by
    refine intervalIntegrable_iff.mpr (Integrable.mono' (intervalIntegrable_iff.mp hint).norm
      (hm.min measurable_const).aestronglyMeasurable (Eventually.of_forall (fun t => ?_)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (m t) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
  have imul : ∀ h, IsMIF h → IntervalIntegrable (fun t => h t * m t) volume 0 M := by
    intro h hh
    refine intervalIntegrable_iff.mpr (Integrable.mono' (intervalIntegrable_iff.mp hint).norm
      (hh.1.mul hm).aestronglyMeasurable (Eventually.of_forall (fun t => ?_)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh.2 t).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hh.2 t).2
  have pt : ∀ h, IsMIF h → ∀ t, 0 ≤ h t * m t - min (m t) 0 := by
    intro h hh t
    rw [sub_nonneg]
    rcases le_total (m t) 0 with c | c
    · rw [min_eq_left c]
      have := mul_le_mul_of_nonpos_right (hh.2 t).2 c
      linarith
    · rw [min_eq_right c]; exact mul_nonneg (hh.2 t).1 c
  have zero_iff : ∀ h, IsMIF h → ∀ t, (h t * m t - min (m t) 0 = 0 ↔
      (m t < 0 → h t = 1) ∧ (0 < m t → h t = 0)) := by
    intro h _ t
    rcases lt_trichotomy (m t) 0 with c | c | c
    · rw [min_eq_left c.le]
      constructor
      · intro e
        refine ⟨fun _ => ?_, fun c' => absurd c' (not_lt.mpr c.le)⟩
        have : (h t - 1) * m t = 0 := by rw [sub_mul, one_mul]; exact e
        rcases mul_eq_zero.mp this with k | k
        · linarith
        · exact absurd k c.ne
      · rintro ⟨e, _⟩; rw [e c, one_mul, sub_self]
    · simp [c]
    · rw [min_eq_right c.le, sub_zero]
      constructor
      · intro e
        exact ⟨fun c' => absurd c' (not_lt.mpr c.le),
          fun _ => (mul_eq_zero.mp e).resolve_right c.ne'⟩
      · rintro ⟨_, e⟩; rw [e c, zero_mul]
  have gap : ∀ h, IsMIF h → Jf h - (C + ∫ t in (0:ℝ)..M, min (m t) 0)
      = ∫ t in (0:ℝ)..M, (h t * m t - min (m t) 0) := by
    intro h hh
    rw [hJ h hh, intervalIntegral.integral_sub (imul h hh) imin]; ring
  have lower : ∀ h, IsMIF h → C + ∫ t in (0:ℝ)..M, min (m t) 0 ≤ Jf h := by
    intro h hh
    have := intervalIntegral.integral_nonneg (μ := volume) hM (fun t _ => pt h hh t)
    rw [← gap h hh] at this
    linarith
  have attain : ∃ hs, IsMIF hs ∧ Jf hs = C + ∫ t in (0:ℝ)..M, min (m t) 0 := by
    have hh : IsMIF ({t | m t < 0}.indicator 1) := by
      refine ⟨measurable_one.indicator (measurableSet_lt hm measurable_const), fun t => ?_⟩
      by_cases c : t ∈ {t | m t < 0} <;> simp [c]
    refine ⟨_, hh, ?_⟩
    rw [hJ _ hh]
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    by_cases c : m t < 0
    · simp [c, c.le]
    · simp [c, not_lt.mp c]
  refine ⟨lower, fun hs hhs => ?_, attain⟩
  have iff1 : (∀ h, IsMIF h → Jf hs ≤ Jf h) ↔
      ∫ t in (0:ℝ)..M, (hs t * m t - min (m t) 0) = 0 := by
    rw [← gap hs hhs]
    constructor
    · intro hmin
      obtain ⟨h0, hh0, e⟩ := attain
      have a := hmin h0 hh0
      have b := lower hs hhs
      linarith
    · intro e h hh
      have := lower h hh
      linarith
  rw [iff1, intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hM
    (Eventually.of_forall (pt hs hhs)) ((imul hs hhs).sub imin)]
  constructor
  · intro h
    filter_upwards [h] with t ht
    exact (zero_iff hs hhs t).mp ht
  · intro h
    filter_upwards [h] with t ht
    exact (zero_iff hs hhs t).mpr ht

/-! ### (a): continuous `f` -/

section continuousf

open ProbabilityTheory

variable (X) (f : Dist)

lemma S_eq [IsProbabilityMeasure μ] (mX : Measurable X) (v : ℝ) :
    μ.real {ω | v < X ω} = 1 - cdf (μ.map X) v := by
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply mX MeasurableSet.univ]; simp⟩
  rw [cdf_eq_real, measureReal_def (μ.map X), Measure.map_apply mX measurableSet_Iic,
    ← measureReal_def, ← probReal_compl_eq_one_sub (mX measurableSet_Iic)]
  congr 1
  ext ω
  simp

noncomputable def Gm (v : ℝ) : ℝ := 1 - f.φ (1 - cdf (μ.map X) v)

lemma one_sub_cdf_mem (v : ℝ) : 1 - cdf (μ.map X) v ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (cdf_le_one _ _), sub_le_self _ (cdf_nonneg _ _)⟩

lemma Gm_mono : Monotone (Gm μ X f) := by
  intro a b h
  have := f.mono (one_sub_cdf_mem μ X b) (one_sub_cdf_mem μ X a)
    (sub_le_sub_left (monotone_cdf _ h) 1)
  unfold Gm; linarith

lemma Gm_tendsto (hf : ContinuousOn f.φ (Icc 0 1)) {l : Filter ℝ} {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (h : Tendsto (fun v => 1 - cdf (μ.map X) v) l (𝓝 c)) :
    Tendsto (Gm μ X f) l (𝓝 (1 - f.φ c)) := by
  refine tendsto_const_nhds.sub ((hf c hc).tendsto.comp ?_)
  exact tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall (one_sub_cdf_mem μ X)⟩

noncomputable def nuS (hf : ContinuousOn f.φ (Icc 0 1)) : StieltjesFunction ℝ :=
  ⟨Gm μ X f, Gm_mono μ X f, fun v => Gm_tendsto μ X f hf (one_sub_cdf_mem μ X v)
    (tendsto_const_nhds.sub ((cdf (μ.map X)).right_continuous v))⟩

variable (hf : ContinuousOn f.φ (Icc 0 1))

lemma nu_bot : Tendsto (nuS μ X f hf) atBot (𝓝 0) := by
  have := Gm_tendsto μ X f hf (c := 1) (l := atBot) (by norm_num)
    (by simpa using (tendsto_cdf_atBot (μ.map X)).const_sub 1)
  rwa [f.one, sub_self] at this

lemma nu_top : Tendsto (nuS μ X f hf) atTop (𝓝 1) := by
  have := Gm_tendsto μ X f hf (c := 0) (l := atTop) (by norm_num)
    (by simpa using (tendsto_cdf_atTop (μ.map X)).const_sub 1)
  rwa [f.zero, sub_zero] at this

lemma nu_prob : IsProbabilityMeasure (nuS μ X f hf).measure :=
  StieltjesFunction.isProbabilityMeasure _ (nu_bot μ X f hf) (nu_top μ X f hf)

lemma nu_Iic (x : ℝ) : (nuS μ X f hf).measure (Iic x) = ENNReal.ofReal (Gm μ X f x) := by
  rw [StieltjesFunction.measure_Iic _ (nu_bot μ X f hf), sub_zero]
  rfl

variable [IsProbabilityMeasure μ] (mX : Measurable X)
include mX

lemma nu_Ioi (x : ℝ) : (nuS μ X f hf).measure.real (Ioi x) = f.φ (μ.real {ω | x < X ω}) := by
  have := nu_prob μ X f hf
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, nu_Iic,
    ENNReal.toReal_ofReal, S_eq μ X mX]
  · unfold Gm; ring
  · have := f.mono (one_sub_cdf_mem μ X x) (by norm_num : (1:ℝ) ∈ Icc (0:ℝ) 1)
      (one_sub_cdf_mem μ X x).2
    rw [f.one] at this
    unfold Gm; linarith

lemma nu_Ici (x : ℝ) : (nuS μ X f hf).measure.real (Ici x) = f.φ (μ.real {ω | x ≤ X ω}) := by
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply mX MeasurableSet.univ]; simp⟩
  have key : 1 - Function.leftLim (cdf (μ.map X)) x = μ.real {ω | x ≤ X ω} := by
    have h1 : (cdf (μ.map X)).measure {x}
        = ENNReal.ofReal (cdf (μ.map X) x - Function.leftLim (cdf (μ.map X)) x) :=
      StieltjesFunction.measure_singleton _ x
    rw [measure_cdf] at h1
    have h2 : (μ.map X).real {x} = cdf (μ.map X) x - Function.leftLim (cdf (μ.map X)) x := by
      rw [measureReal_def, h1, ENNReal.toReal_ofReal]
      exact sub_nonneg.mpr ((monotone_cdf _).leftLim_le le_rfl)
    have h3 : μ.real {ω | x ≤ X ω} = (μ.map X).real {x} + μ.real {ω | x < X ω} := by
      rw [measureReal_def (μ.map X), Measure.map_apply mX (measurableSet_singleton x),
        ← measureReal_def, ← measureReal_union]
      · congr 1
        ext ω
        simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_singleton_iff]
        rw [le_iff_eq_or_lt, eq_comm]
      · rw [disjoint_left]
        intro ω h1 h2
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq] at h1 h2
        exact h2.ne' h1
      · exact measurableSet_lt measurable_const mX
    rw [h3, h2, S_eq μ X mX]; ring
  have tl : Function.leftLim (nuS μ X f hf) x = 1 - f.φ (μ.real {ω | x ≤ X ω}) := by
    have t1 : Tendsto (nuS μ X f hf) (𝓝[<] x) (𝓝 (1 - f.φ (μ.real {ω | x ≤ X ω}))) := by
      refine Gm_tendsto μ X f hf (prob_mem μ _) ?_
      rw [← key]
      exact tendsto_const_nhds.sub ((monotone_cdf _).tendsto_leftLim x)
    exact tendsto_nhds_unique ((nuS μ X f hf).mono.tendsto_leftLim x) t1
  rw [measureReal_def, StieltjesFunction.measure_Ici _ (nu_top μ X f hf), tl,
    ENNReal.toReal_ofReal]
  · ring
  · have := f.nonneg (prob_mem μ {ω | x ≤ X ω})
    linarith

/-- For continuous `f` the distorted measure of an upper set is `f` of its probability. -/
lemma nu_upper {U : Set ℝ} (hU : IsUpperSet U) :
    (nuS μ X f hf).measure.real U = f.φ (μ.real (X ⁻¹' U)) := by
  have := nu_prob μ X f hf
  rcases U.eq_empty_or_nonempty with h | hne
  · simp [h, f.zero]
  by_cases hb : BddBelow U
  swap
  · have : U = univ := by
      refine eq_univ_of_forall (fun x => ?_)
      obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hb x
      exact hU hyx.le hy
    simp [this, f.one]
  by_cases hc : sInf U ∈ U
  · have e : U = Ici (sInf U) := by
      ext x
      exact ⟨fun h => csInf_le hb h, fun h => hU h hc⟩
    rw [e, nu_Ici μ X f hf mX]
    rfl
  · have e : U = Ioi (sInf U) := by
      ext x
      constructor
      · intro h
        exact lt_of_le_of_ne (csInf_le hb h) (fun he => hc (by rw [he]; exact h))
      · intro h
        obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne h
        exact hU hyx.le hy
    rw [e, nu_Ioi μ X f hf mX]
    rfl

lemma rho_eq_int {z : ℝ → ℝ} (hz : Monotone z) {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ x, 0 ≤ z x)
    (h1 : ∀ x, z x ≤ M) :
    rho μ f M (fun ω => z (X ω)) = ∫ x, z x ∂(nuS μ X f hf).measure := by
  have := nu_prob μ X f hf
  have hint : Integrable z (nuS μ X f hf).measure := by
    refine Integrable.of_bound hz.measurable.aestronglyMeasurable M
      (Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x
  rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall h0)]
  unfold rho
  rw [intervalIntegral.integral_of_le hM]
  have e : ∀ s : ℝ, (nuS μ X f hf).measure.real {x | s < z x}
      = f.φ (μ.real {ω | s < z (X ω)}) := by
    intro s
    have hU : IsUpperSet {x | s < z x} := fun a b hab ha => lt_of_lt_of_le ha (hz hab)
    rw [nu_upper μ X f hf mX hU]
    rfl
  simp_rw [e]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun s hs => hs.1) (fun s hs => ?_)
  have hsM : M < s := by
    by_contra h
    exact hs.2 ⟨hs.1, not_lt.mp h⟩
  have : {ω | s < z (X ω)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact le_trans (h1 _) hsM.le
  rw [this]
  simp [f.zero]

/-- support points with positive mass or approached from the left by mass -/
def goodS (μ : Measure Ω) (X : Ω → ℝ) : Set ℝ :=
  {x | x ∈ (μ.map X).support ∧ ((μ.map X) {x} ≠ 0 ∨ ∀ a < x, (μ.map X) (Ioo a x) ≠ 0)}

omit [IsProbabilityMeasure μ] mX in
lemma lonely_countable :
    {x | x ∈ (μ.map X).support ∧ ∃ a < x, (μ.map X) (Ioo a x) = 0}.Countable := by
  set L := {x | x ∈ (μ.map X).support ∧ ∃ a < x, (μ.map X) (Ioo a x) = 0}
  have key : ∀ x ∈ L, ∃ q : ℚ, (q:ℝ) < x ∧ (μ.map X) (Ioo (q:ℝ) x) = 0 := by
    rintro x ⟨_, a, ha, h0⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha
    exact ⟨q, h2, measure_mono_null (Ioo_subset_Ioo h1.le le_rfl) h0⟩
  choose q hq using key
  have hlt : ∀ x y (hx : x ∈ L) (hy : y ∈ L), x < y → q x hx ≠ q y hy := by
    intro x y hx hy hxy h
    have h1 := (hq x hx).1
    have h2 := (hq y hy).2
    rw [← h] at h2
    have pos : 0 < (μ.map X) (Ioo (q x hx : ℝ) y) :=
      (Measure.mem_support_iff_forall x).mp hx.1 _ (Ioo_mem_nhds h1 hxy)
    exact pos.ne' h2
  have : Countable L :=
    Function.Injective.countable (f := fun x => q x.1 x.2) (fun x y h => by
      apply Subtype.ext
      rcases lt_trichotomy x.1 y.1 with h' | h' | h'
      · exact absurd h (hlt _ _ x.2 y.2 h')
      · exact h'
      · exact absurd h.symm (hlt _ _ y.2 x.2 h'))
  exact this

lemma good_null : (μ.map X) (goodS μ X)ᶜ = 0 ∧ (nuS μ X f hf).measure (goodS μ X)ᶜ = 0 := by
  have := nu_prob μ X f hf
  set κ := μ.map X with hκ
  set L := {x | x ∈ κ.support ∧ κ {x} = 0 ∧ ∃ a < x, κ (Ioo a x) = 0} with hL
  have hsub : (goodS μ X)ᶜ ⊆ κ.supportᶜ ∪ L := by
    intro x hx
    by_cases h : x ∈ κ.support
    swap
    · exact Or.inl h
    right
    unfold goodS at hx
    rw [← hκ] at hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_and, not_or, not_not] at hx
    have := hx h
    refine ⟨h, this.1, ?_⟩
    have h2 := this.2
    push Not at h2
    exact h2
  have Lc : L.Countable := by
    refine (lonely_countable μ X).mono (fun x hx => ?_)
    rw [← hκ]
    exact ⟨hx.1, hx.2.2⟩
  have Sx : ∀ s : Set ℝ, MeasurableSet s → κ s = μ (X ⁻¹' s) := fun s hs =>
    Measure.map_apply mX hs
  have Lk : κ L = 0 := by
    have : L = ⋃ x ∈ L, {x} := by simp
    rw [this]
    exact (measure_biUnion_null_iff Lc).mpr (fun x hx => hx.2.1)
  have zero_of : ∀ s : Set ℝ, (nuS μ X f hf).measure.real s = 0 →
      (nuS μ X f hf).measure s = 0 := fun s h =>
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  have Ln : (nuS μ X f hf).measure L = 0 := by
    have : L = ⋃ x ∈ L, {x} := by simp
    rw [this]
    refine (measure_biUnion_null_iff Lc).mpr (fun x hx => zero_of _ ?_)
    have e : ({x} : Set ℝ) = Ici x \ Ioi x := (Ici_sdiff_Ioi_same).symm
    rw [e, measureReal_sdiff Ioi_subset_Ici_self measurableSet_Ioi, nu_Ici μ X f hf mX,
      nu_Ioi μ X f hf mX, sub_eq_zero]
    congr 1
    refine measureReal_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · have h0 : μ (X ⁻¹' {x}) = 0 := by rw [← Sx _ (measurableSet_singleton x)]; exact hx.2.1
      refine measure_mono_null (fun ω hω => ?_) h0
      have h1 : x ≤ X ω := hω.1
      have h2 : ¬ x < X ω := hω.2
      exact le_antisymm (not_lt.mp h2) h1
    · have : {ω | x < X ω} \ {ω | x ≤ X ω} = ∅ := by
        ext ω
        simp only [Set.mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
        exact le_of_lt
      rw [this, measure_empty]
  have Cn : (nuS μ X f hf).measure κ.supportᶜ = 0 := by
    refine measure_null_of_locally_null _ (fun x hx => ?_)
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (Measure.isClosed_support.isOpen_compl.mem_nhds hx)
    refine ⟨Ioo a b, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hab.1 hab.2), zero_of _ ?_⟩
    have k0 : κ (Ioo a b) = 0 := measure_mono_null hsub Measure.measure_compl_support
    have hab' : a < b := lt_trans hab.1 hab.2
    have e : Ioo a b = Ioi a \ Ici b := by
      ext y; simp
    have sub : Ici b ⊆ Ioi a := fun y hy => lt_of_lt_of_le hab' hy
    rw [e, measureReal_sdiff sub measurableSet_Ici, nu_Ioi μ X f hf mX, nu_Ici μ X f hf mX,
      sub_eq_zero]
    congr 1
    refine measureReal_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · rw [Sx _ measurableSet_Ioo] at k0
      refine measure_mono_null (fun ω hω => ?_) k0
      have h1 : a < X ω := hω.1
      have h2 : ¬ b ≤ X ω := hω.2
      exact ⟨h1, not_le.mp h2⟩
    · have : {ω | b ≤ X ω} \ {ω | a < X ω} = ∅ := by
        ext ω
        simp only [Set.mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun h => lt_of_lt_of_le hab' h
      rw [this, measure_empty]
  constructor
  · exact measure_mono_null hsub (measure_union_null Measure.measure_compl_support Lk)
  · exact measure_mono_null hsub (measure_union_null Cn Ln)

end continuousf

/-- `m(t) = (1+r) g(S(t)) - ∫_{(t,∞)} φ dν` -/
noncomputable def mA (μ : Measure Ω) (X : Ω → ℝ) (r : ℝ) (g : Dist) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (t : ℝ) : ℝ := (1+r) * g.φ (μ.real {ω | t < X ω}) - ∫ x in Ioi t, φ x ∂ν

/-- A2(a): the affine representation of the cost. -/
theorem A2_a (d : Data X Y M) (hco : Como μ X (Ww X Y)) (r : ℝ) (f g : Dist)
    (hf : ContinuousOn f.φ (Icc 0 1)) (φ : ℝ → ℝ) (hφm : Measurable φ)
    (hY : ∀ᵐ ω ∂μ, Y ω = φ (X ω))
    (hlc : ∀ x ∈ (μ.map X).support, ContinuousWithinAt φ ((μ.map X).support ∩ Iic x) x)
    {h : ℝ → ℝ} (hh : IsMIF h) :
    let ν := (nuS μ X f hf).measure
    J μ X Y M r f g h = rho μ f M X + ∫ t in (0:ℝ)..M, h t * mA μ X r g ν φ t ∧
    IntervalIntegrable (mA μ X r g ν φ) volume 0 M ∧ Measurable (mA μ X r g ν φ) := by
  intro ν
  have hνp : IsProbabilityMeasure ν := nu_prob μ X f hf
  set κ := μ.map X with hκ
  have : IsProbabilityMeasure κ :=
    ⟨by rw [hκ, Measure.map_apply d.mX MeasurableSet.univ]; simp⟩
  have hK := chain_support μ d hco
  set K := (lawXW μ X Y).support with hKdef
  set S := goodS μ X with hS
  have Snull := good_null μ X f hf d.mX
  rw [← hS] at Snull
  have κsupp : κ.support ⊆ Icc 0 M := by
    refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    rw [mem_ae_iff, hκ, Measure.map_apply d.mX isClosed_Icc.isOpen_compl.measurableSet]
    have : X ⁻¹' (Icc 0 M)ᶜ = ∅ := by ext ω; simp [d.X0 ω, d.XM ω]
    rw [this, measure_empty]
  -- the points where `(x, x(1-φ x))` lies in the support of `(X,W)`
  set G : Set ℝ := {x | (x, x * (1 - φ x)) ∈ K} with hG
  have Gm' : MeasurableSet G :=
    (measurable_id.prodMk (measurable_id.mul (measurable_const.sub hφm)))
      Measure.isClosed_support.measurableSet
  have Gnull : κ Gᶜ = 0 := by
    rw [hκ, Measure.map_apply d.mX Gm'.compl]
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [ae_mem_support μ d, hY] with ω h1 h2
    intro h
    apply h
    show (X ω, X ω * (1 - φ (X ω))) ∈ K
    rw [← h2]; exact h1
  have SG : S ⊆ G := by
    intro x hx
    obtain ⟨hxs, h⟩ := hx
    rw [← hκ] at hxs h
    rcases h with h | h
    · by_contra hc
      exact h (measure_mono_null (singleton_subset_iff.mpr hc) Gnull)
    · set T := (κ.support ∩ Iic x) ∩ G with hT
      have hcl : x ∈ closure T := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have h1 := h (x - ε) (by linarith)
        have h2 : (Ioo (x-ε) x ∩ (κ.support ∩ G)).Nonempty := by
          by_contra hc
          apply h1
          have : Ioo (x-ε) x ⊆ κ.supportᶜ ∪ Gᶜ := by
            intro y hy
            by_contra hy'
            rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at hy'
            exact hc ⟨y, hy, hy'⟩
          exact measure_mono_null this (measure_union_null Measure.measure_compl_support Gnull)
        obtain ⟨y, hy, hys, hyG⟩ := h2
        refine ⟨y, ⟨⟨hys, hy.2.le⟩, hyG⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith [hy.2])]
        linarith [hy.1]
      have cw : ContinuousWithinAt (fun y => (y, y * (1 - φ y))) T x := by
        have c1 : ContinuousWithinAt φ T x := (hlc x hxs).mono inter_subset_left
        exact continuousWithinAt_id.prodMk
          (continuousWithinAt_id.mul (continuousWithinAt_const.sub c1))
      have := cw.mem_closure hcl (t := K) (fun y hy => hy.2)
      rwa [Measure.isClosed_support.closure_eq] at this
  have chainx : ∀ x ∈ S, 0 ≤ x ∧ x ≤ M ∧ 0 ≤ x * (1 - φ x) ∧ x * (1 - φ x) ≤ x := by
    intro x hx
    have a := κsupp (show x ∈ κ.support by rw [hκ]; exact hx.1)
    have w := hK.wedge _ (SG hx)
    exact ⟨a.1, a.2, w.1, w.2⟩
  set z : ℝ → ℝ := fun x => x - φ x * Ih h x with hz
  have zv : ∀ x ∈ S, cF K h (x + x * (1 - φ x)) = z x := fun x hx =>
    cF_val hK h (chainx x hx).1 (mem_insert_of_mem _ (SG hx))
  have zmono : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → z x ≤ z y := by
    intro x hx y hy hxy
    rcases hxy.lt_or_eq with hlt | heq
    swap
    · rw [heq]
    rw [← zv x hx, ← zv y hy]
    refine cF_mono hK hh ?_
    have := hK.como _ (SG hy) _ (SG hx)
    simp only at this
    have := nonneg_of_mul_nonneg_right this (sub_pos.mpr hlt)
    linarith
  have zbounds : ∀ x ∈ S, 0 ≤ z x ∧ z x ≤ M := by
    intro x hx
    obtain ⟨x0, xM, w0, w1⟩ := chainx x hx
    rcases x0.lt_or_eq with hp | hp
    swap
    · have : z x = 0 := by rw [hz]; simp [← hp, Ih_zero]
      rw [this]; exact ⟨le_rfl, d.M0⟩
    have y0 : 0 ≤ 1 - φ x := nonneg_of_mul_nonneg_right w0 hp
    have y1 : 0 ≤ φ x := by
      have : x * (1 - φ x) ≤ x * 1 := by rwa [mul_one]
      have := le_of_mul_le_mul_left this hp
      linarith
    have I := Ih_bounds hh x0
    have a := mul_nonneg y1 I.1
    have b : φ x * Ih h x ≤ 1 * x := mul_le_mul (by linarith) I.2 I.1 zero_le_one
    exact ⟨by show 0 ≤ x - φ x * Ih h x; linarith, by show x - φ x * Ih h x ≤ M; linarith⟩
  have φS : ∀ x ∈ S, 0 < x → φ x ∈ Icc (0:ℝ) 1 := by
    intro x hx hp
    obtain ⟨_, _, w0, w1⟩ := chainx x hx
    have y0 : 0 ≤ 1 - φ x := nonneg_of_mul_nonneg_right w0 hp
    have : x * (1 - φ x) ≤ x * 1 := by rwa [mul_one]
    have := le_of_mul_le_mul_left this hp
    exact ⟨by linarith, by linarith⟩
  -- the monotone extension
  set zt : ℝ → ℝ := fun x => sSup (insert 0 (z '' (S ∩ Iic x))) with hzt
  have bdd : ∀ x, ∀ v ∈ insert 0 (z '' (S ∩ Iic x)), v ≤ M := by
    rintro x v (rfl | ⟨y, hy, rfl⟩)
    · exact d.M0
    · exact (zbounds y hy.1).2
  have ztm : Monotone zt := by
    intro a b hab
    exact csSup_le_csSup ⟨M, bdd b⟩ (insert_nonempty _ _)
      (insert_subset_insert (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hab))))
  have zt0 : ∀ x, 0 ≤ zt x := fun x => le_csSup ⟨M, bdd x⟩ (mem_insert _ _)
  have ztM : ∀ x, zt x ≤ M := fun x => csSup_le (insert_nonempty _ _) (bdd x)
  have ztz : ∀ x ∈ S, zt x = z x := by
    intro x hx
    refine le_antisymm (csSup_le (insert_nonempty _ _) ?_)
      (le_csSup ⟨M, bdd x⟩ (mem_insert_of_mem _ ⟨x, ⟨hx, mem_Iic.mpr le_rfl⟩, rfl⟩))
    rintro v (rfl | ⟨y, hy, rfl⟩)
    · exact (zbounds x hx).1
    · exact zmono y hy.1 x hx hy.2
  have aeS : ∀ᵐ ω ∂μ, X ω ∈ S := by
    have : ∀ᵐ x ∂κ, x ∈ S := by
      rw [ae_iff]; exact Snull.1
    exact ae_of_ae_map d.mX.aemeasurable this
  have aeSν : ∀ᵐ x ∂ν, x ∈ S := by
    rw [ae_iff]; exact Snull.2
  have step1 : rho μ f M (Zh X Y h) = ∫ x, zt x ∂ν := by
    rw [← rho_eq_int μ X f hf d.mX ztm d.M0 zt0 ztM]
    unfold rho
    congr 1; funext s; congr 1
    refine measureReal_congr (eventuallyEq_set.mpr ?_)
    filter_upwards [aeS, hY] with ω h1 h2
    show s < Zh X Y h ω ↔ s < zt (X ω)
    rw [ztz _ h1]
    simp only [Zh, hz, h2]
  -- bounded version of φ
  set φ' : ℝ → ℝ := fun x => max 0 (min 1 (φ x)) with hφ'
  have φ'm : Measurable φ' := measurable_const.max (measurable_const.min hφm)
  have φ'0 : ∀ x, 0 ≤ φ' x := fun x => le_max_left _ _
  have φ'1 : ∀ x, φ' x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  set xc : ℝ → ℝ := fun x => max 0 (min M x) with hxc
  have xcm : Monotone xc := fun a b hab => max_le_max le_rfl (min_le_min le_rfl hab)
  have xc0 : ∀ x, 0 ≤ xc x := fun x => le_max_left _ _
  have xcM : ∀ x, xc x ≤ M := fun x => max_le d.M0 (min_le_left _ _)
  have xcS : ∀ x ∈ S, xc x = x := by
    intro x hx
    obtain ⟨a, b, _, _⟩ := chainx x hx
    simp [hxc, min_eq_right b, max_eq_right a]
  have rhoX : rho μ f M X = ∫ x, xc x ∂ν := by
    rw [← rho_eq_int μ X f hf d.mX xcm d.M0 xc0 xcM]
    congr 1
    funext ω
    simp [hxc, min_eq_right (d.XM ω), max_eq_right (d.X0 ω)]
  have ae1 : ∀ᵐ x ∂ν, zt x = xc x - φ' x * Ih h (xc x) := by
    filter_upwards [aeSν] with x hx
    rw [ztz x hx, xcS x hx]
    show x - φ x * Ih h x = x - φ' x * Ih h x
    rcases (chainx x hx).1.lt_or_eq with hp | hp
    · have := φS x hx hp
      simp [hφ', min_eq_right this.2, max_eq_right this.1]
    · simp [← hp, Ih_zero]
  have ixc : Integrable xc ν := by
    refine Integrable.of_bound xcm.measurable.aestronglyMeasurable M
      (Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (xc0 x)]; exact xcM x
  have iI : Integrable (fun x => φ' x * Ih h (xc x)) ν := by
    refine Integrable.of_bound (φ'm.mul ((Ih_cont hh).measurable.comp
      xcm.measurable)).aestronglyMeasurable M (Eventually.of_forall (fun x => ?_))
    have I := Ih_bounds hh (xc0 x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (φ'0 x) I.1)]
    have := mul_le_mul (φ'1 x) (le_trans I.2 (xcM x)) I.1 zero_le_one
    simpa using this
  have step2 : rho μ f M (Zh X Y h) = rho μ f M X - ∫ x, φ' x * Ih h (xc x) ∂ν := by
    rw [step1, integral_congr_ae ae1, integral_sub ixc iI, rhoX]
  -- Fubini
  set F : ℝ → ℝ → ℝ := fun x t => if t < xc x then φ' x * h t else 0 with hF
  have Fm : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_lt measurable_snd (xcm.measurable.comp measurable_fst))
      ((φ'm.comp measurable_fst).mul (hh.1.comp measurable_snd)) measurable_const
  have hvol : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) M)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have Fi : Integrable (Function.uncurry F) (ν.prod (volume.restrict (Ioc 0 M))) := by
    refine Integrable.of_bound Fm.aestronglyMeasurable 1 (Eventually.of_forall (fun p => ?_))
    simp only [Function.uncurry, hF]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (φ'0 _) (hh.2 _).1)]
      exact mul_le_one₀ (φ'1 _) (hh.2 _).1 (hh.2 _).2
    · simp
  have inner : ∀ x, ∫ t in Ioc 0 M, F x t = φ' x * Ih h (xc x) := by
    intro x
    have e : (fun t => F x t) = (Iio (xc x)).indicator (fun t => φ' x * h t) := by
      funext t; simp [hF, indicator_apply]
    rw [e, setIntegral_indicator measurableSet_Iio]
    have : Ioc 0 M ∩ Iio (xc x) = Ioo 0 (xc x) := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, le_trans b.le (xcM x)⟩, b⟩
    rw [this, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (xc0 x)]
    rfl
  have outer : ∀ t ∈ Ioc (0:ℝ) M, ∫ x, F x t ∂ν = h t * ∫ x in Ioi t, φ x ∂ν := by
    intro t ht
    have e : ∀ᵐ x ∂ν, F x t = (Ioi t).indicator (fun x => h t * φ x) x := by
      filter_upwards [aeSν] with x hx
      simp only [hF, indicator_apply, mem_Ioi, xcS x hx]
      split_ifs with c
      · have := φS x hx (lt_trans ht.1 c)
        simp [hφ', min_eq_right this.2, max_eq_right this.1, mul_comm]
      · rfl
    rw [integral_congr_ae e, integral_indicator measurableSet_Ioi, integral_const_mul]
  have fub : ∫ x, φ' x * Ih h (xc x) ∂ν
      = ∫ t in (0:ℝ)..M, h t * ∫ x in Ioi t, φ x ∂ν := by
    simp_rw [← inner]
    rw [integral_integral_swap Fi, intervalIntegral.integral_of_le d.M0]
    exact setIntegral_congr_fun measurableSet_Ioc outer
  -- the function t ↦ ∫_{(t,∞)} φ dν
  have tail_eq : ∀ t, 0 ≤ t → ∫ x in Ioi t, φ x ∂ν = ∫ x in Ioi t, φ' x ∂ν := by
    intro t ht
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [aeSν] with x hx c
    have := φS x hx (lt_of_le_of_lt ht c)
    simp [hφ', min_eq_right this.2, max_eq_right this.1]
  have iφ' : Integrable φ' ν := by
    refine Integrable.of_bound φ'm.aestronglyMeasurable 1 (Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (φ'0 x)]; exact φ'1 x
  have tail_anti : Antitone (fun t => ∫ x in Ioi t, φ' x ∂ν) := fun a b hab =>
    setIntegral_mono_set iφ'.integrableOn (Eventually.of_forall φ'0)
      (Eventually.of_forall (Ioi_subset_Ioi hab))
  have gi : IntervalIntegrable (fun t => (1+r) * g.φ (μ.real {ω | t < X ω})) volume 0 M :=
    ((integrand_anti μ g X).intervalIntegrable).const_mul _
  have ti : IntervalIntegrable (fun t => ∫ x in Ioi t, φ x ∂ν) volume 0 M := by
    refine (tail_anti.intervalIntegrable (μ := volume) (a := 0) (b := M)).congr (fun t ht => ?_)
    rw [uIoc_of_le d.M0] at ht
    exact (tail_eq t ht.1.le).symm
  have mi : IntervalIntegrable (mA μ X r g ν φ) volume 0 M := gi.sub ti
  have mm : Measurable (mA μ X r g ν φ) := by
    refine (measurable_const.mul (integrand_anti μ g X).measurable).sub ?_
    have : StronglyMeasurable (fun p : ℝ × ℝ => if p.1 < p.2 then φ p.2 else 0) :=
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (hφm.comp measurable_snd) measurable_const).stronglyMeasurable
    have h2 := this.integral_prod_right' (ν := ν)
    have e : (fun t => ∫ x in Ioi t, φ x ∂ν)
        = fun t => ∫ x, (if t < x then φ x else 0) ∂ν := by
      funext t
      rw [← integral_indicator measurableSet_Ioi]
      congr 1
    rw [e]; exact h2.measurable
  refine ⟨?_, mi, mm⟩
  have hit : IntervalIntegrable (fun t => h t * ∫ x in Ioi t, φ x ∂ν) volume 0 M := by
    refine intervalIntegrable_iff.mpr (Integrable.mono' (intervalIntegrable_iff.mp ti).norm
      (hh.1.aestronglyMeasurable.mul (intervalIntegrable_iff.mp ti).aestronglyMeasurable)
      (Eventually.of_forall (fun t => ?_)))
    rw [norm_mul, Real.norm_eq_abs (h t), abs_of_nonneg (hh.2 t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hh.2 t).2
  have hig : IntervalIntegrable (fun t => g.φ (μ.real {ω | t < X ω}) * h t) volume 0 M :=
    prem_int μ g hh 0 M
  unfold J
  rw [step2, fub]
  have : ∫ t in (0:ℝ)..M, h t * mA μ X r g ν φ t
      = (1+r) * (∫ t in (0:ℝ)..M, g.φ (μ.real {ω | t < X ω}) * h t)
        - ∫ t in (0:ℝ)..M, h t * ∫ x in Ioi t, φ x ∂ν := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hig.const_mul _) hit]
    congr 1; funext t; unfold mA; ring
  rw [this]; ring

/-- A2(a) with the sign rule and the minimal value. -/
theorem A2_a_sign_rule (d : Data X Y M) (hco : Como μ X (Ww X Y)) (r : ℝ) (f g : Dist)
    (hf : ContinuousOn f.φ (Icc 0 1)) (φ : ℝ → ℝ) (hφm : Measurable φ)
    (hY : ∀ᵐ ω ∂μ, Y ω = φ (X ω))
    (hlc : ∀ x ∈ (μ.map X).support, ContinuousWithinAt φ ((μ.map X).support ∩ Iic x) x) :
    let m := mA μ X r g (nuS μ X f hf).measure φ
    (∀ h, IsMIF h → J μ X Y M r f g h = rho μ f M X + ∫ t in (0:ℝ)..M, h t * m t) ∧
    (∀ hs, IsMIF hs → ((∀ h, IsMIF h → J μ X Y M r f g hs ≤ J μ X Y M r f g h) ↔
      ∀ᵐ t ∂(volume.restrict (Ioc 0 M)), (m t < 0 → hs t = 1) ∧ (0 < m t → hs t = 0))) ∧
    (∃ hs, IsMIF hs ∧ J μ X Y M r f g hs = rho μ f M X + ∫ t in (0:ℝ)..M, min (m t) 0) := by
  intro m
  have z : IsMIF (hconst 0) := hconst_MIF (by norm_num)
  have base := A2_a μ d hco r f g hf φ hφm hY hlc z
  have rep : ∀ h, IsMIF h → J μ X Y M r f g h = rho μ f M X + ∫ t in (0:ℝ)..M, h t * m t :=
    fun h hh => (A2_a μ d hco r f g hf φ hφm hY hlc hh).1
  have s := sign_rule d.M0 m base.2.2 base.2.1 (rho μ f M X) (J μ X Y M r f g) rep
  exact ⟨rep, s.2.1, s.2.2⟩

/-! ### the printed form of the integral, `∫_{(F(t),1]} φ(q(u)) dΠ_f(u)` -/

open ProbabilityTheory in
noncomputable def qX (μ : Measure Ω) (X : Ω → ℝ) (u : ℝ) : ℝ := sInf {x | u ≤ cdf (μ.map X) x}

def PiS (f : Dist) (hf : ContinuousOn f.φ (Icc 0 1)) : StieltjesFunction ℝ where
  toFun u := 1 - f.φ (1 - max 0 (min 1 u))
  mono' := by
    intro a b hab
    have mem : ∀ u : ℝ, 1 - max 0 (min 1 u) ∈ Icc (0:ℝ) 1 := by
      intro u
      have h1 : max 0 (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h0 : (0:ℝ) ≤ max 0 (min 1 u) := le_max_left _ _
      exact ⟨by linarith, by linarith⟩
    have := f.mono (mem b) (mem a) (sub_le_sub_left (max_le_max le_rfl (min_le_min le_rfl hab)) 1)
    simp only; linarith
  right_continuous' := by
    have : Continuous (fun u : ℝ => f.φ (1 - max 0 (min 1 u))) := by
      refine hf.comp_continuous (by fun_prop) (fun u => ?_)
      have h1 : max 0 (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h0 : (0:ℝ) ≤ max 0 (min 1 u) := le_max_left _ _
      exact ⟨by linarith, by linarith⟩
    exact fun u => (continuous_const.sub this).continuousWithinAt

open ProbabilityTheory in
theorem A2_printed_form (d : Data X Y M) (f : Dist) (hf : ContinuousOn f.φ (Icc 0 1))
    (φ : ℝ → ℝ) (hφm : Measurable φ) (t : ℝ) :
    ∫ u in Ioc (cdf (μ.map X) t) 1, φ (qX μ X u) ∂(PiS f hf).measure
      = ∫ x in Ioi t, φ x ∂(nuS μ X f hf).measure := by
  have : IsProbabilityMeasure (μ.map X) :=
    ⟨by rw [Measure.map_apply d.mX MeasurableSet.univ]; simp⟩
  set F := cdf (μ.map X) with hF
  have Fneg : ∀ x < 0, F x = 0 := by
    intro x hx
    rw [hF, cdf_eq_real, measureReal_def, Measure.map_apply d.mX measurableSet_Iic]
    have : X ⁻¹' Iic x = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hx (d.X0 ω)
    simp [this]
  have FM : F M = 1 := by
    rw [hF, cdf_eq_real, measureReal_def, Measure.map_apply d.mX measurableSet_Iic]
    have : X ⁻¹' Iic M = univ := eq_univ_of_forall (fun ω => d.XM ω)
    simp [this]
  have gal : ∀ u ∈ Ioc (0:ℝ) 1, ∀ x, qX μ X u ≤ x ↔ u ≤ F x := by
    intro u hu x
    have ne : {y | u ≤ F y}.Nonempty := ⟨M, show u ≤ F M by rw [FM]; exact hu.2⟩
    have bb : BddBelow {y | u ≤ F y} := by
      refine ⟨0, fun y hy => ?_⟩
      by_contra h
      have := Fneg y (not_le.mp h)
      have : u ≤ F y := hy
      linarith [hu.1]
    constructor
    · intro h
      have key : ∀ y > x, u ≤ F y := by
        intro y hy
        obtain ⟨w, hw, hwy⟩ := exists_lt_of_csInf_lt ne (lt_of_le_of_lt h hy)
        exact le_trans hw (monotone_cdf _ hwy.le)
      have tr : Tendsto F (𝓝[>] x) (𝓝 (F x)) :=
        (F.right_continuous x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      exact ge_of_tendsto tr (eventually_nhdsWithin_of_forall key)
    · intro h
      exact csInf_le bb h
  have qmono : MonotoneOn (qX μ X) (Ioc 0 1) := by
    intro a ha b hb hab
    exact (gal a ha _).mpr (le_trans hab ((gal b hb _).mp le_rfl))
  set P := (PiS f hf).measure.restrict (Ioc 0 1) with hP
  have qm : AEMeasurable (qX μ X) P := aemeasurable_restrict_of_monotoneOn measurableSet_Ioc qmono
  have hPfin : IsFiniteMeasure P :=
    ⟨by rw [hP, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hνp := nu_prob μ X f hf
  have push : Measure.map (qX μ X) P = (nuS μ X f hf).measure := by
    refine Measure.ext_of_Iic _ _ (fun x => ?_)
    rw [Measure.map_apply_of_aemeasurable qm measurableSet_Iic, nu_Iic, hP,
      Measure.restrict_apply' measurableSet_Ioc]
    have e : qX μ X ⁻¹' Iic x ∩ Ioc 0 1 = Ioc 0 (F x) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2.1, (gal u h2 x).mp h1⟩
      · rintro ⟨h1, h2⟩
        have hu : u ∈ Ioc (0:ℝ) 1 := ⟨h1, le_trans h2 (cdf_le_one _ _)⟩
        exact ⟨(gal u hu x).mpr h2, hu⟩
    rw [e, StieltjesFunction.measure_Ioc]
    congr 1
    have a : max 0 (min 1 (F x)) = F x := by
      rw [min_eq_right (cdf_le_one _ _), max_eq_right (cdf_nonneg _ _)]
    have b : max (0:ℝ) (min 1 0) = 0 := by norm_num
    show (1 - f.φ (1 - max 0 (min 1 (F x)))) - (1 - f.φ (1 - max 0 (min 1 0))) = Gm μ X f x
    rw [a, b, sub_zero, f.one, sub_self, sub_zero]
    rfl
  have F0 : 0 ≤ F t := cdf_nonneg _ _
  rw [← push, ← integral_indicator measurableSet_Ioi, integral_map qm
    (hφm.indicator measurableSet_Ioi).aestronglyMeasurable, ← integral_indicator measurableSet_Ioc,
    hP, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext u
  by_cases hu : u ∈ Ioc (0:ℝ) 1
  · have iff : u ∈ Ioc (F t) 1 ↔ qX μ X u ∈ Ioi t := by
      constructor
      · intro h
        exact not_le.mp (fun c => absurd ((gal u hu t).mp c) (not_le.mpr h.1))
      · intro h
        exact ⟨not_le.mp (fun c => absurd ((gal u hu t).mpr c) (not_le.mpr h)), hu.2⟩
    rw [indicator_of_mem hu]
    by_cases h : u ∈ Ioc (F t) 1
    · rw [indicator_of_mem h, indicator_of_mem (iff.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun c => h (iff.mpr c))]
  · rw [indicator_of_notMem hu, indicator_of_notMem (fun c => hu ⟨lt_of_le_of_lt F0 c.1, c.2⟩)]

/-! ### (b): finite support, any distortion -/

noncomputable def mB {n : ℕ} (ν : Measure (Fin n)) (X Y : Fin n → ℝ) (r : ℝ) (f g : Dist)
    (t : ℝ) : ℝ :=
  (1+r) * g.φ (ν.real {k | t < X k})
    - ∑ k : Fin n, if t < X k then Y k * (f.φ (ν.real (Ici k)) - f.φ (ν.real (Ioi k))) else 0

/-- Atoms listed in the lexicographic order (loss ascending, then recovery descending). -/
theorem A2_b {n : ℕ} (ν : Measure (Fin n)) [IsProbabilityMeasure ν] (hp : ∀ k, 0 < ν.real {k})
    {X Y : Fin n → ℝ} {M : ℝ} (d : Data X Y M) (hco : Como ν X (Ww X Y))
    (hX : Monotone X) (hlex : ∀ i j, i < j → X i = X j → Y j ≤ Y i) (r : ℝ) (f g : Dist) :
    let m := mB ν X Y r f g
    (∀ h, IsMIF h → J ν X Y M r f g h = rho ν f M X + ∫ t in (0:ℝ)..M, h t * m t) ∧
    (∀ hs, IsMIF hs → ((∀ h, IsMIF h → J ν X Y M r f g hs ≤ J ν X Y M r f g h) ↔
      ∀ᵐ t ∂(volume.restrict (Ioc 0 M)), (m t < 0 → hs t = 1) ∧ (0 < m t → hs t = 0))) ∧
    (∃ hs, IsMIF hs ∧ J ν X Y M r f g hs = rho ν f M X + ∫ t in (0:ℝ)..M, min (m t) 0) := by
  intro m
  -- the set of atoms is a chain
  set K : Set (ℝ × ℝ) := range (fun k => (X k, Ww X Y k)) with hKd
  have como : ∀ i j, 0 ≤ (X i - X j) * (Ww X Y i - Ww X Y j) := by
    intro i j
    by_contra hc
    have : (ν.prod ν) {(i, j)} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hco)
      rintro z rfl
      exact hc
    rw [← singleton_prod_singleton, Measure.prod_prod] at this
    rcases mul_eq_zero.mp this with h | h
    · exact (hp i).ne' (by simp [measureReal_def, h])
    · exact (hp j).ne' (by simp [measureReal_def, h])
  have hK : Chain K := by
    constructor
    · rintro p ⟨k, rfl⟩
      exact ⟨d.W0 k, d.WX k⟩
    · rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩
      exact como i j
  set w : Fin n → ℝ := fun k => f.φ (ν.real (Ici k)) - f.φ (ν.real (Ioi k)) with hw
  -- rho of a function nondecreasing along the list
  have rhow : ∀ Z : Fin n → ℝ, Monotone Z → (∀ k, 0 ≤ Z k) → (∀ k, Z k ≤ M) →
      rho ν f M Z = ∑ k, w k * Z k := by
    intro Z hZ h0 hM
    set σ : Equiv.Perm (Fin n) := Fin.revPerm with hσ
    have anti : Antitone (Z ∘ σ) := fun a b hab => hZ (Fin.rev_le_rev.mpr hab)
    rw [rho_sorted ν f σ Z d.M0 h0 hM anti]
    refine Fintype.sum_equiv σ _ _ (fun j => ?_)
    congr 1
    have img : ∀ (m : ℕ), m ≤ n → ∑ i ∈ Finset.range m, qs ν σ i
        = ν.real {k : Fin n | n - m ≤ k.val} := by
      intro m hm
      have e : Finset.range m
          = (Finset.univ.filter (fun a : Fin n => a.val < m)).map Fin.valEmbedding := by
        ext i
        simp only [Finset.mem_range, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply]
        constructor
        · intro h; exact ⟨⟨i, lt_of_lt_of_le h hm⟩, h, rfl⟩
        · rintro ⟨a, h, rfl⟩; exact h
      rw [e, sum_val]
      congr 1
      ext k
      simp only [mem_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, hσ,
        Fin.revPerm_apply]
      constructor
      · rintro ⟨a, h, rfl⟩
        rw [Fin.val_rev]; omega
      · intro h
        refine ⟨k.rev, ?_, Fin.rev_rev k⟩
        rw [Fin.val_rev]; omega
    unfold wts
    have jn := j.isLt
    rw [img (j.val+1) (by omega), img j.val (by omega), hw]
    simp only [hσ, Fin.revPerm_apply]
    congr 2
    all_goals first
      | (congr 1; ext k
         simp only [mem_ofPred_eq, mem_Ioi, Fin.lt_def, Fin.val_rev]; omega)
      | (congr 1; ext k
         simp only [mem_ofPred_eq, mem_Ici, Fin.le_def, Fin.val_rev]; omega)
  have rep : ∀ h, IsMIF h → J ν X Y M r f g h = rho ν f M X + ∫ t in (0:ℝ)..M, h t * m t := by
    intro h hh
    have zmono : Monotone (Zh X Y h) := by
      intro i j hij
      rcases hij.lt_or_eq with hlt | heq
      swap
      · rw [heq]
      have val : ∀ k, cF K h (X k + Ww X Y k) = Zh X Y h k := fun k =>
        cF_val hK h (d.X0 k) (mem_insert_of_mem _ ⟨k, rfl⟩)
      rw [← val i, ← val j]
      refine cF_mono hK hh ?_
      have x := hX hij
      refine add_le_add x ?_
      rcases x.lt_or_eq with c | c
      · have := como j i
        have := nonneg_of_mul_nonneg_right this (sub_pos.mpr c)
        linarith
      · unfold Ww
        rw [c]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hlex i j hlt c) 1) (d.X0 j)
    have z0 : ∀ k, 0 ≤ Zh X Y h k := by
      intro k
      unfold Zh
      have I := Ih_bounds hh (d.X0 k)
      have := mul_le_mul (d.Y1 k) I.2 I.1 zero_le_one
      linarith
    have e1 := rhow (Zh X Y h) zmono z0 (Zh_le d hh)
    have e2 := rhow X hX d.X0 d.XM
    have Iint : ∀ k, Ih h (X k) = ∫ t in (0:ℝ)..M, if t < X k then h t else 0 := by
      intro k
      rw [intervalIntegral.integral_of_le d.M0]
      have e : (fun t => if t < X k then h t else 0) = (Iio (X k)).indicator h := by
        funext t; simp [indicator_apply]
      rw [e, setIntegral_indicator measurableSet_Iio]
      have : Ioc 0 M ∩ Iio (X k) = Ioo 0 (X k) := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨⟨a, le_trans b.le (d.XM k)⟩, b⟩
      rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (d.X0 k)]
      rfl
    have iite : ∀ k, IntervalIntegrable (fun t => if t < X k then h t else 0) volume 0 M := by
      intro k
      have e : (fun t => if t < X k then h t else 0) = (Iio (X k)).indicator h := by
        funext t; simp [indicator_apply]
      rw [e]
      exact ⟨(MIF_int hh 0 M).1.indicator measurableSet_Iio,
        (MIF_int hh 0 M).2.indicator measurableSet_Iio⟩
    have isum : IntervalIntegrable
        (fun t => ∑ k, (w k * Y k) * (if t < X k then h t else 0)) volume 0 M := by
      have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := M) Finset.univ
        (f := fun k t => (w k * Y k) * (if t < X k then h t else 0))
        (fun k _ => (iite k).const_mul _)
      simpa [Finset.sum_fn] using this
    have sumI : ∑ k, w k * (Y k * Ih h (X k))
        = ∫ t in (0:ℝ)..M, ∑ k, (w k * Y k) * (if t < X k then h t else 0) := by
      rw [intervalIntegral.integral_finset_sum (fun k _ => (iite k).const_mul _)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [intervalIntegral.integral_const_mul, ← Iint, mul_assoc]
    have e3 : rho ν f M (Zh X Y h) = rho ν f M X - ∑ k, w k * (Y k * Ih h (X k)) := by
      rw [e1, e2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by unfold Zh; ring)
    have hig : IntervalIntegrable (fun t => g.φ (ν.real {k | t < X k}) * h t) volume 0 M :=
      prem_int ν g hh 0 M
    have : ∫ t in (0:ℝ)..M, h t * m t
        = (1+r) * (∫ t in (0:ℝ)..M, g.φ (ν.real {k | t < X k}) * h t)
          - ∫ t in (0:ℝ)..M, ∑ k, (w k * Y k) * (if t < X k then h t else 0) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hig.const_mul _) isum]
      congr 1; funext t
      show h t * mB ν X Y r f g t = _
      unfold mB
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs
        · rw [hw]; ring
        · ring
    unfold J
    rw [e3, sumI, this]; ring
  have mm : Measurable m := by
    show Measurable (mB ν X Y r f g)
    unfold mB
    refine (measurable_const.mul (integrand_anti ν g X).measurable).sub ?_
    refine Finset.measurable_sum _ (fun k _ => ?_)
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have mi : IntervalIntegrable m volume 0 M := by
    show IntervalIntegrable (mB ν X Y r f g) volume 0 M
    unfold mB
    refine (((integrand_anti ν g X).intervalIntegrable).const_mul _).sub ?_
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := M) Finset.univ
      (f := fun k t => if t < X k then Y k * (f.φ (ν.real (Ici k)) - f.φ (ν.real (Ioi k))) else 0)
      (fun k _ => by
        have e : (fun t => if t < X k then Y k * (f.φ (ν.real (Ici k)) - f.φ (ν.real (Ioi k))) else 0)
            = (Iio (X k)).indicator
              (fun _ => Y k * (f.φ (ν.real (Ici k)) - f.φ (ν.real (Ioi k)))) := by
          funext t; simp [indicator_apply]
        rw [e]
        have c : IntervalIntegrable
            (fun _ : ℝ => Y k * (f.φ (ν.real (Ici k)) - f.φ (ν.real (Ioi k)))) volume 0 M :=
          intervalIntegrable_const
        exact ⟨c.1.indicator measurableSet_Iio, c.2.indicator measurableSet_Iio⟩)
    simpa [Finset.sum_fn] using this
  have s := sign_rule d.M0 m mm mi (rho ν f M X) (J ν X Y M r f g) rep
  exact ⟨rep, s.2.1, s.2.2⟩

#print axioms sign_rule
#print axioms A2_a
#print axioms A2_a_sign_rule
#print axioms A2_printed_form
#print axioms A2_b

#print axioms A1_i
#print axioms A1_ii
#print axioms A1_ii'

end InsA
