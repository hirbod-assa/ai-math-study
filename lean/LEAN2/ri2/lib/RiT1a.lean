/-
ri:T1a (Theorem "one invariant pair", APPROACH/claims/ri.tex l.40-52; proof APPROACH/proofs/ri.tex
l.120-160). Raised from SPECIALISED to FULL.

Statement in words. Assume (H): H is continuous and strictly convex on the closed simplex Δ and differentiable
at every point of its relative interior. Let n ≥ 2, i ≠ j. Equivalent:
 (i) {i,j} is invariant; (i') {i,j} is weakly invariant; (ii) there is φ with D_ij H(γ) = φ(γ_i/γ_j) on the
 open simplex; (iii) with σ = γ_i + γ_j there are a continuous strictly convex Φ : [0,1] → ℝ and a function G
 with H(γ) = σ Φ(γ_i/σ) + G(σ, (γ_w)_{w≠i,j}) whenever σ > 0 (and H = G(0,·) where σ = 0).
 The implication (iii) ⇒ (i) holds without differentiability.

Lean (this file imports the module `RiCore` = ri2/lib/RiCore.lean, a verbatim copy, with unused blocks
removed, of PROOF/LEAN/LP-B2/T214_one_pair.lean, the earlier SPECIALISED check; its definitions are used
unchanged):
  * Δ n, S n: closed and open simplex. `D H i j x` = derivative at 0 of t ↦ H(x + t(e_i - e_j)).
  * `Invariant`, `WeakInvariant`: the behavioural definitions of the document (all finite action sets Fin m,
    all interior priors; "weakly": some optimal policy, for non-empty action sets). Policies are finite
    families of (weight, posterior, action), posteriors anywhere in the closed simplex; Optimal = Bayes
    plausible and value-maximal among all such policies, value = expected payoff - (Σ p H(γ) - H(μ)).
  * `RatioForm H i j` = (ii).
  * `PairFormC H i j` = (iii) exactly: Φ strictly convex AND continuous on [0,1], G : ℝ → (Fin n → ℝ) → ℝ
    a function of σ and of `outside i j γ` (γ with coordinates i, j set to 0, i.e. (γ_w)_{w≠i,j}); the
    identity holds on the whole closed simplex; at σ = 0 the first term is 0 (Lean: 0 * Φ(0/0) = 0), so
    H = G(0,·) there. (`RiCore.PairForm` is the same without continuity of Φ.)
  * (H) is `StrictConvexOn ℝ (Δ n) H`, `ContinuousOn H (Δ n)` and `DiffOnS H`: H agrees on the open simplex
    with a function differentiable on an open set containing it. This is differentiability of H at every
    point of the relative interior (restricted to the affine hull): if the restriction is differentiable,
    G := H ∘ P with P the projection onto the hyperplane Σ = 1 along (1,...,1) is such a function.
New Lean material (beyond the earlier check, which assumed C^1 and stopped at the open simplex):
  * `ckOnS1_of_diff`: (H) implies C^1 on the open simplex (the "standard fact" quoted in (H)); via
    `fderiv_dir_continuousOn` (a convex function differentiable on an open set has continuous directional
    derivatives: upper and lower semicontinuity from one-sided slopes).
  * `exists_optimal`: for H continuous and convex on Δ, every decision problem (non-empty action set,
    interior prior) has an optimal policy (merging posteriors by action, Jensen, compactness); this closes
    (i) ⇒ (i').
  * `pairFormC_of_interior`: the boundary-extension step (ii) ⇒ (iii) on the closed simplex, with Φ
    continuous on [0,1] (Φ defined on a reference segment; Lemma riP:ext by a limit along segments to the
    barycentre).
Main theorems: `T1a_full` (the cycle (i) ⇒ (i') ⇒ (ii) ⇒ (iii) ⇒ (i) under (H)), `T1a_iff` (the three
equivalences with (i)), and `LPB2.invariant_of_pairForm` ((iii) ⇒ (i) for ANY H, re-exported as
`iii_imp_i_any`). Differences from the document: none. (The proof remarks "Φ is C^1 with Φ' = φ(t/(1-t)),
G continuous" are not part of the statement and are not checked.)
-/
import RiCore

open Finset Filter Topology

noncomputable section
namespace RiT1a
open LPB2

variable {n : ℕ}

/-- differentiability on the open simplex (relative interior) -/
def DiffOnS (H : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ S n ⊆ U ∧
    ∃ G : (Fin n → ℝ) → ℝ, DifferentiableOn ℝ G U ∧ Set.EqOn H G (S n)

/-- the form (iii) on the closed simplex, with `Φ` continuous and strictly convex on `[0,1]` -/
def PairFormC (H : (Fin n → ℝ) → ℝ) (i j : Fin n) : Prop :=
  ∃ Φ : ℝ → ℝ, ∃ G : ℝ → (Fin n → ℝ) → ℝ, StrictConvexOn ℝ (Set.Icc 0 1) Φ ∧
    ContinuousOn Φ (Set.Icc 0 1) ∧
    ∀ x ∈ Δ n, H x = (x i + x j) * Φ (x i / (x i + x j)) + G (x i + x j) (outside i j x)

/-! ### Part A. Differentiability implies `C^1` on the open simplex -/

lemma line_hasDeriv {G : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ} (hG : DifferentiableAt ℝ G x) :
    HasDerivAt (fun t : ℝ => G (x + t • d)) (fderiv ℝ G x d) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
  have hx0 : x + (0:ℝ) • d = x := by simp
  have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • d) := by rw [hx0]; exact hG.hasFDerivAt
  exact hG0.comp_hasDerivAt (0:ℝ) hline

lemma add_smul_mem_S {x d : Fin n → ℝ} (hx : ∑ w, x w = 1) (hd : ∑ w, d w = 0) {t : ℝ}
    (hpos : ∀ w, 0 < x w + t * d w) : x + t • d ∈ S n := by
  refine ⟨fun w => by simpa using hpos w, ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hd, hx]

lemma line_convex {G : (Fin n → ℝ) → ℝ} (hc : ConvexOn ℝ (S n) G) (x d : Fin n → ℝ) :
    ConvexOn ℝ {t : ℝ | x + t • d ∈ S n} (fun t => G (x + t • d)) := by
  have h := hc.comp_affineMap (AffineMap.lineMap x (x + d))
  have heq : (AffineMap.lineMap x (x + d) : ℝ → (Fin n → ℝ)) = fun t => x + t • d := by
    funext t
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_comm]
  rw [heq] at h
  exact h

lemma slope_right (G : (Fin n → ℝ) → ℝ) (x d : Fin n → ℝ) (t : ℝ) :
    slope (fun s : ℝ => G (x + s • d)) 0 t = (G (x + t • d) - G x) / t := by
  rw [slope_def_field]; simp only [zero_smul, add_zero, sub_zero]

lemma slope_left (G : (Fin n → ℝ) → ℝ) (x d : Fin n → ℝ) (t : ℝ) :
    slope (fun s : ℝ => G (x + s • d)) t 0 = (G (x + t • d) - G x) / t := by
  rw [slope_def_field]; simp only [zero_smul, add_zero]
  by_cases ht : t = 0
  · simp [ht]
  · rw [div_eq_div_iff (by intro h; apply ht; linarith) ht]; ring

/-- A convex function differentiable on an open set containing the open simplex has continuous
directional derivatives (along zero-sum directions) on the open simplex. -/
lemma fderiv_dir_continuousOn {G : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hSU : S n ⊆ U) (hG : DifferentiableOn ℝ G U) (hc : ConvexOn ℝ (S n) G)
    (d : Fin n → ℝ) (hd : ∑ w, d w = 0) :
    ContinuousOn (fun x => fderiv ℝ G x d) (S n) := by
  have hGat : ∀ x ∈ S n, DifferentiableAt ℝ G x :=
    fun x hx => hG.differentiableAt (hU.mem_nhds (hSU hx))
  have hGc : ContinuousOn G U := hG.continuousOn
  have h0mem : ∀ x ∈ S n, (0:ℝ) ∈ {s : ℝ | x + s • d ∈ S n} := fun x hx => by simpa using hx
  have up : ∀ x ∈ S n, ∀ t : ℝ, 0 < t → x + t • d ∈ S n →
      fderiv ℝ G x d ≤ (G (x + t • d) - G x) / t := by
    intro x hx t ht hxt
    have := (line_convex hc x d).le_slope_of_hasDerivAt (h0mem x hx) hxt ht
      (line_hasDeriv (hGat x hx))
    rwa [slope_right] at this
  have low : ∀ x ∈ S n, ∀ t : ℝ, t < 0 → x + t • d ∈ S n →
      (G (x + t • d) - G x) / t ≤ fderiv ℝ G x d := by
    intro x hx t ht hxt
    have := (line_convex hc x d).slope_le_of_hasDerivAt hxt (h0mem x hx) ht
      (line_hasDeriv (hGat x hx))
    rwa [slope_left] at this
  -- continuity of a difference quotient in the base point, and stability of the segment end
  have qcont : ∀ x0 ∈ S n, ∀ t : ℝ, x0 + t • d ∈ S n →
      ContinuousAt (fun x => (G (x + t • d) - G x) / t) x0 := by
    intro x0 hx0 t h2
    have hcA : ContinuousAt (fun x => G (x + t • d)) x0 :=
      ContinuousAt.comp (f := fun x => x + t • d)
        (hGc.continuousAt (hU.mem_nhds (hSU h2))) (continuous_id.add continuous_const).continuousAt
    have hcB : ContinuousAt G x0 := hGc.continuousAt (hU.mem_nhds (hSU hx0))
    exact (hcA.sub hcB).div_const t
  have evS : ∀ x0 ∈ S n, ∀ t : ℝ, x0 + t • d ∈ S n → ∀ᶠ x in 𝓝[S n] x0, x + t • d ∈ S n := by
    intro x0 _ t h2
    have : ∀ w, ∀ᶠ x in 𝓝 x0, 0 < x w + t * d w := by
      intro w
      have hc : Continuous (fun x : Fin n → ℝ => x w + t * d w) := by fun_prop
      have h0 : 0 < x0 w + t * d w := by simpa using h2.1 w
      exact hc.continuousAt.eventually (lt_mem_nhds h0)
    filter_upwards [nhdsWithin_le_nhds (Filter.eventually_all.mpr this), self_mem_nhdsWithin]
      with x hx hxS
    exact add_smul_mem_S hxS.2 hd hx
  intro x0 hx0
  have hD0 := line_hasDeriv (d := d) (hGat x0 hx0)
  rw [ContinuousWithinAt]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hlim := hD0.tendsto_slope_zero_left
    have e1 : ∀ᶠ t in 𝓝[<] (0:ℝ),
        a < t⁻¹ • ((fun s : ℝ => G (x0 + s • d)) (0 + t) - (fun s : ℝ => G (x0 + s • d)) 0) :=
      hlim (lt_mem_nhds ha)
    have e2 : ∀ᶠ t in 𝓝[<] (0:ℝ), x0 + t • d ∈ S n :=
      (mem_S_line hx0 d hd).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] at h1
    have ht' : t < 0 := ht
    filter_upwards [nhdsWithin_le_nhds ((qcont x0 hx0 t h2).eventually (lt_mem_nhds h1)),
      evS x0 hx0 t h2, self_mem_nhdsWithin] with x hx1 hx2 hxS
    exact lt_of_lt_of_le hx1 (low x hxS t ht' hx2)
  · have hlim := hD0.tendsto_slope_zero_right
    have e1 : ∀ᶠ t in 𝓝[>] (0:ℝ),
        t⁻¹ • ((fun s : ℝ => G (x0 + s • d)) (0 + t) - (fun s : ℝ => G (x0 + s • d)) 0) < a :=
      hlim (gt_mem_nhds ha)
    have e2 : ∀ᶠ t in 𝓝[>] (0:ℝ), x0 + t • d ∈ S n :=
      (mem_S_line hx0 d hd).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] at h1
    have ht' : 0 < t := ht
    filter_upwards [nhdsWithin_le_nhds ((qcont x0 hx0 t h2).eventually (gt_mem_nhds h1)),
      evS x0 hx0 t h2, self_mem_nhdsWithin] with x hx1 hx2 hxS
    exact lt_of_le_of_lt (up x hxS t ht' hx2) hx1

/-- projection onto the hyperplane `Σ = 1` along `(1,…,1)` -/
def Pj (n : ℕ) (z : Fin n → ℝ) : Fin n → ℝ := fun w => z w + (1 - ∑ v, z v) / n

/-- its linear part -/
def Lj (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
  { toFun := fun y w => y w - (∑ v, y v) / n
    map_add' := by intro y y'; funext w; simp [Finset.sum_add_distrib]; ring
    map_smul' := by
      intro c y; funext w
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← Finset.mul_sum]; ring }

lemma Lj_apply (y : Fin n → ℝ) (w : Fin n) : Lj n y w = y w - (∑ v, y v) / n := rfl

lemma Pj_eq : Pj n = fun z => Lj n z + fun _ => 1 / (n:ℝ) := by
  funext z w; simp only [Pj, Lj_apply, Pi.add_apply]; ring

lemma sum_Pj (hn : 0 < n) (z : Fin n → ℝ) : ∑ w, Pj n z w = 1 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Pj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp; ring

lemma sum_Lj (hn : 0 < n) (y : Fin n → ℝ) : ∑ w, Lj n y w = 0 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Lj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp; ring

lemma Pj_of_sum {z : Fin n → ℝ} (h : ∑ w, z w = 1) : Pj n z = z := by
  funext w; simp [Pj, h]

/-- **(H) implies `C^1` on the open simplex.** -/
theorem ckOnS1_of_diff (hn : 0 < n) {H : (Fin n → ℝ) → ℝ} (hconv : ConvexOn ℝ (Δ n) H)
    (hd : DiffOnS H) : CkOnS 1 H := by
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hd
  have hGc : ConvexOn ℝ (S n) G :=
    (hconv.subset (fun x hx => S_sub_Δ hx) (convex_S n)).congr hHG
  set U' := Pj n ⁻¹' {x | ∀ w, 0 < x w} with hU'def
  have hPc : Continuous (Pj n) := by rw [Pj_eq]; fun_prop
  have hU' : IsOpen U' := by
    apply IsOpen.preimage hPc
    have : {x : Fin n → ℝ | ∀ w, 0 < x w} = ⋂ w, {x | 0 < x w} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite (fun w => isOpen_lt continuous_const (continuous_apply w))
  have hPS : ∀ z ∈ U', Pj n z ∈ S n := fun z hz => ⟨hz, sum_Pj hn z⟩
  refine ⟨U', hU', fun x hx => ?_, G ∘ Pj n, ?_, fun x hx => ?_⟩
  · show ∀ w, 0 < Pj n x w
    rw [Pj_of_sum hx.2]; exact hx.1
  · have hPd : ∀ z, HasFDerivAt (Pj n) (Lj n) z := by
      intro z; rw [Pj_eq]; exact (Lj n).hasFDerivAt.add_const _
    have hdiff : ∀ z ∈ U', HasFDerivAt (G ∘ Pj n) ((fderiv ℝ G (Pj n z)).comp (Lj n)) z := by
      intro z hz
      have hGd : DifferentiableAt ℝ G (Pj n z) := hG.differentiableAt (hU.mem_nhds (hSU (hPS z hz)))
      exact hGd.hasFDerivAt.comp z (hPd z)
    have h1 : ((1:ℕ) : WithTop ℕ∞) = 0 + 1 := by norm_num
    rw [h1, contDiffOn_succ_iff_fderiv_of_isOpen hU']
    refine ⟨fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    have hcongr : Set.EqOn (fun z => (fderiv ℝ G (Pj n z)).comp (Lj n)) (fderiv ℝ (G ∘ Pj n)) U' :=
      fun z hz => (hdiff z hz).fderiv.symm
    refine ContinuousOn.congr ?_ hcongr.symm
    rw [continuousOn_clm_apply]
    intro y
    have hcont := fderiv_dir_continuousOn hU hSU hG hGc (Lj n y) (sum_Lj hn y)
    exact hcont.comp hPc.continuousOn (fun z hz => hPS z hz)
  · show H x = G (Pj n x)
    rw [Pj_of_sum hx.2]; exact hHG hx

/-! ### Part B. Existence of optimal policies -/

section existence
variable {m : ℕ}

/-- canonical policy with one atom per action -/
def canonP (q : Fin m → ℝ) (X : Fin m → Fin n → ℝ) : Policy n m := ⟨m, q, X, id⟩

/-- the compact set of one-atom-per-action feasible policies -/
def Cset (μ : Fin n → ℝ) : Set ((Fin m → ℝ) × (Fin m → Fin n → ℝ)) :=
  {qX | (∀ a, 0 ≤ qX.1 a) ∧ ∑ a, qX.1 a = 1 ∧ (∀ a, qX.2 a ∈ Δ n) ∧ ∑ a, qX.1 a • qX.2 a = μ}

lemma Δ_eq (n : ℕ) : Δ n = stdSimplex ℝ (Fin n) := rfl

lemma Cset_compact (μ : Fin n → ℝ) : IsCompact (Cset (m := m) μ) := by
  have hΔc : IsCompact (Δ n) := by rw [Δ_eq]; exact isCompact_stdSimplex ℝ (Fin n)
  have h1 : IsCompact ((stdSimplex ℝ (Fin m)) ×ˢ (Set.pi Set.univ (fun _ : Fin m => Δ n))) :=
    IsCompact.prod (isCompact_stdSimplex ℝ (Fin m)) (isCompact_univ_pi (fun _ => hΔc))
  have h2 : IsClosed {qX : (Fin m → ℝ) × (Fin m → Fin n → ℝ) | ∑ a, qX.1 a • qX.2 a = μ} :=
    isClosed_eq (by fun_prop) continuous_const
  have heq : Cset (m := m) μ = ((stdSimplex ℝ (Fin m)) ×ˢ (Set.pi Set.univ (fun _ : Fin m => Δ n))) ∩
      {qX | ∑ a, qX.1 a • qX.2 a = μ} := by
    ext qX
    simp only [Cset, stdSimplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_pi,
      Set.mem_univ, true_implies]
    tauto
  rw [heq]; exact h1.inter_right h2

lemma sum_ite_act {K : ℕ} (act : Fin K → Fin m) (f : Fin K → ℝ) :
    ∑ a, ∑ k, (if act k = a then f k else 0) = ∑ k, f k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp

lemma dot_sum_left {K : ℕ} (c : Fin K → ℝ) (y : Fin K → Fin n → ℝ) (g : Fin n → ℝ) :
    dot (∑ k, c k • y k) g = ∑ k, c k * dot (y k) g := by
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun w _ => by ring))

/-- merging: every feasible policy is weakly improved by a one-atom-per-action policy -/
lemma merge {H : (Fin n → ℝ) → ℝ} (hconv : ConvexOn ℝ (Δ n) H) {μ : Fin n → ℝ} (hμ : μ ∈ Δ n)
    (u : Fin m → Fin n → ℝ) {π : Policy n m} (hπ : Feasible μ π) :
    ∃ qX ∈ Cset (m := m) μ, val H μ u π ≤ val H μ u (canonP qX.1 qX.2) := by
  classical
  set q : Fin m → ℝ := fun a => ∑ k, if π.act k = a then π.p k else 0 with hq
  set Y : Fin m → Fin n → ℝ := fun a => ∑ k, if π.act k = a then π.p k • π.γ k else 0 with hY
  set X : Fin m → Fin n → ℝ := fun a => if q a = 0 then μ else (q a)⁻¹ • Y a with hX
  have hp := hπ.1
  have hq0 : ∀ a, 0 ≤ q a := fun a => Finset.sum_nonneg (fun k _ => by split_ifs <;> simp [hp k])
  -- if `q a = 0` then every atom with action `a` has weight `0`
  have hz : ∀ a, q a = 0 → ∀ k, π.act k = a → π.p k = 0 := by
    intro a ha k hk
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ (if π.act l = a then π.p l else 0) :=
      fun l _ => by split_ifs <;> simp [hp l]
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp ha k (Finset.mem_univ _)
    simpa [hk] using this
  have hY0 : ∀ a, q a = 0 → Y a = 0 := by
    intro a ha
    simp only [hY]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    split_ifs with hk
    · rw [hz a ha k hk, zero_smul]
    · rfl
  have hqX : ∀ a, q a • X a = Y a := by
    intro a
    simp only [hX]
    split_ifs with ha
    · rw [ha, zero_smul, hY0 a ha]
    · rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  have hYsum : ∑ a, Y a = μ := by
    rw [← hπ.2.2.2]
    funext w
    simp only [hY, Finset.sum_apply]
    rw [← sum_ite_act π.act (fun k => (π.p k • π.γ k) w)]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun k _ => ?_))
    split_ifs <;> simp
  have hXΔ : ∀ a, X a ∈ Δ n := by
    intro a
    simp only [hX]
    split_ifs with ha
    · exact hμ
    · have hqpos : 0 < q a := lt_of_le_of_ne (hq0 a) (Ne.symm ha)
      refine ⟨fun w => ?_, ?_⟩
      · simp only [hY, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        refine mul_nonneg (inv_nonneg.mpr hqpos.le) (Finset.sum_nonneg (fun k _ => ?_))
        split_ifs
        · exact mul_nonneg (hp k) ((hπ.2.2.1 k).1 w)
        · simp
      · simp only [hY, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ k, (∑ w, (if π.act k = a then π.p k • π.γ k else 0) w) =
            (if π.act k = a then π.p k else 0) := by
          intro k
          split_ifs
          · simp [← Finset.mul_sum, (hπ.2.2.1 k).2]
          · simp
        simp only [this]
        have hqa : (∑ x, if π.act x = a then π.p x else 0) = q a := rfl
        rw [hqa]; field_simp
  refine ⟨(q, X), ⟨hq0, ?_, hXΔ, ?_⟩, ?_⟩
  · show ∑ a, q a = 1
    simp only [hq]; rw [sum_ite_act]; exact hπ.2.1
  · show ∑ a, q a • X a = μ
    simp only [hqX]; exact hYsum
  · -- payoff and cost comparison
    have hpay : ∀ a, q a * dot (X a) (u a) = ∑ k, if π.act k = a then π.p k * dot (π.γ k) (u a) else 0 := by
      intro a
      have h1 : q a * dot (X a) (u a) = dot (q a • X a) (u a) := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => by ring)
      rw [h1, hqX a]
      simp only [hY]
      have h2 : (∑ k, if π.act k = a then π.p k • π.γ k else 0) =
          ∑ k, (if π.act k = a then π.p k else 0) • π.γ k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs <;> simp
      rw [h2, dot_sum_left]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs <;> simp
    have hcost : ∀ a, q a * H (X a) ≤ ∑ k, if π.act k = a then π.p k * H (π.γ k) else 0 := by
      intro a
      by_cases ha : q a = 0
      · rw [ha, zero_mul]
        refine le_of_eq (Finset.sum_eq_zero (fun k _ => ?_)).symm
        split_ifs with hk
        · rw [hz a ha k hk, zero_mul]
        · rfl
      · have hqpos : 0 < q a := lt_of_le_of_ne (hq0 a) (Ne.symm ha)
        set wt : Fin π.K → ℝ := fun k => if π.act k = a then π.p k / q a else 0 with hwt
        have hw0 : ∀ k ∈ Finset.univ, 0 ≤ wt k := fun k _ => by
          simp only [hwt]; split_ifs
          · exact div_nonneg (hp k) hqpos.le
          · exact le_refl 0
        have hw1 : ∑ k ∈ Finset.univ, wt k = 1 := by
          simp only [hwt]
          have : ∀ k, (if π.act k = a then π.p k / q a else 0) =
              (if π.act k = a then π.p k else 0) / q a := fun k => by split_ifs <;> simp
          simp only [this, ← Finset.sum_div]
          have hqa : (∑ x, if π.act x = a then π.p x else 0) = q a := rfl
          rw [hqa]; field_simp
        have hXw : X a = ∑ k ∈ Finset.univ, wt k • π.γ k := by
          simp only [hX, if_neg ha, hY, Finset.smul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [hwt]
          split_ifs
          · rw [smul_smul]; congr 1; field_simp
          · simp
        have hJ := hconv.map_sum_le hw0 hw1 (fun k _ => hπ.2.2.1 k)
        rw [← hXw] at hJ
        have : q a * ∑ k ∈ Finset.univ, wt k • H (π.γ k) =
            ∑ k, if π.act k = a then π.p k * H (π.γ k) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [hwt, smul_eq_mul]
          split_ifs
          · field_simp
          · simp
        rw [← this]
        exact mul_le_mul_of_nonneg_left hJ hqpos.le
    have hP1 : ∑ k, π.p k * dot (π.γ k) (u (π.act k)) = ∑ a, q a * dot (X a) (u a) := by
      simp only [hpay]
      rw [← sum_ite_act π.act (fun k => π.p k * dot (π.γ k) (u (π.act k)))]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun k _ => ?_))
      split_ifs with hk
      · rw [hk]
      · rfl
    have hP2 : ∑ a, q a * H (X a) ≤ ∑ k, π.p k * H (π.γ k) := by
      calc ∑ a, q a * H (X a) ≤ ∑ a, ∑ k, (if π.act k = a then π.p k * H (π.γ k) else 0) :=
            Finset.sum_le_sum (fun a _ => hcost a)
        _ = _ := sum_ite_act π.act _
    show LPB2.val H μ u π ≤ ∑ k, q k * dot (X k) (u k) - (∑ k, q k * H (X k) - H μ)
    unfold LPB2.val
    linarith

/-- **Existence of optimal policies** for a continuous convex generator (supplement Lemma riP:foc(i)). -/
theorem exists_optimal {H : (Fin n → ℝ) → ℝ} (hconv : ConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) (hm : 0 < m) {μ : Fin n → ℝ} (hμ : μ ∈ S n)
    (u : Fin m → Fin n → ℝ) : ∃ π : Policy n m, Optimal H μ u π := by
  classical
  have hμΔ : μ ∈ Δ n := S_sub_Δ hμ
  set a0 : Fin m := ⟨0, hm⟩
  have hne : (Cset (m := m) μ).Nonempty := by
    refine ⟨(fun a => if a = a0 then 1 else 0, fun _ => μ), fun a => ?_, ?_, fun _ => hμΔ, ?_⟩
    · show 0 ≤ (if a = a0 then (1:ℝ) else 0); split_ifs <;> norm_num
    · show ∑ a, (if a = a0 then (1:ℝ) else 0) = 1; simp
    · show ∑ a, (if a = a0 then (1:ℝ) else 0) • μ = μ; simp
  set V : (Fin m → ℝ) × (Fin m → Fin n → ℝ) → ℝ := fun qX => val H μ u (canonP qX.1 qX.2) with hV
  have hVc : ContinuousOn V (Cset μ) := by
    have hH : ∀ a : Fin m, ContinuousOn (fun qX : (Fin m → ℝ) × (Fin m → Fin n → ℝ) => H (qX.2 a))
        (Cset μ) := fun a =>
      hcont.comp (by fun_prop) (fun qX hqX => hqX.2.2.1 a)
    have e : V = fun qX => ∑ a, qX.1 a * dot (qX.2 a) (u a) - (∑ a, qX.1 a * H (qX.2 a) - H μ) := rfl
    rw [e]
    refine ContinuousOn.sub ?_ (ContinuousOn.sub ?_ continuousOn_const)
    · exact (continuous_finsetSum _ (fun a _ => by unfold dot; fun_prop)).continuousOn
    · exact continuousOn_finsetSum _ (fun a _ => (by fun_prop : Continuous
        (fun qX : (Fin m → ℝ) × (Fin m → Fin n → ℝ) => qX.1 a)).continuousOn.mul (hH a))
  obtain ⟨qX, hqX, hmax⟩ := (Cset_compact μ).exists_isMaxOn hne hVc
  refine ⟨canonP qX.1 qX.2, hqX, fun π' hπ' => ?_⟩
  obtain ⟨qX', hqX', hle⟩ := merge hconv hμΔ u hπ'
  exact hle.trans (hmax hqX')

/-- (i) ⇒ (i′) -/
theorem weak_of_inv {H : (Fin n → ℝ) → ℝ} (hconv : ConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) {i j : Fin n} (h : Invariant H i j) : WeakInvariant H i j := by
  intro m hm μ u hμ hu
  obtain ⟨π, hπ⟩ := exists_optimal hconv hcont hm hμ u
  exact ⟨π, hπ, h m μ u π hμ hu hπ⟩

end existence

/-! ### Part C. The boundary extension (ii) ⇒ (iii) on the closed simplex -/

/-- the remainder `R = H - σ Φ(γ_i/σ)` -/
def Rem (H : (Fin n → ℝ) → ℝ) (Φ : ℝ → ℝ) (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  H x - (x i + x j) * Φ (x i / (x i + x j))

/-- the segment from `x` towards the barycentre `c` -/
def seg (c x : Fin n → ℝ) (s : ℝ) : Fin n → ℝ := x + s • (c - x)

lemma seg_mem_S {c x : Fin n → ℝ} (hc : c ∈ S n) (hx : x ∈ Δ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    seg c x s ∈ S n := by
  refine ⟨fun w => ?_, ?_⟩
  · simp only [seg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have := hc.1 w; have := hx.1 w
    nlinarith
  · simp only [seg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hc.2, hx.2]
    ring

lemma seg_mem_Δ {c x : Fin n → ℝ} (hc : c ∈ S n) (hx : x ∈ Δ n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    seg c x s ∈ Δ n := by
  rcases hs0.lt_or_eq with h | h
  · exact S_sub_Δ (seg_mem_S hc hx h hs1)
  · rw [← h]; simpa [seg] using hx

lemma seg_cont (c x : Fin n → ℝ) : Continuous (seg c x) := by unfold seg; fun_prop

theorem pairFormC_of_interior {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) {i j : Fin n} (hij : i ≠ j)
    (hint : PairForm H i j (Set.Ioo 0 1) (S n)) : PairFormC H i j := by
  classical
  obtain ⟨Φ0, G0, -, hH0⟩ := hint
  have hn : 0 < n := Fin.pos i
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  -- the barycentre and the reference segment
  set c : Fin n → ℝ := fun _ => 1 / (n:ℝ) with hcdef
  have hcS : c ∈ S n := by
    refine ⟨fun w => by simp [hcdef, hn'], ?_⟩
    simp only [hcdef, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  set σ0 := c i + c j with hσ0
  have hσ0pos : 0 < σ0 := add_pos (hcS.1 i) (hcS.1 j)
  set A : ℝ → (Fin n → ℝ) := fun t => c + (t * σ0 - c i) • e i j with hA
  have hAi : ∀ t, A t i = t * σ0 := fun t => by simp [hA, e_i i j hij]
  have hAj : ∀ t, A t j = (1 - t) * σ0 := fun t => by simp [hA, e_j i j hij, hσ0]; ring
  have hAo : ∀ t w, w ≠ i → w ≠ j → A t w = c w := fun t w hi hj => by simp [hA, e_o hi hj]
  have hAsum : ∀ t, ∑ w, A t w = 1 := fun t => by
    simp only [hA, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_e, mul_zero, add_zero]
    exact hcS.2
  have hAΔ : ∀ t ∈ Set.Icc (0:ℝ) 1, A t ∈ Δ n := by
    intro t ht
    refine ⟨fun w => ?_, hAsum t⟩
    by_cases hi : w = i
    · subst hi; rw [hAi]; exact mul_nonneg ht.1 hσ0pos.le
    · by_cases hj : w = j
      · subst hj; rw [hAj]; exact mul_nonneg (by linarith [ht.2]) hσ0pos.le
      · rw [hAo t w hi hj]; exact (hcS.1 w).le
  have hAS : ∀ t ∈ Set.Ioo (0:ℝ) 1, A t ∈ S n := by
    intro t ht
    refine ⟨fun w => ?_, hAsum t⟩
    by_cases hi : w = i
    · subst hi; rw [hAi]; exact mul_pos ht.1 hσ0pos
    · by_cases hj : w = j
      · subst hj; rw [hAj]; exact mul_pos (by linarith [ht.2]) hσ0pos
      · rw [hAo t w hi hj]; exact hcS.1 w
  have hAc : Continuous A := by rw [hA]; fun_prop
  -- Φ on the reference segment
  set Φ : ℝ → ℝ := fun t => H (A t) / σ0 with hΦ
  have hΦc : ContinuousOn Φ (Set.Icc 0 1) :=
    (hcont.comp hAc.continuousOn (fun t ht => hAΔ t ht)).div_const σ0
  have hΦsc : StrictConvexOn ℝ (Set.Icc 0 1) Φ := by
    refine ⟨convex_Icc 0 1, fun s hs t ht hst a b ha hb hab => ?_⟩
    have hAff : A (a * s + b * t) = a • A s + b • A t := by
      funext w
      simp only [hA, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      have : a = 1 - b := by linarith
      subst this; ring
    have hne : A s ≠ A t := by
      intro h
      have := congrFun h i
      rw [hAi, hAi] at this
      exact hst (mul_right_cancel₀ hσ0pos.ne' this)
    have := hconv.2 (hAΔ s hs) (hAΔ t ht) hne ha hb hab
    simp only [hΦ, smul_eq_mul]
    rw [hAff]
    rw [div_lt_iff₀ hσ0pos]
    have e : (a * (H (A s) / σ0) + b * (H (A t) / σ0)) * σ0 = a * H (A s) + b * H (A t) := by
      field_simp
    rw [e]
    simpa [smul_eq_mul] using this
  -- relation with the interior form
  have hΦ0 : ∀ t ∈ Set.Ioo (0:ℝ) 1, Φ t = Φ0 t + G0 σ0 (outside i j c) / σ0 := by
    intro t ht
    have h1 := hH0 (A t) (hAS t ht)
    have hs : A t i + A t j = σ0 := by rw [hAi, hAj]; ring
    have hr : A t i / (A t i + A t j) = t := by rw [hs, hAi]; field_simp
    have ho : outside i j (A t) = outside i j c := outside_add_e i j c _
    rw [hr, hs, ho] at h1
    simp only [hΦ, h1]
    field_simp
  have hRS : ∀ x ∈ S n, Rem H Φ i j x = G0 (x i + x j) (outside i j x) -
      (x i + x j) * (G0 σ0 (outside i j c) / σ0) := by
    intro x hx
    have hσ : 0 < x i + x j := add_pos (hx.1 i) (hx.1 j)
    have ht : x i / (x i + x j) ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨div_pos (hx.1 i) hσ, (div_lt_one hσ).mpr (by linarith [hx.1 j])⟩
    simp only [Rem, hΦ0 _ ht, hH0 x hx]
    ring
  -- the remainder along a segment to the barycentre converges to its value
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hΦc
  have hlim : ∀ x ∈ Δ n, Tendsto (fun s => Rem H Φ i j (seg c x s)) (𝓝[>] 0) (𝓝 (Rem H Φ i j x)) := by
    intro x hx
    have hseg0 : seg c x 0 = x := by simp [seg]
    have hT : Tendsto (seg c x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      have := ((seg_cont c x).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [hseg0] at this
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioo (0:ℝ) 1 :=
      Ioo_mem_nhdsGT (by norm_num)
    have hTΔ : Tendsto (seg c x) (𝓝[>] (0:ℝ)) (𝓝[Δ n] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hT, hev.mono (fun s hs => seg_mem_Δ hcS hx hs.1.le hs.2.le)⟩
    have hHlim : Tendsto (fun s => H (seg c x s)) (𝓝[>] 0) (𝓝 (H x)) :=
      (hcont x hx).tendsto.comp hTΔ
    have hσlim : Tendsto (fun s => seg c x s i + seg c x s j) (𝓝[>] 0) (𝓝 (x i + x j)) :=
      ((continuous_apply i).continuousAt.tendsto.comp hT).add
        ((continuous_apply j).continuousAt.tendsto.comp hT)
    have hratio_mem : ∀ y ∈ Δ n, y i / (y i + y j) ∈ Set.Icc (0:ℝ) 1 := by
      intro y hy
      refine ⟨div_nonneg (hy.1 i) (add_nonneg (hy.1 i) (hy.1 j)), ?_⟩
      rcases (add_nonneg (hy.1 i) (hy.1 j)).lt_or_eq with h | h
      · exact (div_le_one h).mpr (by linarith [hy.1 j])
      · rw [← h, div_zero]; norm_num
    have hsecond : Tendsto (fun s => (seg c x s i + seg c x s j) *
        Φ (seg c x s i / (seg c x s i + seg c x s j))) (𝓝[>] 0)
        (𝓝 ((x i + x j) * Φ (x i / (x i + x j)))) := by
      rcases (add_nonneg (hx.1 i) (hx.1 j)).lt_or_eq with hσ | hσ
      · have hr : Tendsto (fun s => seg c x s i / (seg c x s i + seg c x s j)) (𝓝[>] 0)
            (𝓝[Set.Icc 0 1] (x i / (x i + x j))) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev.mono (fun s hs =>
            hratio_mem _ (seg_mem_Δ hcS hx hs.1.le hs.2.le))⟩
          exact (((continuous_apply i).continuousAt.tendsto.comp hT)).div hσlim hσ.ne'
        exact hσlim.mul ((hΦc _ (hratio_mem x hx)).tendsto.comp hr)
      · rw [← hσ, zero_mul]
        rw [← hσ] at hσlim
        refine squeeze_zero_norm' ?_ (hσlim.mul_const M |>.trans (by rw [zero_mul]))
        filter_upwards [hev] with s hs
        have hyΔ := seg_mem_Δ hcS hx hs.1.le hs.2.le
        have hσnn : 0 ≤ seg c x s i + seg c x s j := add_nonneg (hyΔ.1 i) (hyΔ.1 j)
        rw [norm_mul, Real.norm_of_nonneg hσnn]
        exact mul_le_mul_of_nonneg_left (hM _ (hratio_mem _ hyΔ)) hσnn
    exact hHlim.sub hsecond
  -- equal fibres give equal remainders
  have hfib : ∀ x ∈ Δ n, ∀ y ∈ Δ n, x i + x j = y i + y j → outside i j x = outside i j y →
      Rem H Φ i j x = Rem H Φ i j y := by
    intro x hx y hy hsig ho
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), Rem H Φ i j (seg c x s) = Rem H Φ i j (seg c y s) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
      rw [hRS _ (seg_mem_S hcS hx hs.1 hs.2.le), hRS _ (seg_mem_S hcS hy hs.1 hs.2.le)]
      have h1 : seg c x s i + seg c x s j = seg c y s i + seg c y s j := by
        simp only [seg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (1 - s) * hsig
      have h2 : outside i j (seg c x s) = outside i j (seg c y s) := by
        funext w
        simp only [outside, seg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        split_ifs with hw
        · rfl
        · have := congrFun ho w
          simp only [outside, if_neg hw] at this
          rw [this]
      rw [h1, h2]
    exact tendsto_nhds_unique (hlim x hx) ((hlim y hy).congr' (hev.mono fun s h => h.symm))
  -- the function `G`
  set G : ℝ → (Fin n → ℝ) → ℝ := fun s o =>
    if h : ∃ y ∈ Δ n, y i + y j = s ∧ outside i j y = o then Rem H Φ i j (Classical.choose h) else 0
    with hG
  refine ⟨Φ, G, hΦsc, hΦc, fun x hx => ?_⟩
  have hex : ∃ y ∈ Δ n, y i + y j = x i + x j ∧ outside i j y = outside i j x := ⟨x, hx, rfl, rfl⟩
  have hGx : G (x i + x j) (outside i j x) = Rem H Φ i j x := by
    simp only [hG, dif_pos hex]
    obtain ⟨hyΔ, hys, hyo⟩ := Classical.choose_spec hex
    exact hfib _ hyΔ x hx hys hyo
  rw [hGx, Rem]; ring

/-! ### Assembly -/

/-- **Theorem ri:T1a**, the full cycle under (H). -/
theorem T1a_full {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) (hdiff : DiffOnS H) {i j : Fin n} (hij : i ≠ j) :
    (Invariant H i j → WeakInvariant H i j) ∧ (WeakInvariant H i j → RatioForm H i j) ∧
    (RatioForm H i j → PairFormC H i j) ∧ (PairFormC H i j → Invariant H i j) := by
  have hreg : CkOnS 1 H := ckOnS1_of_diff (Fin.pos i) hconv.convexOn hdiff
  obtain ⟨-, h2, h3, -⟩ := T214 hconv hreg hij
  refine ⟨weak_of_inv hconv.convexOn hcont, h2, fun h => pairFormC_of_interior hconv hcont hij (h3 h),
    fun ⟨Φ, G, hΦ, _, hH⟩ => invariant_of_pairForm hij ⟨Φ, G, hΦ, hH⟩⟩

/-- **Theorem ri:T1a**, as equivalences: (i) ⇔ (i′), (i) ⇔ (ii), (i) ⇔ (iii). -/
theorem T1a_iff {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) (hdiff : DiffOnS H) {i j : Fin n} (hij : i ≠ j) :
    (Invariant H i j ↔ WeakInvariant H i j) ∧ (Invariant H i j ↔ RatioForm H i j) ∧
    (Invariant H i j ↔ PairFormC H i j) := by
  obtain ⟨a, b, c, d⟩ := T1a_full hconv hcont hdiff hij
  exact ⟨⟨a, fun h => d (c (b h))⟩, ⟨fun h => b (a h), fun h => d (c h)⟩,
    ⟨fun h => c (b (a h)), d⟩⟩

/-- (iii) ⇒ (i) for every `H` (no continuity, convexity or differentiability of `H`). -/
theorem iii_imp_i_any {H : (Fin n → ℝ) → ℝ} {i j : Fin n} (hij : i ≠ j)
    (hF : PairForm H i j (Set.Icc 0 1) (Δ n)) : Invariant H i j :=
  invariant_of_pairForm hij hF

end RiT1a

#print axioms RiT1a.T1a_full
#print axioms RiT1a.T1a_iff
#print axioms RiT1a.iii_imp_i_any
#print axioms RiT1a.ckOnS1_of_diff
#print axioms RiT1a.exists_optimal
#print axioms RiT1a.pairFormC_of_interior
