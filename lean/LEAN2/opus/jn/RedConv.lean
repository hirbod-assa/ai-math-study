/-
eq:ups:red (opus/red): finite-dimensional convexity tools.

* `hull_param`    : Carathéodory, every point of `conv S ⊆ ℝ^n` is a convex combination of
                    `n+1` points of `S`
* `linear_formula`: a continuous linear functional on `ℝ^n` is `x ↦ Σ x_i f(e_i)`
* `support`       : (separation lemma eqP:ups:sep, n-dimensional, by Mathlib's geometric
                    Hahn-Banach) a point of a convex downward closed set that is not interior is
                    supported by some `λ ∈ Δ_n`
* `separate_closed` : a point outside a closed convex downward closed set is strictly separated by
                    some `λ ≥ 0`
* `Cset_closed`, `Cset_convex`, `Cset_down` : `conv ŵ(Δ_n) - ℝ^n_+` is closed, convex, downward
                    closed (w continuous on `[0,1]`)
* `face`          : every point of `conv ŵ(Δ_n)` is dominated by a convex combination of `n+1`
                    co-maximisers of some `λ ∈ Δ_n`
-/
import RedMax

open Set Filter Topology

namespace EqUpsRedOpus
open EqBase

section param
variable {n : ℕ}

lemma hull_param {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ S) :
    ∃ (θ : Fin (n+1) → ℝ) (z : Fin (n+1) → (Fin n → ℝ)), (∀ k, 0 ≤ θ k) ∧ ∑ k, θ k = 1 ∧
      (∀ k, z k ∈ S) ∧ x = ∑ k, θ k • z k := by
  classical
  obtain ⟨ι, _, z, wt, hzS, hind, hpos, hsum, hxe⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ n + 1 := by
    have h1 := hind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ n := by
      calc _ ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
        _ = n := Module.finrank_fin_fun ℝ
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin (n+1)) by simpa using hcard)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsum
  obtain ⟨i0⟩ := hne
  set θ : Fin (n+1) → ℝ := fun k => ∑ i, if e i = k then wt i else 0 with hθ
  set z' : Fin (n+1) → (Fin n → ℝ) := fun k =>
    if h : ∃ i, e i = k then z (Classical.choose h) else z i0 with hz'
  have hz'e : ∀ i, z' (e i) = z i := by
    intro i
    have h : ∃ i', e i' = e i := ⟨i, rfl⟩
    simp only [hz', dif_pos h]
    congr 1
    exact e.injective (Classical.choose_spec h)
  refine ⟨θ, z', fun k => Finset.sum_nonneg (fun i _ => ?_), ?_, fun k => ?_, ?_⟩
  · split_ifs
    · exact (hpos i).le
    · exact le_rfl
  · simp only [hθ]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact hsum
  · simp only [hz']
    split_ifs with h
    · exact hzS (mem_range_self _)
    · exact hzS (mem_range_self _)
  · rw [← hxe]
    simp only [hθ, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hz'e]

lemma param_mem_hull {K : ℕ} {S : Set (Fin n → ℝ)} {θ : Fin K → ℝ} {z : Fin K → (Fin n → ℝ)}
    (hθ : ∀ k, 0 ≤ θ k) (hθ1 : ∑ k, θ k = 1) (hz : ∀ k, z k ∈ S) :
    ∑ k, θ k • z k ∈ convexHull ℝ S :=
  (convex_convexHull ℝ S).sum_mem (fun k _ => hθ k) hθ1
    (fun k _ => subset_convexHull ℝ S (hz k))

lemma sum_smul_apply {K : ℕ} (θ : Fin K → ℝ) (z : Fin K → (Fin n → ℝ)) (i : Fin n) :
    (∑ k, θ k • z k) i = ∑ k, θ k * z k i := by
  rw [Finset.sum_apply]
  rfl

end param

section sep
variable {n : ℕ}

/-- unit vector -/
def ev (i : Fin n) : Fin n → ℝ := fun j => if i = j then 1 else 0

lemma linear_formula (g : StrongDual ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    g x = ∑ i, x i * g (ev i) := by
  rw [show g x = (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) x from rfl, LinearMap.pi_apply_eq_sum_univ]
  exact Finset.sum_congr rfl (fun i _ => by rw [smul_eq_mul]; rfl)

lemma sub_const_mem_interior {C : Set (Fin n → ℝ)} (hdown : ∀ v c, c ∈ C → v ≤ c → v ∈ C)
    {x : Fin n → ℝ} (hx : x ∈ C) {δ : ℝ} (hδ : 0 < δ) :
    (fun i => x i - δ) ∈ interior C := by
  have hsub : Metric.ball (fun i => x i - δ) δ ⊆ C := by
    intro y hy
    rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hy
    refine hdown y x hx (fun i => ?_)
    have := hy i
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.2]
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hδ)

/-- separation lemma (eqP:ups:sep): a non-interior point of a convex downward closed set is
supported by some `λ ∈ Δ_n` -/
theorem support (hn : 0 < n) {C : Set (Fin n → ℝ)} (hC : Convex ℝ C)
    (hdown : ∀ v c, c ∈ C → v ≤ c → v ∈ C) {b : Fin n → ℝ} (hb : b ∈ C)
    (hbint : b ∉ interior C) :
    ∃ lam : Fin n → ℝ, lam ∈ Dn n ∧ ∀ x ∈ C, ∑ i, lam i * x i ≤ ∑ i, lam i * b i := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior hbint
  have hone : ∀ (x : Fin n → ℝ) (δ : ℝ), f (fun i => x i - δ) = f x - δ * ∑ i, f (ev i) := by
    intro x δ
    rw [linear_formula f (fun i => x i - δ), linear_formula f x, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hle : ∀ x ∈ C, f x ≤ f b := by
    intro x hx
    refine le_of_forall_pos_lt_add (fun ε hε => ?_)
    set c := |∑ i, f (ev i)| + 1 with hc
    have hcpos : 0 < c := by positivity
    have h1 := hf _ (sub_const_mem_interior hdown hx (div_pos hε hcpos))
    rw [hone] at h1
    have h2 : ε / c * ∑ i, f (ev i) ≤ ε / c * |∑ i, f (ev i)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos hε hcpos).le
    have h3 : ε / c * |∑ i, f (ev i)| < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hcpos]
      nlinarith [abs_nonneg (∑ i, f (ev i))]
    linarith
  have hnn : ∀ i, 0 ≤ f (ev i) := by
    intro i
    have hmem : (fun j => b j - ev i j) ∈ C := hdown _ b hb (fun j => by
      show b j - ev i j ≤ b j
      have : 0 ≤ ev i j := by unfold ev; split_ifs <;> norm_num
      linarith)
    have := hle _ hmem
    have e : f (fun j => b j - ev i j) = f b - f (ev i) := by
      rw [show (fun j => b j - ev i j) = b - ev i from rfl, map_sub]
    linarith
  have hSpos : 0 < ∑ i, f (ev i) := by
    have h1 := hf _ (sub_const_mem_interior hdown hb one_pos)
    rw [hone] at h1
    linarith
  set S := ∑ i, f (ev i)
  refine ⟨fun i => f (ev i) / S, ⟨fun i => div_nonneg (hnn i) hSpos.le, ?_⟩, fun x hx => ?_⟩
  · rw [← Finset.sum_div, div_self hSpos.ne']
  · have h1 := hle x hx
    rw [linear_formula f x, linear_formula f b] at h1
    have e : ∀ y : Fin n → ℝ, ∑ i, f (ev i) / S * y i = (∑ i, y i * f (ev i)) / S := by
      intro y
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e, e]
    exact div_le_div_of_nonneg_right h1 hSpos.le

/-- strict separation of a point from a closed convex downward closed set by `λ ≥ 0` -/
theorem separate_closed {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) (hCc : IsClosed C)
    (hCne : C.Nonempty) (hdown : ∀ v c, c ∈ C → v ≤ c → v ∈ C) {v : Fin n → ℝ} (hv : v ∉ C) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∃ u : ℝ, (∀ x ∈ C, ∑ i, lam i * x i < u) ∧
      u < ∑ i, lam i * v i := by
  obtain ⟨f, u, hfC, hfv⟩ := geometric_hahn_banach_closed_point hC hCc hv
  refine ⟨fun i => f (ev i), fun i => ?_, u, fun x hx => ?_, ?_⟩
  · by_contra hneg
    push_neg at hneg
    obtain ⟨x, hx⟩ := hCne
    set t := (|u - f x| + 1) / (-f (ev i)) with ht
    have htpos : 0 < t := div_pos (by positivity) (by linarith)
    have hmem : x - t • ev i ∈ C := hdown _ x hx (fun j => by
      show x j - t * ev i j ≤ x j
      have : 0 ≤ ev i j := by unfold ev; split_ifs <;> norm_num
      nlinarith)
    have h1 := hfC _ hmem
    rw [map_sub, map_smul, smul_eq_mul] at h1
    have h2 : t * f (ev i) = -(|u - f x| + 1) := by
      rw [ht, div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
    have := le_abs_self (u - f x)
    linarith
  · have := hfC x hx
    rwa [linear_formula f x, show ∑ i, x i * f (ev i) = ∑ i, f (ev i) * x i from
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)] at this
  · rwa [linear_formula f v, show ∑ i, v i * f (ev i) = ∑ i, f (ev i) * v i from
      Finset.sum_congr rfl (fun i _ => mul_comm _ _)] at hfv

end sep

/-! ## The set `conv ŵ(Δ_n) - ℝ^n_+` -/

section cset
variable {n : ℕ}

lemma Dn_closed (m : ℕ) : IsClosed (Dn m) := by
  have : Dn m = (⋂ i, {p : Fin m → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
    ext p; simp [Dn]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)

lemma Dn_sub_box (m : ℕ) : Dn m ⊆ univ.pi fun _ => Icc (0:ℝ) 1 :=
  fun p hp => mem_univ_pi.2 fun i => Dn_mem_Icc hp i

/-- clamped version of `w` (continuous on `ℝ` when `w` is continuous on `[0,1]`) -/
noncomputable def wc (w : ℝ → ℝ) (t : ℝ) : ℝ := w (max 0 (min 1 t))

lemma wc_eq {w : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : wc w t = w t := by
  unfold wc; rw [min_eq_right ht.2, max_eq_right ht.1]

lemma wc_cont {w : ℝ → ℝ} (hc : ContinuousOn w (Icc 0 1)) : Continuous (wc w) :=
  hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)

/-- the compact parameter set of `n+1`-point convex combinations of points of `Δ_n` -/
def K0 (n : ℕ) : Set ((Fin (n+1) → ℝ) × (Fin (n+1) → Fin n → ℝ)) :=
  {x | x.1 ∈ Dn (n+1) ∧ ∀ k, x.2 k ∈ Dn n}

lemma K0_compact (n : ℕ) : IsCompact (K0 n) := by
  have hbox : IsCompact ((univ.pi fun _ : Fin (n+1) => Icc (0:ℝ) 1) ×ˢ
      (univ.pi fun _ : Fin (n+1) => univ.pi fun _ : Fin n => Icc (0:ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ ?_
  · have : K0 n = (Prod.fst ⁻¹' Dn (n+1)) ∩ ⋂ k, (fun x : (Fin (n+1) → ℝ) ×
        (Fin (n+1) → Fin n → ℝ) => x.2 k) ⁻¹' Dn n := by
      ext x; simp [K0]
    rw [this]
    exact ((Dn_closed _).preimage continuous_fst).inter
      (isClosed_iInter fun k => (Dn_closed _).preimage ((continuous_apply k).comp continuous_snd))
  · intro x hx
    exact ⟨Dn_sub_box _ hx.1, mem_univ_pi.2 fun k => Dn_sub_box _ (hx.2 k)⟩

lemma Cset_down {w : ℝ → ℝ} : ∀ v c, c ∈ Cset w n → v ≤ c → v ∈ Cset w n := by
  rintro v c ⟨d, hd, hcd⟩ hvc
  exact ⟨d, hd, hvc.trans hcd⟩

lemma Cset_convex (w : ℝ → ℝ) : Convex ℝ (Cset w n) := by
  rintro x ⟨cx, hcx, hx⟩ y ⟨cy, hcy, hy⟩ a b ha hb hab
  refine ⟨a • cx + b • cy, convex_convexHull ℝ _ hcx hcy ha hb hab, fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := hx i; have := hy i
  nlinarith

lemma hull_le_one {w : ℝ → ℝ} (hw : IsWeight w) {c : Fin n → ℝ}
    (hc : c ∈ convexHull ℝ ((what w) '' Dn n)) (i : Fin n) : c i ≤ 1 := by
  obtain ⟨θ, z, hθ, hθ1, hz, rfl⟩ := hull_param hc
  rw [sum_smul_apply]
  calc ∑ k, θ k * z k i ≤ ∑ k, θ k * 1 := Finset.sum_le_sum (fun k _ => by
        obtain ⟨p, hp, hpz⟩ := hz k
        rw [← hpz]
        exact mul_le_mul_of_nonneg_left (weight_mem hw (Dn_mem_Icc hp i)).2 (hθ k))
    _ = 1 := by simp [hθ1]

lemma Cset_closed {w : ℝ → ℝ} (hcont : ContinuousOn w (Icc 0 1)) : IsClosed (Cset w n) := by
  rw [← isSeqClosed_iff_isClosed]
  intro v v0 hv hlim
  choose c hc hvc using hv
  choose θ z hθ hθ1 hz hce using fun m => hull_param (hc m)
  choose p hp hpz using fun m k => hz m k
  set X : ℕ → (Fin (n+1) → ℝ) × (Fin (n+1) → Fin n → ℝ) := fun m => (θ m, fun k => p m k)
  have hX : ∀ m, X m ∈ K0 n := fun m => ⟨⟨hθ m, hθ1 m⟩, fun k => hp m k⟩
  obtain ⟨x, hx, φ, hφ, hconv⟩ := (K0_compact n).tendsto_subseq hX
  set Φ : (Fin (n+1) → ℝ) × (Fin (n+1) → Fin n → ℝ) → (Fin n → ℝ) :=
    fun x => ∑ k, x.1 k • fun i => wc w (x.2 k i)
  have hΦc : Continuous Φ := by
    refine continuous_finset_sum _ (fun k _ => ?_)
    refine ((continuous_apply k).comp continuous_fst).smul (continuous_pi fun i => ?_)
    exact (wc_cont hcont).comp ((continuous_apply i).comp ((continuous_apply k).comp continuous_snd))
  have hΦX : ∀ m, c m = Φ (X m) := by
    intro m
    rw [hce m]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    rw [← hpz m k]
    funext i
    simp only [what, X]
    rw [wc_eq (Dn_mem_Icc (hp m k) i)]
  have hle : v0 ≤ Φ x := by
    refine le_of_tendsto_of_tendsto' (hlim.comp hφ.tendsto_atTop)
      ((hΦc.tendsto x).comp hconv) (fun m => ?_)
    simp only [Function.comp]
    rw [← hΦX]
    exact hvc (φ m)
  refine ⟨Φ x, ?_, hle⟩
  have : Φ x = ∑ k, x.1 k • what w (x.2 k) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    funext i
    simp only [what]
    rw [wc_eq (Dn_mem_Icc (hx.2 k) i)]
  rw [this]
  exact param_mem_hull hx.1.1 hx.1.2 (fun k => ⟨x.2 k, hx.2 k, rfl⟩)

end cset

/-- every point of `conv ŵ(Δ_n)` is dominated by a convex combination of `n+1` co-maximisers of
some `λ ∈ Δ_n` -/
theorem face {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : IsWeight f) (hfc : ContinuousOn f (Icc 0 1))
    {c0 : Fin n → ℝ} (hc0 : c0 ∈ convexHull ℝ ((what f) '' Dn n)) :
    ∃ (lam : Fin n → ℝ) (θ : Fin (n+1) → ℝ) (p : Fin (n+1) → Fin n → ℝ), lam ∈ Dn n ∧
      (∀ k, 0 ≤ θ k) ∧ ∑ k, θ k = 1 ∧ (∀ k, IsMaxim f lam (p k)) ∧
      ∀ i, c0 i ≤ ∑ k, θ k * f (p k i) := by
  set C := Cset f n
  have hCc : IsClosed C := Cset_closed hfc
  set i0 : Fin n := ⟨0, hn⟩
  set T : Set ℝ := {t | (fun i => c0 i + t) ∈ C} with hT
  have h0T : (0:ℝ) ∈ T := ⟨c0, hc0, fun i => by simp⟩
  have hTbdd : BddAbove T := by
    refine ⟨1 - c0 i0, fun t ht => ?_⟩
    obtain ⟨c, hc, hle⟩ := ht
    have := (hle i0).trans (hull_le_one hf hc i0)
    simp only at this
    linarith
  have hTc : IsClosed T :=
    hCc.preimage (continuous_pi fun i => continuous_const.add continuous_id)
  have htmem : sSup T ∈ T := hTc.csSup_mem ⟨0, h0T⟩ hTbdd
  set b : Fin n → ℝ := fun i => c0 i + sSup T with hb
  have hbC : b ∈ C := htmem
  have hbint : b ∉ interior C := by
    intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior b hint
    have hmem : (fun i => c0 i + (sSup T + ε / 2)) ∈ C := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, hb]
      simp only
      rw [show c0 i + (sSup T + ε / 2) - (c0 i + sSup T) = ε / 2 by ring,
        abs_of_pos (half_pos hε)]
      linarith
    have := le_csSup hTbdd hmem
    linarith
  obtain ⟨lam, hlam, hsup⟩ := support hn (Cset_convex f) Cset_down hbC hbint
  obtain ⟨c', hc', hbc'⟩ := hbC
  obtain ⟨θ, z, hθ, hθ1, hz, hc'e⟩ := hull_param hc'
  choose p hp hpz using hz
  have hc'i : ∀ i, c' i = ∑ k, θ k * f (p k i) := by
    intro i
    rw [hc'e, sum_smul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← hpz k]; rfl
  set M := ∑ i, lam i * b i
  have hFle : ∀ q ∈ Dn n, Fobj f lam q ≤ M := fun q hq =>
    hsup (what f q) ⟨what f q, subset_convexHull ℝ _ ⟨q, hq, rfl⟩, le_rfl⟩
  have hlamc' : ∑ i, lam i * c' i = ∑ k, θ k * Fobj f lam (p k) := by
    simp only [hc'i, Fobj, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
  have hMle : M ≤ ∑ i, lam i * c' i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hbc' i) (hlam.1 i))
  have hc'le : ∑ i, lam i * c' i ≤ M := hsup c' ⟨c', hc', le_rfl⟩
  have hzero : ∑ k, θ k * (M - Fobj f lam (p k)) = 0 := by
    have : ∑ k, θ k * (M - Fobj f lam (p k)) = M * ∑ k, θ k - ∑ k, θ k * Fobj f lam (p k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this, hθ1, ← hlamc']; linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (hθ k) (sub_nonneg.2 (hFle _ (hp k))))).1 hzero
  have hmaxk : ∀ k, 0 < θ k → IsMaxim f lam (p k) := by
    intro k hk
    have h := hterm k (Finset.mem_univ k)
    have hEq : Fobj f lam (p k) = M := by
      rcases mul_eq_zero.1 h with h | h
      · linarith
      · linarith
    exact ⟨hp k, fun q hq => (hFle q hq).trans hEq.ge⟩
  obtain ⟨k0, hk0⟩ : ∃ k0, 0 < θ k0 := by
    by_contra hno
    push_neg at hno
    have : ∑ k, θ k ≤ 0 := Finset.sum_nonpos (fun k _ => hno k)
    linarith
  classical
  set p' : Fin (n+1) → Fin n → ℝ := fun k => if 0 < θ k then p k else p k0 with hp'
  refine ⟨lam, θ, p', hlam, hθ, hθ1, fun k => ?_, fun i => ?_⟩
  · simp only [hp']
    split_ifs with h
    · exact hmaxk k h
    · exact hmaxk k0 hk0
  · have h1 : c0 i ≤ b i := by
      simp only [hb]
      have : 0 ≤ sSup T := le_csSup hTbdd h0T
      linarith
    refine h1.trans ((hbc' i).trans (le_of_eq ?_))
    rw [hc'i]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hp']
    split_ifs with h
    · rfl
    · have : θ k = 0 := le_antisymm (not_lt.1 h) (hθ k)
      rw [this, zero_mul, zero_mul]

end EqUpsRedOpus
