/-
eq:ups:half -- full assembly (opus worker).

Base: haiku/half/eq_ups_half_attain.lean (lead-verified, exit 0), copied verbatim below except that
`halfTable` is made public so that the half-layer allocation can be stated explicitly.
New declarations (end of file): wT_continuous, Psi_attained, half_layer_alloc, Vval, Lval,
hsetGen, hval, eq_ups_half_full.

Claim (APPROACH/claims/eq.tex, eq:ups:half), with w continuous on [0,1]:
(a) every allocation of 1: sum_i l_i rho_w(Y_i) <= psiHat(1) (concave envelope of Psi on [0,n]);
    Psi(r) is an attained maximum for r in [0,n]; for w_T, n = 3, l = 1: psiHat(1) = 27/20 = V(1) > 1 = h(1).
(b) n = 3, l = 1: L(w) = (3/2) Psi2(2/3) <= V(1) <= (3/2) psiHat2^{01}(2/3); L(w) is the value of an
    explicit half-layer allocation (cells = the 3 permutations of (1,0,0), probability a each, and the
    3 permutations of (1/2,1/2,0), probability b each, 3a+3b = 1); if psiHat2^{01}(2/3) = Psi2(2/3) then
    V(1) = L(w) and V(1) = h(1) iff L(w) = h(1).
w_T is continuous (proved: wT_continuous), so the w_T values are inside the claim's scope.
-/
import EqBase
import EqAtomless
import EqUpsWT
import eq_rdu_cor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FinCases
open MeasureTheory Set Filter BigOperators EqBase
namespace EqUpsHalf

/-- A concave function on `[0,n]` has a supporting line at every interior point. -/
theorem concave_tangent {n : ℝ} {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc (0:ℝ) n) F)
    {c : ℝ} (hc : c ∈ Ioo (0:ℝ) n) :
    ∃ m : ℝ, ∀ x ∈ Icc (0:ℝ) n, F x ≤ F c + m * (x - c) := by
  obtain ⟨hc0, hcn⟩ := hc
  have hcI : c ∈ Icc (0:ℝ) n := ⟨hc0.le, hcn.le⟩
  have hLR : ∀ y ∈ Ico (0:ℝ) c, ∀ x ∈ Ioc c n,
      (F x - F c) / (x - c) ≤ (F c - F y) / (c - y) := by
    intro y hy x hx
    have hyI : y ∈ Icc (0:ℝ) n := ⟨hy.1, by linarith [hy.2]⟩
    have hxI : x ∈ Icc (0:ℝ) n := ⟨by linarith [hx.1], hx.2⟩
    have := hF.slope_anti_adjacent hyI hxI hy.2 hx.1
    simpa using this
  set R : Set ℝ := {q | ∃ x ∈ Ioc c n, q = (F x - F c) / (x - c)} with hR
  have hRne : R.Nonempty := ⟨_, n, ⟨hcn, le_rfl⟩, rfl⟩
  have hRbdd : BddAbove R := by
    refine ⟨(F c - F 0) / (c - 0), ?_⟩
    rintro q ⟨x, hx, rfl⟩
    exact hLR 0 ⟨le_rfl, hc0⟩ x hx
  refine ⟨sSup R, fun x hx => ?_⟩
  rcases lt_trichotomy x c with hxc | hxc | hxc
  · have hle : sSup R ≤ (F c - F x) / (c - x) := by
      apply csSup_le hRne
      rintro q ⟨z, hz, rfl⟩
      exact hLR x ⟨hx.1, hxc⟩ z hz
    have hpos : 0 < c - x := by linarith
    have h2 := (le_div_iff₀ hpos).1 hle
    nlinarith
  · subst hxc
    simp
  · have hle : (F x - F c) / (x - c) ≤ sSup R :=
      le_csSup hRbdd ⟨x, ⟨hxc, hx.2⟩, rfl⟩
    have hpos : 0 < x - c := by linarith
    have h2 := (div_le_iff₀ hpos).1 hle
    nlinarith

/-- Jensen's inequality for a concave `F` on `[0,n]` without continuity of `F`: if `G ≤ F ∘ X`
a.e., `X ∈ [0,n]` a.e. with mean `c ∈ [0,n]`, then `∫ G ≤ F c`. -/
theorem jensen_tangent {T : Type*} [MeasurableSpace T] {ν : Measure T}
    [IsProbabilityMeasure ν] {n : ℝ} {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc (0:ℝ) n) F)
    {X G : T → ℝ} {c : ℝ} (hX : Integrable X ν) (hXb : ∀ᵐ t ∂ν, X t ∈ Icc (0:ℝ) n)
    (hG : Integrable G ν) (hGF : ∀ᵐ t ∂ν, G t ≤ F (X t))
    (hm : ∫ t, X t ∂ν = c) (hc : c ∈ Icc (0:ℝ) n) :
    ∫ t, G t ∂ν ≤ F c := by
  obtain ⟨hc0, hcn⟩ := hc
  have hend : ∀ z : ℝ, (∫ t, X t ∂ν = z) → (∀ᵐ t ∂ν, X t = z) → ∫ t, G t ∂ν ≤ F z := by
    intro z _ hXz
    have hGz : ∀ᵐ t ∂ν, G t ≤ F z := by
      filter_upwards [hGF, hXz] with t h1 h2
      rw [h2] at h1
      exact h1
    calc ∫ t, G t ∂ν ≤ ∫ _t, F z ∂ν := integral_mono_ae hG (integrable_const _) hGz
      _ = F z := by simp
  rcases hc0.eq_or_lt with h0 | h0
  · have hnn : 0 ≤ᵐ[ν] X := hXb.mono fun t ht => ht.1
    have hX0 : X =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hX).1 (hm.trans h0.symm)
    have hz : ∀ᵐ t ∂ν, X t = 0 := hX0.mono fun t ht => by simpa using ht
    rw [← h0]
    exact hend 0 (hm.trans h0.symm) hz
  rcases hcn.eq_or_lt with h1 | h1
  · have hnn : 0 ≤ᵐ[ν] (fun t => n - X t) := hXb.mono fun t ht => by
      show 0 ≤ n - X t
      linarith [ht.2]
    have hI : ∫ t, (n - X t) ∂ν = 0 := by
      rw [integral_sub (integrable_const _) hX, hm]
      simp [h1]
    have hZ : (fun t => n - X t) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const _).sub hX)).1 hI
    have hXn : ∀ᵐ t ∂ν, X t = n := hZ.mono fun t ht => by
      simp only [Pi.zero_apply] at ht
      linarith
    rw [h1]
    exact hend n (hm.trans h1) hXn
  · obtain ⟨m, hm'⟩ := concave_tangent hF ⟨h0, h1⟩
    have h1' : Integrable (fun t => m * (X t - c)) ν := (hX.sub (integrable_const c)).const_mul m
    have haff : Integrable (fun t => F c + m * (X t - c)) ν := (integrable_const _).add h1'
    have hint : ∫ t, (F c + m * (X t - c)) ∂ν = F c := by
      rw [integral_add (integrable_const _) h1', integral_const_mul,
        integral_sub hX (integrable_const c), hm]
      simp
    calc ∫ t, G t ∂ν ≤ ∫ t, (F c + m * (X t - c)) ∂ν :=
          integral_mono_ae hG haff (by
            filter_upwards [hGF, hXb] with t h1'' h2''
            exact h1''.trans (hm' _ h2''))
      _ = F c := hint

/-! ### Psi and its concave envelope -/

theorem sSup_le_of_bound {s : Set ℝ} {a : ℝ} (h : ∀ x ∈ s, x ≤ a) (ha : 0 ≤ a) :
    sSup s ≤ a := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using ha
  · exact csSup_le hne h

theorem w_mem {w : ℝ → ℝ} (hw : IsWeight w) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    w x ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have := hw.mono (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Icc (0:ℝ) 1) hx hx.1
    rw [hw.zero] at this
    exact this
  · have := hw.mono hx (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ Icc (0:ℝ) 1) hx.2
    rw [hw.one] at this
    exact this

/-- `Psi(r) = max { sum_i l_i w(s_i) : s in [0,1]^ι, sum s_i = r }` (as a supremum). -/
noncomputable def Psi {ι : Type*} [Fintype ι] (w : ℝ → ℝ) (l : ι → ℝ) (r : ℝ) : ℝ :=
  sSup {v | ∃ p : ι → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) ∧ ∑ i, p i = r ∧ v = ∑ i, l i * w (p i)}

/-- The concave envelope on `[0,n]` of `Psi`, as the infimum of the concave majorants at `r`. -/
noncomputable def psiHat {ι : Type*} [Fintype ι] (w : ℝ → ℝ) (l : ι → ℝ) (n r : ℝ) : ℝ :=
  sInf {x | ∃ F : ℝ → ℝ, ConcaveOn ℝ (Icc (0:ℝ) n) F ∧
    (∀ q ∈ Icc (0:ℝ) n, Psi w l q ≤ F q) ∧ x = F r}

theorem sum_l_w_le {ι : Type*} [Fintype ι] {w : ℝ → ℝ} (hw : IsWeight w) (l : ι → ℝ)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) : ∑ i, l i * w (p i) ≤ ∑ i, |l i| := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := w_mem hw (hp i)
  have h2 : |w (p i)| ≤ 1 := abs_le.2 ⟨by linarith [h1.1], h1.2⟩
  calc l i * w (p i) ≤ |l i * w (p i)| := le_abs_self _
    _ = |l i| * |w (p i)| := abs_mul _ _
    _ ≤ |l i| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |l i| := mul_one _

theorem le_Psi {ι : Type*} [Fintype ι] {w : ℝ → ℝ} (hw : IsWeight w) (l : ι → ℝ)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    ∑ i, l i * w (p i) ≤ Psi w l (∑ i, p i) := by
  unfold Psi
  apply le_csSup
  · refine ⟨∑ i, |l i|, ?_⟩
    rintro _ ⟨q, hq, _, rfl⟩
    exact sum_l_w_le hw l hq
  · exact ⟨p, hp, rfl, rfl⟩

theorem Psi_le_const {ι : Type*} [Fintype ι] {w : ℝ → ℝ} (hw : IsWeight w) (l : ι → ℝ)
    (r : ℝ) : Psi w l r ≤ ∑ i, |l i| := by
  unfold Psi
  exact sSup_le_of_bound (by
    rintro _ ⟨q, hq, _, rfl⟩
    exact sum_l_w_le hw l hq) (Finset.sum_nonneg fun i _ => abs_nonneg _)

/-- A concave majorant of `Psi` on `[0,N]` dominates the admissible sums. -/
theorem majorant_hdom {ι : Type*} [Fintype ι] {w : ℝ → ℝ} (hw : IsWeight w) (l : ι → ℝ)
    {N : ℝ} {F : ℝ → ℝ} (hmaj : ∀ q ∈ Icc (0:ℝ) N, Psi w l q ≤ F q)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (hsum : ∑ i, p i ∈ Icc (0:ℝ) N) :
    ∑ i, l i * w (p i) ≤ F (∑ i, p i) :=
  (le_Psi hw l hp).trans (hmaj _ hsum)

/-- Jensen for the envelope: the layer-sum bound for weighted functionals with total mean `1`. -/
theorem psi_majorisation {T : Type*} [MeasurableSpace T] {ν : Measure T}
    [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι] (w F : ℝ → ℝ) (l : ι → ℝ)
    (s : ι → T → ℝ) {N : ℝ} (hN1 : 1 ≤ N) (hF : ConcaveOn ℝ (Icc (0:ℝ) N) F)
    (hdom : ∀ p : ι → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) → ∑ i, l i * w (p i) ≤ F (∑ i, p i))
    (hs : ∀ᵐ t ∂ν, ∀ i, s i t ∈ Icc (0:ℝ) 1)
    (hsN : ∀ᵐ t ∂ν, (∑ i, s i t) ∈ Icc (0:ℝ) N)
    (hm : ∫ t, ∑ i, s i t ∂ν = 1) (hi : Integrable (fun t => ∑ i, s i t) ν)
    (hsi : ∀ i, Integrable (fun t => w (s i t)) ν) :
    ∑ i, l i * ∫ t, w (s i t) ∂ν ≤ F 1 := by
  have hG : Integrable (fun t => ∑ i, l i * w (s i t)) ν :=
    integrable_finsetSum _ (fun i _ => (hsi i).const_mul (l i))
  have key : ∫ t, ∑ i, l i * w (s i t) ∂ν = ∑ i, l i * ∫ t, w (s i t) ∂ν := by
    rw [integral_finsetSum _ (fun i _ => (hsi i).const_mul (l i))]
    simp_rw [integral_const_mul]
  rw [← key]
  exact jensen_tangent hF hi hsN hG (hs.mono fun t ht => hdom _ ht) hm
    ⟨zero_le_one, hN1⟩

/-- Part (a) for allocations: `sum_i l_i rho(Y_i) <= F(1)` for every concave majorant `F`
of `Psi` on `[0,N]`, with `n <= N`. -/
theorem alloc_psi {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : ℝ → ℝ} (hw : IsWeight w) (l : Fin n → ℝ)
    {A : Fin n → Ω → ℝ} (hA : IsAlloc (fun _ => (1:ℝ)) A) {N : ℝ} (hnN : (n:ℝ) ≤ N)
    (hN1 : 1 ≤ N) {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc (0:ℝ) N) F)
    (hmaj : ∀ q ∈ Icc (0:ℝ) N, Psi w l q ≤ F q) :
    ∑ i, l i * rho μ w (A i) ≤ F 1 := by
  let ν' : Measure ℝ := volume.restrict (Ioc 0 1)
  haveI : IsProbabilityMeasure ν' := ⟨by norm_num [ν', Real.volume_Ioc]⟩
  let s (i : Fin n) := surv μ (A i)
  have hSm (i) : Measurable (s i) := (surv_antitone _).measurable
  have hS (i) (t : ℝ) : s i t ∈ Icc (0:ℝ) 1 := surv_mem t
  have hsum (t : ℝ) : (∑ i, s i t) ∈ Icc (0:ℝ) N := by
    refine ⟨Finset.sum_nonneg fun i _ => (hS i t).1, ?_⟩
    calc _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => (hS i t).2
      _ = n := by simp
      _ ≤ N := hnN
  have hm : Measurable (fun t => ∑ i, s i t) := Finset.measurable_fun_sum _ fun i _ => hSm i
  have hmean : (∫ t, ∑ i, s i t ∂ν') = 1 := by
    have hZ (i) : Integrable (A i) μ := integrable_of_bounded (hA.1 i) (hA.2.1 i)
      (EqRduCor.alloc_bound hA i)
    rw [integral_finsetSum _ (fun i _ =>
      integrable_of_bounded (hSm i) (fun t => (hS i t).1) (fun t => (hS i t).2))]
    conv_rhs => rw [← show (∑ i, ∫ ω, A i ω ∂μ) = 1 by
      rw [← integral_finsetSum _ (fun i _ => hZ i)]
      simp [hA.2.2]]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_eq_surv (hA.1 i) (hA.2.1 i) zero_le_one (EqRduCor.alloc_bound hA i),
      intervalIntegral.integral_of_le zero_le_one]
  have hwint (i) : Integrable (fun t => w (s i t)) ν' := by
    apply integrable_of_bounded (wsurv_antitone hw (A i)).measurable
    · intro t
      simpa only [hw.zero] using hw.mono (by simp) (hS i t) (hS i t).1
    · intro t
      simpa only [hw.one] using hw.mono (hS i t) (by simp) (hS i t).2
  have hint : Integrable (fun t => ∑ i, s i t) ν' :=
    integrable_of_bounded hm (fun t => (hsum t).1) (fun t => (hsum t).2)
  simp_rw [rho_eq_interval hw.zero zero_le_one (EqRduCor.alloc_bound hA _),
    intervalIntegral.integral_of_le zero_le_one]
  have hdomp : ∀ p : Fin n → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) →
      ∑ i, l i * w (p i) ≤ F (∑ i, p i) := fun p hp =>
    majorant_hdom hw l hmaj hp ⟨Finset.sum_nonneg fun i _ => (hp i).1,
      (Finset.sum_le_sum fun i _ => (hp i).2).trans (by simpa using hnN)⟩
  exact psi_majorisation w F l s hN1 hF hdomp
    (Eventually.of_forall fun t => fun i => hS i t)
    (Eventually.of_forall hsum) hmean hint hwint


/-! ### Part (a): the sum bound by the envelope; allocations -/

theorem alloc_le_psiHat {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : ℝ → ℝ} (hw : IsWeight w) (l : Fin n → ℝ)
    {A : Fin n → Ω → ℝ} (hA : IsAlloc (fun _ => (1:ℝ)) A) {N : ℝ} (hnN : (n:ℝ) ≤ N)
    (hN1 : 1 ≤ N) :
    ∑ i, l i * rho μ w (A i) ≤ psiHat w l N 1 := by
  unfold psiHat
  apply le_csInf
  · exact ⟨_, fun _ => ∑ i, |l i|, concaveOn_const _ (convex_Icc _ _),
      fun q _ => Psi_le_const hw l q, rfl⟩
  · rintro _ ⟨F, hF, hmaj, rfl⟩
    exact alloc_psi hw l hA hnN hN1 hF hmaj

/-! ### Three agents, n = 3, lambda = 1 (reused constructions from the draft) -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w : ℝ → ℝ} {Y : Fin 3 → Ω → ℝ}

private noncomputable def ν : Measure ℝ := volume.restrict (Ioc 0 1)
private instance : IsProbabilityMeasure ν := ⟨by norm_num [ν, Real.volume_Ioc]⟩

private lemma rho_integral (hw : IsWeight w) (hY : IsAlloc (fun _ => (1:ℝ)) Y) (i : Fin 3) :
    rho μ w (Y i) = ∫ t, w (surv μ (Y i) t) ∂ν := by
  rw [rho_eq_interval hw.zero zero_le_one (EqRduCor.alloc_bound hY i),
    intervalIntegral.integral_of_le zero_le_one]
  rfl

private lemma mean_integral (hY : IsAlloc (fun _ => (1:ℝ)) Y) (i : Fin 3) :
    (∫ ω, Y i ω ∂μ) = ∫ t, surv μ (Y i) t ∂ν := by
  rw [integral_eq_surv (hY.1 i) (hY.2.1 i) zero_le_one (EqRduCor.alloc_bound hY i),
    intervalIntegral.integral_of_le zero_le_one]
  rfl

private lemma reflect (f : ℝ → ℝ) : (∫ t, f (1-t) ∂ν) = ∫ t, f t ∂ν := by
  simp only [ν, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_sub_left]
  simp

private lemma mean_sum (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    (∑ i, ∫ ω, Y i ω ∂μ) = 1 := by
  rw [← integral_finsetSum _ (fun i _ =>
    integrable_of_bounded (hY.1 i) (hY.2.1 i) (EqRduCor.alloc_bound hY i))]
  simp [hY.2.2]

/-- Pair bound, no continuity: `U_i + U_j <= F(E Y_i + E Y_j)` for a concave `F` on `[0,1]`
dominating the pair sums. -/
theorem pair_bound (hw : IsWeight w) (hY : IsAlloc (fun _ => (1:ℝ)) Y)
    {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc 0 1) F)
    (hdom : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → w a + w b ≤ F (a+b))
    {i j : Fin 3} (hij : i ≠ j) :
    rho μ w (Y i) + rho μ w (Y j) ≤ F ((∫ ω, Y i ω ∂μ) + ∫ ω, Y j ω ∂μ) := by
  let a := surv μ (Y i)
  let b (t : ℝ) := surv μ (Y j) (1-t)
  have hsum (t : ℝ) : a t + b t ∈ Icc (0:ℝ) 1 := by
    refine ⟨add_nonneg (surv_nonneg _) (surv_nonneg _), ?_⟩
    have hd : Disjoint {ω | t < Y i ω} {ω | 1-t < Y j ω} := by
      apply disjoint_left.2
      intro ω hi hj
      have hh := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i,j} : Finset (Fin 3))) (f := fun k => Y k ω)
        (fun k _ _ => hY.2.1 k ω)
      rw [hY.2.2 ω] at hh
      have hn : i ∉ ({j} : Finset (Fin 3)) := by simpa using hij
      rw [Finset.sum_insert hn, Finset.sum_singleton] at hh
      exact (not_lt_of_ge hh) (by linarith [show t < Y i ω from hi, show 1-t < Y j ω from hj])
    rw [show a t + b t = μ.real ({ω | t < Y i ω} ∪ {ω | 1-t < Y j ω}) from
      (measureReal_union hd (measurableSet_lt measurable_const (hY.1 j))).symm]
    exact measureReal_le_one
  have ha : Measurable a := (surv_antitone _).measurable
  have hb : Measurable b := (surv_antitone _).measurable.comp (measurable_const.sub measurable_id)
  have hi : Integrable (fun t => a t+b t) ν :=
    integrable_of_bounded (ha.add hb) (fun t => (hsum t).1) (fun t => (hsum t).2)
  have hleft (k : Fin 3) : Integrable (fun t => w (surv μ (Y k) t)) ν := by
    apply integrable_of_bounded (wsurv_antitone hw _).measurable
    · intro t
      simpa only [hw.zero] using hw.mono (by simp) (surv_mem (μ := μ) (Y := Y k) t) (surv_nonneg t)
    · intro t
      simpa only [hw.one] using hw.mono (surv_mem (μ := μ) (Y := Y k) t) (by simp) (surv_le_one t)
  have hbint : Integrable (fun t => w (b t)) ν := by
    apply integrable_of_bounded ((wsurv_antitone hw _).measurable.comp (measurable_const.sub measurable_id))
    · intro t
      change 0 ≤ w (b t)
      simpa only [hw.zero] using hw.mono (by simp) (surv_mem (μ := μ) (Y := Y j) (1-t)) (surv_nonneg (1-t))
    · intro t
      change w (b t) ≤ 1
      simpa only [hw.one] using hw.mono (surv_mem (μ := μ) (Y := Y j) (1-t)) (by simp) (surv_le_one (1-t))
  have hm : (∫ t, a t+b t ∂ν) = (∫ ω, Y i ω ∂μ) + ∫ ω, Y j ω ∂μ := by
    rw [integral_add (integrable_of_bounded ha (fun _ => surv_nonneg _) (fun _ => surv_le_one _))
      (integrable_of_bounded hb (fun _ => surv_nonneg _) (fun _ => surv_le_one _))]
    rw [mean_integral hY i, mean_integral hY j]
    congr 1
    exact reflect (surv μ (Y j))
  calc
    _ = ∫ t, (w (a t) + w (b t)) ∂ν := by
      rw [rho_integral hw hY i, rho_integral hw hY j, integral_add (hleft i) hbint]
      exact congrArg (_ + ·) (reflect (fun t => w (surv μ (Y j) t))).symm
    _ ≤ F (∫ t, (a t + b t) ∂ν) :=
      jensen_tangent hF hi (Eventually.of_forall hsum) ((hleft i).add hbint)
        (Eventually.of_forall fun t => hdom _ _ (surv_nonneg _) (surv_nonneg _) (hsum t).2) rfl
        ⟨integral_nonneg fun t => add_nonneg (surv_nonneg _) (surv_nonneg _), by
          have := integral_mono hi (integrable_const (1:ℝ)) (fun t => (hsum t).2)
          simpa using this⟩
    _ = _ := by rw [hm]

/-- Part (b) upper bound: `sum_i rho(Y_i) <= (3/2) F(2/3)` for a concave majorant `F` on `[0,1]`
of the pair sums, for every allocation of `1` among three agents. -/
theorem three_agent_upper (hw : IsWeight w) (hY : IsAlloc (fun _ => (1:ℝ)) Y)
    {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Icc 0 1) F)
    (hdom : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → w a + w b ≤ F (a+b)) :
    ∑ i, rho μ w (Y i) ≤ (3/2) * F (2/3) := by
  let e (i : Fin 3) := ∫ ω, Y i ω ∂μ
  have hn (i) : 0 ≤ e i := integral_nonneg (hY.2.1 i)
  have he : e 0 + e 1 + e 2 = 1 := by simpa [e, Fin.sum_univ_three] using mean_sum hY
  let a := e 0 + e 1
  let b := e 0 + e 2
  let c := e 1 + e 2
  have ha : a ∈ Icc (0:ℝ) 1 := ⟨add_nonneg (hn 0) (hn 1), by dsimp [a]; linarith [hn 2]⟩
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨add_nonneg (hn 0) (hn 2), by dsimp [b]; linarith [hn 1]⟩
  have hc : c ∈ Icc (0:ℝ) 1 := ⟨add_nonneg (hn 1) (hn 2), by dsimp [c]; linarith [hn 0]⟩
  have hmid : (1/2)*a+(1/2)*b ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1,hb.1], by linarith [ha.2,hb.2]⟩
  have h₁ := hF.2 ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2+1/2=1)
  have h₂ := hF.2 hmid hc (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num : (2:ℝ)/3+1/3=1)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (2/3)*((1/2)*a+(1/2)*b)+(1/3)*c = 2/3 by dsimp [a,b,c]; linarith] at h₂
  have hab := pair_bound (μ := μ) hw hY hF hdom (by decide : (0:Fin 3) ≠ 1)
  have hac := pair_bound (μ := μ) hw hY hF hdom (by decide : (0:Fin 3) ≠ 2)
  have hbc := pair_bound (μ := μ) hw hY hF hdom (by decide : (1:Fin 3) ≠ 2)
  change _ ≤ F a at hab
  change _ ≤ F b at hac
  change _ ≤ F c at hbc
  rw [Fin.sum_univ_three]
  linarith

noncomputable def halfTable : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1/2, 1/2, 0], ![1/2, 0, 1/2], ![0, 1/2, 1/2]]

theorem half_layer_probabilities (w : ℝ → ℝ) (s : ℝ)
    (hs : s ∈ Icc (1/3 : ℝ) (2/3)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 3*a+3*b = 1 ∧ a+2*b=s ∧
      3 * ((w (a+2*b) + w a)/2) = (3/2)*(w s + w (2/3-s)) := by
  refine ⟨2/3-s,s-1/3,sub_nonneg.mpr hs.2,sub_nonneg.mpr hs.1,by ring,by ring,?_⟩
  rw [show (2/3-s)+(2*(s-1/3)) = s by ring]
  ring

theorem three_agent_lower (ha : EqAtomless.Atomless μ) (hw : IsWeight w)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) (2/3)) :
    ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      ∑ i, rho μ w (Y i) = (3/2)*(w s + w (2/3-s)) := by
  suffices build : ∀ t ∈ Icc (1/3:ℝ) (2/3),
      ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
        ∑ i, rho μ w (Y i) = (3/2)*(w t + w (2/3-t)) by
    by_cases h : 1/3 ≤ s
    · exact build s ⟨h,hs.2⟩
    · obtain ⟨Y, hY, he⟩ := build (2/3-s) ⟨by linarith, by linarith [hs.1]⟩
      refine ⟨Y,hY,?_⟩
      rw [he, sub_sub_cancel, add_comm (w (2/3-s))]
  intro t ht
  obtain ⟨a,b,ha',hb',hab,htab,hscore⟩ := half_layer_probabilities w t ht
  let p : Fin 6 → ℝ := ![a,a,a,b,b,b]
  obtain ⟨C, hCm, hCd, hCu, hp⟩ := EqAtomless.partition μ ha MeasurableSet.univ p
    (by intro i; fin_cases i <;> simp [p, ha', hb'])
    (by simp [p, Fin.sum_univ_succ]; linarith)
  have hC : IsCellPartition C := ⟨hCm, hCd, fun ω => mem_iUnion.mp (by rw [hCu]; trivial)⟩
  let Y (i : Fin 3) := cellFun C (fun k => halfTable k i)
  have hY : IsAlloc (fun _ => (1:ℝ)) Y :=
    cell_isAlloc hC halfTable (fun k i => by fin_cases k <;> fin_cases i <;> norm_num [halfTable])
      (fun k _ _ => by fin_cases k <;> norm_num [halfTable, Fin.sum_univ_three])
  have hu (i : Fin 3) : rho μ w (Y i) = (w (a+2*b)+w a)/2 := by
    have hh := rho_cell_two_level (μ := μ) (d1 := 1/2) (d2 := 1/2) hw hC
      (by norm_num) (by norm_num) (a := fun k => halfTable k i)
      (by intro k; fin_cases k <;> fin_cases i <;> norm_num [halfTable])
    change rho μ w (Y i) = _ at hh
    rw [hh]
    fin_cases i <;> norm_num [hp, p, halfTable, Fin.sum_univ_succ] <;> ring_nf
  exact ⟨Y,hY,by simp only [hu, Fin.sum_const, nsmul_eq_mul]; exact hscore⟩

theorem sharp_wT (ha : EqAtomless.Atomless μ) :
    IsGreatest {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      v = ∑ i, rho μ EqUpsWT.wT (Y i)} (27/20) ∧ IsGreatest EqUpsWT.hset 1 := by
  refine ⟨⟨?_, ?_⟩, EqUpsWT.h_one⟩
  · obtain ⟨A, hm, hd, _, hA⟩ := EqAtomless.partition μ ha MeasurableSet.univ
      (fun _ : Fin 3 => (1:ℝ)/3) (by norm_num) (by norm_num)
    obtain ⟨hY, hv⟩ := EqUpsWT.perm_alloc (hm 0) (hm 1) (hd (by decide : (0:Fin 3) ≠ 1)) (hA 0) (hA 1)
    exact ⟨_, hY, hv.symm⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have hline (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : EqUpsWT.wT s ≤ 27/20*s := by
      unfold EqUpsWT.wT
      split_ifs <;> linarith [hs.1, hs.2]
    calc
      _ ≤ ∑ i, (0 + (27/20) * ∫ ω, Y i ω ∂μ) :=
        Finset.sum_le_sum fun i _ => rho_le_affine EqUpsWT.wT_weight
          (fun s hs => by simpa using hline s hs) (hY.1 i) (hY.2.1 i) (EqRduCor.alloc_bound hY i)
      _ = _ := by simp only [zero_add, ← Finset.mul_sum, mean_sum hY, mul_one]

/-- The envelope value for w_T with three agents and lambda = 1. -/
theorem psiHat_wT (ha : EqAtomless.Atomless μ) :
    psiHat EqUpsWT.wT (fun _ : Fin 3 => (1:ℝ)) 3 1 = 27/20 := by
  obtain ⟨Y, hY, hv⟩ := (sharp_wT (μ := μ) ha).1.1
  have hline : ∀ s ∈ Icc (0:ℝ) 1, EqUpsWT.wT s ≤ 27/20 * s := by
    intro s hs
    unfold EqUpsWT.wT
    split_ifs <;> linarith [hs.1, hs.2]
  have hmajw : ∀ q ∈ Icc (0:ℝ) 3, Psi EqUpsWT.wT (fun _ : Fin 3 => (1:ℝ)) q ≤ 27/20 * q := by
    intro q hq
    unfold Psi
    apply sSup_le_of_bound
    · rintro _ ⟨p, hp, hs, rfl⟩
      calc ∑ i, (fun _ : Fin 3 => (1:ℝ)) i * EqUpsWT.wT (p i) = ∑ i, EqUpsWT.wT (p i) := by simp
        _ ≤ ∑ i, 27/20 * p i := Finset.sum_le_sum fun i _ => hline (p i) (hp i)
        _ = 27/20 * q := by rw [← Finset.mul_sum, hs]
    · show (0:ℝ) ≤ 27/20 * q
      linarith [hq.1]
  have hlin : ConcaveOn ℝ (Icc (0:ℝ) 3) (fun q : ℝ => 27/20 * q) := by
    refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [smul_eq_mul]
    apply le_of_eq
    ring
  have hlow : ∀ F : ℝ → ℝ, ConcaveOn ℝ (Icc (0:ℝ) 3) F →
      (∀ q ∈ Icc (0:ℝ) 3, Psi EqUpsWT.wT (fun _ : Fin 3 => (1:ℝ)) q ≤ F q) → 27/20 ≤ F 1 := by
    intro F hF hmaj
    have h := alloc_psi (μ := μ) (N := 3) EqUpsWT.wT_weight (fun _ : Fin 3 => (1:ℝ)) hY
      (by norm_num) (by norm_num) hF hmaj
    simp only [one_mul] at h
    linarith [hv]
  have hbdd : BddBelow {x : ℝ | ∃ F : ℝ → ℝ, ConcaveOn ℝ (Icc (0:ℝ) 3) F ∧
      (∀ q ∈ Icc (0:ℝ) 3, Psi EqUpsWT.wT (fun _ : Fin 3 => (1:ℝ)) q ≤ F q) ∧ x = F 1} :=
    ⟨27/20, by
      rintro x ⟨F, hF, hmaj', rfl⟩
      exact hlow F hF hmaj'⟩
  have hmem : (27/20 : ℝ) * 1 ∈ {x : ℝ | ∃ F : ℝ → ℝ, ConcaveOn ℝ (Icc (0:ℝ) 3) F ∧
      (∀ q ∈ Icc (0:ℝ) 3, Psi EqUpsWT.wT (fun _ : Fin 3 => (1:ℝ)) q ≤ F q) ∧ x = F 1} :=
    ⟨fun q : ℝ => 27/20 * q, hlin, hmajw, rfl⟩
  unfold psiHat
  apply le_antisymm
  · have h1 := csInf_le hbdd hmem
    linarith [h1]
  · apply le_csInf ⟨_, hmem⟩
    rintro x ⟨F, hF, hmaj', rfl⟩
    exact hlow F hF hmaj'

/-! ### Part (b) -/

/-- Lower bound: `(3/2) Psi2(2/3) <= V(1)` where `Psi2(r) = Psi w (1,1) r` and
`V(1) = sSup` of the allocation values. -/
theorem half_lower (ha : EqAtomless.Atomless μ) (hw : IsWeight w) :
    (3/2) * Psi w (fun _ : Fin 2 => (1:ℝ)) (2/3) ≤
      sSup {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ v = ∑ i, rho μ w (Y i)} := by
  set S : Set ℝ := {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
    v = ∑ i, rho μ w (Y i)} with hSdef
  have hbdd : BddAbove S := by
    refine ⟨9/2, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    have h := three_agent_upper (μ := μ) hw hY (F := fun _ : ℝ => (3:ℝ))
      (concaveOn_const _ (convex_Icc _ _))
      (fun a b ha0 hb0 hab => by
        have h1 := w_mem hw (⟨ha0, by linarith⟩ : a ∈ Icc (0:ℝ) 1)
        have h2 := w_mem hw (⟨hb0, by linarith⟩ : b ∈ Icc (0:ℝ) 1)
        show w a + w b ≤ 3
        linarith [h1.2, h2.2])
    calc ∑ i, rho μ w (Y i) ≤ (3/2) * (fun _ : ℝ => (3:ℝ)) (2/3) := h
      _ = 9/2 := by norm_num
  have hSne : S.Nonempty := by
    obtain ⟨Y, hY, _⟩ := three_agent_lower (μ := μ) ha hw 0 ⟨le_rfl, by norm_num⟩
    exact ⟨_, Y, hY, rfl⟩
  have hTne : Set.Nonempty {v : ℝ | ∃ p : Fin 2 → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) ∧
      ∑ i, p i = 2/3 ∧ v = ∑ i, (fun _ : Fin 2 => (1:ℝ)) i * w (p i)} :=
    ⟨_, ![2/3, 0], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two], rfl⟩
  unfold Psi
  have key : sSup {v : ℝ | ∃ p : Fin 2 → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) ∧
      ∑ i, p i = 2/3 ∧ v = ∑ i, (fun _ : Fin 2 => (1:ℝ)) i * w (p i)} ≤ (2/3) * sSup S := by
    apply csSup_le hTne
    rintro _ ⟨p, hp, hs, rfl⟩
    simp only [Fin.sum_univ_two, one_mul] at hs ⊢
    have hp0 : p 0 ∈ Icc (0:ℝ) (2/3) := ⟨(hp 0).1, by linarith [(hp 1).1]⟩
    obtain ⟨Y, hY, hv⟩ := three_agent_lower (μ := μ) ha hw (p 0) hp0
    have hp1 : 2/3 - p 0 = p 1 := by linarith
    rw [hp1] at hv
    have hmem : (3/2) * (w (p 0) + w (p 1)) ∈ S := ⟨Y, hY, hv.symm⟩
    have hle := le_csSup hbdd hmem
    linarith
  linarith

/-- Upper bound: `V(1) <= (3/2) psiHat2(2/3)` where `psiHat2` is the concave envelope on `[0,1]`
of the pair sums. -/
theorem sup_upper (ha : EqAtomless.Atomless μ) (hw : IsWeight w) :
    sSup {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ v = ∑ i, rho μ w (Y i)} ≤
      (3/2) * psiHat w (fun _ : Fin 2 => (1:ℝ)) 1 (2/3) := by
  set S : Set ℝ := {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
    v = ∑ i, rho μ w (Y i)} with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨Y, hY, _⟩ := three_agent_lower (μ := μ) ha hw 0 ⟨le_rfl, by norm_num⟩
    exact ⟨_, Y, hY, rfl⟩
  have hAne : Set.Nonempty {x : ℝ | ∃ F : ℝ → ℝ, ConcaveOn ℝ (Icc (0:ℝ) 1) F ∧
      (∀ q ∈ Icc (0:ℝ) 1, Psi w (fun _ : Fin 2 => (1:ℝ)) q ≤ F q) ∧ x = F (2/3)} :=
    ⟨_, fun _ => 2, concaveOn_const _ (convex_Icc _ _), fun q _ => by
      have := Psi_le_const hw (fun _ : Fin 2 => (1:ℝ)) q
      simpa using this, rfl⟩
  have hlow : (2/3) * sSup S ≤ psiHat w (fun _ : Fin 2 => (1:ℝ)) 1 (2/3) := by
    unfold psiHat
    apply le_csInf hAne
    rintro _ ⟨F, hF, hmaj, rfl⟩
    have hS' : sSup S ≤ (3/2) * F (2/3) := by
      apply csSup_le hSne
      rintro _ ⟨Y, hY, rfl⟩
      apply three_agent_upper (μ := μ) hw hY hF
      intro a b ha0 hb0 hab
      have ha1 : a ≤ 1 := by linarith
      have hb1 : b ≤ 1 := by linarith
      have hp : ∀ i, (![a, b] : Fin 2 → ℝ) i ∈ Icc (0:ℝ) 1 := by
        intro i
        fin_cases i <;> simp [ha0, hb0, ha1, hb1]
      have hsum : ∑ i, (![a, b] : Fin 2 → ℝ) i ∈ Icc (0:ℝ) 1 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        exact ⟨by linarith, hab⟩
      have h := majorant_hdom hw (fun _ : Fin 2 => (1:ℝ)) hmaj hp hsum
      simpa [Fin.sum_univ_two] using h
    linarith
  linarith

/-- If the envelope touches `Psi` at `2/3`, the three-agent value equals the half-layer value. -/
theorem V_eq_L_of_contact (ha : EqAtomless.Atomless μ) (hw : IsWeight w)
    (hc : psiHat w (fun _ : Fin 2 => (1:ℝ)) 1 (2/3) = Psi w (fun _ : Fin 2 => (1:ℝ)) (2/3)) :
    (3/2) * Psi w (fun _ : Fin 2 => (1:ℝ)) (2/3) =
      sSup {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ v = ∑ i, rho μ w (Y i)} := by
  apply le_antisymm (half_lower ha hw)
  have := sup_upper (μ := μ) ha hw
  rw [hc] at this
  exact this

/-! ### Attainment (uses the explicit continuity hypothesis `hcont`; owner approval needed) -/

/-- Under continuity of `w` on `[0,1]`, the supremum defining `Psi2(2/3)` is a maximum:
`Psi2(2/3) = w(s) + w(2/3 - s)` for some `s` in `[0, 2/3]`. -/
theorem psi2_attained (hw : IsWeight w) (hcont : ContinuousOn w (Icc (0:ℝ) 1)) :
    ∃ s ∈ Icc (0:ℝ) (2/3), Psi w (fun _ : Fin 2 => (1:ℝ)) (2/3) = w s + w (2/3 - s) := by
  have hKc : IsCompact (Icc (0:ℝ) (2/3)) := isCompact_Icc
  have hKsub : Icc (0:ℝ) (2/3) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hw0 : ContinuousOn w (Icc (0:ℝ) (2/3)) := hcont.mono hKsub
  have hmaps : MapsTo (fun s : ℝ => 2/3 - s) (Icc (0:ℝ) (2/3)) (Icc (0:ℝ) 1) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hf : ContinuousOn (fun s : ℝ => 2/3 - s) (Icc (0:ℝ) (2/3)) :=
    continuousOn_const.sub continuousOn_id
  have hw2 : ContinuousOn (fun s : ℝ => w (2/3 - s)) (Icc (0:ℝ) (2/3)) :=
    hcont.comp hf hmaps
  have hg : ContinuousOn (fun s : ℝ => w s + w (2/3 - s)) (Icc (0:ℝ) (2/3)) :=
    hw0.add hw2
  obtain ⟨s, hsK, hmax⟩ := hKc.exists_isMaxOn ⟨0, le_rfl, by norm_num⟩ hg
  have hmax' : ∀ x ∈ Icc (0:ℝ) (2/3), w x + w (2/3 - x) ≤ w s + w (2/3 - s) :=
    fun x hx => isMaxOn_iff.mp hmax x hx
  have hTne : Set.Nonempty {v : ℝ | ∃ p : Fin 2 → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) ∧
      ∑ i, p i = 2/3 ∧ v = ∑ i, (fun _ : Fin 2 => (1:ℝ)) i * w (p i)} :=
    ⟨_, ![2/3, 0], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two], rfl⟩
  refine ⟨s, hsK, le_antisymm ?_ ?_⟩
  · unfold Psi
    apply csSup_le hTne
    rintro _ ⟨p, hp, hs, rfl⟩
    have hs' := hs
    rw [Fin.sum_univ_two] at hs'
    have hp1 : p 1 = 2/3 - p 0 := by linarith
    have hp0 : p 0 ∈ Icc (0:ℝ) (2/3) := ⟨(hp 0).1, by linarith [(hp 1).1]⟩
    calc ∑ i, (fun _ : Fin 2 => (1:ℝ)) i * w (p i) = w (p 0) + w (p 1) := by
          simp [Fin.sum_univ_two]
      _ = w (p 0) + w (2/3 - p 0) := by rw [hp1]
      _ ≤ w s + w (2/3 - s) := hmax' (p 0) hp0
  · have hbdd : BddAbove {v : ℝ | ∃ p : Fin 2 → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) ∧
        ∑ i, p i = 2/3 ∧ v = ∑ i, (fun _ : Fin 2 => (1:ℝ)) i * w (p i)} := by
      refine ⟨∑ i, |(fun _ : Fin 2 => (1:ℝ)) i|, ?_⟩
      rintro _ ⟨q, hq, _, rfl⟩
      exact sum_l_w_le hw (fun _ : Fin 2 => (1:ℝ)) hq
    have hA : s ∈ Icc (0:ℝ) 1 := ⟨hsK.1, by linarith [hsK.2]⟩
    have hB : 2/3 - s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hsK.2], by linarith [hsK.1]⟩
    have hp : ∀ i : Fin 2, (![s, 2/3 - s] : Fin 2 → ℝ) i ∈ Icc (0:ℝ) 1 :=
      Fin.forall_fin_two.2 ⟨hA, hB⟩
    have hsum : ∑ i, (![s, 2/3 - s] : Fin 2 → ℝ) i = 2/3 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring
    have hval : ∑ i, (fun _ : Fin 2 => (1:ℝ)) i * w ((![s, 2/3 - s] : Fin 2 → ℝ) i)
        = w s + w (2/3 - s) := by
      simp [Fin.sum_univ_two]
    have hmem : w s + w (2/3 - s) ∈ {v : ℝ | ∃ p : Fin 2 → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) ∧
        ∑ i, p i = 2/3 ∧ v = ∑ i, (fun _ : Fin 2 => (1:ℝ)) i * w (p i)} :=
      ⟨![s, 2/3 - s], hp, hsum, hval.symm⟩
    unfold Psi
    exact le_csSup hbdd hmem

/-- Attainment of the half-layer allocation (under `hcont`): there is a split `s` in `[0,2/3]`
and an explicit three-agent allocation `Y` of `1` with `sum_i rho(Y_i) = (3/2) Psi2(2/3)`. -/
theorem half_attained (ha : EqAtomless.Atomless μ) (hw : IsWeight w)
    (hcont : ContinuousOn w (Icc (0:ℝ) 1)) :
    ∃ s ∈ Icc (0:ℝ) (2/3), ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      ∑ i, rho μ w (Y i) = (3/2) * Psi w (fun _ : Fin 2 => (1:ℝ)) (2/3) := by
  obtain ⟨s, hs, heq⟩ := psi2_attained hw hcont
  obtain ⟨Y, hY, hv⟩ := three_agent_lower (μ := μ) ha hw s hs
  exact ⟨s, hs, Y, hY, by rw [heq, hv]⟩

/-- Sandwich with attained `L` (under `hcont`): `L(w) <= V <= (3/2) psiHat2(2/3)`, and `L(w)` is
realised by an explicit allocation at split `s`. -/
theorem half_attained_sandwich (ha : EqAtomless.Atomless μ) (hw : IsWeight w)
    (hcont : ContinuousOn w (Icc (0:ℝ) 1)) :
    ∃ s ∈ Icc (0:ℝ) (2/3), ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
      ∑ i, rho μ w (Y i) = (3/2) * Psi w (fun _ : Fin 2 => (1:ℝ)) (2/3) ∧
      (3/2) * Psi w (fun _ : Fin 2 => (1:ℝ)) (2/3) ≤
        sSup {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ v = ∑ i, rho μ w (Y i)} ∧
      sSup {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ v = ∑ i, rho μ w (Y i)} ≤
        (3/2) * psiHat w (fun _ : Fin 2 => (1:ℝ)) 1 (2/3) := by
  obtain ⟨s, hs, Y, hY, hv⟩ := half_attained (μ := μ) ha hw hcont
  exact ⟨s, hs, Y, hY, hv, half_lower ha hw, sup_upper ha hw⟩


/-! ### Full assembly (opus) -/

/-- `w_T` is continuous (the pieces agree at `1/2` and at `2/3`). -/
theorem wT_continuous : Continuous EqUpsWT.wT := by
  unfold EqUpsWT.wT
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    have hx' : x = 2/3 := hx
    rw [hx']
    norm_num
  · intro x hx
    have hx' : x = 1/2 := hx
    rw [hx']
    norm_num

/-- Under continuity of `w` on `[0,1]`, `Psi w l r` is an attained maximum for every `r ∈ [0,n]`. -/
theorem Psi_attained {n : ℕ} {w : ℝ → ℝ} (hcont : ContinuousOn w (Icc (0:ℝ) 1))
    (l : Fin n → ℝ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) n) :
    IsGreatest {v | ∃ p : Fin n → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) ∧ ∑ i, p i = r ∧
      v = ∑ i, l i * w (p i)} (Psi w l r) := by
  set K : Set (Fin n → ℝ) := {p | (∀ i, p i ∈ Icc (0:ℝ) 1) ∧ ∑ i, p i = r} with hKdef
  have hK : IsCompact K := by
    have h1 : IsCompact (Set.pi univ fun _ : Fin n => Icc (0:ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have h2 : IsClosed {p : Fin n → ℝ | ∑ i, p i = r} :=
      isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
    have : K = (Set.pi univ fun _ : Fin n => Icc (0:ℝ) 1) ∩ {p | ∑ i, p i = r} := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i _ => h1 i, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i => h1 i (Set.mem_univ i), h2⟩
    rw [this]
    exact h1.inter_right h2
  have hne : K.Nonempty := by
    refine ⟨fun _ => r / n, fun _ => ⟨div_nonneg hr.1 (Nat.cast_nonneg n),
      div_le_one_of_le₀ hr.2 (Nat.cast_nonneg n)⟩, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hn : (n:ℝ) = 0
    · have : r = 0 := le_antisymm (hn ▸ hr.2) hr.1
      rw [hn, this]
      simp
    · field_simp
  have hf : ContinuousOn (fun p : Fin n → ℝ => ∑ i, l i * w (p i)) K := by
    apply continuousOn_finset_sum
    intro i _
    exact continuousOn_const.mul
      (hcont.comp (continuous_apply i).continuousOn (fun p hp => hp.1 i))
  obtain ⟨p, hpK, hmax⟩ := hK.exists_isMaxOn hne hf
  have hG : IsGreatest {v | ∃ p : Fin n → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) ∧ ∑ i, p i = r ∧
      v = ∑ i, l i * w (p i)} (∑ i, l i * w (p i)) := by
    refine ⟨⟨p, hpK.1, hpK.2, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, hs, rfl⟩
    exact isMaxOn_iff.mp hmax q ⟨hq, hs⟩
  have hP : Psi w l r = ∑ i, l i * w (p i) := hG.csSup_eq
  rw [hP]
  exact hG

/-- The half-layer allocation, stated explicitly: a cell partition `C` of `Ω` into six cells, the first
three carrying the permutations `(1,0,0),(0,1,0),(0,0,1)` with probability `a` each and the last three
carrying `(1/2,1/2,0),(1/2,0,1/2),(0,1/2,1/2)` with probability `b` each (`3a+3b = 1`); agent `i`
receives `halfTable k i` on cell `k`. Its value is `(3/2)(w s + w(2/3-s))`. -/
theorem half_layer_alloc (ha : EqAtomless.Atomless μ) (hw : IsWeight w)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) (2/3)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 3*a + 3*b = 1 ∧ ∃ C : Fin 6 → Set Ω, IsCellPartition C ∧
      (∀ k, μ.real (C k) = (![a, a, a, b, b, b] : Fin 6 → ℝ) k) ∧
      IsAlloc (fun _ => (1:ℝ)) (fun i => cellFun C (fun k => halfTable k i)) ∧
      ∑ i, rho μ w (cellFun C (fun k => halfTable k i)) = (3/2)*(w s + w (2/3-s)) := by
  suffices build : ∀ t ∈ Icc (1/3:ℝ) (2/3),
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 3*a + 3*b = 1 ∧ ∃ C : Fin 6 → Set Ω, IsCellPartition C ∧
        (∀ k, μ.real (C k) = (![a, a, a, b, b, b] : Fin 6 → ℝ) k) ∧
        IsAlloc (fun _ => (1:ℝ)) (fun i => cellFun C (fun k => halfTable k i)) ∧
        ∑ i, rho μ w (cellFun C (fun k => halfTable k i)) = (3/2)*(w t + w (2/3-t)) by
    by_cases h : 1/3 ≤ s
    · exact build s ⟨h, hs.2⟩
    · obtain ⟨a, b, h1, h2, h3, C, hC, hp, hY, hv⟩ :=
        build (2/3-s) ⟨by linarith, by linarith [hs.1]⟩
      refine ⟨a, b, h1, h2, h3, C, hC, hp, hY, ?_⟩
      rw [hv, sub_sub_cancel]
      ring
  intro t ht
  obtain ⟨a, b, ha', hb', hab, htab, hscore⟩ := half_layer_probabilities w t ht
  let p : Fin 6 → ℝ := ![a, a, a, b, b, b]
  obtain ⟨C, hCm, hCd, hCu, hp⟩ := EqAtomless.partition μ ha MeasurableSet.univ p
    (by intro i; fin_cases i <;> simp [p, ha', hb'])
    (by simp [p, Fin.sum_univ_succ]; linarith)
  have hC : IsCellPartition C := ⟨hCm, hCd, fun ω => mem_iUnion.mp (by rw [hCu]; trivial)⟩
  let Y (i : Fin 3) := cellFun C (fun k => halfTable k i)
  have hY : IsAlloc (fun _ => (1:ℝ)) Y :=
    cell_isAlloc hC halfTable (fun k i => by fin_cases k <;> fin_cases i <;> norm_num [halfTable])
      (fun k _ _ => by fin_cases k <;> norm_num [halfTable, Fin.sum_univ_three])
  have hu (i : Fin 3) : rho μ w (Y i) = (w (a+2*b)+w a)/2 := by
    have hh := rho_cell_two_level (μ := μ) (d1 := 1/2) (d2 := 1/2) hw hC
      (by norm_num) (by norm_num) (a := fun k => halfTable k i)
      (by intro k; fin_cases k <;> fin_cases i <;> norm_num [halfTable])
    change rho μ w (Y i) = _ at hh
    rw [hh]
    fin_cases i <;> norm_num [hp, p, halfTable, Fin.sum_univ_succ] <;> ring_nf
  refine ⟨a, b, ha', hb', hab, C, hC, hp, hY, ?_⟩
  change ∑ i, rho μ w (Y i) = _
  simp only [hu, Fin.sum_const, nsmul_eq_mul]
  exact hscore

/-- `V(1)` for three agents and `λ = 1`: the supremum of `Σ_i ρ_w(Y_i)` over allocations of `1`. -/
noncomputable def Vval {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') (w' : ℝ → ℝ) : ℝ :=
  sSup {v | ∃ Y : Fin 3 → Ω' → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ v = ∑ i, rho μ' w' (Y i)}

/-- `L(w) = (3/2) Psi_2(2/3)`. -/
noncomputable def Lval (w' : ℝ → ℝ) : ℝ := (3/2) * Psi w' (fun _ : Fin 2 => (1:ℝ)) (2/3)

/-- The jackpot scores `Σ_i w(p_i)`, `p ∈ Δ_3`, and `h(1)` = their supremum. -/
def hsetGen (w' : ℝ → ℝ) : Set ℝ :=
  {v | ∃ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ v = ∑ i, w' (p i)}

noncomputable def hval (w' : ℝ → ℝ) : ℝ := sSup (hsetGen w')

/-- **eq:ups:half**, full statement. Hypotheses: atomless probability space, `w` a weighting function
continuous on `[0,1]`. -/
theorem eq_ups_half_full (ha : EqAtomless.Atomless μ) (hw : IsWeight w)
    (hcont : ContinuousOn w (Icc (0:ℝ) 1)) :
    -- (a) the envelope bound, every n, every (real) weight vector, every allocation of 1
    (∀ (n : ℕ) (l : Fin n → ℝ) (A : Fin n → Ω → ℝ), IsAlloc (fun _ => (1:ℝ)) A →
        ∑ i, l i * rho μ w (A i) ≤ psiHat w l n 1) ∧
    -- Psi (hence Psi_2 = the case n = 2, l = 1) is an attained maximum on [0,n]
    (∀ (n : ℕ) (l : Fin n → ℝ) (r : ℝ), r ∈ Icc (0:ℝ) n →
        IsGreatest {v | ∃ p : Fin n → ℝ, (∀ i, p i ∈ Icc (0:ℝ) 1) ∧ ∑ i, p i = r ∧
          v = ∑ i, l i * w (p i)} (Psi w l r)) ∧
    -- w_T (continuous): psiHat(1) = 27/20 = V(1) (attained) > 1 = h(1) (attained)
    (Continuous EqUpsWT.wT ∧ psiHat EqUpsWT.wT (fun _ : Fin 3 => (1:ℝ)) 3 1 = 27/20 ∧
      IsGreatest {v | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧
        v = ∑ i, rho μ EqUpsWT.wT (Y i)} (27/20) ∧
      Vval μ EqUpsWT.wT = 27/20 ∧ IsGreatest (hsetGen EqUpsWT.wT) 1 ∧
      hval EqUpsWT.wT = 1 ∧ (1:ℝ) < 27/20) ∧
    -- (b) L(w) <= V(1) <= (3/2) psiHat_2^{01}(2/3)
    (Lval w ≤ Vval μ w ∧ Vval μ w ≤ (3/2) * psiHat w (fun _ : Fin 2 => (1:ℝ)) 1 (2/3)) ∧
    -- L(w) is the value of an explicit half-layer allocation
    (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 3*a + 3*b = 1 ∧ ∃ C : Fin 6 → Set Ω, IsCellPartition C ∧
      (∀ k, μ.real (C k) = (![a, a, a, b, b, b] : Fin 6 → ℝ) k) ∧
      IsAlloc (fun _ => (1:ℝ)) (fun i => cellFun C (fun k => halfTable k i)) ∧
      ∑ i, rho μ w (cellFun C (fun k => halfTable k i)) = Lval w) ∧
    -- contact: V(1) = L(w), and V(1) = h(1) iff L(w) = h(1)
    (psiHat w (fun _ : Fin 2 => (1:ℝ)) 1 (2/3) = Psi w (fun _ : Fin 2 => (1:ℝ)) (2/3) →
      Vval μ w = Lval w ∧ (Vval μ w = hval w ↔ Lval w = hval w)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n l A hA
    have hn1 : (1:ℝ) ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exfalso
        have hE : IsEmpty Ω := ⟨fun ω => by have := hA.2.2 ω; simp at this⟩
        have h1 := measure_univ (μ := μ)
        rw [Set.univ_eq_empty_iff.mpr hE, measure_empty] at h1
        exact zero_ne_one h1
      · exact_mod_cast h
    exact alloc_le_psiHat hw l hA le_rfl hn1
  · intro n l r hr
    exact Psi_attained hcont l hr
  · exact ⟨wT_continuous, psiHat_wT ha, (sharp_wT ha).1, (sharp_wT (μ := μ) ha).1.csSup_eq,
      EqUpsWT.h_one, EqUpsWT.h_one.csSup_eq, by norm_num⟩
  · exact ⟨half_lower ha hw, sup_upper ha hw⟩
  · obtain ⟨s, hs, heq⟩ := psi2_attained hw hcont
    obtain ⟨a, b, h1, h2, h3, C, hC, hp, hY, hv⟩ := half_layer_alloc (μ := μ) ha hw s hs
    refine ⟨a, b, h1, h2, h3, C, hC, hp, hY, ?_⟩
    rw [hv]
    unfold Lval
    rw [heq]
  · intro hc
    have hVL : Vval μ w = Lval w := (V_eq_L_of_contact ha hw hc).symm
    exact ⟨hVL, by rw [hVL]⟩

#print axioms alloc_psi
#print axioms jensen_tangent
#print axioms psi_majorisation
#print axioms alloc_le_psiHat
#print axioms psiHat_wT
#print axioms half_lower
#print axioms sup_upper
#print axioms V_eq_L_of_contact
#print axioms pair_bound
#print axioms three_agent_upper
#print axioms three_agent_lower
#print axioms sharp_wT
#print axioms psi2_attained
#print axioms half_attained
#print axioms wT_continuous
#print axioms Psi_attained
#print axioms half_layer_alloc
#print axioms eq_ups_half_full

end EqUpsHalf
