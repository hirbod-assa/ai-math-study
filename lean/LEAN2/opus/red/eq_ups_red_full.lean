/-
eq:ups:red (Corollary "reduction to the jackpot conjecture", APPROACH/claims/eq.tex l.266),
opus/red worker, 12 Dec 2026.  Main theorem: `EqUpsRedOpus.eq_ups_red_full`.

Setting (eq.tex notation section, subsection eq:ups, Theorem eq:ups:O1): a probability space with
ER (a uniform random variable U), constant wealth `X ≡ x ∈ (0,x0]`, `n ≥ 2` RDU agents with the
H-RDU utility `u` (concave, increasing, `u(0)=0 < u(x0)`, linear on `[0,x0]`) and a common
continuous cavex weighting function `w`; agent utility `U(Y) = ρ_w(u(Y))`.
J_n (eq.tex l.217): `V(λ) = h(λ)` for all `λ ∈ ℝ^n_+`, with `V`, `h` at unit wealth (RedDesc.Jn).

(1) J_n for w ⇒ `K(x) = a x conv ŵ(Δ_n) - ℝ^n_+` (a = u(x0)/x0), K(x) convex, every Pareto
    optimum λ-optimal for some λ ∈ Δ_n; also: the jackpot with winning probabilities p has utility
    vector `a x ŵ(p)`.
(2) J_n under H-RDU for every n ⇒ J_3 for every continuous cavex w with γ(w) > 0, including w_g.
(3) cavex w with 0 < γ < 1/3 and J_3 false ⇒ for every n ≥ 1/γ, w satisfies H-RDU for n and
    J_n fails for it (so "J_n under H-RDU" is refuted).

Module chain (all in opus/red, LEAN_PATH = opus/red/lib : eq/lib):
RedBase → RedNest, RedMax, RedApprox, RedDesc → RedConv (RedMax) → RedHull → (tk_analytic) → this.
-/
import RedHull
import RedDesc
import tk_analytic

open MeasureTheory Set Filter Topology

namespace EqUpsRedOpus
open EqBase

section rdu
variable {Ω : Type*} [MeasurableSpace Ω]

/-- RDU utility `ρ_w(u(Y))` -/
noncomputable def Urdu (μ : Measure Ω) (w u : ℝ → ℝ) (Y : Ω → ℝ) : ℝ :=
  rho μ w (fun ω => u (Y ω))

/-- `K(x) = UPS(x) - ℝ^n_+` for the RDU agents -/
def Kr {n : ℕ} (μ : Measure Ω) (w u : ℝ → ℝ) (x : ℝ) : Set (Fin n → ℝ) :=
  {v | ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ v ≤ fun i => Urdu μ w u (Y i)}

/-- Pareto optimal allocation of the constant wealth `x` -/
def IsPOr {n : ℕ} (μ : Measure Ω) (w u : ℝ → ℝ) (x : ℝ) (Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc (fun _ => x) Y ∧ ¬ ∃ Z : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Z ∧
    (∀ i, Urdu μ w u (Y i) ≤ Urdu μ w u (Z i)) ∧ ∃ i, Urdu μ w u (Y i) < Urdu μ w u (Z i)

/-- λ-optimal allocation of the constant wealth `x` -/
def IsLamOptr {n : ℕ} (μ : Measure Ω) (w u : ℝ → ℝ) (x : ℝ) (lam : Fin n → ℝ)
    (Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc (fun _ => x) Y ∧ ∀ Z : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Z →
    ∑ i, lam i * Urdu μ w u (Z i) ≤ ∑ i, lam i * Urdu μ w u (Y i)

end rdu

/-- the utility part of H-RDU: `u` concave and increasing on `[0,∞)`, `u(0) = 0 < u(x0)`, `u`
linear (affine) on `[0, x0]` -/
def HRDUu (u : ℝ → ℝ) (x0 : ℝ) : Prop :=
  0 < x0 ∧ ConcaveOn ℝ (Ici 0) u ∧ MonotoneOn u (Ici 0) ∧ u 0 = 0 ∧ 0 < u x0 ∧
    ∃ c d : ℝ, ∀ y ∈ Icc 0 x0, u y = c + d * y

section scaling
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w u : ℝ → ℝ} {x0 x : ℝ} {n : ℕ}

lemma u_lin (hu : HRDUu u x0) {y : ℝ} (hy : y ∈ Icc 0 x0) : u y = u x0 / x0 * y := by
  obtain ⟨hx0, -, -, hu0, -, c, d, hcd⟩ := hu
  have h0 := hcd 0 ⟨le_rfl, hx0.le⟩
  have h1 := hcd x0 ⟨hx0.le, le_rfl⟩
  rw [hu0, mul_zero, add_zero] at h0
  rw [hcd y hy, ← h0, zero_add, h1, ← h0, zero_add]
  field_simp

lemma a_pos (hu : HRDUu u x0) : 0 < u x0 / x0 := div_pos hu.2.2.2.2.1 hu.1

lemma alloc_le_x {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => x) Y) (i : Fin n) (ω : Ω) :
    Y i ω ≤ x := by
  have h : ∑ j, Y j ω = x := hY.2.2 ω
  rw [← h]
  exact Finset.single_le_sum (fun j _ => hY.2.1 j ω) (Finset.mem_univ i)

lemma alloc_div {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => x) Y) (hx : 0 < x) :
    IsAlloc (fun _ => (1:ℝ)) (fun i ω => Y i ω / x) := by
  refine ⟨fun i => (hY.1 i).div_const x, fun i ω => div_nonneg (hY.2.1 i ω) hx.le, fun ω => ?_⟩
  have h : ∑ j, Y j ω = x := hY.2.2 ω
  show ∑ j, Y j ω / x = 1
  rw [← Finset.sum_div, h, div_self hx.ne']

lemma alloc_mul {Z : Fin n → Ω → ℝ} (hZ : IsAlloc (fun _ => (1:ℝ)) Z) (hx : 0 < x) :
    IsAlloc (fun _ => x) (fun i ω => x * Z i ω) := by
  refine ⟨fun i => (hZ.1 i).const_mul x, fun i ω => mul_nonneg hx.le (hZ.2.1 i ω), fun ω => ?_⟩
  have h : ∑ j, Z j ω = 1 := hZ.2.2 ω
  show ∑ j, x * Z j ω = x
  rw [← Finset.mul_sum, h, mul_one]

/-- on allocations of `x ≤ x0` the RDU utility is `a x ρ_w(Y/x)` -/
lemma Urdu_scale (hu : HRDUu u x0) (hx : 0 < x) (hxx : x ≤ x0) {Y : Fin n → Ω → ℝ}
    (hY : IsAlloc (fun _ => x) Y) (i : Fin n) :
    Urdu μ w u (Y i) = u x0 / x0 * x * rho μ w (fun ω => Y i ω / x) := by
  unfold Urdu
  have e : (fun ω => u (Y i ω)) = fun ω => u x0 / x0 * (x * (Y i ω / x)) := by
    funext ω
    rw [u_lin hu ⟨hY.2.1 i ω, (alloc_le_x hY i ω).trans hxx⟩]
    field_simp
  rw [e, rho_smul _ (a_pos hu), rho_smul _ hx]
  ring

lemma div_mul_cancel_fun {Z : Ω → ℝ} (hx : 0 < x) : (fun ω => x * Z ω / x) = Z := by
  funext ω; field_simp

end scaling

section part1
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℝ → ℝ}

/-- J_n (the value identity `V = h`) gives the set form `UPS(1) ⊆ conv ŵ(Δ_n) - ℝ^n_+` -/
theorem ups_sub_of_Jn {n : ℕ} (hn : 0 < n) (hw : IsWeight w) (hcont : ContinuousOn w (Icc 0 1))
    (hJ : Jn μ w n) {Z : Fin n → Ω → ℝ} (hZ : IsAlloc (fun _ => (1:ℝ)) Z) :
    (fun i => rho μ w (Z i)) ∈ Cset w n := by
  classical
  by_contra hnot
  have hne : (Cset w n).Nonempty := by
    set i0 : Fin n := ⟨0, hn⟩
    refine ⟨what w (fun i => if i = i0 then (1:ℝ) else 0), _,
      subset_convexHull ℝ _ ⟨_, ⟨fun i => by by_cases h : i = i0 <;> simp [h], by simp⟩, rfl⟩,
      le_rfl⟩
  obtain ⟨lam, hl, us, hus, hlt⟩ := separate_closed (Cset_convex w) (Cset_closed hcont) hne
    Cset_down hnot
  have hV : ∑ i, lam i * rho μ w (Z i) ≤ Vval μ w lam :=
    le_csSup (Vset_bdd hw hl) ⟨Z, hZ, rfl⟩
  have hh : hval w lam ≤ us := by
    refine csSup_le (hset_ne hn lam) ?_
    rintro r ⟨p, hp, rfl⟩
    exact (hus (what w p) ⟨what w p, subset_convexHull ℝ _ ⟨p, hp, rfl⟩, le_rfl⟩).le
  rw [hJ lam hl] at hV
  linarith

/-- jackpot realisation for the RDU agents: the jackpot allocation of `x` with winning
probabilities `p ∈ Δ_n` has utility vector `a x ŵ(p)` -/
theorem jackpot_rdu (hER : ER μ) (hw : IsWeight w) {n : ℕ} (hn : 0 < n) {u : ℝ → ℝ} {x0 x : ℝ}
    (hu : HRDUu u x0) (hx : 0 < x) (hxx : x ≤ x0) {p : Fin n → ℝ} (hp : p ∈ Dn n) :
    ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ IsJackpot μ (fun _ => x) Y ∧
      ∀ i, Urdu μ w u (Y i) = u x0 / x0 * x * w (p i) := by
  obtain ⟨Z, hZ, ⟨A, hAm, hAd, hAu, hAe⟩, hZu⟩ := jackpot_realise hER hw hn hp
  refine ⟨fun i ω => x * Z i ω, alloc_mul hZ hx, ⟨A, hAm, hAd, hAu, fun i => ?_⟩, fun i => ?_⟩
  · filter_upwards [hAe i] with ω hω
    show x * Z i ω = (A i).indicator (fun _ => x) ω
    rw [hω]
    by_cases h : ω ∈ A i <;> simp [h]
  · rw [Urdu_scale hu hx hxx (alloc_mul hZ hx) i, div_mul_cancel_fun hx, hZu i]

/-- Corollary eq:ups:red, first assertion -/
theorem part1 (hER : ER μ) {n : ℕ} (hn : 2 ≤ n) (hw : IsWeight w) (hcav : IsCavex w)
    {u : ℝ → ℝ} {x0 x : ℝ} (hu : HRDUu u x0) (hx : 0 < x) (hxx : x ≤ x0) (hJ : Jn μ w n) :
    Kr μ w u x = {v | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ (u x0 / x0 * x) • c} ∧
      Convex ℝ (Kr (n := n) μ w u x) ∧
      ∀ Y : Fin n → Ω → ℝ, IsPOr μ w u x Y → ∃ lam ∈ Dn n, IsLamOptr μ w u x lam Y := by
  have hn0 : 0 < n := by omega
  have hcont := hcav.1
  set s := u x0 / x0 * x with hs
  have hspos : 0 < s := mul_pos (a_pos hu) hx
  have hEq : Kr μ w u x = {v | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ s • c} := by
    ext v
    constructor
    · rintro ⟨Y, hY, hvY⟩
      obtain ⟨c, hc, hle⟩ := ups_sub_of_Jn hn0 hw hcont hJ (alloc_div hY hx)
      refine ⟨c, hc, fun i => ?_⟩
      have := hvY i
      simp only at this
      rw [Urdu_scale hu hx hxx hY i] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      exact this.trans (mul_le_mul_of_nonneg_left (hle i) hspos.le)
    · rintro ⟨c, hc, hvc⟩
      obtain ⟨Z, hZ, hcZ⟩ := hull_attain hER hn0 hw hcav ⟨c, hc, le_rfl⟩
      refine ⟨fun i ω => x * Z i ω, alloc_mul hZ hx, fun i => ?_⟩
      simp only
      rw [Urdu_scale hu hx hxx (alloc_mul hZ hx) i, div_mul_cancel_fun hx]
      have := hvc i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hcZ i) hspos.le)
  have hconv : Convex ℝ (Kr (n := n) μ w u x) := by
    rw [hEq]
    rintro v1 ⟨c1, hc1, h1⟩ v2 ⟨c2, hc2, h2⟩ a b ha hb hab
    refine ⟨a • c1 + b • c2, convex_convexHull ℝ _ hc1 hc2 ha hb hab, fun i => ?_⟩
    have e1 := h1 i
    have e2 := h2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
    nlinarith
  have hdown : ∀ v c, c ∈ Kr (n := n) μ w u x → v ≤ c → v ∈ Kr (n := n) μ w u x := by
    rintro v c ⟨Y, hY, hcY⟩ hvc
    exact ⟨Y, hY, hvc.trans hcY⟩
  refine ⟨hEq, hconv, fun Y hPO => ?_⟩
  set uY : Fin n → ℝ := fun i => Urdu μ w u (Y i)
  have huY : uY ∈ Kr (n := n) μ w u x := ⟨Y, hPO.1, le_rfl⟩
  have hint : uY ∉ interior (Kr (n := n) μ w u x) := by
    intro hin
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior uY hin
    have hmem : (fun i => uY i + ε / 2) ∈ Kr (n := n) μ w u x := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, show uY i + ε / 2 - uY i = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith
    obtain ⟨Z, hZ, hZle⟩ := hmem
    refine hPO.2 ⟨Z, hZ, fun i => ?_, ⟨0, hn0⟩, ?_⟩
    · have := hZle i; simp only [uY] at this; linarith
    · have := hZle ⟨0, hn0⟩; simp only [uY] at this; linarith
  obtain ⟨lam, hlam, hsup⟩ := support hn0 hconv hdown huY hint
  exact ⟨lam, hlam, hPO.1, fun Z hZ => hsup _ ⟨Z, hZ, le_rfl⟩⟩

end part1

/-- `w_g` (g = 0.71) is a continuous cavex weighting function with `γ(w_g) = β > 0` -/
theorem wg_facts : IsWeight EqTK.wTK ∧ IsCavex EqTK.wTK ∧
    IsConcEnv EqTK.wTK EqRduTkAnalytic.wbTK ∧
    IsGreatest (gammaSet EqTK.wTK EqRduTkAnalytic.wbTK) EqRduTkAnalytic.beta ∧
    0 < EqRduTkAnalytic.beta := by
  obtain ⟨-, hcav, hcvx, -, -, -, -⟩ := EqRduTkAnalytic.part_i
  obtain ⟨-, -, -, henv, -, -, -, -, -, hgam, -⟩ := EqRduTkAnalytic.part_ii
  exact ⟨EqTK.wTK_weight, ⟨EqRduTkAnalytic.wTK_contOn, EqRduTkAnalytic.pI,
    ⟨EqRduTkAnalytic.pI_pos.le, EqRduTkAnalytic.pI_lt_one.le⟩, hcav.concaveOn, hcvx.convexOn⟩,
    henv, hgam, EqRduTkAnalytic.beta_pos⟩

/-- **Corollary eq:ups:red (reduction to the jackpot conjecture)**, all three assertions. -/
theorem eq_ups_red_full {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hER : ER μ) :
    -- (1) J_n for w ⇒ K(x) = a x conv ŵ(Δ_n) - ℝ^n_+, convex, PO ⇒ λ-optimal; jackpot utilities
    (∀ n : ℕ, 2 ≤ n → ∀ w : ℝ → ℝ, IsWeight w → IsCavex w →
      ∀ (u : ℝ → ℝ) (x0 x : ℝ), HRDUu u x0 → 0 < x → x ≤ x0 → Jn μ w n →
        Kr μ w u x = {v | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ (u x0 / x0 * x) • c} ∧
        Convex ℝ (Kr (n := n) μ w u x) ∧
        (∀ Y : Fin n → Ω → ℝ, IsPOr μ w u x Y → ∃ lam ∈ Dn n, IsLamOptr μ w u x lam Y) ∧
        (∀ p ∈ Dn n, ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ IsJackpot μ (fun _ => x) Y ∧
          ∀ i, Urdu μ w u (Y i) = u x0 / x0 * x * w (p i))) ∧
    -- (2) J_n under H-RDU for every n ⇒ J_3 for every continuous cavex w with γ(w) > 0, incl. w_g
    ((∀ n : ℕ, 2 ≤ n → ∀ w : ℝ → ℝ, HRDUw w n → Jn μ w n) →
      (∀ w : ℝ → ℝ, IsWeight w → IsCavex w → ∀ (wb : ℝ → ℝ) (γ : ℝ), IsConcEnv w wb →
        IsGreatest (gammaSet w wb) γ → 0 < γ → Jn μ w 3) ∧ Jn μ EqTK.wTK 3) ∧
    -- (3) a cavex w with 0 < γ < 1/3 and J_3 false refutes J_n under H-RDU for all n ≥ 1/γ
    (∀ w : ℝ → ℝ, IsWeight w → IsCavex w → ∀ (wb : ℝ → ℝ) (γ : ℝ), IsConcEnv w wb →
      IsGreatest (gammaSet w wb) γ → 0 < γ → γ < 1 / 3 → ¬ Jn μ w 3 →
        ∀ n : ℕ, 1 / γ ≤ (n:ℝ) →
          HRDUw w n ∧ ¬ Jn μ w n ∧ ¬ (∀ w' : ℝ → ℝ, HRDUw w' n → Jn μ w' n)) := by
  refine ⟨fun n hn w hw hcav u x0 x hu hx hxx hJ => ?_, fun hJ => ?_,
    fun w hw hcav wb γ henv hγ hγ0 hγ3 hJ3 => part3 hw hcav henv hγ hγ0 hγ3 hJ3⟩
  · obtain ⟨h1, h2, h3⟩ := part1 hER hn hw hcav hu hx hxx hJ
    exact ⟨h1, h2, h3, fun p hp => jackpot_rdu hER hw (by omega) hu hx hxx hp⟩
  · refine ⟨fun w hw hcav wb γ henv hγ hγ0 => part2 hJ hw hcav henv hγ hγ0, ?_⟩
    obtain ⟨hw, hcav, henv, hgam, hpos⟩ := wg_facts
    exact part2 hJ hw hcav henv hgam hpos

end EqUpsRedOpus

#print axioms EqUpsRedOpus.hull_attain
#print axioms EqUpsRedOpus.chain
#print axioms EqUpsRedOpus.descend
#print axioms EqUpsRedOpus.part1
#print axioms EqUpsRedOpus.part2
#print axioms EqUpsRedOpus.part3
#print axioms EqUpsRedOpus.jackpot_rdu
#print axioms EqUpsRedOpus.wg_facts
#print axioms EqUpsRedOpus.eq_ups_red_full
