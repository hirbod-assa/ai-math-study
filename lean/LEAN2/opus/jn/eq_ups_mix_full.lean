/-
eq:ups:mix (Remark "two-point mixtures of jackpots"), APPROACH/claims/eq.tex l.426, LAST SENTENCE:
"For smooth strictly cavex w, mixtures of any number of jackpot vectors lie in K(x)
(Theorem eq:ups:hull)."  opus/jn worker, 12 Dec 2026.  Main theorem: `EqUpsMixFull.eq_ups_mix_last`.
(The two-point part and "mixtures of three need not" are FULL in codex2/A: EqUpsMix.two_point,
EqUpsMix.mixture_mem_UPS, EqUpsR3.seven_fifteenths / R3_of_uniform; not repeated here.)

Lean:
* constant wealth x > 0; ER = `EqUpsRedOpus.ER μ` (uniform U), or atomless via `JnBridge`;
* jackpot vector with winning probabilities p ∈ Δ_n: `x • ŵ(p)`; it IS the utility vector of a
  jackpot allocation of x (`jackpot_vector`);
* a mixture of K jackpot vectors: `Σ_k θ_k • (x • ŵ(p_k))`, θ ∈ Δ_K, p_k ∈ Δ_n (any K);
* K(x) = `EqBase.Kset μ w (fun _ => x)`.
Proved for EVERY continuous cavex w (`eq_ups_mix_cavex`, from EqUpsHullFull.eq_ups_hull_full),
which contains the smooth strictly cavex case; `eq_ups_mix_last` states the sentence literally
with "smooth strictly cavex" = `C^k` on [0,1] for some k (any k, e.g. ∞), strictly concave on
[0,p0] and strictly convex on [p0,1].
-/
import eq_ups_hull_full

open MeasureTheory Set EqBase EqUpsRedOpus

namespace EqUpsMixFull

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- each `x • ŵ(p)` is the utility vector of a jackpot allocation of `x` -/
theorem jackpot_vector (hER : ER μ) {n : ℕ} (hn : 0 < n) {w : ℝ → ℝ} (hw : IsWeight w)
    {x : ℝ} (hx : 0 < x) {p : Fin n → ℝ} (hp : p ∈ Dn n) :
    ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ IsJackpot μ (fun _ => x) Y ∧
      ∀ i, rho μ w (Y i) = (x • what w p) i := by
  obtain ⟨Z, hZ, ⟨A, hAm, hAd, hAu, hAe⟩, hZu⟩ := jackpot_realise hER hw hn hp
  refine ⟨fun i ω => x * Z i ω, EqUpsHullFull.alloc_mul' hZ hx, ⟨A, hAm, hAd, hAu, fun i => ?_⟩,
    fun i => ?_⟩
  · filter_upwards [hAe i] with ω hω
    show x * Z i ω = (A i).indicator (fun _ => x) ω
    rw [hω]
    by_cases h : ω ∈ A i <;> simp [h]
  · rw [rho_smul _ hx, hZu i]; rfl

/-- mixtures of any number of jackpot vectors lie in `K(x)`, every continuous cavex `w` -/
theorem eq_ups_mix_cavex (hER : ER μ) {n : ℕ} (hn : 2 ≤ n) {w : ℝ → ℝ} (hw : IsWeight w)
    (hcav : IsCavex w) {x : ℝ} (hx : 0 < x) {K : ℕ} (θ : Fin K → ℝ) (hθ0 : ∀ k, 0 ≤ θ k)
    (hθ1 : ∑ k, θ k = 1) (p : Fin K → Fin n → ℝ) (hp : ∀ k, p k ∈ Dn n) :
    (∑ k, θ k • (x • what w (p k))) ∈ Kset μ w (fun _ => x) := by
  refine EqUpsHullFull.eq_ups_hull_full hER hn hw hcav hx
    ⟨∑ k, θ k • what w (p k), (convex_convexHull ℝ _).sum_mem (fun k _ => hθ0 k) hθ1
      (fun k _ => subset_convexHull ℝ _ ⟨p k, hp k, rfl⟩), fun i => le_of_eq ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- smooth strictly cavex: `C^k` on `[0,1]`, strictly concave on `[0,p0]`, strictly convex on
`[p0,1]` -/
def IsSmoothStrictCavex (k : WithTop ℕ∞) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ k w (Icc 0 1) ∧ ∃ p0 ∈ Icc (0:ℝ) 1,
    StrictConcaveOn ℝ (Icc 0 p0) w ∧ StrictConvexOn ℝ (Icc p0 1) w

lemma cavex_of_smooth {k : WithTop ℕ∞} {w : ℝ → ℝ} (h : IsSmoothStrictCavex k w) : IsCavex w := by
  obtain ⟨hd, p0, hp0, hc, hv⟩ := h
  exact ⟨hd.continuousOn, p0, hp0, hc.concaveOn, hv.convexOn⟩

/-- **eq:ups:mix, last sentence**: for smooth strictly cavex `w`, mixtures of any number of jackpot
vectors lie in `K(x)`; (ER form and atomless form). -/
theorem eq_ups_mix_last :
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ], ER μ →
      ∀ (n : ℕ), 2 ≤ n → ∀ (k : WithTop ℕ∞) (w : ℝ → ℝ), IsWeight w → IsSmoothStrictCavex k w →
      ∀ x : ℝ, 0 < x →
        -- jackpot vectors are utility vectors of jackpot allocations of x
        (∀ p ∈ Dn n, ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ IsJackpot μ (fun _ => x) Y ∧
          ∀ i, rho μ w (Y i) = (x • what w p) i) ∧
        -- mixtures of any number of them lie in K(x)
        ∀ (K : ℕ) (θ : Fin K → ℝ), (∀ j, 0 ≤ θ j) → ∑ j, θ j = 1 →
          ∀ p : Fin K → Fin n → ℝ, (∀ j, p j ∈ Dn n) →
            (∑ j, θ j • (x • what w (p j))) ∈ Kset μ w (fun _ => x)) ∧
    (∀ (μ : Measure Ω) [IsProbabilityMeasure μ], EqAtomless.Atomless μ →
      ∀ (n : ℕ), 2 ≤ n → ∀ (k : WithTop ℕ∞) (w : ℝ → ℝ), IsWeight w → IsSmoothStrictCavex k w →
      ∀ x : ℝ, 0 < x → ∀ (K : ℕ) (θ : Fin K → ℝ), (∀ j, 0 ≤ θ j) → ∑ j, θ j = 1 →
          ∀ p : Fin K → Fin n → ℝ, (∀ j, p j ∈ Dn n) →
            (∑ j, θ j • (x • what w (p j))) ∈ Kset μ w (fun _ => x)) := by
  refine ⟨fun μ _ hER n hn k w hw hs x hx => ⟨fun p hp => jackpot_vector hER (by omega) hw hx hp,
    fun K θ h0 h1 p hp => eq_ups_mix_cavex hER hn hw (cavex_of_smooth hs) hx θ h0 h1 p hp⟩,
    fun μ _ ha n hn k w hw hs x hx K θ h0 h1 p hp =>
      eq_ups_mix_cavex (JnBridge.ER_of_atomless ha) hn hw (cavex_of_smooth hs) hx θ h0 h1 p hp⟩

end EqUpsMixFull

#print axioms EqUpsMixFull.eq_ups_mix_cavex
#print axioms EqUpsMixFull.eq_ups_mix_last
