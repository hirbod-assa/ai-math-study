/-
eq:ups:hull (Theorem "every jackpot-hull point is attainable, every continuous cavex w"),
APPROACH/claims/eq.tex l.249; proof APPROACH/proofs/eq.tex, eqP:ups.  opus/jn worker, 12 Dec 2026.
Main theorem: `EqUpsHullFull.eq_ups_hull_full`.

Claim: ER, X ≡ x > 0, n ≥ 2, distortion agents with a common continuous cavex weighting function w
(piecewise-linear allowed; H-RDU not assumed).  Then x conv ŵ(Δ_n) - ℝ^n_+ ⊆ K(x).

Lean:
* ER = `EqUpsRedOpus.ER μ` (a random variable uniform on [0,1]; for constant X this is ER of
  eq.tex l.28); the same statement on every atomless space via `JnBridge.ER_of_atomless`;
* `IsWeight w`, `IsCavex w` (EqBase: continuous on [0,1], concave on [0,p0], convex on [p0,1]);
* K(x) = `EqBase.Kset μ w (fun _ => x)` = UPS(x) - ℝ^n_+, the distortion agents' set;
* x conv ŵ(Δ_n) - ℝ^n_+ = `{v | ∃ c ∈ convexHull ℝ (ŵ '' Δ_n), v ≤ x • c}`.
Proof: wealth 1 is `EqUpsRedOpus.hull_attain` (opus/red, lead-checked; copied unchanged), then
scaling: Y = x Z is an allocation of x and ρ_w(x Z_i) = x ρ_w(Z_i) (positive homogeneity).
-/
import RedHull
import JnBridge

open MeasureTheory Set EqBase EqUpsRedOpus

namespace EqUpsHullFull

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma alloc_mul' {n : ℕ} {Z : Fin n → Ω → ℝ} (hZ : IsAlloc (fun _ => (1:ℝ)) Z) {x : ℝ}
    (hx : 0 < x) : IsAlloc (fun _ => x) (fun i ω => x * Z i ω) := by
  refine ⟨fun i => (hZ.1 i).const_mul x, fun i ω => mul_nonneg hx.le (hZ.2.1 i ω), fun ω => ?_⟩
  have h : ∑ j, Z j ω = 1 := hZ.2.2 ω
  show ∑ j, x * Z j ω = x
  rw [← Finset.mul_sum, h, mul_one]

/-- **eq:ups:hull, full statement** (ER form): `x conv ŵ(Δ_n) - ℝ^n_+ ⊆ K(x)`. -/
theorem eq_ups_hull_full (hER : ER μ) {n : ℕ} (hn : 2 ≤ n) {w : ℝ → ℝ} (hw : IsWeight w)
    (hcav : IsCavex w) {x : ℝ} (hx : 0 < x) :
    {v : Fin n → ℝ | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ x • c} ⊆
      Kset μ w (fun _ => x) := by
  rintro v ⟨c, hc, hvc⟩
  obtain ⟨Z, hZ, hcZ⟩ := hull_attain hER (by omega) hw hcav ⟨c, hc, le_rfl⟩
  refine ⟨fun i => rho μ w (fun ω => x * Z i ω), ⟨fun i ω => x * Z i ω, alloc_mul' hZ hx,
    fun i => rfl⟩, fun i => ?_⟩
  have h1 := hvc i
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  show v i ≤ rho μ w (fun ω => x * Z i ω)
  rw [rho_smul _ hx]
  exact h1.trans (mul_le_mul_of_nonneg_left (hcZ i) hx.le)

/-- the same on every atomless probability space -/
theorem eq_ups_hull_full_atomless (ha : EqAtomless.Atomless μ) {n : ℕ} (hn : 2 ≤ n)
    {w : ℝ → ℝ} (hw : IsWeight w) (hcav : IsCavex w) {x : ℝ} (hx : 0 < x) :
    {v : Fin n → ℝ | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ x • c} ⊆
      Kset μ w (fun _ => x) :=
  eq_ups_hull_full (JnBridge.ER_of_atomless ha) hn hw hcav hx

end EqUpsHullFull

#print axioms EqUpsHullFull.eq_ups_hull_full
#print axioms EqUpsHullFull.eq_ups_hull_full_atomless
