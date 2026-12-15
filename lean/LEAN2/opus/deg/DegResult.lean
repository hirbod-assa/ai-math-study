import DegIf3
import DegCounter
import DegPower

/-!
# rm:prud:deg (Theorem, rm.tex line ~48) for every `n ≥ 3`

> Let `n ≥ 3`. Under (S), `ρ` is `≤_n`-consistent iff at every simple `X` some profile `φ` with
> `φ(X) ∈ ∂ρ(X)` has non-negative divided differences of orders `2,…,n-1` on `supp X`.
> Moreover `ρ_{p,c}` with `0 < c ≤ 1` is `≤_n`-consistent iff `p ≥ n-1`.

Setting (as in rm_main, opus/rm_main/RmMainBasic.lean, imported unchanged): `P` a probability measure on
`Ω`, `EqAtomless.Atomless P`; `L^∞` = `Bdd` (measurable, everywhere bounded); `ρ : (Ω → ℝ) → ℝ`, its
properties asked on `Bdd` variables.
* `CondS P ρ` = (S): law invariant, convex, monotone, cash additive.
* `UN n u` (DegU): `u` has `n` derivatives, `u^{(k)} ≥ 0` for `k = 1,…,n`; `LeNU P n X Y`: `E u(X) ≤ E u(Y)`
  for all such `u`; `ConsN P n ρ`: `X,Y ∈ L^∞`, `X ≤_n Y ⇒ ρ X ≤ ρ Y`.
* `CondG P n ρ` (DegStep): every simple `X` has `φ` with `Subgrad P ρ X (φ ∘ X)` and
  `DDNonneg n (supp P X) φ` (DegDD: `[y_0,…,y_k] φ ≥ 0` for `k = 2,…,n-1` and consecutive atoms).
* `rhoP P p c X = E X + c ‖(X - E X)_+‖_p` (RmPrudExFull2); `p ≥ 1` is part of the definition of `ρ_{p,c}`.
-/

open MeasureTheory RmMain RmPrudP2 RmPrudP RmPrudQ

noncomputable section
namespace RmDeg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **First assertion, "only if"** (no atomlessness needed). -/
theorem rm_prud_deg_only_if {n : ℕ} (hn : 3 ≤ n) {ρ : (Ω → ℝ) → ℝ}
    (hS : CondS P ρ) (hcons : ConsN P n ρ) : CondG P n ρ :=
  fun _ hX => onlyif_profile_n hn hS hcons hX

/-- **First assertion**: under (S) on an atomless space, `ρ` is `≤_n`-consistent iff the profile
condition holds at every simple `X`. -/
theorem rm_prud_deg_first {n : ℕ} (hn : 3 ≤ n) (ha : EqAtomless.Atomless P) {ρ : (Ω → ℝ) → ℝ}
    (hS : CondS P ρ) :
    ConsN P n ρ ↔ ∀ X : Ω → ℝ, IsSimple X → ∃ φ : ℝ → ℝ,
      Subgrad P ρ X (fun ω => φ (X ω)) ∧ DDNonneg n (supp P X) φ :=
  ⟨rm_prud_deg_only_if hn hS, fun hG =>
    condG_cons_n hn ha hS.1 hS.2.2.1 hS.2.2.2 hG⟩

/-- **Second assertion**: for `p ≥ 1`, `0 < c ≤ 1`, `ρ_{p,c}` is `≤_n`-consistent iff `p ≥ n-1`. -/
theorem rm_prud_deg_second {n : ℕ} (hn : 3 ≤ n) (ha : EqAtomless.Atomless P) {p c : ℝ}
    (hp : 1 ≤ p) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ConsN P n (rhoP P p c) ↔ ((n - 1 : ℕ) : ℝ) ≤ p :=
  ⟨fun h => le_of_not_gt fun hlt => rhoP_not_consN hn ha hp hlt hc0 hc1 h,
   fun h => rhoP_consN_of_ge hn h hc0.le hc1⟩

/-- the two sentences together, for every `n ≥ 3` -/
theorem rm_prud_deg {n : ℕ} (hn : 3 ≤ n) (ha : EqAtomless.Atomless P) :
    (∀ ρ : (Ω → ℝ) → ℝ, CondS P ρ →
      (ConsN P n ρ ↔ ∀ X : Ω → ℝ, IsSimple X → ∃ φ : ℝ → ℝ,
        Subgrad P ρ X (fun ω => φ (X ω)) ∧ DDNonneg n (supp P X) φ)) ∧
    (∀ p c : ℝ, 1 ≤ p → 0 < c → c ≤ 1 → (ConsN P n (rhoP P p c) ↔ ((n - 1 : ℕ) : ℝ) ≤ p)) :=
  ⟨fun _ hS => rm_prud_deg_first hn ha hS, fun _ _ hp hc0 hc1 => rm_prud_deg_second hn ha hp hc0 hc1⟩

/-- `n = 3` agrees with the utility class `U_3` of rm_main -/
theorem rm_prud_deg_three_cons {ρ : (Ω → ℝ) → ℝ} : ConsN P 3 ρ ↔ Cons3 P ρ := consN_three_iff

end RmDeg
end

#print axioms RmDeg.rm_prud_deg_only_if
#print axioms RmDeg.rm_prud_deg_first
#print axioms RmDeg.rm_prud_deg_second
#print axioms RmDeg.rm_prud_deg
#print axioms RmDeg.rm_prud_deg_three_cons
