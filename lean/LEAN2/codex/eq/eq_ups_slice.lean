/-
eq:ups:slice. The zero-coordinate slice of the expanded utility possibility
set equals the two-agent set with zeros appended, and inherits its nonconvexity.
The first two allocations and utilities are represented by pairs. The remaining
agents are indexed by Fin m. Payoffs live in an ordered additive commutative
monoid (so one may use random variables modulo almost-sure equality).
The feasible sum is X; utility maps represent the document's U_i. As for the
document's normalised preferences, added agents have utility zero at zero.
-/
import Mathlib

open Set BigOperators

namespace EqUpsSlice
variable {P : Type*} [AddCommMonoid P] [PartialOrder P] {m : ℕ}

def ups₂ (X : P) (u v : P → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a + b = X ∧ z = (u a, v b)}

def ups (X : P) (u v : P → ℝ) (w : Fin m → P → ℝ) :
    Set ((ℝ × ℝ) × (Fin m → ℝ)) :=
  {z | ∃ (a b : P) (c : Fin m → P), 0 ≤ a ∧ 0 ≤ b ∧ (∀ i, 0 ≤ c i) ∧
    a + b + ∑ i, c i = X ∧ z = ((u a, v b), fun i => w i (c i))}

theorem slice (X : P) (u v : P → ℝ) (w : Fin m → P → ℝ)
    (hz : ∀ i, w i 0 = 0)
    (hzero : ∀ i y, 0 ≤ y → w i y = 0 → y = 0) :
    {z ∈ ups X u v w | z.2 = 0} = ups₂ X u v ×ˢ ({0} : Set (Fin m → ℝ)) := by
  ext ⟨⟨r,s⟩,t⟩
  constructor
  · rintro ⟨⟨a,b,c,ha,hb,hc,hs,he⟩, ht⟩
    have hcz : c = 0 := by
      funext i
      apply hzero i _ (hc i)
      change t = 0 at ht
      have hh := congrFun (congrArg Prod.snd he) i
      change t i = w i (c i) at hh
      simpa [ht] using hh.symm
    exact ⟨⟨a,b,ha,hb,by simpa [hcz] using hs,congrArg Prod.fst he⟩,ht⟩
  · rintro ⟨⟨a,b,ha,hb,hs,he⟩, ht⟩
    change t = 0 at ht
    subst t
    exact ⟨⟨a,b,0,ha,hb,fun _ => le_rfl,by simpa using hs,
      Prod.ext he (by funext i; exact (hz i).symm)⟩,rfl⟩

theorem nonconvex (X : P) (u v : P → ℝ) (w : Fin m → P → ℝ)
    (hz : ∀ i, w i 0 = 0)
    (hzero : ∀ i y, 0 ≤ y → w i y = 0 → y = 0)
    (hn : ¬ Convex ℝ (ups₂ X u v)) : ¬ Convex ℝ (ups X u v w) := by
  intro h
  apply hn
  intro x hx y hy a b ha hb hab
  have hx' : (x, 0) ∈ {z ∈ ups X u v w | z.2 = 0} :=
    slice X u v w hz hzero ▸ ⟨hx, rfl⟩
  have hy' : (y, 0) ∈ {z ∈ ups X u v w | z.2 = 0} :=
    slice X u v w hz hzero ▸ ⟨hy, rfl⟩
  have hxy : (a • x + b • y, 0) ∈ {z ∈ ups X u v w | z.2 = 0} := by
    refine ⟨?_, rfl⟩
    simpa using h hx'.1 hy'.1 ha hb hab
  rw [slice X u v w hz hzero] at hxy
  exact hxy.1

#print axioms slice
#print axioms nonconvex
end EqUpsSlice
