/-
rdu:ev, capacity counts (no Mathlib; core Lean only).

Capacities on three states are encoded by a natural number k: the value on the event with
bitmask s (s = 0 empty, s = 7 full, s = 1..6 the proper nonempty events) is the digit
(k / (den+1)^(s-1)) % (den+1), with value 0 at the empty event and value den at the full event.
So the values lie in {0, 1/den, ..., 1}, scaled by den.

Checked here, exhaustively by decide +kernel (no native_decide):
  * 129 monotone normalised capacities on three states with values in {0, 1/2, 1}  (den = 2, 729 candidates)
  * 571 monotone normalised capacities on three states with values in {0, 1/3, 2/3, 1} (den = 3, 4096 candidates)
  * 29 of the 129 are supermodular (den = 2).
The two counts 129 and 571 are the ones the claim names; the 571 grid is identified here by its count only.
NOT formalised: the 7246 four-state count (3^14 = 4 782 969 candidates, too large for kernel decide),
and the comparison with the convexity characterisation of CEU (a theorem of Schmeidler, not re-derived).
-/

namespace EVCap

/-- value of capacity code `k` on the event with bitmask `s`, values scaled by `den`. -/
def vm (den k s : Nat) : Nat :=
  if s = 0 then 0 else if s = 7 then den else (k / (den + 1) ^ (s - 1)) % (den + 1)

/-- monotone: `a ⊆ b` implies `ν a ≤ ν b`. -/
def monoK (den k : Nat) : Bool :=
  (List.range 8).all (fun a => (List.range 8).all (fun b =>
    (!((a &&& b) == a)) || decide (vm den k a ≤ vm den k b)))

/-- supermodular: `ν a + ν b ≤ ν (a ∪ b) + ν (a ∩ b)`. -/
def superK (den k : Nat) : Bool :=
  (List.range 8).all (fun a => (List.range 8).all (fun b =>
    decide (vm den k a + vm den k b ≤ vm den k (a ||| b) + vm den k (a &&& b))))

theorem cap3_den2_count : ((List.range 729).filter (monoK 2)).length = 129 := by decide +kernel
theorem cap3_den3_count : ((List.range 4096).filter (monoK 3)).length = 571 := by decide +kernel
theorem cap3_den2_super :
    ((List.range 729).filter (fun k => monoK 2 k && superK 2 k)).length = 29 := by decide +kernel

end EVCap

#print axioms EVCap.cap3_den2_count
#print axioms EVCap.cap3_den3_count
#print axioms EVCap.cap3_den2_super
