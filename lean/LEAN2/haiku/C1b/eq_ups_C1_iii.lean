/-
eq:ups:C1 part (iii), finite core (scratch build by haiku/C1b).
Real-arithmetic lemma: on T = {(a,b,c) in [0,1]^3 : c <= b} the quantity
  G(a,b,c) = 811 (w(s1)+w(s3)) + 793 (w(s2)+w(s4)),  s1 = a/5+4b/5, s2 = (1-a)/5+4(1-c)/5,
  s3 = 4c/5, s4 = 4(1-b)/5,
where w = w3 is the piecewise-linear weight of the document (nodes k/10, values /1504),
satisfies G >= K := 811*(1213/1504) + 793*(1213/1504), and G = K only at
(a,b,c) = (1/2,1,0) (= v1) and (1,0,0) (= v2).
Proof: case split on the ten linear pieces of w at each of the four arguments, with pruning,
then linarith in each leaf (no vertex list is used; the leaves are the cells of the arrangement).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace EqUpsC1III

/-- the document's weight `w3` (same definition as eq_ups_C1.lean) -/
noncomputable def w3 (s : ℝ) : ℝ :=
  if s ≤ 1/10 then 230/1504 * (10 * s) else if s ≤ 2/10 then (230 + 190 * (10 * s - 1)) / 1504
  else if s ≤ 3/10 then (420 + 180 * (10 * s - 2)) / 1504
  else if s ≤ 4/10 then (600 + 150 * (10 * s - 3)) / 1504
  else if s ≤ 5/10 then (750 + 130 * (10 * s - 4)) / 1504
  else if s ≤ 6/10 then (880 + 50 * (10 * s - 5)) / 1504
  else if s ≤ 7/10 then (930 + 21 * (10 * s - 6)) / 1504
  else if s ≤ 8/10 then (951 + 61 * (10 * s - 7)) / 1504
  else if s ≤ 9/10 then (1012 + 201 * (10 * s - 8)) / 1504
  else (1213 + 291 * (10 * s - 9)) / 1504

lemma w3_pieces (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (0 ≤ s ∧ s ≤ 1/10 ∧ w3 s = 230/1504*(10*s)) ∨ (1/10 ≤ s ∧ s ≤ 2/10 ∧ w3 s = (230 + 190*(10*s-1))/1504) ∨ (2/10 ≤ s ∧ s ≤ 3/10 ∧ w3 s = (420 + 180*(10*s-2))/1504) ∨ (3/10 ≤ s ∧ s ≤ 4/10 ∧ w3 s = (600 + 150*(10*s-3))/1504) ∨ (4/10 ≤ s ∧ s ≤ 5/10 ∧ w3 s = (750 + 130*(10*s-4))/1504) ∨ (5/10 ≤ s ∧ s ≤ 6/10 ∧ w3 s = (880 + 50*(10*s-5))/1504) ∨ (6/10 ≤ s ∧ s ≤ 7/10 ∧ w3 s = (930 + 21*(10*s-6))/1504) ∨ (7/10 ≤ s ∧ s ≤ 8/10 ∧ w3 s = (951 + 61*(10*s-7))/1504) ∨ (8/10 ≤ s ∧ s ≤ 9/10 ∧ w3 s = (1012 + 201*(10*s-8))/1504) ∨ (9/10 ≤ s ∧ s ≤ 1 ∧ w3 s = (1213 + 291*(10*s-9))/1504) := by
  unfold w3
  split_ifs <;> first
    | exact Or.inl ⟨by linarith, by linarith, rfl⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, rfl⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, rfl⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, rfl⟩)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, rfl⟩))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith, by linarith, rfl⟩)))))))))

set_option maxHeartbeats 40000000 in
theorem partIII_min (a b c : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcb : c ≤ b) :
    811 * (1213/1504) + 793 * (1213/1504) ≤
        811 * (w3 (1/5*a + 4/5*b) + w3 (4/5*c)) + 793 * (w3 (1/5*(1-a) + 4/5*(1-c)) + w3 (4/5*(1-b))) ∧
    (811 * (w3 (1/5*a + 4/5*b) + w3 (4/5*c)) + 793 * (w3 (1/5*(1-a) + 4/5*(1-c)) + w3 (4/5*(1-b)))
        = 811 * (1213/1504) + 793 * (1213/1504) →
      (a = 1/2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0)) := by
  rcases w3_pieces (1/5*a + 4/5*b) (by linarith) (by linarith) with
    ⟨p1, q1, e1⟩ | ⟨p1, q1, e1⟩ | ⟨p1, q1, e1⟩ | ⟨p1, q1, e1⟩ | ⟨p1, q1, e1⟩ | ⟨p1, q1, e1⟩ | ⟨p1, q1, e1⟩ | ⟨p1, q1, e1⟩ | ⟨p1, q1, e1⟩ | ⟨p1, q1, e1⟩ <;>
  rcases w3_pieces (1/5*(1-a) + 4/5*(1-c)) (by linarith) (by linarith) with
    ⟨p2, q2, e2⟩ | ⟨p2, q2, e2⟩ | ⟨p2, q2, e2⟩ | ⟨p2, q2, e2⟩ | ⟨p2, q2, e2⟩ | ⟨p2, q2, e2⟩ | ⟨p2, q2, e2⟩ | ⟨p2, q2, e2⟩ | ⟨p2, q2, e2⟩ | ⟨p2, q2, e2⟩ <;>
  (try (exfalso; linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2])) <;>
  rcases w3_pieces (4/5*c) (by linarith) (by linarith) with
    ⟨p3, q3, e3⟩ | ⟨p3, q3, e3⟩ | ⟨p3, q3, e3⟩ | ⟨p3, q3, e3⟩ | ⟨p3, q3, e3⟩ | ⟨p3, q3, e3⟩ | ⟨p3, q3, e3⟩ | ⟨p3, q3, e3⟩ | ⟨p3, q3, e3⟩ | ⟨p3, q3, e3⟩ <;>
  (try (exfalso; linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2, p3, q3, e3])) <;>
  rcases w3_pieces (4/5*(1-b)) (by linarith) (by linarith) with
    ⟨p4, q4, e4⟩ | ⟨p4, q4, e4⟩ | ⟨p4, q4, e4⟩ | ⟨p4, q4, e4⟩ | ⟨p4, q4, e4⟩ | ⟨p4, q4, e4⟩ | ⟨p4, q4, e4⟩ | ⟨p4, q4, e4⟩ | ⟨p4, q4, e4⟩ | ⟨p4, q4, e4⟩ <;>
  (try (exfalso; linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4])) <;>
  (refine ⟨by linarith only [p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4], fun hG => ?_⟩
   first
    | exact Or.inl ⟨by linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4, hG], by linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4, hG], by linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4, hG]⟩
    | exact Or.inr ⟨by linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4, hG], by linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4, hG], by linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4, hG]⟩
    | (exfalso; linarith only [ha0, ha1, hb0, hb1, hc0, hc1, hcb, p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4, hG]))

end EqUpsC1III
