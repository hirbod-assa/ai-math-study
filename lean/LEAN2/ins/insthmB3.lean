/-
Claim ins:thm:B3 (two policyholders, two-point loss), claims/ins.tex l.241-249, items (i)-(vii).
(a) Statement in words: N=2, X_i ∈ {0,1} independent with P(X_i=1)=p, q=(1+rho)p<1, A>=0, f any
  distortion, a_i = I_i(1) ∈ [0,1], m0 = q - f(p).  (i) a symmetric equilibrium exists; (ii) m0>0:
  a=0 only; (iii) m0<0 and A>=2(1-q): a=1 only; (iv) A>0, f(p^2)>0, m0≠0: unique; (v) at A=0 the
  equilibria can be {0,1}, Pareto ranked (p=1/4, rho=3/2, f=min(1,3s): costs 3/4 and 89/128), and
  at q=1/2 every a is an equilibrium iff q - f(p) + (1-q) f(p^2) <= 0, else a=0 only; (vi)
  equilibria are never above I0 and may lie above or below the cooperative optimum (two numerical
  instances); (vii) a continuum of asymmetric equilibria.
(b) Definitions:
  * contracts of this two-point loss are the numbers a_i = I_i(1) ∈ [0,1] (I_i(0)=0).
  * premium P_i = (1+rho) E I_i(X_i) = q a_i.  Paid fraction min{1,(A+P_1+P_2)/T}, 1 if T=0.
    `rec10 a1 a2` = amount player 1 receives when only she has a loss, `rec11` when both do
    (`rec_from_model` proves that these closed forms are fraction × promise).
  * cost of player 1: rho_f(X_1 - R I_1(X_1)) + P_1 with rho_f(Z) = ∫_0^1 f(P(Z>s)) ds and
    P(Z>s) computed from the product law of (X_1,X_2) (`Pgt`).  `cost_formula` proves
    cost = f(p) - (f(p)-f(p^2)) rec10 - f(p^2) rec11 + q a1.
  * `SymEq a`: a ∈ [0,1] and a is a best reply to a.  `Eq a1 a2`: mutual best replies.
  * (vi) "no over-insurance relative to I0": I0(1) is the no-default optimum (0 if m0>0, 1 if m0<0,
    any if m0=0); "cooperative contract": the minimiser of a ↦ C(a;a) over [0,1].
(c) Differences: rho >= 0 is allowed (document: loading rho; q<1).  None otherwise.
-/
import Mathlib

namespace InsB3

open Set MeasureTheory Filter Topology

structure Distortion where
  φ : ℝ → ℝ
  mono : MonotoneOn φ (Icc 0 1)
  zero : φ 0 = 0
  one : φ 1 = 1

structure Par where
  p : ℝ
  r : ℝ
  A : ℝ
  p0 : 0 < p
  p1 : p < 1
  r0 : 0 ≤ r
  A0 : 0 ≤ A
  q1 : (1+r)*p < 1

variable (P : Par) (f : Distortion)

def q : ℝ := (1+P.r)*P.p

lemma q_pos : 0 < q P := mul_pos (by linarith [P.r0]) P.p0
lemma q_lt : q P < 1 := P.q1

/-- amount received when only player 1 has a loss -/
noncomputable def rec10 (a1 a2 : ℝ) : ℝ := min a1 (P.A + q P * (a1 + a2))
/-- amount received when both have a loss -/
noncomputable def rec11 (a1 a2 : ℝ) : ℝ := min a1 (a1 * P.A / (a1 + a2) + q P * a1)

noncomputable def frac (funds T : ℝ) : ℝ := if T = 0 then 1 else min 1 (funds / T)

lemma rec_from_model (a1 a2 : ℝ) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) :
    frac (P.A + q P * a1 + q P * a2) a1 * a1 = rec10 P a1 a2 ∧
    frac (P.A + q P * a1 + q P * a2) (a1 + a2) * a1 = rec11 P a1 a2 := by
  have hq := (q_pos P).le
  have hA := P.A0
  have e : P.A + q P * a1 + q P * a2 = P.A + q P * (a1+a2) := by ring
  constructor
  · unfold frac rec10
    split_ifs with h
    · subst h
      rw [mul_zero, min_eq_left]
      nlinarith
    · have : 0 < a1 := lt_of_le_of_ne h1 (Ne.symm h)
      rw [min_mul_of_nonneg _ _ h1, one_mul, div_mul_cancel₀ _ h, e]
  · unfold frac rec11
    split_ifs with h
    · have : a1 = 0 := by linarith
      subst this; simp
    · have : 0 < a1 + a2 := lt_of_le_of_ne (by linarith) (Ne.symm h)
      rw [min_mul_of_nonneg _ _ h1, one_mul]
      congr 1
      rw [e]; field_simp

lemma rec11_nonneg {a1 a2 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) : 0 ≤ rec11 P a1 a2 := by
  unfold rec11
  have hq := (q_pos P).le
  have hA := P.A0
  exact le_min h1 (add_nonneg (div_nonneg (mul_nonneg h1 hA) (by linarith)) (mul_nonneg hq h1))

lemma rec11_le_rec10 {a1 a2 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) : rec11 P a1 a2 ≤ rec10 P a1 a2 := by
  unfold rec11 rec10
  have hq := (q_pos P).le
  have hA := P.A0
  refine min_le_min le_rfl (add_le_add ?_ (by nlinarith))
  rcases (add_nonneg h1 h2).lt_or_eq with h | h
  · rw [div_le_iff₀ h]; nlinarith
  · rw [← h, div_zero]; exact hA

/-- `P(Z > s)` for the retained loss of player 1 under the product law. -/
noncomputable def Pgt (a1 a2 s : ℝ) : ℝ :=
  (1-P.p)*(1-P.p) * (if s < 0 then 1 else 0) + (1-P.p)*P.p * (if s < 0 then 1 else 0)
  + P.p*(1-P.p) * (if s < 1 - rec10 P a1 a2 then 1 else 0)
  + P.p*P.p * (if s < 1 - rec11 P a1 a2 then 1 else 0)

noncomputable def cost (a1 a2 : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..1, f.φ (Pgt P a1 a2 s)) + q P * a1

noncomputable def w1 : ℝ := f.φ P.p - f.φ (P.p^2)
noncomputable def w2 : ℝ := f.φ (P.p^2)

lemma sq_mem : P.p^2 ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ P.p0.le P.p1.le⟩
lemma p_mem : P.p ∈ Icc (0:ℝ) 1 := ⟨P.p0.le, P.p1.le⟩

lemma w1_nonneg : 0 ≤ w1 P f := by
  unfold w1
  have : P.p^2 ≤ P.p := by nlinarith [P.p0, P.p1]
  have := f.mono (sq_mem P) (p_mem P) this
  linarith
lemma w2_nonneg : 0 ≤ w2 P f := by
  unfold w2
  have := f.mono (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1) (sq_mem P) (sq_mem P).1
  rwa [f.zero] at this
lemma fp_le : f.φ P.p ≤ 1 := by
  rw [← f.one]; exact f.mono (p_mem P) (by norm_num) P.p1.le

theorem cost_formula (a1 a2 : ℝ) (h1 : 0 ≤ a1) (h1' : a1 ≤ 1) (h2 : 0 ≤ a2) :
    cost P f a1 a2 = f.φ P.p - w1 P f * rec10 P a1 a2 - w2 P f * rec11 P a1 a2 + q P * a1 := by
  set x := rec10 P a1 a2 with hx
  set y := rec11 P a1 a2 with hy
  have hyx : y ≤ x := rec11_le_rec10 P h1 h2
  have hy0 : 0 ≤ y := rec11_nonneg P h1 h2
  have hx1 : x ≤ 1 := le_trans (min_le_left _ _) h1'
  unfold cost
  have key : (∫ s in (0:ℝ)..1, f.φ (Pgt P a1 a2 s))
      = f.φ P.p * (1-x) + w2 P f * (x - y) := by
    have e1 : Set.EqOn (fun s => f.φ (Pgt P a1 a2 s)) (fun _ => f.φ P.p) (Ioo 0 (1-x)) := by
      intro s hs
      have hs0 : ¬ s < 0 := not_lt.mpr hs.1.le
      have hs1 : s < 1 - x := hs.2
      have hs2 : s < 1 - y := lt_of_lt_of_le hs1 (by linarith)
      simp only [Pgt, ← hx, ← hy, if_neg hs0, if_pos hs1, if_pos hs2]
      congr 1; ring
    have e2 : Set.EqOn (fun s => f.φ (Pgt P a1 a2 s)) (fun _ => w2 P f) (Ioo (1-x) (1-y)) := by
      intro s hs
      have hs0 : ¬ s < 0 := not_lt.mpr (le_trans (by linarith) hs.1.le)
      have hs1 : ¬ s < 1 - x := not_lt.mpr hs.1.le
      have hs2 : s < 1 - y := hs.2
      simp only [Pgt, ← hx, ← hy, if_neg hs0, if_neg hs1, if_pos hs2, w2]
      congr 1; ring
    have e3 : Set.EqOn (fun s => f.φ (Pgt P a1 a2 s)) (fun _ => (0:ℝ)) (Ioo (1-y) 1) := by
      intro s hs
      have hs0 : ¬ s < 0 := not_lt.mpr (le_trans (by linarith) hs.1.le)
      have hs1 : ¬ s < 1 - x := not_lt.mpr (le_trans (by linarith) hs.1.le)
      have hs2 : ¬ s < 1 - y := not_lt.mpr hs.1.le
      simp only [Pgt, ← hx, ← hy, if_neg hs0, if_neg hs1, if_neg hs2]
      simp [f.zero]
    have piece : ∀ (a b c : ℝ), a ≤ b → Set.EqOn (fun s => f.φ (Pgt P a1 a2 s)) (fun _ => c) (Ioo a b)
        → IntervalIntegrable (fun s => f.φ (Pgt P a1 a2 s)) volume a b ∧
          (∫ s in a..b, f.φ (Pgt P a1 a2 s)) = (b-a)*c := by
      intro a b c hab h
      have hae : ∀ᵐ s ∂volume, s ∈ uIoc a b → f.φ (Pgt P a1 a2 s) = c := by
        have : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ b := by
          simp [ae_iff]
        filter_upwards [this] with s hs hmem
        rw [uIoc_of_le hab] at hmem
        exact h ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
      constructor
      · refine (intervalIntegrable_const (c := c)).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hae] with s hs hmem using (hs hmem).symm
      · rw [intervalIntegral.integral_congr_ae hae]; simp
    obtain ⟨i1, v1⟩ := piece 0 (1-x) _ (by linarith) e1
    obtain ⟨i2, v2⟩ := piece (1-x) (1-y) _ (by linarith) e2
    obtain ⟨i3, v3⟩ := piece (1-y) 1 _ (by linarith) e3
    rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2, v1, v2, v3]
    ring
  rw [key]; unfold w1 w2; ring

def Br (x a : ℝ) : Prop := x ∈ Icc (0:ℝ) 1 ∧ ∀ y ∈ Icc (0:ℝ) 1, cost P f x a ≤ cost P f y a
def SymEq (a : ℝ) : Prop := Br P f a a
def Eqm (a1 a2 : ℝ) : Prop := Br P f a1 a2 ∧ Br P f a2 a1

/-- closed form of the cost -/
noncomputable def C (x a : ℝ) : ℝ :=
  f.φ P.p - w1 P f * rec10 P x a - w2 P f * rec11 P x a + q P * x

lemma br_iff {x a : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc (0:ℝ) 1) :
    Br P f x a ↔ ∀ y ∈ Icc (0:ℝ) 1, C P f x a ≤ C P f y a := by
  unfold Br C
  constructor
  · intro h y hy
    have := h.2 y hy
    rwa [cost_formula P f x a hx.1 hx.2 ha, cost_formula P f y a hy.1 hy.2 ha] at this
  · intro h
    refine ⟨hx, fun y hy => ?_⟩
    rw [cost_formula P f x a hx.1 hx.2 ha, cost_formula P f y a hy.1 hy.2 ha]
    exact h y hy

/-! ### (i) existence -/

lemma rec11_cont : ContinuousOn (fun z : ℝ × ℝ => rec11 P z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hq := (q_pos P).le
  have hA := P.A0
  intro z hz
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := hz
  rcases (add_nonneg h1 h2).lt_or_eq with h | h
  · apply ContinuousAt.continuousWithinAt
    unfold rec11
    refine continuous_fst.continuousAt.min (ContinuousAt.add (ContinuousAt.div ?_ ?_ h.ne') ?_)
    · exact (continuous_fst.mul continuous_const).continuousAt
    · exact (continuous_fst.add continuous_snd).continuousAt
    · exact (continuous_const.mul continuous_fst).continuousAt
  · have hz1 : z.1 = 0 := by linarith
    have hv : rec11 P z.1 z.2 = 0 := by
      rw [hz1]; unfold rec11; simp
    show Tendsto (fun y : ℝ × ℝ => rec11 P y.1 y.2) _ (𝓝 (rec11 P z.1 z.2))
    rw [hv]
    have hlim : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝[Icc 0 1 ×ˢ Icc 0 1] z) (𝓝 0) := by
      have : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝 z) (𝓝 z.1) := continuous_fst.tendsto z
      rw [hz1] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact rec11_nonneg P hy.1.1 hy.2.1
    · filter_upwards with y
      exact min_le_left _ _

lemma C_cont : ContinuousOn (fun z : ℝ × ℝ => C P f z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  unfold C
  have h10 : Continuous (fun z : ℝ × ℝ => rec10 P z.1 z.2) := by
    unfold rec10; fun_prop
  refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.sub continuousOn_const ?_) ?_) ?_
  · exact (continuous_const.mul h10).continuousOn
  · exact continuousOn_const.mul (rec11_cont P)
  · exact (continuous_const.mul continuous_fst).continuousOn

lemma rec11_concave {a : ℝ} (ha : 0 ≤ a) : ConcaveOn ℝ (Ici 0) (fun x => rec11 P x a) := by
  have hq := (q_pos P).le
  have hA := P.A0
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy s t hs ht hst
  simp only [smul_eq_mul]
  simp only [Set.mem_Ici] at hx hy
  unfold rec11
  have hz : 0 ≤ s*x+t*y := add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  refine le_min ?_ ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
  · have h1 : s * min x (x * P.A / (x + a) + q P * x) ≤ s * (x * P.A / (x + a) + q P * x) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hs
    have h2 : t * min y (y * P.A / (y + a) + q P * y) ≤ t * (y * P.A / (y + a) + q P * y) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ht
    have key : s * (x / (x+a)) + t * (y/(y+a)) ≤ (s*x+t*y)/(s*x+t*y+a) := by
      rcases ha.lt_or_eq with ha' | ha'
      · have e : ∀ u : ℝ, 0 ≤ u → u/(u+a) = 1 - a/(u+a) := by
          intro u hu
          have : u + a ≠ 0 := by positivity
          field_simp; ring
        rw [e x hx, e y hy, e _ hz]
        have hconv : ConvexOn ℝ (Ioi (0:ℝ)) (fun u => u⁻¹) := by
          have := convexOn_zpow (𝕜 := ℝ) (-1)
          simpa using this
        have := hconv.2 (show x + a ∈ Ioi (0:ℝ) from add_pos_of_nonneg_of_pos hx ha')
          (show y + a ∈ Ioi (0:ℝ) from add_pos_of_nonneg_of_pos hy ha') hs ht hst
        simp only [smul_eq_mul] at this
        have e2 : s*(x+a)+t*(y+a) = s*x+t*y+a := by linear_combination a * hst
        rw [e2] at this
        have := mul_le_mul_of_nonneg_left this ha
        simp only [div_eq_mul_inv]
        have e3 : s * (1 - a * (x+a)⁻¹) + t * (1 - a * (y+a)⁻¹)
            = 1 - a * (s * (x+a)⁻¹ + t * (y+a)⁻¹) := by linear_combination hst
        rw [e3]; linarith
      · subst ha'
        simp only [add_zero]
        rcases hz.lt_or_eq with h | h
        · rw [div_self h.ne']
          have b : ∀ u : ℝ, u/u ≤ 1 := fun u => div_self_le_one u
          calc s * (x/x) + t * (y/y) ≤ s*1 + t*1 :=
                add_le_add (mul_le_mul_of_nonneg_left (b x) hs) (mul_le_mul_of_nonneg_left (b y) ht)
            _ = 1 := by linarith
        · have hsx : s * x = 0 := by
            have := mul_nonneg hs hx; have := mul_nonneg ht hy; linarith
          have hty : t * y = 0 := by
            have := mul_nonneg hs hx; have := mul_nonneg ht hy; linarith
          have z1 : s * (x/x) = 0 := by
            rcases mul_eq_zero.mp hsx with h' | h' <;> simp [h']
          have z2 : t * (y/y) = 0 := by
            rcases mul_eq_zero.mp hty with h' | h' <;> simp [h']
          rw [z1, z2, ← h]; simp
    have := mul_le_mul_of_nonneg_left key hA
    have e4 : ∀ u : ℝ, u * P.A / (u + a) = P.A * (u/(u+a)) := by intro u; ring
    rw [e4 (s*x+t*y)]
    rw [e4 x] at h1 ⊢
    rw [e4 y] at h2 ⊢
    nlinarith

lemma C_convex {a : ℝ} (ha : 0 ≤ a) : ConvexOn ℝ (Icc 0 1) (fun x => C P f x a) := by
  have h11 := (rec11_concave P ha).subset (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ h => h.1) (convex_Icc 0 1)
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy s t hs ht hst
  have c11 := h11.2 hx hy hs ht hst
  have c10 : s * rec10 P x a + t * rec10 P y a ≤ rec10 P (s*x+t*y) a := by
    unfold rec10
    refine le_min ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
    · have h1 := mul_le_mul_of_nonneg_left (min_le_right x (P.A + q P * (x+a))) hs
      have h2 := mul_le_mul_of_nonneg_left (min_le_right y (P.A + q P * (y+a))) ht
      have e : s * (P.A + q P * (x+a)) + t * (P.A + q P * (y+a))
          = P.A + q P * (s*x+t*y+a) := by linear_combination (P.A + q P * a) * hst
      linarith
  simp only [smul_eq_mul] at c11 ⊢
  unfold C
  have m1 := mul_le_mul_of_nonneg_left c10 (w1_nonneg P f)
  have m2 := mul_le_mul_of_nonneg_left c11 (w2_nonneg P f)
  have e : s * f.φ P.p + t * f.φ P.p = f.φ P.p := by linear_combination f.φ P.p * hst
  nlinarith

/-- A one-dimensional fixed-point lemma (Kakutani on an interval). -/
lemma fixed_point (F : ℝ → ℝ → ℝ) (hF : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hc : ∀ a ∈ Icc (0:ℝ) 1, ConvexOn ℝ (Icc 0 1) (fun x => F x a)) :
    ∃ a ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, F a a ≤ F y a := by
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  -- the graph of the best-reply correspondence (pairs (x,a)) is closed
  set G : Set (ℝ × ℝ) := {z | z ∈ K ∧ ∀ y ∈ Icc (0:ℝ) 1, F z.1 z.2 ≤ F y z.2} with hG
  have hGclosed : IsClosed G := by
    have : G = K ∩ ⋂ y ∈ Icc (0:ℝ) 1, {z | z ∈ K ∧ F z.1 z.2 ≤ F y z.2} := by
      ext z
      simp only [hG, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun y hy => ⟨h1, h2 y hy⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun y hy => (h2 y hy).2⟩
    rw [this]
    refine hKc.isClosed.inter (isClosed_biInter (fun y hy => ?_))
    have hg : ContinuousOn (fun z : ℝ × ℝ => F y z.2) K := by
      refine hF.comp (continuousOn_const.prodMk continuousOn_snd) (fun z hz => ?_)
      exact ⟨hy, hz.2⟩
    exact hKc.isClosed.isClosed_le hF hg
  have hGc : IsCompact G := hKc.of_isClosed_subset hGclosed (fun z hz => hz.1)
  have hbr : ∀ a ∈ Icc (0:ℝ) 1, ∃ x, (x, a) ∈ G := by
    intro a ha
    have hcont : ContinuousOn (fun x => F x a) (Icc 0 1) :=
      hF.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, ha⟩)
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hcont
    exact ⟨x, ⟨hx, ha⟩, fun y hy => hmin hy⟩
  set S : Set ℝ := Prod.snd '' (G ∩ {z | z.2 ≤ z.1}) with hS
  have hSc : IsCompact S :=
    (hGc.inter_right (isClosed_le continuous_snd continuous_fst)).image continuous_snd
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hbr 0 (by norm_num)
    exact ⟨0, (x, 0), ⟨hx, hx.1.1.1⟩, rfl⟩
  obtain ⟨s, hs⟩ := hSc.exists_isGreatest hSne
  obtain ⟨⟨b, a⟩, ⟨hbG, hab⟩, has⟩ := hs.1
  obtain rfl : a = s := has
  simp only [mem_ofPred_eq] at hab
  have hbK := hbG.1
  have haI : a ∈ Icc (0:ℝ) 1 := hbK.2
  have hbI : b ∈ Icc (0:ℝ) 1 := hbK.1
  rcases hab.lt_or_eq with hlt | heq
  swap
  · subst heq; exact ⟨a, haI, hbG.2⟩
  -- best replies just above a lie below the diagonal
  set T : Set (ℝ × ℝ) := G ∩ {z | z.1 ≤ z.2 ∧ a ≤ z.2} with hT
  have hTc : IsCompact T := hGc.inter_right
    ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_const continuous_snd))
  have hsnd : a ∈ Prod.snd '' T := by
    have hcl : IsClosed (Prod.snd '' T) := (hTc.image continuous_snd).isClosed
    have hsub : Ioo a b ⊆ Prod.snd '' T := by
      intro t ht
      have htI : t ∈ Icc (0:ℝ) 1 := ⟨le_trans haI.1 ht.1.le, le_trans ht.2.le hbI.2⟩
      obtain ⟨x, hx⟩ := hbr t htI
      have hxt : x < t := by
        by_contra h
        push Not at h
        have : t ∈ S := ⟨(x, t), ⟨hx, h⟩, rfl⟩
        exact absurd (hs.2 this) (not_le.mpr ht.1)
      exact ⟨(x, t), ⟨hx, hxt.le, ht.1.le⟩, rfl⟩
    have := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ioo hlt.ne] at this
    exact this (left_mem_Icc.mpr hlt.le)
  obtain ⟨⟨c, a'⟩, ⟨hcG, hca, _⟩, ha'⟩ := hsnd
  obtain rfl : a' = a := ha'
  simp only at hca
  refine ⟨a', haI, fun y hy => ?_⟩
  have hcI : c ∈ Icc (0:ℝ) 1 := hcG.1.1
  have hmem : a' ∈ segment ℝ c b := by
    rw [segment_eq_Icc (le_trans hca hlt.le)]
    exact ⟨hca, hlt.le⟩
  have hmax := (hc a' haI).le_on_segment hcI hbI hmem
  have h1 := hbG.2 y hy
  have h2 := hcG.2 y hy
  simp only at h1 h2 hmax
  exact le_trans hmax (max_le h2 h1)

theorem part_i : ∃ a, SymEq P f a := by
  obtain ⟨a, ha, h⟩ := fixed_point (C P f) (C_cont P f) (fun a ha => C_convex P f ha.1)
  exact ⟨a, (br_iff P f ha.1 ha).mpr h⟩

/-! ### (ii), (iii) -/

noncomputable def m0 : ℝ := q P - f.φ P.p

lemma C_zero (a : ℝ) (ha : 0 ≤ a) : C P f 0 a = f.φ P.p := by
  unfold C rec10 rec11
  have : min 0 (P.A + q P * (0 + a)) = 0 :=
    min_eq_left (add_nonneg P.A0 (mul_nonneg (q_pos P).le (by linarith)))
  rw [this]
  simp

lemma C_lower (x a : ℝ) : f.φ P.p + m0 P f * x ≤ C P f x a := by
  unfold C m0
  have h1 : rec10 P x a ≤ x := min_le_left _ _
  have h2 : rec11 P x a ≤ x := min_le_left _ _
  have m1 := mul_le_mul_of_nonneg_left h1 (w1_nonneg P f)
  have m2 := mul_le_mul_of_nonneg_left h2 (w2_nonneg P f)
  have : w1 P f + w2 P f = f.φ P.p := by unfold w1 w2; ring
  have e : f.φ P.p * x = w1 P f * x + w2 P f * x := by rw [← this]; ring
  nlinarith

theorem part_ii (hm : 0 < m0 P f) (a : ℝ) : SymEq P f a ↔ a = 0 := by
  constructor
  · intro h
    have ha := h.1
    have := (br_iff P f ha.1 ha).mp h 0 (by norm_num)
    rw [C_zero P f a ha.1] at this
    have l := C_lower P f a a
    have : m0 P f * a ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right this hm
    exact le_antisymm this ha.1
  · rintro rfl
    rw [SymEq, br_iff P f le_rfl (by norm_num)]
    intro y hy
    rw [C_zero P f 0 le_rfl]
    have l := C_lower P f y 0
    have := mul_nonneg hm.le hy.1
    linarith

lemma solvent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : (1 - q P) * (x + a) ≤ P.A) :
    rec10 P x a = x ∧ rec11 P x a = x := by
  have hq := q_lt P
  constructor
  · unfold rec10
    apply min_eq_left
    nlinarith
  · unfold rec11
    apply min_eq_left
    rcases (add_nonneg hx ha).lt_or_eq with h' | h'
    · have : x * (1 - q P) ≤ x * P.A / (x+a) := by
        rw [le_div_iff₀ h']
        have := mul_le_mul_of_nonneg_left h hx
        nlinarith
      linarith
    · have : x = 0 := by linarith
      subst this; simp

lemma C_solvent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : (1 - q P) * (x + a) ≤ P.A) :
    C P f x a = f.φ P.p + m0 P f * x := by
  obtain ⟨h1, h2⟩ := solvent P hx ha h
  unfold C m0 w1 w2
  rw [h1, h2]; ring

theorem part_iii (hm : m0 P f < 0) (hA : 2 * (1 - q P) ≤ P.A) (a : ℝ) :
    SymEq P f a ↔ a = 1 := by
  have hq := q_lt P
  have key : ∀ x b : ℝ, x ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → C P f x b = f.φ P.p + m0 P f * x := by
    intro x b hx hb
    refine C_solvent P f hx.1 hb.1 (le_trans ?_ hA)
    have : x + b ≤ 2 := by linarith [hx.2, hb.2]
    nlinarith
  constructor
  · intro h
    have ha := h.1
    have := (br_iff P f ha.1 ha).mp h 1 (by norm_num)
    rw [key a a ha ha, key 1 a (by norm_num) ha] at this
    refine le_antisymm ha.2 ?_
    by_contra hc
    push Not at hc
    nlinarith
  · rintro rfl
    rw [SymEq, br_iff P f zero_le_one (by norm_num)]
    intro y hy
    rw [key 1 1 (by norm_num) (by norm_num), key y 1 hy (by norm_num)]
    nlinarith [hy.2]

/-! ### (iv) -/

lemma eps_choice (a b s : ℝ) (hA : 0 < P.A) (hab : a < b) (hsb : s < b) :
    ∃ ε > 0, ε < b - a ∧ ε < b - s ∧ (a < s → ε < s - a) ∧
      (q P < 1/2 → (1 - q P) * ε ≤ (1 - 2 * q P) * (b - a)) ∧ (1 - q P) * ε ≤ P.A := by
  have h1q : 0 < 1 - q P := by linarith only [q_lt P]
  have x1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < b - a :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith only [hab]))
  have x2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < b - s :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith only [hsb]))
  have x3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), a < s → ε < s - a := by
    by_cases h : a < s
    · have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < s - a :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith only [h]))
      exact this.mono (fun _ h' _ => h')
    · exact Eventually.of_forall (fun _ h' => absurd h' h)
  have x4 : ∀ᶠ ε in 𝓝[>] (0:ℝ), q P < 1/2 → (1 - q P) * ε ≤ (1 - 2 * q P) * (b - a) := by
    by_cases h : q P < 1/2
    · have hpos : 0 < (1 - 2 * q P) * (b - a) :=
        mul_pos (by linarith only [h]) (by linarith only [hab])
      have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < (1 - 2 * q P) * (b - a) / (1 - q P) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hpos h1q))
      refine this.mono (fun ε h' _ => ?_)
      rw [lt_div_iff₀ h1q, mul_comm] at h'
      exact h'.le
    · exact Eventually.of_forall (fun _ h' => absurd h' h)
  have x5 : ∀ᶠ ε in 𝓝[>] (0:ℝ), (1 - q P) * ε ≤ P.A := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < P.A / (1 - q P) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hA h1q))
    refine this.mono (fun ε h' => ?_)
    rw [lt_div_iff₀ h1q, mul_comm] at h'
    exact h'.le
  have x0 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, h0, h1, h2, h3, h4, h5⟩ :=
    (x0.and (x1.and (x2.and (x3.and (x4.and x5))))).exists
  exact ⟨ε, h0, h1, h2, h3, h4, h5⟩

lemma rec10_max (x o : ℝ) : rec10 P x o = x - max 0 ((1 - q P) * x - q P * o - P.A) := by
  unfold rec10
  rcases le_total x (P.A + q P * (x+o)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith only [h])]; ring
  · rw [min_eq_right h, max_eq_right (by linarith only [h])]; ring

lemma inc10 (a b ε : ℝ) (ha : 0 ≤ a) (hab : a < b) (hε : 0 ≤ ε)
    (h4 : q P < 1/2 → (1 - q P) * ε ≤ (1 - 2 * q P) * (b - a)) (h5 : (1 - q P) * ε ≤ P.A) :
    rec10 P b b - rec10 P (b-ε) b ≤ rec10 P (a+ε) a - rec10 P a a := by
  have h1q : 0 < 1 - q P := by linarith only [q_lt P]
  rw [rec10_max, rec10_max, rec10_max, rec10_max]
  have u1 : (1 - q P) * (a+ε) - q P * a - P.A
      = ((1 - 2 * q P) * a - P.A) + (1 - q P) * ε := by ring
  have u2 : (1 - q P) * a - q P * a - P.A = (1 - 2 * q P) * a - P.A := by ring
  have u3 : (1 - q P) * b - q P * b - P.A = (1 - 2 * q P) * b - P.A := by ring
  have u4 : (1 - q P) * (b-ε) - q P * b - P.A
      = ((1 - 2 * q P) * b - P.A) - (1 - q P) * ε := by ring
  rw [u1, u2, u3, u4]
  set d := (1 - q P) * ε with hd
  have hd0 : 0 ≤ d := mul_nonneg h1q.le hε
  have hmono : ∀ u v : ℝ, u ≤ v → max 0 (u + d) - max 0 u ≤ max 0 (v + d) - max 0 v := by
    intro u v huv
    simp only [max_def]
    split_ifs <;> linarith
  have goal : max 0 (((1 - 2 * q P) * a - P.A) + d) - max 0 ((1 - 2 * q P) * a - P.A)
      ≤ max 0 ((1 - 2 * q P) * b - P.A) - max 0 (((1 - 2 * q P) * b - P.A) - d) := by
    by_cases hh : q P < 1/2
    · have := hmono ((1 - 2 * q P) * a - P.A) (((1 - 2 * q P) * b - P.A) - d)
        (by linarith only [h4 hh])
      rwa [sub_add_cancel] at this
    · have hh' : 0 ≤ 2 * q P - 1 := by linarith only [not_lt.mp hh]
      have na : (1 - 2 * q P) * a - P.A ≤ -P.A := by
        have := mul_nonneg hh' ha
        linarith only [this]
      have nb : (1 - 2 * q P) * b - P.A ≤ -P.A := by
        have := mul_nonneg hh' (le_trans ha hab.le)
        linarith only [this]
      have hA0 := P.A0
      rw [max_eq_left (by linarith only [na, h5]), max_eq_left (by linarith only [na, hA0]),
        max_eq_left (by linarith only [nb, hA0]), max_eq_left (by linarith only [nb, hA0, hd0])]
  linarith only [goal]

lemma rec11_branch {x o : ℝ} (hx : 0 ≤ x) (hxo : 0 < x + o) (h : P.A ≤ (1 - q P) * (x+o)) :
    rec11 P x o = x * P.A / (x+o) + q P * x := by
  unfold rec11
  apply min_eq_right
  have : x * P.A / (x+o) ≤ x * (1 - q P) := by
    rw [div_le_iff₀ hxo]
    have := mul_le_mul_of_nonneg_left h hx
    linarith only [this]
  linarith only [this]

/-- increment of `rec11` above the solvency point -/
lemma inc11_up {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (h : P.A ≤ (1 - q P) * (2*a)) :
    rec11 P (a+ε) a - rec11 P a a = ε * (q P + P.A / (2 * (2*a+ε))) := by
  have h1q : 0 < 1 - q P := by linarith only [q_lt P]
  have e1 : a + a = 2 * a := by ring
  have e2 : a + ε + a = 2*a + ε := by ring
  rw [rec11_branch P (x := a+ε) (o := a) (by linarith only [ha, hε]) (by linarith only [ha, hε])
      (by rw [e2]; exact le_trans h (mul_le_mul_of_nonneg_left (by linarith only [hε]) h1q.le)),
    rec11_branch P (x := a) (o := a) ha.le (by linarith only [ha]) (by rw [e1]; exact h), e1, e2]
  have n1 : 2*a+ε ≠ 0 := by
    have : 0 < 2*a+ε := by linarith only [ha, hε]
    exact this.ne'
  have n2 : a ≠ 0 := ha.ne'
  have k1 : a * P.A / (2*a) = P.A/2 := by field_simp
  have k2 : P.A / (2 * (2*a+ε)) * (2*a+ε) = P.A/2 := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero n1)]; ring
  have k3 : (a+ε) * P.A / (2*a+ε) = P.A/2 + ε * (P.A / (2 * (2*a+ε))) := by
    rw [div_eq_iff n1]
    linear_combination (-ε) * k2
  rw [k1, k3]
  ring

lemma inc11_down {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (hεb : ε < b)
    (h : P.A ≤ (1 - q P) * (2*b-ε)) :
    rec11 P b b - rec11 P (b-ε) b = ε * (q P + P.A / (2 * (2*b-ε))) := by
  have h1q : 0 < 1 - q P := by linarith only [q_lt P]
  have e1 : b + b = 2 * b := by ring
  have e2 : b - ε + b = 2*b - ε := by ring
  rw [rec11_branch P (x := b) (o := b) hb.le (by linarith only [hb])
      (by rw [e1]; exact le_trans h (mul_le_mul_of_nonneg_left (by linarith only [hε]) h1q.le)),
    rec11_branch P (x := b-ε) (o := b) (by linarith only [hεb]) (by linarith only [hb, hεb])
      (by rw [e2]; exact h), e1, e2]
  have n1 : 2*b-ε ≠ 0 := by
    have : 0 < 2*b-ε := by linarith only [hb, hεb]
    exact this.ne'
  have n2 : b ≠ 0 := hb.ne'
  have k1 : b * P.A / (2*b) = P.A/2 := by field_simp
  have k2 : P.A / (2 * (2*b-ε)) * (2*b-ε) = P.A/2 := by
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero n1)]; ring
  have k3 : (b-ε) * P.A / (2*b-ε) = P.A/2 - ε * (P.A / (2 * (2*b-ε))) := by
    rw [div_eq_iff n1]
    linear_combination (ε) * k2
  rw [k1, k3]
  ring

lemma inc11 (a b ε s : ℝ) (hA : 0 < P.A) (hs : 2 * (1 - q P) * s = P.A) (ha : 0 ≤ a)
    (hab : a < b) (hsb : s < b) (hε : 0 < ε) (h1 : ε < b - a) (h2 : ε < b - s)
    (h3 : a < s → ε < s - a) :
    rec11 P b b - rec11 P (b-ε) b < rec11 P (a+ε) a - rec11 P a a := by
  have h1q : 0 < 1 - q P := by linarith only [q_lt P]
  have hspos : 0 < s := by
    have : 0 < 2 * (1 - q P) * s := by rw [hs]; exact hA
    exact pos_of_mul_pos_right this (by linarith only [h1q])
  have hb0 : 0 < b := lt_trans hspos hsb
  have h2bε : 0 < 2*b - ε := by linarith only [h1, ha, hb0]
  have hbA : P.A < (1 - q P) * (2 * b - ε) := by
    have : (1 - q P) * (2 * s) < (1 - q P) * (2 * b - ε) :=
      mul_lt_mul_of_pos_left (by linarith only [h2, hsb]) h1q
    linarith only [this, hs]
  rw [inc11_down P hb0 hε.le (by linarith only [h2, hspos]) hbA.le]
  by_cases has : a < s
  · have h3' := h3 has
    have hsm : ∀ x : ℝ, x ≤ a + ε → (1 - q P) * (x + a) ≤ P.A := by
      intro x hx
      have : (1 - q P) * (x + a) ≤ (1 - q P) * (2 * s) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx, h3', has]) h1q.le
      linarith only [this, hs]
    rw [(solvent P (by linarith only [ha, hε]) ha (hsm _ le_rfl)).2,
      (solvent P ha ha (hsm a (by linarith only [hε]))).2]
    have : P.A / (2 * (2*b-ε)) < 1 - q P := by
      rw [div_lt_iff₀ (by linarith only [h2bε])]
      have : (1 - q P) * (2 * s) < (1 - q P) * (2*(2*b-ε)) :=
        mul_lt_mul_of_pos_left (by linarith only [h2, hsb, h2bε]) h1q
      linarith only [this, hs]
    have := mul_lt_mul_of_pos_left this hε
    linarith only [this]
  · have has' : s ≤ a := not_lt.mp has
    have hap : 0 < a := lt_of_lt_of_le hspos has'
    have haA : P.A ≤ (1 - q P) * (2*a) := by
      have : (1 - q P) * (2 * s) ≤ (1 - q P) * (2*a) :=
        mul_le_mul_of_nonneg_left (by linarith only [has']) h1q.le
      linarith only [this, hs]
    rw [inc11_up P hap hε.le haA]
    have : P.A / (2 * (2*b-ε)) < P.A / (2 * (2*a+ε)) :=
      div_lt_div_of_pos_left hA (by linarith only [hap, hε]) (by linarith only [h1, hε])
    exact mul_lt_mul_of_pos_left (by linarith only [this]) hε

theorem part_iv (hA : 0 < P.A) (hw : 0 < f.φ (P.p^2)) (hm : m0 P f ≠ 0) :
    ∃! a, SymEq P f a := by
  obtain ⟨a0, ha0⟩ := part_i P f
  have h1q : 0 < 1 - q P := by linarith only [q_lt P]
  have main : ∀ a b, SymEq P f a → SymEq P f b → a < b → False := by
    intro a b ha hb hab
    have haI := ha.1
    have hbI := hb.1
    have Ha := (br_iff P f haI.1 haI).mp ha
    have Hb := (br_iff P f hbI.1 hbI).mp hb
    have ha0 : 0 ≤ a := haI.1
    have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
    set s : ℝ := P.A / (2 * (1 - q P)) with hs
    have hsA : 2 * (1 - q P) * s = P.A := by
      rw [hs]; exact mul_div_cancel₀ _ (by linarith only [h1q])
    by_cases hbs : b ≤ s
    · have h1 := Ha b hbI
      have h2 := Hb a haI
      have solv : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ b → y ≤ b →
          C P f x y = f.φ P.p + m0 P f * x := by
        intro x y hx hy hxb hyb
        refine C_solvent P f hx hy ?_
        have : (1 - q P) * (x + y) ≤ (1 - q P) * (2 * s) :=
          mul_le_mul_of_nonneg_left (by linarith only [hxb, hyb, hbs]) h1q.le
        linarith only [this, hsA]
      rw [solv b a hb0.le ha0 le_rfl hab.le, solv a a ha0 ha0 hab.le hab.le] at h1
      rw [solv a b ha0 hb0.le hab.le le_rfl, solv b b hb0.le hb0.le le_rfl le_rfl] at h2
      have : m0 P f * (b - a) = 0 := by linarith only [h1, h2]
      rcases mul_eq_zero.mp this with h | h
      · exact hm h
      · linarith only [h, hab]
    · have hsb : s < b := not_le.mp hbs
      obtain ⟨ε, hε0, hε1, hε2, hε3, hε4, hε5⟩ := eps_choice P a b s hA hab hsb
      have haε : a + ε ∈ Icc (0:ℝ) 1 :=
        ⟨by linarith only [ha0, hε0], by linarith only [hbI.2, hε1]⟩
      have hbε : b - ε ∈ Icc (0:ℝ) 1 :=
        ⟨by linarith only [hε1, ha0], by linarith only [hbI.2, hε0]⟩
      have h1 := Ha (a+ε) haε
      have h2 := Hb (b-ε) hbε
      have d10 := inc10 P a b ε ha0 hab hε0.le hε4 hε5
      have d11 := inc11 P a b ε s hA hsA ha0 hab hsb hε0 hε1 hε2 hε3
      have m1 := mul_le_mul_of_nonneg_left d10 (w1_nonneg P f)
      have m2 := mul_lt_mul_of_pos_left d11 (show 0 < w2 P f from hw)
      unfold C at h1 h2
      linarith only [h1, h2, m1, m2]
  refine ⟨a0, ha0, fun b hb => ?_⟩
  rcases lt_trichotomy b a0 with h | h | h
  · exact (main b a0 hb ha0 h).elim
  · exact h
  · exact (main a0 b ha0 hb h).elim

/-! ### (v) the case A = 0 -/

lemma C_A0 (hA : P.A = 0) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    C P f x a = f.φ P.p - w1 P f * min x (q P * (x+a)) - w2 P f * (q P * x) + q P * x := by
  unfold C rec10 rec11
  have h2 : min x (x * P.A / (x+a) + q P * x) = q P * x := by
    rw [hA, mul_zero, zero_div, zero_add]
    exact min_eq_right (by nlinarith [q_lt P])
  rw [h2, hA, zero_add]

noncomputable def sig : ℝ := q P - f.φ P.p + (1 - q P) * f.φ (P.p^2)

lemma sig_eq : sig P f = q P - w1 P f - q P * w2 P f := by unfold sig w1 w2; ring

lemma eq_zero_A0 (hA : P.A = 0) : SymEq P f 0 := by
  rw [SymEq, br_iff P f le_rfl (by norm_num)]
  intro y hy
  rw [C_zero P f 0 le_rfl, C_A0 P f hA hy.1 le_rfl, add_zero]
  have : min y (q P * y) = q P * y := min_eq_right (by nlinarith [q_lt P, hy.1])
  rw [this]
  have h1 : w1 P f + w2 P f = f.φ P.p := by unfold w1 w2; ring
  have : 0 ≤ (1 - f.φ P.p) * (q P * y) :=
    mul_nonneg (by linarith [fp_le P f]) (mul_nonneg (q_pos P).le hy.1)
  have h2 : w1 P f * (q P * y) + w2 P f * (q P * y) = f.φ P.p * (q P * y) := by
    rw [← add_mul, h1]
  linarith only [this, h2]

theorem part_v_two (hA : P.A = 0) (hq : 1/2 < q P) (hs : sig P f < 0) (a : ℝ) :
    SymEq P f a ↔ a = 0 ∨ a = 1 := by
  have hq1 := q_lt P
  constructor
  · intro h
    have ha := h.1
    rcases ha.1.lt_or_eq with ha0 | ha0
    swap
    · exact Or.inl ha0.symm
    rcases ha.2.lt_or_eq with ha1 | ha1
    swap
    · exact Or.inr ha1
    exfalso
    set ε := min (1 - a) ((2 * q P - 1) * a) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (mul_pos (by linarith) ha0)
    have hε1 : ε ≤ 1 - a := min_le_left _ _
    have hε2 : ε ≤ (2 * q P - 1) * a := min_le_right _ _
    have h' := (br_iff P f ha.1 ha).mp h (a+ε) ⟨by linarith, by linarith⟩
    rw [C_A0 P f hA ha.1 ha.1, C_A0 P f hA (by linarith) ha.1] at h'
    have e1 : min a (q P * (a+a)) = a := min_eq_left (by nlinarith)
    have e2 : min (a+ε) (q P * (a+ε+a)) = a+ε := by
      apply min_eq_left
      have : (1 - q P) * ε ≤ ε := by nlinarith
      nlinarith
    rw [e1, e2] at h'
    have : sig P f * ε < 0 := mul_neg_of_neg_of_pos hs hε0
    rw [sig_eq] at this
    nlinarith
  · rintro (rfl | rfl)
    · exact eq_zero_A0 P f hA
    · rw [SymEq, br_iff P f zero_le_one (by norm_num)]
      intro y hy
      rw [C_A0 P f hA zero_le_one zero_le_one, C_A0 P f hA hy.1 zero_le_one]
      have e1 : min 1 (q P * (1+1)) = 1 := min_eq_left (by linarith)
      have e2 : min y (q P * (y+1)) = y := min_eq_left (by nlinarith [hy.2])
      rw [e1, e2]
      have : 0 ≤ sig P f * (y - 1) := mul_nonneg_of_nonpos_of_nonpos hs.le (by linarith [hy.2])
      rw [sig_eq] at this
      nlinarith

theorem part_v_half (hA : P.A = 0) (hq : q P = 1/2) :
    (sig P f ≤ 0 → ∀ a ∈ Icc (0:ℝ) 1, SymEq P f a) ∧
    (0 < sig P f → ∀ a, SymEq P f a ↔ a = 0) := by
  have h1 : w1 P f + w2 P f = f.φ P.p := by unfold w1 w2; ring
  have lo : ∀ x a : ℝ, 0 ≤ x → x ≤ a → C P f x a = f.φ P.p + sig P f * x := by
    intro x a hx hxa
    rw [C_A0 P f hA hx (le_trans hx hxa), sig_eq]
    have : min x (q P * (x+a)) = x := min_eq_left (by rw [hq]; linarith)
    rw [this]; ring
  have hi : ∀ x a : ℝ, 0 ≤ a → a ≤ x →
      C P f x a = f.φ P.p + sig P f * a + (1 - f.φ P.p)/2 * (x - a) := by
    intro x a ha hax
    rw [C_A0 P f hA (le_trans ha hax) ha, sig_eq]
    have : min x (q P * (x+a)) = (x+a)/2 := by
      rw [min_eq_right (by rw [hq]; linarith), hq]; ring
    rw [this, hq, ← h1]; ring
  constructor
  · intro hs a ha
    rw [SymEq, br_iff P f ha.1 ha]
    intro y hy
    rw [lo a a ha.1 le_rfl]
    rcases le_total y a with h | h
    · rw [lo y a hy.1 h]
      have := mul_le_mul_of_nonpos_left h hs
      linarith
    · rw [hi y a ha.1 h]
      have : 0 ≤ (1 - f.φ P.p)/2 * (y - a) :=
        mul_nonneg (by linarith [fp_le P f]) (by linarith)
      linarith
  · intro hs a
    constructor
    · intro h
      have ha := h.1
      have := (br_iff P f ha.1 ha).mp h 0 (by norm_num)
      rw [lo a a ha.1 le_rfl, lo 0 a le_rfl ha.1] at this
      have : sig P f * a ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right this hs) ha.1
    · rintro rfl; exact eq_zero_A0 P f hA

/-! ### the numerical instances -/

noncomputable def fMin3 : Distortion where
  φ s := min 1 (3*s)
  mono := fun _ _ _ _ h => min_le_min le_rfl (by linarith)
  zero := by norm_num
  one := by norm_num

def fId : Distortion := ⟨fun s => s, fun _ _ _ _ h => h, rfl, rfl⟩

def fSq : Distortion where
  φ s := 2*s - s^2
  mono := fun a ha b hb h => by
    have := ha.2; have := hb.2
    nlinarith
  zero := by norm_num
  one := by norm_num

def fCube : Distortion where
  φ s := 1 - (1-s)^3
  mono := fun a ha b hb h => by
    have h1 : 0 ≤ 1 - b := by linarith [hb.2]
    have := pow_le_pow_left₀ h1 (by linarith : 1 - b ≤ 1 - a) 3
    simp only; linarith
  zero := by norm_num
  one := by norm_num

/-- (v), example: p=1/4, rho=3/2, A=0, f=min(1,3s): equilibria {0,1}, costs 3/4 and 89/128. -/
noncomputable def P5 : Par := ⟨1/4, 3/2, 0, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num⟩

theorem part_v_example :
    (∀ a, SymEq P5 fMin3 a ↔ a = 0 ∨ a = 1) ∧
    cost P5 fMin3 0 0 = 3/4 ∧ cost P5 fMin3 1 1 = 89/128 := by
  have hq : q P5 = 5/8 := by norm_num [q, P5]
  have f1 : fMin3.φ P5.p = 3/4 := by norm_num [fMin3, P5]
  have f2 : fMin3.φ (P5.p^2) = 3/16 := by norm_num [fMin3, P5]
  refine ⟨part_v_two P5 fMin3 rfl (by rw [hq]; norm_num) (by rw [sig, hq, f1, f2]; norm_num), ?_, ?_⟩
  · rw [cost_formula P5 fMin3 0 0 le_rfl zero_le_one le_rfl]
    norm_num [rec10, rec11, w1, w2, f1, f2, hq]
    norm_num [P5]
  · rw [cost_formula P5 fMin3 1 1 zero_le_one le_rfl zero_le_one]
    have e1 : rec10 P5 1 1 = 1 := by norm_num [rec10, hq, P5, q]
    have e2 : rec11 P5 1 1 = 5/8 := by norm_num [rec11, hq, P5, q]
    rw [e1, e2, w1, w2, f1, f2, hq]; norm_num

noncomputable def Phalf : Par := ⟨1/4, 1, 0, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num⟩

theorem part_v_half_examples :
    (∀ a ∈ Icc (0:ℝ) 1, SymEq Phalf fMin3 a) ∧ (∀ a, SymEq Phalf fId a ↔ a = 0) := by
  have hq : q Phalf = 1/2 := by norm_num [q, Phalf]
  constructor
  · refine (part_v_half Phalf fMin3 rfl hq).1 ?_
    rw [sig, hq]; norm_num [fMin3, Phalf]
  · refine (part_v_half Phalf fId rfl hq).2 ?_
    rw [sig, hq]; norm_num [fId, Phalf]

/-! ### (vi) -/

/-- No symmetric equilibrium exceeds a no-default optimum: if `m0 > 0` it is `0 = I0(1)`; if
`m0 ≤ 0` the largest no-default optimum is `1`. -/
theorem part_vi_noover (a : ℝ) (h : SymEq P f a) :
    a ≤ (if 0 < m0 P f then 0 else 1) := by
  split_ifs with hm
  · exact le_of_eq ((part_ii P f hm a).mp h)
  · exact h.1.2

noncomputable def P6 : Par := ⟨1/4, 1/2, 1/8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- (vi), first instance: cooperative contract 1/10, unique symmetric equilibrium 31/108. -/
theorem part_vi_above :
    (∀ a, SymEq P6 fSq a ↔ a = 31/108) ∧
    (∀ a ∈ Icc (0:ℝ) 1, a ≠ 1/10 → cost P6 fSq (1/10) (1/10) < cost P6 fSq a a) ∧
    cost P6 fSq (1/10) (1/10) = 69/160 ∧ cost P6 fSq (31/108) (31/108) = 3553/8192 ∧
    rec11 P6 (31/108) (31/108) < 31/108 := by
  have hq : q P6 = 3/8 := by norm_num [q, P6]
  have hA : P6.A = 1/8 := rfl
  have f1 : fSq.φ P6.p = 7/16 := by norm_num [fSq, P6]
  have f2 : fSq.φ (P6.p^2) = 31/256 := by norm_num [fSq, P6]
  have w1v : w1 P6 fSq = 81/256 := by rw [w1, f1, f2]; norm_num
  have w2v : w2 P6 fSq = 31/256 := by rw [w2, f2]
  have r10d : ∀ a : ℝ, rec10 P6 a a = min a (1/8 + 3/4 * a) := by
    intro a; unfold rec10; rw [hq, hA]; congr 1; ring
  have r11d : ∀ a : ℝ, 0 < a → rec11 P6 a a = min a (1/16 + 3/8 * a) := by
    intro a ha; unfold rec11; rw [hq, hA]; congr 1
    have := ha.ne'; field_simp; ring
  have Cd : ∀ a : ℝ, 0 < a → C P6 fSq a a = 7/16 - 81/256 * min a (1/8 + 3/4 * a)
      - 31/256 * min a (1/16 + 3/8 * a) + 3/8 * a := by
    intro a ha
    unfold C; rw [w1v, w2v, f1, hq, r10d, r11d a ha]
  have C10 : C P6 fSq (1/10) (1/10) = 69/160 := by
    rw [Cd _ (by norm_num), min_eq_left (by norm_num), min_eq_left (by norm_num)]; norm_num
  have eqm : SymEq P6 fSq (31/108) := by
    rw [SymEq, br_iff P6 fSq (by norm_num) (by norm_num)]
    intro y hy
    have a10 : rec10 P6 (31/108) (31/108) = 31/108 := by rw [r10d, min_eq_left (by norm_num)]
    have a11 : rec11 P6 (31/108) (31/108) = 1/16 + 3/8 * (31/108) := by
      rw [r11d _ (by norm_num), min_eq_right (by norm_num)]
    have y10 : rec10 P6 y (31/108) ≤ y := min_le_left _ _
    have y11 : rec11 P6 y (31/108)
        ≤ 1/8 * (1/2 + (y - 31/108) / (4 * (31/108))) + 3/8 * y := by
      unfold rec11
      refine le_trans (min_le_right _ _) ?_
      rw [hq, hA]
      have hpos : 0 < y + 31/108 := by linarith [hy.1]
      have : y * (1/8) / (y + 31/108) ≤ 1/8 * (1/2 + (y - 31/108) / (4 * (31/108))) := by
        rw [div_le_iff₀ hpos]
        have key : 1/8 * (1/2 + (y - 31/108) / (4 * (31/108))) * (y + 31/108) - y * (1/8)
            = 27/248 * (y - 31/108)^2 := by ring
        linarith only [key, sq_nonneg (y - 31/108)]
      linarith
    unfold C
    rw [w1v, w2v, f1, hq, a10, a11]
    have m1 := mul_le_mul_of_nonneg_left y10 (show (0:ℝ) ≤ 81/256 by norm_num)
    have m2 := mul_le_mul_of_nonneg_left y11 (show (0:ℝ) ≤ 31/256 by norm_num)
    have key : 31/256 * (1/8 * (1/2 + (y - 31/108) / (4 * (31/108))) + 3/8 * y)
        = 15/256 * y - 15/256 * (31/108) + 31/256 * (1/16 + 3/8 * (31/108)) := by ring
    rw [key] at m2
    linarith only [m1, m2]
  have uniq := part_iv P6 fSq (by norm_num [P6]) (by rw [f2]; norm_num)
    (by rw [m0, hq, f1]; norm_num)
  refine ⟨fun a => ⟨fun h => uniq.unique h eqm, fun h => h ▸ eqm⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha hne
    rw [cost_formula P6 fSq a a ha.1 ha.2 ha.1,
      cost_formula P6 fSq (1/10) (1/10) (by norm_num) (by norm_num) (by norm_num)]
    show C P6 fSq (1/10) (1/10) < C P6 fSq a a
    rw [C10]
    rcases ha.1.lt_or_eq with h0 | h0
    swap
    · rw [← h0, C_zero P6 fSq 0 le_rfl, f1]; norm_num
    rw [Cd a h0]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left (by linarith), min_eq_left (by linarith)]; linarith
    · rw [min_eq_right (a := a) (b := 1/16 + 3/8 * a) (by linarith)]
      rcases le_total a (1/2) with h' | h'
      · rw [min_eq_left (by linarith)]; linarith
      · rw [min_eq_right (by linarith)]; linarith
  · rw [cost_formula P6 fSq (1/10) (1/10) (by norm_num) (by norm_num) (by norm_num)]
    exact C10
  · rw [cost_formula P6 fSq _ _ (by norm_num) (by norm_num) (by norm_num)]
    show C P6 fSq _ _ = _
    rw [Cd _ (by norm_num), min_eq_left (by norm_num), min_eq_right (by norm_num)]; norm_num
  · rw [r11d _ (by norm_num), min_eq_right (by norm_num)]; norm_num

noncomputable def P6b : Par := ⟨1/3, 0, 0, by norm_num, by norm_num, le_rfl, le_rfl, by norm_num⟩

/-- (vi), second instance: cooperative contract 1, but 0 is a symmetric equilibrium. -/
theorem part_vi_below :
    SymEq P6b fCube 0 ∧ (∀ a ∈ Icc (0:ℝ) 1, a ≠ 1 → cost P6b fCube 1 1 < cost P6b fCube a a) ∧
    cost P6b fCube 0 0 = 19/27 ∧ cost P6b fCube 1 1 = 1459/2187 := by
  have hq : q P6b = 1/3 := by norm_num [q, P6b]
  have f1 : fCube.φ P6b.p = 19/27 := by norm_num [fCube, P6b]
  have f2 : fCube.φ (P6b.p^2) = 217/729 := by norm_num [fCube, P6b]
  have Cd : ∀ a : ℝ, 0 ≤ a → C P6b fCube a a = 19/27 - 80/2187 * a := by
    intro a ha
    rw [C_A0 P6b fCube rfl ha ha, w1, w2, f1, f2, hq,
      min_eq_right (show 1/3 * (a+a) ≤ a by linarith)]
    ring
  have cd : ∀ a ∈ Icc (0:ℝ) 1, cost P6b fCube a a = 19/27 - 80/2187 * a := by
    intro a ha
    rw [cost_formula P6b fCube a a ha.1 ha.2 ha.1]
    exact Cd a ha.1
  refine ⟨eq_zero_A0 P6b fCube rfl, ?_, ?_, ?_⟩
  · intro a ha hne
    rw [cd a ha, cd 1 (by norm_num)]
    have := lt_of_le_of_ne ha.2 hne
    linarith
  · rw [cd 0 (by norm_num)]; norm_num
  · rw [cd 1 (by norm_num)]; norm_num

/-! ### (vii) a continuum of asymmetric equilibria -/

noncomputable def P7 : Par := ⟨1/3, 1, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem part_vii (a1 : ℝ) (h1 : 243/434 ≤ a1) (h2 : a1 ≤ 204/217) :
    Eqm P7 fCube a1 (3/2 - a1) := by
  have hq : q P7 = 2/3 := by norm_num [q, P7]
  have hA : P7.A = 1/2 := rfl
  have f1 : fCube.φ P7.p = 19/27 := by norm_num [fCube, P7]
  have f2 : fCube.φ (P7.p^2) = 217/729 := by norm_num [fCube, P7]
  have w1v : w1 P7 fCube = 296/729 := by rw [w1, f1, f2]; norm_num
  have w2v : w2 P7 fCube = 217/729 := by rw [w2, f2]
  have main : ∀ b c : ℝ, b + c = 3/2 → b ∈ Icc (0:ℝ) 1 → c ∈ Icc (0:ℝ) 1 → c ≤ 204/217 →
      Br P7 fCube b c := by
    intro b c hbc hb hc hc'
    rw [br_iff P7 fCube hc.1 hb]
    intro y hy
    have sol : ∀ x ∈ Icc (0:ℝ) 1, x ≤ b →
        C P7 fCube x c = 19/27 + (2/3 - 19/27) * x := by
      intro x hx hxb
      have := C_solvent P7 fCube hx.1 hc.1 (by rw [hq, hA]; linarith)
      rw [this, m0, hq, f1]
    rcases le_total y b with h | h
    · rw [sol b hb le_rfl, sol y hy h]; linarith
    · have y10 : rec10 P7 y c = y := by
        unfold rec10; rw [hq, hA]
        exact min_eq_left (by linarith [hy.2, hc.1])
      have b10 : rec10 P7 b c = b := by
        unfold rec10; rw [hq, hA]
        exact min_eq_left (by linarith [hb.2, hc.1])
      have b11 : rec11 P7 b c = b := (solvent P7 hb.1 hc.1 (by rw [hq, hA]; linarith)).2
      have y11 : rec11 P7 y c ≤ y * (1/2) / (y + c) + 2/3 * y := by
        unfold rec11; rw [hq, hA]; exact min_le_right _ _
      have hpos : 0 < y + c := by linarith
      have hd : y * (1/2) / (y + c) ≤ b/3 + 2*c/9 * (y - b) := by
        rw [div_le_iff₀ hpos]
        have key : (b/3 + 2*c/9 * (y - b)) * (y+c) - y * (1/2)
            = 2*c/9 * (y-b)^2 := by
          have hbc' : b = 3/2 - c := by linarith
          rw [hbc']; ring
        have : 0 ≤ 2*c/9 * (y-b)^2 := mul_nonneg (by linarith [hc.1]) (sq_nonneg _)
        linarith
      unfold C
      rw [w1v, w2v, f1, hq, y10, b10, b11]
      have : 0 ≤ (2/3 - 296/729 - 217/729 * (2*c/9 + 2/3)) * (y - b) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
  have e : a1 + (3/2 - a1) = 3/2 := by ring
  have m1 : a1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have m2 : 3/2 - a1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  exact ⟨main a1 _ e m1 m2 (by linarith), main _ a1 (by ring) m2 m1 h2⟩

#print axioms cost_formula
#print axioms rec_from_model
#print axioms part_i
#print axioms part_ii
#print axioms part_iii
#print axioms part_iv
#print axioms part_v_two
#print axioms part_v_half
#print axioms part_v_example
#print axioms part_v_half_examples
#print axioms part_vi_noover
#print axioms part_vi_above
#print axioms part_vi_below
#print axioms part_vii

end InsB3
