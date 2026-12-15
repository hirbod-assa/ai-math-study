/-
CxLink (dep:cxmin:rest (i), the link "stop-loss order + equal means = convex order";
opus/cxmin, 11 Dec 2026).  Lemma depP:cxmin:lem:sl (iii) of the proof text.

For probability laws P, Q on ℝ with finite first moment and equal means:
  (∀ t, ∫ (x - t)_+ dP ≤ ∫ (x - t)_+ dQ)  ↔  P ≤_cx Q.

Convex order, faithful version (`CxLe`): for every convex φ : ℝ → ℝ, E_Q φ < ∞ implies
E_P φ < ∞ and E_P φ ≤ E_Q φ.  (For an integrable law, E φ always exists in (-∞, ∞], because
φ lies above an affine function; so this is "E_P φ ≤ E_Q φ in (-∞,∞] for every convex φ".)
The weaker reading `CxLeW` (compare only when both sides are finite) is also shown equivalent.

Proof (as in the text, with explicit approximants): supporting lines ℓ_a(x) = φ(a) + φ'_+(a)(x-a);
the maximum of the supporting lines at the grid points of mesh 1/(k+1) on [-(k+1), k+1] is
ℓ_{a_0} + Σ (ℓ_{a_{j+1}} - ℓ_{a_j})_+, and each summand is a nonnegative multiple of a
stop-loss function plus an affine part; the approximants increase to φ pointwise (not
monotonically in k; Fatou's lemma is used instead of monotone convergence).
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open MeasureTheory Set Filter Topology

namespace CxMin

/-- Convex order (faithful, extended-value form). -/
def CxLe (P Q : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable φ Q →
    Integrable φ P ∧ ∫ x, φ x ∂P ≤ ∫ x, φ x ∂Q

/-- Convex order, weak form: compare only when both expectations are finite. -/
def CxLeW (P Q : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable φ P → Integrable φ Q →
    ∫ x, φ x ∂P ≤ ∫ x, φ x ∂Q

/-- Stop-loss transform of a law on ℝ. -/
noncomputable def slr (P : Measure ℝ) (t : ℝ) : ℝ := ∫ x, max (x - t) 0 ∂P

/-! ### Supporting lines -/

section support

variable {φ : ℝ → ℝ}

/-- right derivative -/
noncomputable def rd (φ : ℝ → ℝ) (a : ℝ) : ℝ := derivWithin φ (Ioi a) a

/-- the supporting line at `a` -/
noncomputable def tl (φ : ℝ → ℝ) (a x : ℝ) : ℝ := φ a + rd φ a * (x - a)

lemma tl_le (hφ : ConvexOn ℝ univ φ) (a x : ℝ) : tl φ a x ≤ φ x := by
  have ha : a ∈ interior (univ : Set ℝ) := by simp
  rcases lt_trichotomy x a with h | rfl | h
  · have h1 := hφ.slope_le_leftDeriv_of_mem_interior (mem_univ x) ha h
    have h2 := hφ.leftDeriv_le_rightDeriv_of_mem_interior ha
    have h3 : slope φ x a ≤ rd φ a := h1.trans h2
    rw [slope_def_field] at h3
    have hpos : 0 < a - x := by linarith
    rw [div_le_iff₀ hpos] at h3
    have e : rd φ a * (x - a) = -(rd φ a * (a - x)) := by ring
    unfold tl; rw [e]; linarith
  · simp [tl]
  · have h1 := hφ.rightDeriv_le_slope_of_mem_interior ha (mem_univ x) h
    have h3 : rd φ a ≤ slope φ a x := h1
    rw [slope_def_field] at h3
    have hpos : 0 < x - a := by linarith
    rw [le_div_iff₀ hpos] at h3
    unfold tl; linarith

lemma rd_mono (hφ : ConvexOn ℝ univ φ) : Monotone (rd φ) := by
  intro a b hab
  exact hφ.monotoneOn_rightDeriv (by simp : a ∈ interior (univ : Set ℝ))
    (by simp : b ∈ interior (univ : Set ℝ)) hab

lemma tl_mono_right (hφ : ConvexOn ℝ univ φ) {a b x : ℝ} (hab : a ≤ b) (hbx : b ≤ x) :
    tl φ a x ≤ tl φ b x := by
  have h1 := tl_le hφ a b
  have h2 := rd_mono hφ hab
  have h3 : 0 ≤ (rd φ b - rd φ a) * (x - b) := mul_nonneg (by linarith) (by linarith)
  have e : tl φ b x - tl φ a x = (φ b - tl φ a b) + (rd φ b - rd φ a) * (x - b) := by
    unfold tl; ring
  linarith

lemma tl_mono_left (hφ : ConvexOn ℝ univ φ) {a b x : ℝ} (hab : a ≤ b) (hxa : x ≤ a) :
    tl φ b x ≤ tl φ a x := by
  have h1 := tl_le hφ b a
  have h2 := rd_mono hφ hab
  have h3 : 0 ≤ (rd φ a - rd φ b) * (x - a) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have e : tl φ a x - tl φ b x = (φ a - tl φ b a) + (rd φ a - rd φ b) * (x - a) := by
    unfold tl; ring
  linarith

lemma tl_affine (a x : ℝ) : tl φ a x = (φ a - rd φ a * a) + rd φ a * x := by
  unfold tl; ring

lemma tl_sub_affine (a b x : ℝ) :
    tl φ b x - tl φ a x = (rd φ b - rd φ a) * x + ((φ b - rd φ b * b) - (φ a - rd φ a * a)) := by
  unfold tl; ring

lemma continuous_tl (a : ℝ) : Continuous (tl φ a) := by
  unfold tl; fun_prop

/-- running maximum of the supporting lines at the points `a 0, ..., a m` -/
noncomputable def mx (φ : ℝ → ℝ) (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => tl φ (a 0) x
  | m + 1 => fun x => max (mx φ a m x) (tl φ (a (m + 1)) x)

variable {a : ℕ → ℝ}

lemma mx_le (hφ : ConvexOn ℝ univ φ) (m : ℕ) (x : ℝ) : mx φ a m x ≤ φ x := by
  induction m with
  | zero => exact tl_le hφ _ _
  | succ m ih => exact max_le ih (tl_le hφ _ _)

lemma le_mx (m : ℕ) (x : ℝ) : ∀ j ≤ m, tl φ (a j) x ≤ mx φ a m x := by
  induction m with
  | zero => intro j hj; rw [Nat.le_zero.1 hj]; exact le_rfl
  | succ m ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact (ih j (Nat.lt_succ_iff.1 h)).trans (le_max_left _ _)
    · rw [h]; exact le_max_right _ _

lemma mx_eq_of_ge (hφ : ConvexOn ℝ univ φ) (ha : Monotone a) (m : ℕ) (x : ℝ) (hx : a m ≤ x) :
    mx φ a m x = tl φ (a m) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : a m ≤ a (m + 1) := ha (Nat.le_succ m)
    have h2 := ih (h1.trans hx)
    show max (mx φ a m x) (tl φ (a (m + 1)) x) = _
    rw [h2]
    exact max_eq_right (tl_mono_right hφ h1 hx)

lemma max_eq_add_pos (p q : ℝ) : max p q = p + max (q - p) 0 := by
  rcases le_total p q with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : (0:ℝ) ≤ q - p)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith : q - p ≤ 0)]; ring

lemma mx_succ (hφ : ConvexOn ℝ univ φ) (ha : Monotone a) (m : ℕ) (x : ℝ) :
    mx φ a (m + 1) x = mx φ a m x + max (tl φ (a (m + 1)) x - tl φ (a m) x) 0 := by
  show max (mx φ a m x) (tl φ (a (m + 1)) x) = _
  have h1 : a m ≤ a (m + 1) := ha (Nat.le_succ m)
  rcases le_total x (a m) with hx | hx
  · have h2 := tl_mono_left hφ h1 hx
    have h3 := le_mx (φ := φ) (a := a) m x m le_rfl
    rw [max_eq_left (h2.trans h3), max_eq_right (by linarith)]
    ring
  · rw [mx_eq_of_ge hφ ha m x hx]
    exact max_eq_add_pos _ _

lemma continuous_mx (m : ℕ) : Continuous (mx φ a m) := by
  induction m with
  | zero => exact continuous_tl _
  | succ m ih => exact ih.max (continuous_tl _)

end support

/-! ### Integrals against laws with stop-loss dominance and equal means -/

section integrals

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma integral_affine (hP : Integrable (fun x : ℝ => x) P) (α β : ℝ) :
    ∫ x, (α + β * x) ∂P = α + β * ∫ x, x ∂P := by
  rw [integral_add (integrable_const α) (hP.const_mul β), integral_const, integral_const_mul]
  simp

lemma integrable_affine (hP : Integrable (fun x : ℝ => x) P) (α β : ℝ) :
    Integrable (fun x => α + β * x) P :=
  (integrable_const α).add (hP.const_mul β)

lemma integrable_hinge (hP : Integrable (fun x : ℝ => x) P) (c d : ℝ) :
    Integrable (fun x => max (c * x + d) 0) P :=
  ((hP.const_mul c).add (integrable_const d)).pos_part

lemma hinge_le (hsl : ∀ t, slr P t ≤ slr Q t) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    ∫ x, max (c * x + d) 0 ∂P ≤ ∫ x, max (c * x + d) 0 ∂Q := by
  rcases hc.eq_or_lt with h0 | hc
  · subst h0; simp
  · have e : ∀ x : ℝ, max (c * x + d) 0 = c * max (x - (-d / c)) 0 := by
      intro x
      rw [mul_max_of_nonneg _ _ hc.le, mul_zero]
      congr 1
      field_simp
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hsl _) hc.le

variable {φ : ℝ → ℝ} {a : ℕ → ℝ}

lemma integrable_mx (hφ : ConvexOn ℝ univ φ) (ha : Monotone a)
    (hP : Integrable (fun x : ℝ => x) P) (m : ℕ) : Integrable (mx φ a m) P := by
  induction m with
  | zero =>
    have e : mx φ a 0 = fun x => (φ (a 0) - rd φ (a 0) * a 0) + rd φ (a 0) * x := by
      funext x; exact tl_affine _ _
    rw [e]; exact integrable_affine hP _ _
  | succ m ih =>
    have e : mx φ a (m + 1) = fun x => mx φ a m x +
        max ((rd φ (a (m + 1)) - rd φ (a m)) * x +
          ((φ (a (m + 1)) - rd φ (a (m + 1)) * a (m + 1)) - (φ (a m) - rd φ (a m) * a m))) 0 := by
      funext x; rw [mx_succ hφ ha, tl_sub_affine]
    rw [e]; exact ih.add (integrable_hinge hP _ _)

lemma integral_mx_le (hφ : ConvexOn ℝ univ φ) (ha : Monotone a)
    (hP : Integrable (fun x : ℝ => x) P) (hQ : Integrable (fun x : ℝ => x) Q)
    (hmean : ∫ x, x ∂P = ∫ x, x ∂Q) (hsl : ∀ t, slr P t ≤ slr Q t) (m : ℕ) :
    ∫ x, mx φ a m x ∂P ≤ ∫ x, mx φ a m x ∂Q := by
  induction m with
  | zero =>
    have e : mx φ a 0 = fun x => (φ (a 0) - rd φ (a 0) * a 0) + rd φ (a 0) * x := by
      funext x; exact tl_affine _ _
    rw [e, integral_affine hP, integral_affine hQ, hmean]
  | succ m ih =>
    have e : mx φ a (m + 1) = fun x => mx φ a m x +
        max ((rd φ (a (m + 1)) - rd φ (a m)) * x +
          ((φ (a (m + 1)) - rd φ (a (m + 1)) * a (m + 1)) - (φ (a m) - rd φ (a m) * a m))) 0 := by
      funext x; rw [mx_succ hφ ha, tl_sub_affine]
    rw [e, integral_add (integrable_mx hφ ha hP m) (integrable_hinge hP _ _),
      integral_add (integrable_mx hφ ha hQ m) (integrable_hinge hQ _ _)]
    have hc : 0 ≤ rd φ (a (m + 1)) - rd φ (a m) :=
      sub_nonneg.2 (rd_mono hφ (ha (Nat.le_succ m)))
    exact add_le_add ih (hinge_le hsl hc _)

end integrals

/-! ### The grid approximants -/

section grid

/-- grid points of mesh 1/(k+1) starting at -(k+1) -/
noncomputable def node (k i : ℕ) : ℝ := (i : ℝ) / (k + 1) - (k + 1)

lemma node_mono (k : ℕ) : Monotone (node k) := by
  intro i j hij
  unfold node
  have hk : (0 : ℝ) < k + 1 := by positivity
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have := div_le_div_of_nonneg_right this hk.le
  linarith

lemma node_mid (k : ℕ) : node k ((k + 1) ^ 2) = 0 := by
  unfold node
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

variable {φ : ℝ → ℝ}

/-- k-th approximant: max of supporting lines at the grid points in [-(k+1), k+1] -/
noncomputable def psi (φ : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := mx φ (node k) (2 * (k + 1) ^ 2) x

lemma tl0_le_psi (k : ℕ) (x : ℝ) : tl φ 0 x ≤ psi φ k x := by
  have h := le_mx (φ := φ) (a := node k) (2 * (k + 1) ^ 2) x ((k + 1) ^ 2) (by nlinarith)
  rwa [node_mid] at h

lemma psi_le (hφ : ConvexOn ℝ univ φ) (k : ℕ) (x : ℝ) : psi φ k x ≤ φ x := mx_le hφ _ x

lemma psi_tendsto (hφ : ConvexOn ℝ univ φ) (x : ℝ) :
    Tendsto (fun k => psi φ k x) atTop (𝓝 (φ x)) := by
  have hcont : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun k => (psi_le hφ k x).trans_lt hb⟩
  set ε := φ x - b with hε
  have hεpos : 0 < ε := by linarith
  obtain ⟨δ, hδ, hδx⟩ := Metric.continuous_iff.1 hcont x (ε / 2) (by linarith)
  set C := |rd φ (x - 1)|
  obtain ⟨N, hN⟩ := exists_nat_gt (|x| + 1 / δ + 2 * C / ε + 1)
  refine eventually_atTop.2 ⟨N, fun k hk => ?_⟩
  have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hK : |x| + 1 / δ + 2 * C / ε + 1 < (k : ℝ) + 1 := by linarith
  have hC0 : 0 ≤ C := abs_nonneg _
  have h1 : 0 ≤ 1 / δ := by positivity
  have h2 : 0 ≤ 2 * C / ε := by positivity
  have hax : 0 ≤ |x| := abs_nonneg x
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hxk : |x| < k + 1 := by linarith
  have hxk1 : x < k + 1 := lt_of_le_of_lt (le_abs_self x) hxk
  have hxk2 : -(k + 1 : ℝ) < x := by linarith [neg_abs_le x]
  set y := (x + (k + 1)) * (k + 1) with hy
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  set i := ⌊y⌋₊ with hi
  have hi1 : (i : ℝ) ≤ y := Nat.floor_le hy0
  have hi2 : y < i + 1 := Nat.lt_floor_add_one y
  have hnode1 : node k i ≤ x := by
    unfold node
    have : (i : ℝ) / (k + 1) ≤ x + (k + 1) := by
      rw [div_le_iff₀ hk1]; linarith
    linarith
  have hnode2 : x - 1 / (k + 1) < node k i := by
    unfold node
    have : x + (k + 1) - 1 / (k + 1) < (i : ℝ) / (k + 1) := by
      rw [lt_div_iff₀ hk1]
      have e : (x + (k + 1) - 1 / (k + 1)) * (k + 1) = y - 1 := by
        rw [hy]; field_simp
      rw [e]; linarith
    linarith
  have hiM : i ≤ 2 * (k + 1) ^ 2 := by
    have : (i : ℝ) ≤ ((2 * (k + 1) ^ 2 : ℕ) : ℝ) := by
      push_cast
      calc (i : ℝ) ≤ y := hi1
        _ ≤ (2 * (k + 1)) * (k + 1) := by
          rw [hy]; exact mul_le_mul_of_nonneg_right (by linarith) hk1.le
        _ = 2 * ((k : ℝ) + 1) ^ 2 := by ring
    exact_mod_cast this
  have hmesh : 1 / ((k : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hk1]
    have := (div_lt_iff₀ hδ).1 (show 1 / δ < (k : ℝ) + 1 by linarith)
    linarith
  have hmesh1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hk1]; linarith
  set a := node k i
  have hdist : dist a x < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hφa := hδx a hdist
  rw [Real.dist_eq, abs_lt] at hφa
  have hrd : rd φ (x - 1) ≤ rd φ a := rd_mono hφ (by linarith)
  have hxa : 0 ≤ x - a := by linarith
  have hxa2 : x - a ≤ 1 / (k + 1) := by linarith
  have htl : φ a - C * (x - a) ≤ tl φ a x := by
    unfold tl
    have : -C ≤ rd φ (x - 1) := neg_abs_le _
    nlinarith
  have hCk : C * (x - a) < ε / 2 := by
    have h3 : C * (x - a) ≤ C * (1 / (k + 1)) := mul_le_mul_of_nonneg_left hxa2 hC0
    have h4 : C * (1 / ((k : ℝ) + 1)) < ε / 2 := by
      rw [mul_one_div, div_lt_iff₀ hk1]
      have := (div_lt_iff₀ hεpos).1 (show 2 * C / ε < (k : ℝ) + 1 by linarith)
      linarith
    linarith
  have hpsi : tl φ a x ≤ psi φ k x := le_mx (φ := φ) (a := node k) _ x i hiM
  linarith

end grid

/-! ### The link -/

section link

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Stop-loss dominance at every level plus equal finite means implies convex order. -/
theorem cxLe_of_slr (hP : Integrable (fun x : ℝ => x) P) (hQ : Integrable (fun x : ℝ => x) Q)
    (hmean : ∫ x, x ∂P = ∫ x, x ∂Q) (hsl : ∀ t, slr P t ≤ slr Q t) : CxLe P Q := by
  intro φ hφ hφQ
  have hcont : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  -- the common lower line
  set L : ℝ → ℝ := tl φ 0
  have hL : ∀ x, L x = (φ 0 - rd φ 0 * 0) + rd φ 0 * x := fun x => tl_affine 0 x
  have hLP : Integrable L P := by
    have : L = fun x => (φ 0 - rd φ 0 * 0) + rd φ 0 * x := funext hL
    rw [this]; exact integrable_affine hP _ _
  have hLQ : Integrable L Q := by
    have : L = fun x => (φ 0 - rd φ 0 * 0) + rd φ 0 * x := funext hL
    rw [this]; exact integrable_affine hQ _ _
  have hLeq : ∫ x, L x ∂P = ∫ x, L x ∂Q := by
    simp_rw [hL]; rw [integral_affine hP, integral_affine hQ, hmean]
  have hpsiP : ∀ k, Integrable (psi φ k) P := fun k =>
    integrable_mx hφ (node_mono k) hP _
  have hpsiQ : ∀ k, Integrable (psi φ k) Q := fun k =>
    integrable_mx hφ (node_mono k) hQ _
  have hcpsi : ∀ k, Continuous (psi φ k) := fun k => continuous_mx _
  -- Fatou
  set f : ℕ → ℝ → ENNReal := fun k x => ENNReal.ofReal (psi φ k x - L x)
  have hfm : ∀ k, Measurable (f k) := fun k =>
    ENNReal.measurable_ofReal.comp ((hcpsi k).sub (continuous_tl 0)).measurable
  have hlim : ∀ x, liminf (fun k => f k x) atTop = ENNReal.ofReal (φ x - L x) := by
    intro x
    exact ((ENNReal.tendsto_ofReal ((psi_tendsto hφ x).sub_const (L x)))).liminf_eq
  have hfk : ∀ k, ∫⁻ x, f k x ∂P ≤ ENNReal.ofReal (∫ x, (φ x - L x) ∂Q) := by
    intro k
    have e : ∫⁻ x, f k x ∂P = ENNReal.ofReal (∫ x, (psi φ k x - L x) ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal ((hpsiP k).sub hLP)
        (Eventually.of_forall fun x => sub_nonneg.2 (tl0_le_psi k x))).symm
    rw [e]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ∫ x, (psi φ k x - L x) ∂P ≤ ∫ x, (psi φ k x - L x) ∂Q := by
      rw [integral_sub (hpsiP k) hLP, integral_sub (hpsiQ k) hLQ, hLeq]
      have := integral_mx_le hφ (node_mono k) hP hQ hmean hsl (2 * (k + 1) ^ 2)
      have eP : ∫ x, psi φ k x ∂P = ∫ x, mx φ (node k) (2 * (k + 1) ^ 2) x ∂P := rfl
      have eQ : ∫ x, psi φ k x ∂Q = ∫ x, mx φ (node k) (2 * (k + 1) ^ 2) x ∂Q := rfl
      linarith
    have h2 : ∫ x, (psi φ k x - L x) ∂Q ≤ ∫ x, (φ x - L x) ∂Q :=
      integral_mono ((hpsiQ k).sub hLQ) (hφQ.sub hLQ) fun x => by linarith [psi_le hφ k x]
    exact h1.trans h2
  have hfat : ∫⁻ x, ENNReal.ofReal (φ x - L x) ∂P ≤ ENNReal.ofReal (∫ x, (φ x - L x) ∂Q) := by
    calc ∫⁻ x, ENNReal.ofReal (φ x - L x) ∂P = ∫⁻ x, liminf (fun k => f k x) atTop ∂P :=
          lintegral_congr fun x => (hlim x).symm
      _ ≤ liminf (fun k => ∫⁻ x, f k x ∂P) atTop := lintegral_liminf_le hfm
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hfk)
  have hnn : 0 ≤ᵐ[P] fun x => φ x - L x :=
    Eventually.of_forall fun x => sub_nonneg.2 (tl_le hφ 0 x)
  have hint : Integrable (fun x => φ x - L x) P := by
    refine ⟨(hcont.sub (continuous_tl 0)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hfat.trans_lt ENNReal.ofReal_lt_top
  have hφP : Integrable φ P := by
    refine (hint.add hLP).congr (Eventually.of_forall fun x => ?_)
    show φ x - L x + L x = φ x
    ring
  refine ⟨hφP, ?_⟩
  have h3 : ENNReal.ofReal (∫ x, (φ x - L x) ∂P) ≤ ENNReal.ofReal (∫ x, (φ x - L x) ∂Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]; exact hfat
  have hQnn : 0 ≤ ∫ x, (φ x - L x) ∂Q := integral_nonneg fun x => sub_nonneg.2 (tl_le hφ 0 x)
  rw [ENNReal.ofReal_le_ofReal_iff hQnn, integral_sub hφP hLP, integral_sub hφQ hLQ, hLeq] at h3
  linarith

lemma convex_hinge (t : ℝ) : ConvexOn ℝ univ (fun x : ℝ => max (x - t) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : a * (x - t) ≤ a * max (x - t) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have h2 : b * (y - t) ≤ b * max (y - t) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
  have h3 : 0 ≤ a * max (x - t) 0 := mul_nonneg ha (le_max_right _ _)
  have h4 : 0 ≤ b * max (y - t) 0 := mul_nonneg hb (le_max_right _ _)
  have e : a * (x - t) + b * (y - t) = a * x + b * y - t := by linear_combination (-t) * hab
  exact max_le (by linarith) (by linarith)

lemma integrable_slr_fun (hP : Integrable (fun x : ℝ => x) P) (t : ℝ) :
    Integrable (fun x => max (x - t) 0) P :=
  (hP.sub (integrable_const t)).pos_part

/-- Convex order implies stop-loss order (only the larger law needs a finite mean). -/
theorem slr_le_of_cxLe (hQ : Integrable (fun x : ℝ => x) Q) (h : CxLe P Q) (t : ℝ) :
    slr P t ≤ slr Q t :=
  (h _ (convex_hinge t) (integrable_slr_fun hQ t)).2

/-- Convex order forces equal means. -/
theorem mean_eq_of_cxLe (hQ : Integrable (fun x : ℝ => x) Q) (h : CxLe P Q) :
    ∫ x, x ∂P = ∫ x, x ∂Q := by
  have h1 := (h (fun x => x) (convexOn_id convex_univ) hQ).2
  have h2 := (h (fun x => -x) (concaveOn_id convex_univ).neg hQ.neg).2
  rw [integral_neg, integral_neg] at h2
  linarith

/-- The link (Lemma depP:cxmin:lem:sl (iii)): for laws with finite and equal means,
convex order is equivalent to stop-loss order at every level. -/
theorem cxLe_iff_slr (hP : Integrable (fun x : ℝ => x) P) (hQ : Integrable (fun x : ℝ => x) Q)
    (hmean : ∫ x, x ∂P = ∫ x, x ∂Q) : CxLe P Q ↔ ∀ t, slr P t ≤ slr Q t :=
  ⟨fun h t => slr_le_of_cxLe hQ h t, cxLe_of_slr hP hQ hmean⟩

/-- The same with the weak reading of the convex order. -/
theorem cxLeW_iff_slr (hP : Integrable (fun x : ℝ => x) P) (hQ : Integrable (fun x : ℝ => x) Q)
    (hmean : ∫ x, x ∂P = ∫ x, x ∂Q) : CxLeW P Q ↔ ∀ t, slr P t ≤ slr Q t := by
  constructor
  · intro h t
    exact h _ (convex_hinge t) (integrable_slr_fun hP t) (integrable_slr_fun hQ t)
  · intro h φ hφ _ hφQ
    exact (cxLe_of_slr hP hQ hmean h φ hφ hφQ).2

end link

end CxMin
