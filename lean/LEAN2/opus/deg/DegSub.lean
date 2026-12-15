import DegOnlyIf
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# rm:prud:deg, second assertion, "only if": the subgradient of `ρ_{p,c}` at a simple variable

(rm.tex Lemma rmP:prud:semi(b),(c): `K(X) = {φ}` with `φ = α + β (· - μ)_+^{p-1}`.)

We work with the explicit simple variable `X = xv ∘ Z`, `Z` a label on `Fin (k+1)` with masses `wt k`:
atoms `xv i = i - 1/2` (`i = 0,…,k`), `wt k 0 = k/(k+1)`, `wt k i = 1/(k(k+1))` (`i ≥ 1`), so that
`E X = 0` and `X` charges the points `±…` on both sides of its mean.

* `hh p x` : the derivative of `x ↦ (x_+)^p / p` (`(x_+)^{p-1}`, resp. `1_{x>0}` for `p = 1`).
* `rho_label` : `ρ_{p,c}(v ∘ Z)` as a finite sum `Rfun`.
* `G_deriv` : `t ↦ ρ_{p,c}((xv + t e_{k0}) ∘ Z)` is differentiable at `0` with the explicit derivative.
* `subgrad_value` : a subgradient `φ(X)` of `ρ_{p,c}` at `X` satisfies
  `φ(xv k0) = 1 + c T^{1/p-1} (hh p (xv k0) - A)`.
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudP RmPrudQ RmMain Finset
open scoped Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

/-- derivative profile -/
def hh (p x : ℝ) : ℝ := if p = 1 then (if 0 < x then 1 else 0) else max x 0 ^ (p - 1)

theorem hinge0_deriv {p : ℝ} (hp : 1 ≤ p) (x : ℝ) (hx : p = 1 → x ≠ 0) :
    HasDerivAt (fun y => max y 0 ^ p) (p * hh p x) x := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [hh, if_true, Real.rpow_one, one_mul]
    rcases lt_or_gt_of_ne (hx rfl) with h | h
    · have ev : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 x] fun y => max y 0 := by
        filter_upwards [gt_mem_nhds h] with y hy; exact (max_eq_right hy.le).symm
      rw [if_neg (not_lt.2 h.le)]
      exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ev.symm
    · have ev : (fun y : ℝ => y) =ᶠ[𝓝 x] fun y => max y 0 := by
        filter_upwards [lt_mem_nhds h] with y hy; exact (max_eq_left hy.le).symm
      rw [if_pos h]
      exact (hasDerivAt_id x).congr_of_eventuallyEq ev.symm
  · have hp0 : p ≠ 0 := by linarith
    have hp10 : p - 1 ≠ 0 := by linarith
    simp only [hh, if_neg hp1.ne']
    rcases lt_trichotomy x 0 with h | rfl | h
    · have ev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] fun y => max y 0 ^ p := by
        filter_upwards [gt_mem_nhds h] with y hy
        simp [max_eq_right hy.le, Real.zero_rpow hp0]
      have := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ev.symm
      simpa [max_eq_right h.le, Real.zero_rpow hp10] using this
    · have h₁ : HasDerivWithinAt (fun y : ℝ => max y 0 ^ p) 0 (Iic 0) 0 := by
        apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem _ (Set.mem_Iic.2 le_rfl)
        intro y hy
        simp [max_eq_right (Set.mem_Iic.mp hy), Real.zero_rpow hp0]
      have h₂ : HasDerivWithinAt (fun y : ℝ => max y 0 ^ p) 0 (Ici 0) 0 := by
        have hr := (hasDerivAt_id (0:ℝ)).rpow_const (p := p) (Or.inr hp)
        have hh := hr.hasDerivWithinAt (s := Ici (0:ℝ))
        simp only [id_eq, Real.zero_rpow hp10, mul_zero] at hh
        apply hh.congr_of_mem _ (Set.mem_Ici.2 le_rfl)
        intro y hy
        simp [max_eq_left (Set.mem_Ici.mp hy)]
      have hh := h₁.union h₂
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hh
      simpa [Real.zero_rpow hp10] using hh
    · have hr := (hasDerivAt_id x).rpow_const (p := p) (Or.inl h.ne')
      have ev : (fun y : ℝ => y ^ p) =ᶠ[𝓝 x] fun y => max y 0 ^ p := by
        filter_upwards [lt_mem_nhds h] with y hy
        simp [max_eq_left hy.le]
      have := hr.congr_of_eventuallyEq ev.symm
      simpa [max_eq_left h.le, mul_comm] using this

/-! ### the atoms -/

def xv (i : ℕ) : ℝ := (i : ℝ) - 1 / 2

def wt (k i : ℕ) : ℝ := if i = 0 then (k : ℝ) / (k + 1) else 1 / ((k : ℝ) * (k + 1))

theorem wt_pos {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : 0 < wt k i := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  simp only [wt]; split_ifs <;> positivity

theorem sum_wt {k : ℕ} (hk : 1 ≤ k) : ∑ i ∈ range (k+1), wt k i = 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [sum_range_succ']
  have : ∀ i ∈ range k, wt k (i+1) = 1 / ((k : ℝ) * (k + 1)) := fun i _ => by simp [wt]
  rw [sum_congr rfl this]
  simp only [wt, sum_const, card_range, nsmul_eq_mul, if_true]
  field_simp
  ring

theorem sum_succ_real : ∀ k : ℕ, ∑ i ∈ range k, ((i : ℝ) + 1) = (k : ℝ) * (k + 1) / 2
  | 0 => by simp
  | k+1 => by rw [sum_range_succ, sum_succ_real k]; push_cast; ring

theorem mean_wt {k : ℕ} (hk : 1 ≤ k) : ∑ i ∈ range (k+1), wt k i * xv i = 0 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [sum_range_succ']
  have : ∀ i ∈ range k, wt k (i+1) * xv (i+1) = 1 / ((k : ℝ) * (k + 1)) * (((i : ℝ) + 1) - 1/2) :=
    fun i _ => by simp [wt, xv]
  rw [sum_congr rfl this, ← mul_sum, sum_sub_distrib, sum_succ_real]
  simp only [wt, xv, if_true, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem xv_pos {i : ℕ} (hi : 1 ≤ i) : 0 < xv i := by
  have : (1:ℝ) ≤ i := by exact_mod_cast hi
  simp only [xv]; linarith

theorem xv_neg : xv 0 < 0 := by simp [xv]

theorem xv_ne_zero (i : ℕ) : xv i ≠ 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact xv_neg.ne
  · exact (xv_pos h).ne'

theorem xv_inj : Function.Injective xv := by
  intro i j h; simp only [xv] at h
  have : (i : ℝ) = j := by linarith
  exact_mod_cast this

/-! ### `ρ_{p,c}` on a label variable -/

def Rfun (k : ℕ) (p c : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (k+1), wt k i * v i +
    c * (∑ i ∈ range (k+1), wt k i * (max (v i - ∑ j ∈ range (k+1), wt k j * v j) 0) ^ p) ^ (1 / p)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem rho_label {k : ℕ} {Z : Ω → Fin (k+1)}
    (hint : ∀ F : Fin (k+1) → ℝ, ∫ ω, F (Z ω) ∂P = ∑ i : Fin (k+1), wt k i * F i)
    (p c : ℝ) (v : ℕ → ℝ) : rhoP P p c (fun ω => v (Z ω)) = Rfun k p c v := by
  have h1 : ∫ ω, v (Z ω) ∂P = ∑ i ∈ range (k+1), wt k i * v i := by
    rw [hint (fun i => v i)]
    exact Fin.sum_univ_eq_sum_range (fun i => wt k i * v i) (k+1)
  unfold rhoP SDp Np Rfun
  simp only [h1]
  congr 3
  rw [hint (fun i => (max (v i - ∑ j ∈ range (k+1), wt k j * v j) 0) ^ p)]
  exact Fin.sum_univ_eq_sum_range
    (fun i => wt k i * (max (v i - ∑ j ∈ range (k+1), wt k j * v j) 0) ^ p) (k+1)

/-! ### the directional derivative -/

def vt (k0 : ℕ) (t : ℝ) (i : ℕ) : ℝ := xv i + t * (if i = k0 then 1 else 0)

def TT (k : ℕ) (p : ℝ) : ℝ := ∑ i ∈ range (k+1), wt k i * (max (xv i) 0) ^ p
def AA (k : ℕ) (p : ℝ) : ℝ := ∑ i ∈ range (k+1), wt k i * hh p (xv i)

theorem TT_pos {k : ℕ} (hk : 1 ≤ k) (p : ℝ) : 0 < TT k p := by
  unfold TT
  have h0 : ∀ i ∈ range (k+1), 0 ≤ wt k i * (max (xv i) 0) ^ p := fun i _ =>
    mul_nonneg (wt_pos hk i).le (Real.rpow_nonneg (le_max_right _ _) _)
  have := single_le_sum h0 (mem_range.2 (Nat.lt_succ_of_le le_rfl : k < k + 1))
  have hpos : 0 < wt k k * (max (xv k) 0) ^ p := by
    have := xv_pos hk
    rw [max_eq_left this.le]
    exact mul_pos (wt_pos hk k) (Real.rpow_pos_of_pos this _)
  linarith

theorem G_deriv {k k0 : ℕ} (hk : 1 ≤ k) (hk0 : k0 ≤ k) {p : ℝ} (hp : 1 ≤ p) (c : ℝ) :
    HasDerivAt (fun t => Rfun k p c (vt k0 t))
      (wt k k0 * (1 + c * (TT k p) ^ (1 / p - 1) * (hh p (xv k0) - AA k p))) 0 := by
  have hp0 : p ≠ 0 := by linarith
  have hsum := sum_wt hk
  have hmean := mean_wt hk
  have hδ : ∑ j ∈ range (k+1), wt k j * (if j = k0 then (1:ℝ) else 0) = wt k k0 := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' (range (k+1)) k0 (wt k), if_pos (mem_range.2 (Nat.lt_succ_of_le hk0))]
  have hmu : ∀ t : ℝ, ∑ j ∈ range (k+1), wt k j * vt k0 t j = t * wt k k0 := by
    intro t
    have : ∀ j, wt k j * vt k0 t j =
        wt k j * xv j + t * (wt k j * (if j = k0 then (1:ℝ) else 0)) := fun j => by
      simp only [vt]; ring
    simp only [this, sum_add_distrib, ← mul_sum, hmean, hδ, zero_add]
  have hfun : (fun t => Rfun k p c (vt k0 t)) = fun t =>
      t * wt k k0 + c * (∑ i ∈ range (k+1),
        wt k i * (max (vt k0 t i - t * wt k k0) 0) ^ p) ^ (1 / p) := by
    funext t
    simp only [Rfun, hmu t]
  rw [hfun]
  -- derivative of each term of T
  have hu : ∀ i : ℕ, HasDerivAt (fun t : ℝ => vt k0 t i - t * wt k k0)
      ((if i = k0 then (1:ℝ) else 0) - wt k k0) 0 := by
    intro i
    have h := ((hasDerivAt_id (0:ℝ)).mul_const ((if i = k0 then (1:ℝ) else 0) - wt k k0)).const_add
      (xv i)
    convert h using 1
    · funext t; simp only [vt, id]; ring
    · simp
  have hTi : ∀ i ∈ range (k+1), HasDerivAt
      (fun t : ℝ => wt k i * (max (vt k0 t i - t * wt k k0) 0) ^ p)
      (wt k i * (p * hh p (xv i) * ((if i = k0 then (1:ℝ) else 0) - wt k k0))) 0 := by
    intro i _
    have h0 : vt k0 0 i - 0 * wt k k0 = xv i := by simp [vt]
    have hc := hinge0_deriv hp (vt k0 0 i - 0 * wt k k0) (fun h => by rw [h0]; exact xv_ne_zero i)
    have hcomp := hc.comp (0:ℝ) (hu i)
    rw [h0] at hcomp
    exact hcomp.const_mul (wt k i)
  have hT := HasDerivAt.fun_sum hTi
  have hT0 : (∑ i ∈ range (k+1), wt k i * (max (vt k0 0 i - 0 * wt k k0) 0) ^ p) = TT k p := by
    simp only [TT]; refine sum_congr rfl fun i _ => by simp [vt]
  have hTpos : 0 < ∑ i ∈ range (k+1), wt k i * (max (vt k0 0 i - 0 * wt k k0) 0) ^ p := by
    rw [hT0]; exact TT_pos hk p
  have hpow := hT.rpow_const (p := 1 / p) (Or.inl hTpos.ne')
  have hlin : HasDerivAt (fun t : ℝ => t * wt k k0) (wt k k0) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (wt k k0)
  have hfin := hlin.add (hpow.const_mul c)
  convert hfin using 1
  rw [hT0]
  -- the value of the derivative
  have hS : ∑ i ∈ range (k+1), wt k i * (p * hh p (xv i) * ((if i = k0 then (1:ℝ) else 0) - wt k k0)) =
      p * wt k k0 * (hh p (xv k0) - AA k p) := by
    have : ∀ i, wt k i * (p * hh p (xv i) * ((if i = k0 then (1:ℝ) else 0) - wt k k0)) =
        p * (hh p (xv i) * (wt k i * (if i = k0 then (1:ℝ) else 0))) -
          p * wt k k0 * (wt k i * hh p (xv i)) := fun i => by ring
    simp only [this, sum_sub_distrib, ← mul_sum]
    have h2 : ∑ i ∈ range (k+1), hh p (xv i) * (wt k i * (if i = k0 then (1:ℝ) else 0)) =
        hh p (xv k0) * wt k k0 := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' (range (k+1)) k0 (fun i => hh p (xv i) * wt k i),
        if_pos (mem_range.2 (Nat.lt_succ_of_le hk0))]
    rw [h2]; simp only [AA]; ring
  rw [hS]
  have : (p * wt k k0 * (hh p (xv k0) - AA k p)) * (1 / p) * TT k p ^ (1 / p - 1) =
      wt k k0 * ((hh p (xv k0) - AA k p) * TT k p ^ (1 / p - 1)) := by
    field_simp
  rw [mul_assoc c, this]
  ring

/-! ### the subgradient inequality pins down `φ` -/

theorem subgrad_value {k : ℕ} (hk : 1 ≤ k) {Z : Ω → Fin (k+1)}
    (hZm : ∀ f : Fin (k+1) → ℝ, Measurable (fun ω => f (Z ω)))
    (hint : ∀ F : Fin (k+1) → ℝ, ∫ ω, F (Z ω) ∂P = ∑ i : Fin (k+1), wt k i * F i)
    {p c : ℝ} (hp : 1 ≤ p) (φ : ℝ → ℝ)
    (hsub : Subgrad P (rhoP P p c) (fun ω => xv (Z ω)) (fun ω => φ (xv (Z ω))))
    {k0 : ℕ} (hk0 : k0 ≤ k) :
    φ (xv k0) = 1 + c * (TT k p) ^ (1 / p - 1) * (hh p (xv k0) - AA k p) := by
  set G : ℝ → ℝ := fun t => Rfun k p c (vt k0 t) with hG
  have hG0 : G 0 = rhoP P p c (fun ω => xv (Z ω)) := by
    rw [rho_label hint]
    have : vt k0 0 = xv := by funext i; simp [vt]
    simp only [hG, this]
  have hineq : ∀ t : ℝ, G 0 + t * (wt k k0 * φ (xv k0)) ≤ G t := by
    intro t
    have hY : Bdd (fun ω => vt k0 t (Z ω)) :=
      label_bdd (f := fun i : Fin (k+1) => vt k0 t i) (hZm (fun i => vt k0 t i))
    have h := hsub.2 _ hY
    rw [rho_label hint p c xv, rho_label hint p c (vt k0 t)] at h
    have hI : ∫ ω, φ (xv (Z ω)) * (vt k0 t (Z ω) - xv (Z ω)) ∂P = t * (wt k k0 * φ (xv k0)) := by
      rw [hint (fun i => φ (xv i) * (vt k0 t i - xv i))]
      rw [Fin.sum_univ_eq_sum_range (fun i => wt k i * (φ (xv i) * (vt k0 t i - xv i))) (k+1)]
      have : ∀ i, wt k i * (φ (xv i) * (vt k0 t i - xv i)) =
          if i = k0 then t * (wt k k0 * φ (xv k0)) else 0 := fun i => by
        by_cases h : i = k0
        · subst h; simp [vt]; ring
        · simp [vt, h]
      simp only [this]
      rw [sum_ite_eq' (range (k+1)) k0, if_pos (mem_range.2 (Nat.lt_succ_of_le hk0))]
    rw [hI] at h
    have hG0' : G 0 = Rfun k p c xv := by rw [hG0, rho_label hint]
    rw [hG0']; exact h
  have hd := G_deriv hk hk0 hp c
  have hlin : HasDerivAt (fun t : ℝ => G t - t * (wt k k0 * φ (xv k0)))
      (wt k k0 * (1 + c * (TT k p) ^ (1 / p - 1) * (hh p (xv k0) - AA k p)) -
        wt k k0 * φ (xv k0)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => t * (wt k k0 * φ (xv k0))) (wt k k0 * φ (xv k0)) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const (wt k k0 * φ (xv k0))
    exact hd.sub h2
  have hmin : IsLocalMin (fun t : ℝ => G t - t * (wt k k0 * φ (xv k0))) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have := hineq t
    simp only [zero_mul, sub_zero]; linarith
  have h0 := hmin.hasDerivAt_eq_zero hlin
  have hw := wt_pos hk k0
  have : wt k k0 * (1 + c * (TT k p) ^ (1 / p - 1) * (hh p (xv k0) - AA k p)) =
      wt k k0 * φ (xv k0) := by linarith
  exact (mul_left_cancel₀ hw.ne' this).symm

end RmDeg
end

#print axioms RmDeg.hinge0_deriv
#print axioms RmDeg.rho_label
#print axioms RmDeg.G_deriv
#print axioms RmDeg.subgrad_value
