import DegSub
import DegPower

/-!
# rm:prud:deg, second assertion, "only if": `ρ_{p,c}` is not `≤_n`-consistent for `1 ≤ p < n-1`

(rm.tex, proof of Theorem rm:prud:deg, second assertion, case `1 ≤ p < n-1`.)

If `ρ_{p,c}` were `≤_n`-consistent, `onlyif_profile_n` would give at the simple variable
`X = xv ∘ Z` (atoms `xv i = i - 1/2`, `i ≤ k`) a subgradient profile `φ` with non-negative divided
differences of orders `2,…,n-1` on the atoms.  `subgrad_value` shows `φ = α + β hh p` on the atoms with
`β = c T^{1/p-1} > 0`.  A negative divided difference of `hh p` of some order `2 ≤ j ≤ n-1` at
consecutive atoms is a contradiction:
* `p - 1 = q0 ∈ ℕ` (incl. `p = 1`): order `q0+2` over `xv 0, …, xv (q0+2)`; the function is `x^{q0}`
  on the nodes `> 0` and `0` at `xv 0 < 0`, so by `dd_poly`/`dd_first` the divided difference is
  `-(2^{-q0})/(q0+2)! < 0`;
* `p - 1 = q ∉ ℕ`: order `⌊q⌋+2` over `xv 1, …`: `x^q` has strictly concave `⌊q⌋`-th derivative
  (`dd_neg_of_strictConcave`).
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudP RmPrudQ RmMain Finset
open scoped Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

theorem hh_pos {p y : ℝ} (hy : 0 < y) : hh p y = y ^ (p - 1) := by
  unfold hh
  by_cases hp : p = 1
  · subst hp; simp [hy]
  · rw [if_neg hp, max_eq_left hy.le]

theorem hh_nonpos {p x : ℝ} (hp : 1 ≤ p) (hx : x ≤ 0) : hh p x = 0 := by
  unfold hh
  by_cases h1 : p = 1
  · simp [h1, not_lt.2 hx]
  · have : 0 < p - 1 := by
      have := lt_of_le_of_ne hp (Ne.symm h1); linarith
    rw [if_neg h1, max_eq_right hx, Real.zero_rpow this.ne']

/-! ### the divided difference of `hh p` for integer `p - 1` -/

theorem dd_hh_neg_nat (q0 : ℕ) :
    dd (q0 + 2) (fun j : Fin (q0 + 2 + 1) => xv ((j : ℕ) + 0)) (hh ((q0 : ℝ) + 1)) < 0 := by
  set y : Fin (q0 + 2 + 1) → ℝ := fun j => xv ((j : ℕ) + 0) with hy
  have hinj : Function.Injective y := by
    intro i j h
    have := xv_inj h
    exact Fin.ext (by simpa using this)
  -- split off the polynomial part
  have hsplit : dd (q0 + 2) y (hh ((q0 : ℝ) + 1)) =
      dd (q0 + 2) y (fun x => x ^ q0) +
        dd (q0 + 2) y (fun x => hh ((q0 : ℝ) + 1) x - x ^ q0) := by
    rw [← dd_add]
    exact dd_congr _ _ _ _ (fun i => by ring)
  have hpoly : dd (q0 + 2) y (fun x => x ^ q0) = 0 := by
    have := dd_poly y hinj (Polynomial.X ^ q0) (by simp)
    simpa using this
  have hnode : ∀ i : Fin (q0 + 2), hh ((q0 : ℝ) + 1) (y i.succ) - (y i.succ) ^ q0 = 0 := by
    intro i
    have hpos : 0 < y i.succ := by
      simp only [hy, Fin.val_succ, add_zero]
      exact xv_pos (by omega)
    rw [hh_pos hpos]
    simp
  have hfirst := dd_first (q0 + 2) y (fun x => hh ((q0 : ℝ) + 1) x - x ^ q0) hnode
  rw [hsplit, hpoly, zero_add, hfirst]
  -- value at the first node
  have h0 : y 0 = -(1/2) := by simp [hy, xv]
  have hh0 : hh ((q0 : ℝ) + 1) (y 0) = 0 :=
    hh_nonpos (by have : (0:ℝ) ≤ q0 := Nat.cast_nonneg _; linarith) (by rw [h0]; norm_num)
  show (hh ((q0 : ℝ) + 1) (y 0) - (y 0) ^ q0) / ∏ i : Fin (q0 + 2), (y 0 - y i.succ) < 0
  have hden : ∏ i : Fin (q0 + 2), (y 0 - y i.succ) =
      (-1) ^ (q0 + 2) * ∏ i : Fin (q0 + 2), ((i : ℝ) + 1) := by
    have : ∀ i : Fin (q0 + 2), (y 0 - y i.succ) = -((i : ℝ) + 1) := fun i => by
      simp only [hy, xv, Fin.val_succ, Fin.val_zero]; push_cast; ring
    simp only [this]
    rw [Finset.prod_neg]; simp
  rw [hden, hh0, h0]
  have hPm : 0 < ∏ i : Fin (q0 + 2), ((i : ℝ) + 1) := Finset.prod_pos fun i _ => by positivity
  have e1 : (-(1/2:ℝ)) ^ q0 = (-1) ^ q0 * (1/2) ^ q0 := by rw [neg_pow]
  have e2 : ((-1:ℝ)) ^ (q0 + 2) = (-1) ^ q0 := by rw [pow_add]; norm_num
  rw [e1, e2]
  have hs : ((-1:ℝ)) ^ q0 ≠ 0 := pow_ne_zero _ (by norm_num)
  have : (0 - (-1:ℝ) ^ q0 * (1/2) ^ q0) / ((-1) ^ q0 * ∏ i : Fin (q0 + 2), ((i : ℝ) + 1)) =
      -((1/2:ℝ) ^ q0 / ∏ i : Fin (q0 + 2), ((i : ℝ) + 1)) := by
    field_simp
    ring
  rw [this]
  exact neg_neg_of_pos (div_pos (by positivity) hPm)

/-! ### the divided difference of `hh p` for non-integer `p - 1` -/

def fall (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => fall q j * (q - j)

def Fq (q : ℝ) (j : ℕ) (x : ℝ) : ℝ := fall q j * x ^ (q - (j : ℝ))

theorem fall_pos {q : ℝ} {m : ℕ} (hm : (m : ℝ) < q) : ∀ j : ℕ, j ≤ m → 0 < fall q j
  | 0, _ => by simp [fall]
  | j+1, hj => by
    have h1 := fall_pos hm j (by omega)
    have h2 : (j : ℝ) < q := lt_of_le_of_lt (by exact_mod_cast (show j ≤ m by omega)) hm
    simp only [fall]
    exact mul_pos h1 (by linarith)

theorem dd_hh_neg_nonint {q : ℝ} (hq0 : 0 < q) (hq : ∀ j : ℕ, q ≠ j) :
    dd (2 + ⌊q⌋₊) (fun j : Fin (2 + ⌊q⌋₊ + 1) => xv ((j : ℕ) + 1)) (hh (q + 1)) < 0 := by
  set m := ⌊q⌋₊ with hmdef
  have hm1 : (m : ℝ) < q := lt_of_le_of_ne (Nat.floor_le hq0.le) (Ne.symm (hq m))
  have hm2 : q < (m : ℝ) + 1 := Nat.lt_floor_add_one q
  set y : Fin (2 + m + 1) → ℝ := fun j => xv ((j : ℕ) + 1) with hy
  have hypos : ∀ j, 0 < y j := fun j => xv_pos (by simp [hy])
  have hmono : StrictMono y := by
    intro i j hij
    simp only [hy, xv]
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    push_cast; linarith
  have hcongr : dd (2 + m) y (hh (q + 1)) = dd (2 + m) y (Fq q 0) :=
    dd_congr _ _ _ _ (fun i => by
      rw [hh_pos (hypos i)]; simp [Fq, fall])
  rw [hcongr]
  refine dd_neg_of_strictConcave m (Fq q) y hmono ?_ ?_
  · intro j hj x hx
    have hx0 : 0 < x := lt_of_lt_of_le (hypos 0) hx.1
    have h := ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne') :
      HasDerivAt (fun x : ℝ => x ^ (q - (j : ℝ))) ((q - j) * x ^ (q - j - 1)) x).const_mul (fall q j))
    exact h.congr_deriv (by
      simp only [Fq, fall]
      rw [show q - ((j + 1 : ℕ) : ℝ) = q - j - 1 by push_cast; ring]
      ring)
  · have hs : StrictConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ (q - (m : ℝ))) :=
      Real.strictConcaveOn_rpow (by linarith) (by linarith)
    have hf : 0 < fall q m := fall_pos hm1 m le_rfl
    refine ⟨convex_Icc _ _, fun x hx y' hy' hxy a b ha hb hab => ?_⟩
    have hx0 : x ∈ Set.Ici (0:ℝ) := Set.mem_Ici.2 (lt_of_lt_of_le (hypos 0) hx.1).le
    have hy0 : y' ∈ Set.Ici (0:ℝ) := Set.mem_Ici.2 (lt_of_lt_of_le (hypos 0) hy'.1).le
    have h3 := mul_lt_mul_of_pos_left (hs.2 hx0 hy0 hxy ha hb hab) hf
    simp only [smul_eq_mul] at h3 ⊢
    simp only [Fq]
    linarith

/-! ### the contradiction -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem dd_hh_nonneg {n : ℕ} (hn : 3 ≤ n) (ha : EqAtomless.Atomless P) {p c : ℝ} (hp : 1 ≤ p)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hcons : ConsN P n (rhoP P p c))
    {k s j : ℕ} (hk : 1 ≤ k) (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) (hs : s + j ≤ k) :
    0 ≤ dd j (fun i : Fin (j + 1) => xv ((i : ℕ) + s)) (hh p) := by
  have hS : CondS P (rhoP P p c) := rhoP_S hp hc0.le hc1
  haveI : Nonempty (Fin (k + 1)) := ⟨0⟩
  obtain ⟨Z, hZm, hint⟩ := exists_label_ft (P := P) ha (fun i : Fin (k + 1) => wt k i)
    (fun i => (wt_pos hk i).le)
    (by rw [Fin.sum_univ_eq_sum_range (fun i => wt k i) (k + 1)]; exact sum_wt hk)
  have hXs : IsSimple (fun ω => xv (Z ω)) :=
    ⟨label_bdd (f := fun i : Fin (k + 1) => xv i) (hZm (fun i => xv i)),
      (Set.finite_range (fun i : Fin (k + 1) => xv i)).subset (by
        rintro _ ⟨ω, rfl⟩; exact ⟨Z ω, rfl⟩)⟩
  obtain ⟨φ, hsub, hdd⟩ := onlyif_profile_n hn hS hcons hXs
  have hφ : ∀ i ≤ k, φ (xv i) = 1 + c * (TT k p) ^ (1 / p - 1) * (hh p (xv i) - AA k p) :=
    fun i hi => subgrad_value hk hZm hint hp φ hsub hi
  set β := c * (TT k p) ^ (1 / p - 1) with hβ
  have hβpos : 0 < β := mul_pos hc0 (Real.rpow_pos_of_pos (TT_pos hk p) _)
  -- the support
  have hmass : ∀ x : ℝ, P.real ((fun ω => xv (Z ω)) ⁻¹' {x}) =
      ∑ i : Fin (k + 1), wt k i * (if xv i = x then 1 else 0) :=
    fun x => label_mass hint (f := fun i : Fin (k + 1) => xv i) (hZm (fun i => xv i)) x
  have hsupp_mem : ∀ i ≤ k, xv i ∈ supp P (fun ω => xv (Z ω)) := by
    intro i hi
    show 0 < P.real ((fun ω => xv (Z ω)) ⁻¹' {xv i})
    rw [hmass]
    have : ∑ l : Fin (k + 1), wt k l * (if xv l = xv i then 1 else 0) = wt k i := by
      rw [Finset.sum_eq_single (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (k + 1))]
      · simp
      · intro l _ hl
        have : (l : ℕ) ≠ i := fun h => hl (Fin.ext h)
        simp [xv_inj.eq_iff, this]
      · simp
    rw [this]; exact wt_pos hk i
  have hsupp_of : ∀ x ∈ supp P (fun ω => xv (Z ω)), ∃ i ≤ k, x = xv i := by
    intro x hx
    have hx' : 0 < P.real ((fun ω => xv (Z ω)) ⁻¹' {x}) := hx
    rw [hmass] at hx'
    by_contra hne
    push Not at hne
    have : ∑ l : Fin (k + 1), wt k l * (if xv l = x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun l _ => by
        rw [if_neg (fun h => hne l (Nat.lt_succ_iff.mp l.2) h.symm)]; ring
    linarith
  have hy : ConsecIn (supp P (fun ω => xv (Z ω))) (fun i : Fin (j + 1) => xv ((i : ℕ) + s)) := by
    refine ⟨?_, fun i => hsupp_mem _ (by have := i.2; omega), ?_⟩
    · intro a b hab
      simp only [xv]
      have : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab
      push_cast; linarith
    · intro i x hx ⟨h1, h2⟩
      obtain ⟨l, hl, rfl⟩ := hsupp_of x hx
      simp only [Fin.val_castSucc, Fin.val_succ, xv] at h1 h2
      push_cast at h1 h2
      have a1 : (((i : ℕ) + s : ℕ) : ℝ) < (l : ℝ) := by push_cast; linarith
      have a2 : (l : ℝ) < (((i : ℕ) + 1 + s : ℕ) : ℝ) := by push_cast; linarith
      have a1' : (i : ℕ) + s < l := by exact_mod_cast a1
      have a2' : l < (i : ℕ) + 1 + s := by exact_mod_cast a2
      omega
  have h := hdd j hj2 hjn _ hy
  have hcongr : dd j (fun i : Fin (j + 1) => xv ((i : ℕ) + s)) φ =
      dd j (fun i : Fin (j + 1) => xv ((i : ℕ) + s))
        (fun x => (1 - β * AA k p) + β * hh p x) :=
    dd_congr _ _ _ _ (fun i => by
      rw [hφ _ (by have := i.2; omega)]; simp only [hβ]; ring)
  rw [hcongr, dd_affine (by omega)] at h
  exact nonneg_of_mul_nonneg_right h hβpos

theorem rhoP_not_consN {n : ℕ} (hn : 3 ≤ n) (ha : EqAtomless.Atomless P) {p c : ℝ}
    (hp : 1 ≤ p) (hpn : p < ((n - 1 : ℕ) : ℝ)) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ¬ ConsN P n (rhoP P p c) := by
  intro hcons
  by_cases hint : ∃ q0 : ℕ, p = (q0 : ℝ) + 1
  · obtain ⟨q0, rfl⟩ := hint
    have hq0n : q0 + 2 ≤ n - 1 := by
      have : (q0 : ℝ) + 1 < ((n - 1 : ℕ) : ℝ) := hpn
      have : q0 + 1 < n - 1 := by exact_mod_cast this
      omega
    have h := dd_hh_nonneg hn ha hp hc0 hc1 hcons (k := q0 + 2) (s := 0) (j := q0 + 2)
      (by omega) (by omega) hq0n (by omega)
    exact absurd h (not_le.2 (dd_hh_neg_nat q0))
  · push Not at hint
    set q := p - 1 with hq
    have hq0 : 0 < q := by
      have : p ≠ 1 := fun h => hint 0 (by simp [h])
      have := lt_of_le_of_ne hp (Ne.symm this); linarith
    have hqn : ∀ j : ℕ, q ≠ j := fun j hj => hint j (by linarith)
    have hqp : q + 1 = p := by rw [hq]; ring
    have hmn : ⌊q⌋₊ + 2 ≤ n - 1 := by
      have h1 : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq0.le
      have h2 : q < ((n - 1 : ℕ) : ℝ) - 1 := by rw [hq]; linarith
      have h3 : (⌊q⌋₊ : ℝ) + 1 < ((n - 1 : ℕ) : ℝ) := by linarith
      have : ⌊q⌋₊ + 1 < n - 1 := by exact_mod_cast h3
      omega
    have h := dd_hh_nonneg hn ha hp hc0 hc1 hcons (k := ⌊q⌋₊ + 3) (s := 1) (j := 2 + ⌊q⌋₊)
      (by omega) (by omega) (by omega) (by omega)
    have hneg := dd_hh_neg_nonint hq0 hqn
    rw [hqp] at hneg
    exact absurd h (not_le.2 hneg)

end RmDeg
end

#print axioms RmDeg.dd_hh_neg_nat
#print axioms RmDeg.dd_hh_neg_nonint
#print axioms RmDeg.dd_hh_nonneg
#print axioms RmDeg.rhoP_not_consN
