/-
rdu:ev (opus/ev), assertion (1): nullity 3 for T_min, T_max, T_min ∪ T_max and AC, and nullity 7 for
the controls (comonotonic pairs, MMR pairs), on the grids {-N..N}^3 for N = 2, 3, 4 (the grids of rduP:ev;
the script t4_classes_and_grid.py was run for N = 2, 3).

Lower bounds: the three coordinate functionals (every class), and for the controls seven Choquet-type
functionals (Choquet integrals w.r.t. the 0/1 set functions δ_B), shown comonotone additive in general.
Upper bounds: peeling certificates (EvNullData.lean) for T_min, T_max and MMR, checked by the kernel;
AC ⊇ T_min ∪ T_max ⊇ T_min and comonotonic ⊇ MMR transfer them.
-/
import EvNull
import EvNullData

namespace RduEv

open Finset

/-! ### Boolean versions of the classes on triples -/

def amin (a b c : ℤ) : Bool := decide (a ≤ b) && decide (a ≤ c)
def amax (a b c : ℤ) : Bool := decide (b ≤ a) && decide (c ≤ a)

def tminB (x y : ℤ × ℤ × ℤ) : Bool :=
  (amin x.1 x.2.1 x.2.2 || amin y.1 y.2.1 y.2.2) && (amin x.2.1 x.1 x.2.2 || amin y.2.1 y.1 y.2.2) &&
    (amin x.2.2 x.1 x.2.1 || amin y.2.2 y.1 y.2.1)

def tmaxB (x y : ℤ × ℤ × ℤ) : Bool :=
  (amax x.1 x.2.1 x.2.2 || amax y.1 y.2.1 y.2.2) && (amax x.2.1 x.1 x.2.2 || amax y.2.1 y.1 y.2.2) &&
    (amax x.2.2 x.1 x.2.1 || amax y.2.2 y.1 y.2.1)

def mmrB (f g : ℤ × ℤ × ℤ) : Bool :=
  ((amax f.1 f.2.1 f.2.2 || amin g.1 g.2.1 g.2.2) && (amax f.2.1 f.1 f.2.2 || amin g.2.1 g.1 g.2.2) &&
    (amax f.2.2 f.1 f.2.1 || amin g.2.2 g.1 g.2.1)) ||
  ((amax g.1 g.2.1 g.2.2 || amin f.1 f.2.1 f.2.2) && (amax g.2.1 g.1 g.2.2 || amin f.2.1 f.1 f.2.2) &&
    (amax g.2.2 g.1 g.2.1 || amin f.2.2 f.1 f.2.1))

theorem tminB_sound (x y : ℤ × ℤ × ℤ) (h : tminB x y = true) : Tmin (toF x) (toF y) := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨d, e, f⟩ := y
  simp only [tminB, amin, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  intro ω
  fin_cases ω <;> simp [IsArgmin, Fin.forall_fin_succ, toF] <;> omega

theorem tmaxB_sound (x y : ℤ × ℤ × ℤ) (h : tmaxB x y = true) : Tmax (toF x) (toF y) := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨d, e, f⟩ := y
  simp only [tmaxB, amax, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  intro ω
  fin_cases ω <;> simp [IsArgmax, Fin.forall_fin_succ, toF] <;> omega

theorem mmrB_sound (x y : ℤ × ℤ × ℤ) (h : mmrB x y = true) : MMR (toF x) (toF y) := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨d, e, f⟩ := y
  simp only [mmrB, amin, amax, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · left; intro ω
    fin_cases ω <;> simp [IsArgmax, IsArgmin, Fin.forall_fin_succ, toF] <;> omega
  · right; intro ω
    fin_cases ω <;> simp [IsArgmax, IsArgmin, Fin.forall_fin_succ, toF] <;> omega

/-! ### Uniqueness from a certificate, with named free points -/

theorem uniq_of_cert {k : ℕ} (N : ℕ) (cls : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool)
    (C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (hcls : ∀ a b, cls a b = true → C (toF a) (toF b))
    (pts : Fin k → GP N) (steps : List (ℕ × ℕ × ℕ × ℕ))
    (hrun : run N cls (bitsOf ((List.ofFn pts).map (fun p => encP N p.1))) steps =
      some (2 ^ ((2 * N + 1) ^ 3) - 1)) :
    ∀ I ∈ sol C N, (∀ j, I (pts j) = 0) → I = 0 := by
  intro I hI hpts
  apply uniq_of_run N cls C hcls _ steps hrun I hI
  intro i hi
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
  rw [(encP_spec N _ (pts j).2).1, extI_mk]
  exact hpts j

/-! ### Nullity 3: coordinates -/

/-- the unit acts `e_j`, in every grid with `N ≥ 1`. -/
def eP (N : ℕ) (hN : 1 ≤ N) (j : Fin 3) : GP N :=
  ⟨fun s => if s = j then 1 else 0, by
    simp only [grid, Fintype.mem_piFinset, Finset.mem_Icc]
    intro s; split_ifs <;> omega⟩

/-- the coordinate functionals `X ↦ X(i)`. -/
def coordB (N : ℕ) (i : Fin 3) : GP N → ℚ := fun X => (X.1 i : ℚ)

theorem coordB_mem (C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (N : ℕ) (i : Fin 3) : coordB N i ∈ sol C N := by
  intro X Y hZ _
  simp [coordB]

theorem finrank_three (C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (N : ℕ) (hN : 1 ≤ N)
    (huniq : ∀ I ∈ sol C N, (∀ j, I (eP N hN j) = 0) → I = 0) : Module.finrank ℚ (sol C N) = 3 := by
  refine finrank_eq_of_cert (sol C N) (eP N hN) (coordB N) (coordB_mem C N) ?_ huniq
  intro i j
  by_cases h : i = j
  · subst h; simp [coordB, eP]
  · simp [coordB, eP, h, Ne.symm h]

/-! ### Nullity 7: Choquet-type functionals for the controls -/

/-- the indicator acts of the seven non-empty events `{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}`. -/
def indA : Fin 7 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

/-- Choquet integral w.r.t. the set function `δ_B` (value 1 at `B`, 0 elsewhere), for the seven `B`:
`(min_B X - max_{B^c} X)^+` for `B ≠ Ω`, and `min X` for `B = Ω`. -/
def cfun : Fin 7 → (Fin 3 → ℤ) → ℤ :=
  ![fun X => max 0 (X 0 - max (X 1) (X 2)), fun X => max 0 (X 1 - max (X 0) (X 2)),
    fun X => max 0 (X 2 - max (X 0) (X 1)), fun X => max 0 (min (X 0) (X 1) - X 2),
    fun X => max 0 (min (X 0) (X 2) - X 1), fun X => max 0 (min (X 1) (X 2) - X 0),
    fun X => min (min (X 0) (X 1)) (X 2)]

set_option maxHeartbeats 4000000 in
theorem cfun_comon (k : Fin 7) (X Y : Fin 3 → ℤ) (h : Comon X Y) : cfun k (X + Y) = cfun k X + cfun k Y := by
  simp only [Comon, not_exists, not_and, not_lt] at h
  have h01 := h 0 1; have h02 := h 0 2; have h10 := h 1 0
  have h12 := h 1 2; have h20 := h 2 0; have h21 := h 2 1
  fin_cases k <;> simp [cfun] <;> omega

theorem cfun_ind : ∀ i j : Fin 7, cfun i (indA j) = if i = j then 1 else 0 := by decide

def indP (N : ℕ) (hN : 1 ≤ N) (j : Fin 7) : GP N :=
  ⟨indA j, by
    simp only [grid, Fintype.mem_piFinset, Finset.mem_Icc]
    intro s; fin_cases j <;> fin_cases s <;> simp [indA] <;> omega⟩

def chqB (N : ℕ) (i : Fin 7) : GP N → ℚ := fun X => (cfun i X.1 : ℚ)

theorem chqB_mem (N : ℕ) (i : Fin 7) : chqB N i ∈ sol Comon N := by
  intro X Y hZ hC
  simp only [chqB]
  rw [cfun_comon i X.1 Y.1 hC]; push_cast; ring

theorem finrank_seven (C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (hC : ∀ X Y, C X Y → Comon X Y)
    (N : ℕ) (hN : 1 ≤ N)
    (huniq : ∀ I ∈ sol C N, (∀ j, I (indP N hN j) = 0) → I = 0) : Module.finrank ℚ (sol C N) = 7 := by
  refine finrank_eq_of_cert (sol C N) (indP N hN) (chqB N) (fun i => sol_anti hC N (chqB_mem N i)) ?_ huniq
  intro i j
  simp only [chqB, indP, cfun_ind i j]
  split_ifs <;> simp

/-! ### The kernel-checked certificates -/

theorem run_Tmin_2 : run 2 tminB (bitsOf ((List.ofFn (eP 2 (by norm_num))).map (fun p => encP 2 p.1)))
    certTminN2 = some (2 ^ ((2 * 2 + 1) ^ 3) - 1) := by decide +kernel
theorem run_Tmax_2 : run 2 tmaxB (bitsOf ((List.ofFn (eP 2 (by norm_num))).map (fun p => encP 2 p.1)))
    certTmaxN2 = some (2 ^ ((2 * 2 + 1) ^ 3) - 1) := by decide +kernel
theorem run_MMR_2 : run 2 mmrB (bitsOf ((List.ofFn (indP 2 (by norm_num))).map (fun p => encP 2 p.1)))
    certMMRN2 = some (2 ^ ((2 * 2 + 1) ^ 3) - 1) := by decide +kernel
theorem run_Tmin_3 : run 3 tminB (bitsOf ((List.ofFn (eP 3 (by norm_num))).map (fun p => encP 3 p.1)))
    certTminN3 = some (2 ^ ((2 * 3 + 1) ^ 3) - 1) := by decide +kernel
theorem run_Tmax_3 : run 3 tmaxB (bitsOf ((List.ofFn (eP 3 (by norm_num))).map (fun p => encP 3 p.1)))
    certTmaxN3 = some (2 ^ ((2 * 3 + 1) ^ 3) - 1) := by decide +kernel
theorem run_MMR_3 : run 3 mmrB (bitsOf ((List.ofFn (indP 3 (by norm_num))).map (fun p => encP 3 p.1)))
    certMMRN3 = some (2 ^ ((2 * 3 + 1) ^ 3) - 1) := by decide +kernel
theorem run_Tmin_4 : run 4 tminB (bitsOf ((List.ofFn (eP 4 (by norm_num))).map (fun p => encP 4 p.1)))
    certTminN4 = some (2 ^ ((2 * 4 + 1) ^ 3) - 1) := by decide +kernel
theorem run_Tmax_4 : run 4 tmaxB (bitsOf ((List.ofFn (eP 4 (by norm_num))).map (fun p => encP 4 p.1)))
    certTmaxN4 = some (2 ^ ((2 * 4 + 1) ^ 3) - 1) := by decide +kernel
theorem run_MMR_4 : run 4 mmrB (bitsOf ((List.ofFn (indP 4 (by norm_num))).map (fun p => encP 4 p.1)))
    certMMRN4 = some (2 ^ ((2 * 4 + 1) ^ 3) - 1) := by decide +kernel

/-! ### Uniqueness for the six classes -/

/-- the four classes `T_min`, `T_max`, `T_min ∪ T_max`, AC on `{-N..N}^3`: nullity 3, given the two
kernel-checked certificates for `T_min` and `T_max`. -/
theorem nullity_three (N : ℕ) (hN : 1 ≤ N) (c1 c2 : List (ℕ × ℕ × ℕ × ℕ))
    (h1 : run N tminB (bitsOf ((List.ofFn (eP N hN)).map (fun p => encP N p.1))) c1 =
      some (2 ^ ((2 * N + 1) ^ 3) - 1))
    (h2 : run N tmaxB (bitsOf ((List.ofFn (eP N hN)).map (fun p => encP N p.1))) c2 =
      some (2 ^ ((2 * N + 1) ^ 3) - 1)) :
    Module.finrank ℚ (sol Tmin N) = 3 ∧ Module.finrank ℚ (sol Tmax N) = 3 ∧
      Module.finrank ℚ (sol TUnion N) = 3 ∧ Module.finrank ℚ (sol AC N) = 3 := by
  have u1 := uniq_of_cert N tminB Tmin tminB_sound (eP N hN) c1 h1
  have u2 := uniq_of_cert N tmaxB Tmax tmaxB_sound (eP N hN) c2 h2
  refine ⟨finrank_three _ N hN u1, finrank_three _ N hN u2, finrank_three _ N hN ?_,
    finrank_three _ N hN ?_⟩
  · intro I hI h0
    exact u1 I (sol_anti (fun X Y h => Or.inl h) N hI) h0
  · intro I hI h0
    exact u1 I (sol_anti (fun X Y h => TUnion_AC (Or.inl h)) N hI) h0

/-- the controls on `{-N..N}^3`: nullity 7, given the kernel-checked certificate for MMR. -/
theorem nullity_seven (N : ℕ) (hN : 1 ≤ N) (c : List (ℕ × ℕ × ℕ × ℕ))
    (h : run N mmrB (bitsOf ((List.ofFn (indP N hN)).map (fun p => encP N p.1))) c =
      some (2 ^ ((2 * N + 1) ^ 3) - 1)) :
    Module.finrank ℚ (sol Comon N) = 7 ∧ Module.finrank ℚ (sol MMR N) = 7 := by
  have u := uniq_of_cert N mmrB MMR mmrB_sound (indP N hN) c h
  refine ⟨finrank_seven _ (fun _ _ h => h) N hN ?_, finrank_seven _ (fun _ _ h => MMR_Comon h) N hN u⟩
  intro I hI h0
  exact u I (sol_anti (fun X Y h => MMR_Comon h) N hI) h0

/-- **Assertion (1) of rdu:ev.** On three states, on the grids `{-N..N}^3`, `N = 2, 3, 4`, the additivity
system `I(X+Y) = I(X) + I(Y)` over the pairs of the class (with `X, Y, X+Y` in the grid) has nullity
(dimension of the rational solution space) 3 for `T_min`, `T_max`, `T_min ∪ T_max` and AC, and 7 for the
controls (comonotonic pairs, MMR pairs). -/
theorem ev_nullity :
    ∀ N ∈ ({2, 3, 4} : Finset ℕ),
      Module.finrank ℚ (sol Tmin N) = 3 ∧ Module.finrank ℚ (sol Tmax N) = 3 ∧
      Module.finrank ℚ (sol TUnion N) = 3 ∧ Module.finrank ℚ (sol AC N) = 3 ∧
      Module.finrank ℚ (sol Comon N) = 7 ∧ Module.finrank ℚ (sol MMR N) = 7 := by
  intro N hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl
  · let a := nullity_three 2 (by norm_num) _ _ run_Tmin_2 run_Tmax_2
    let b := nullity_seven 2 (by norm_num) _ run_MMR_2
    exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2⟩
  · let a := nullity_three 3 (by norm_num) _ _ run_Tmin_3 run_Tmax_3
    let b := nullity_seven 3 (by norm_num) _ run_MMR_3
    exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2⟩
  · let a := nullity_three 4 (by norm_num) _ _ run_Tmin_4 run_Tmax_4
    let b := nullity_seven 4 (by norm_num) _ run_MMR_4
    exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2⟩

end RduEv

#print axioms RduEv.ev_nullity
