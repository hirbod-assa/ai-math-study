/-
rdu:ev (opus/ev), assertion (1): the additivity system over class pairs on integer grids.

The system (script H12team/E5/t4_classes_and_grid.py, `nullity_mod_p`, and rduP:ev): three states,
the grid `G_N = {-N..N}^3`; one unknown `I(X)` for every `X ∈ G_N`; one equation
`I(X+Y) = I(X) + I(Y)` for every pair `(X,Y)` of the class with `X, Y, X+Y ∈ G_N`.
Its solution space over `ℚ` is `sol C N` below; the nullity of the system is `finrank ℚ (sol C N)`.

Method (no arithmetic modulo a prime):
  * lower bound: explicit solutions `b_i` with `b_i (f_j) = δ_ij` at chosen grid points `f_j`;
  * upper bound: a peeling certificate, i.e. a list of equations of the system, each of which determines
    one new unknown (with a non-zero coefficient) from unknowns that are already determined, starting
    from the `f_j`, until every unknown is determined. The list is checked by the kernel (`decide +kernel`
    on a Boolean checker); the checker is proved sound below (`uniq_of_run`).
-/
import EvDefs

namespace RduEv

open Finset

/-- the grid `{-N..N}^3` of integer acts on three states. -/
def grid (N : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

/-- the unknowns: one per grid act. -/
abbrev GP (N : ℕ) := {X : Fin 3 → ℤ // X ∈ grid N}

/-- the solution space of the additivity system of the class `C` on the grid `{-N..N}^3`. -/
def sol (C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (N : ℕ) : Submodule ℚ (GP N → ℚ) where
  carrier := {I | ∀ (X Y : GP N) (hZ : X.1 + Y.1 ∈ grid N), C X.1 Y.1 →
    I ⟨X.1 + Y.1, hZ⟩ = I X + I Y}
  add_mem' := by
    intro a b ha hb X Y hZ hC
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [Pi.add_apply, ha X Y hZ hC, hb X Y hZ hC]; ring
  zero_mem' := by
    intro X Y hZ hC; simp
  smul_mem' := by
    intro c a ha X Y hZ hC
    simp only [Set.mem_setOf_eq] at ha
    simp only [Pi.smul_apply, smul_eq_mul, ha X Y hZ hC]; ring

theorem mem_sol {C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop} {N : ℕ} {I : GP N → ℚ} :
    I ∈ sol C N ↔ ∀ (X Y : GP N) (hZ : X.1 + Y.1 ∈ grid N), C X.1 Y.1 →
      I ⟨X.1 + Y.1, hZ⟩ = I X + I Y := Iff.rfl

/-- more equations, fewer solutions. -/
theorem sol_anti {C C' : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop} (h : ∀ X Y, C X Y → C' X Y) (N : ℕ) :
    sol C' N ≤ sol C N := fun _ hI X Y hZ hC => hI X Y hZ (h _ _ hC)

/-- dimension from a dual pair plus uniqueness. -/
theorem finrank_eq_of_cert {P : Type*} [Fintype P] (S : Submodule ℚ (P → ℚ)) {k : ℕ}
    (f : Fin k → P) (b : Fin k → P → ℚ) (hb : ∀ i, b i ∈ S)
    (hbf : ∀ i j, b i (f j) = if i = j then 1 else 0)
    (huniq : ∀ I ∈ S, (∀ j, I (f j) = 0) → I = 0) : Module.finrank ℚ S = k := by
  let φ : S →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun I j => (I : P → ℚ) (f j)
      map_add' := by intro I J; ext j; simp
      map_smul' := by intro c I; ext j; simp }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro I hI
    apply Subtype.ext
    apply huniq I.1 I.2
    intro j
    have := congrFun hI j
    simpa [φ] using this
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨⟨∑ i, c i • b i, Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hb i))⟩, ?_⟩
    ext j
    simp [φ, Finset.sum_apply, hbf]
  rw [(LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

/-! ### The peeling checker -/

/-- decoding of an index into a grid point (as a triple). -/
def ptT (N i : ℕ) : ℤ × ℤ × ℤ :=
  (((i % (2 * N + 1) : ℕ) : ℤ) - N, (((i / (2 * N + 1)) % (2 * N + 1) : ℕ) : ℤ) - N,
    (((i / (2 * N + 1) / (2 * N + 1)) % (2 * N + 1) : ℕ) : ℤ) - N)

/-- a triple as an act on three states. -/
def toF (t : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![t.1, t.2.1, t.2.2]

def addT (a b : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- one step `(ix, iy, iz, it)`: the equation `I(Z) = I(X) + I(Y)` for `X = pt ix`, `Y = pt iy`,
`Z = pt iz = X + Y`, a pair of the class; it determines the target `T = pt it`: every slot is `T` or
already known, and the coefficient of `T` is non-zero. -/
def stepOK (N : ℕ) (cls : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool) (K : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (ptT N s.2.2.1 = addT (ptT N s.1) (ptT N s.2.1)) && cls (ptT N s.1) (ptT N s.2.1) &&
    (decide (ptT N s.1 = ptT N s.2.2.2) || K.testBit s.1) &&
    (decide (ptT N s.2.1 = ptT N s.2.2.2) || K.testBit s.2.1) &&
    (decide (ptT N s.2.2.1 = ptT N s.2.2.2) || K.testBit s.2.2.1) &&
    decide ((if ptT N s.2.2.1 = ptT N s.2.2.2 then (1 : ℤ) else 0) -
      (if ptT N s.1 = ptT N s.2.2.2 then 1 else 0) - (if ptT N s.2.1 = ptT N s.2.2.2 then 1 else 0) ≠ 0)

/-- run the steps, keeping the set of determined unknowns as a bitmask. -/
def run (N : ℕ) (cls : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Option ℕ
  | K, [] => some K
  | K, s :: ss => if stepOK N cls K s then run N cls (K ||| (1 <<< s.2.2.2)) ss else none

/-- the bitmask of a list of indices. -/
def bitsOf : List ℕ → ℕ
  | [] => 0
  | i :: is => bitsOf is ||| (1 <<< i)

theorem testBit_or_shift (K j i : ℕ) : (K ||| (1 <<< j)).testBit i = true → K.testBit i = true ∨ i = j := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  intro h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (of_decide_eq_true h).symm

theorem testBit_bitsOf (l : List ℕ) (i : ℕ) (h : (bitsOf l).testBit i = true) : i ∈ l := by
  induction l with
  | nil => simp [bitsOf] at h
  | cons j l ih =>
    rcases testBit_or_shift _ _ _ h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h ▸ List.mem_cons_self

theorem coord_mem (r N : ℕ) (h : r < 2 * N + 1) : ((r : ℤ) - N) ∈ Finset.Icc (-(N : ℤ)) N := by
  simp only [Finset.mem_Icc]; omega

theorem toF_ptT_mem (N i : ℕ) : toF (ptT N i) ∈ grid N := by
  have hm : 0 < 2 * N + 1 := by omega
  simp only [grid, Fintype.mem_piFinset]
  intro a
  fin_cases a
  · exact coord_mem _ _ (Nat.mod_lt _ hm)
  · exact coord_mem _ _ (Nat.mod_lt _ hm)
  · exact coord_mem _ _ (Nat.mod_lt _ hm)

theorem toF_addT (a b : ℤ × ℤ × ℤ) : toF (addT a b) = toF a + toF b := by
  funext i; fin_cases i <;> rfl

/-- the value of `I` at an act, `0` off the grid. -/
def extI {N : ℕ} (I : GP N → ℚ) (p : Fin 3 → ℤ) : ℚ := if h : p ∈ grid N then I ⟨p, h⟩ else 0

theorem extI_mk {N : ℕ} (I : GP N → ℚ) (p : GP N) : extI I p.1 = I p := by
  simp [extI, p.2]

theorem extI_of {N : ℕ} (I : GP N → ℚ) (p : Fin 3 → ℤ) (h : p ∈ grid N) : extI I p = I ⟨p, h⟩ :=
  dif_pos h

/-- soundness of one step. -/
theorem step_sound (N : ℕ) (cls : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool)
    (C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (hcls : ∀ a b, cls a b = true → C (toF a) (toF b))
    (I : GP N → ℚ) (hI : I ∈ sol C N) (K : ℕ) (s : ℕ × ℕ × ℕ × ℕ) (hs : stepOK N cls K s = true)
    (hK : ∀ i, K.testBit i = true → extI I (toF (ptT N i)) = 0) :
    extI I (toF (ptT N s.2.2.2)) = 0 := by
  obtain ⟨ix, iy, iz, it⟩ := s
  show extI I (toF (ptT N it)) = 0
  simp only [stepOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hZ, hc⟩, hx⟩, hy⟩, hz⟩, hcoef⟩ := hs
  have hXm := toF_ptT_mem N ix
  have hYm := toF_ptT_mem N iy
  have hZm : toF (ptT N ix) + toF (ptT N iy) ∈ grid N := by
    rw [← toF_addT, ← hZ]; exact toF_ptT_mem N iz
  have heq : extI I (toF (ptT N iz)) = extI I (toF (ptT N ix)) + extI I (toF (ptT N iy)) := by
    have h1 := hI ⟨_, hXm⟩ ⟨_, hYm⟩ hZm (hcls _ _ hc)
    have h2 : extI I (toF (ptT N iz)) = I ⟨toF (ptT N ix) + toF (ptT N iy), hZm⟩ := by
      rw [extI_of I _ (toF_ptT_mem N iz)]
      congr 1; apply Subtype.ext; simp [hZ, toF_addT]
    rw [h2, h1, extI_of I _ hXm, extI_of I _ hYm]
  have slot : ∀ (j : ℕ), (ptT N j = ptT N it ∨ K.testBit j = true) →
      extI I (toF (ptT N j)) = if ptT N j = ptT N it then extI I (toF (ptT N it)) else 0 := by
    intro j hj
    by_cases h : ptT N j = ptT N it
    · simp [h]
    · simp only [h, if_false]
      exact hK j (hj.resolve_left h)
  rw [slot ix hx, slot iy hy, slot iz hz] at heq
  by_cases h1 : ptT N iz = ptT N it <;> by_cases h2 : ptT N ix = ptT N it <;>
    by_cases h3 : ptT N iy = ptT N it <;>
    simp only [h1, h2, h3, if_true, if_false] at heq hcoef <;> (try norm_num at hcoef) <;> (try norm_num at heq) <;> (try linarith)

theorem run_sound (N : ℕ) (cls : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool)
    (C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (hcls : ∀ a b, cls a b = true → C (toF a) (toF b))
    (I : GP N → ℚ) (hI : I ∈ sol C N) :
    ∀ (steps : List (ℕ × ℕ × ℕ × ℕ)) (K K' : ℕ), run N cls K steps = some K' →
      (∀ i, K.testBit i = true → extI I (toF (ptT N i)) = 0) →
      (∀ i, K'.testBit i = true → extI I (toF (ptT N i)) = 0)
  | [], K, K', h, hK => by
    simp only [run, Option.some.injEq] at h; subst h; exact hK
  | s :: ss, K, K', h, hK => by
    simp only [run] at h
    split_ifs at h with hs
    refine run_sound N cls C hcls I hI ss _ _ h ?_
    intro i hi
    rcases testBit_or_shift _ _ _ hi with hi | hi
    · exact hK i hi
    · subst hi; exact step_sound N cls C hcls I hI K s hs hK

/-- the index of a grid point. -/
def encP (N : ℕ) (p : Fin 3 → ℤ) : ℕ :=
  (p 0 + N).toNat + (2 * N + 1) * ((p 1 + N).toNat + (2 * N + 1) * (p 2 + N).toNat)

theorem divmod3 (m a b c : ℕ) (ha : a < m) (hb : b < m) (hc : c < m) :
    (a + m * (b + m * c)) % m = a ∧ (a + m * (b + m * c)) / m % m = b ∧
      (a + m * (b + m * c)) / m / m % m = c := by
  have hm : 0 < m := by omega
  have h1 : (a + m * (b + m * c)) / m = b + m * c := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, zero_add]
  have h2 : (b + m * c) / m = c := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hb, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · rw [h1, h2, Nat.mod_eq_of_lt hc]

theorem encP_spec (N : ℕ) (p : Fin 3 → ℤ) (hp : p ∈ grid N) :
    toF (ptT N (encP N p)) = p ∧ encP N p < (2 * N + 1) ^ 3 := by
  simp only [grid, Fintype.mem_piFinset, Finset.mem_Icc] at hp
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  set a := (p 0 + N).toNat with ha
  set b := (p 1 + N).toNat with hb
  set c := (p 2 + N).toNat with hc
  have ha' : a < 2 * N + 1 := by omega
  have hb' : b < 2 * N + 1 := by omega
  have hc' : c < 2 * N + 1 := by omega
  obtain ⟨e1, e2, e3⟩ := divmod3 (2 * N + 1) a b c ha' hb' hc'
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i
    · show (((encP N p % (2 * N + 1) : ℕ) : ℤ) - N) = p 0
      simp only [encP]; rw [← ha, ← hb, ← hc, e1]; omega
    · show ((((encP N p / (2 * N + 1)) % (2 * N + 1) : ℕ) : ℤ) - N) = p 1
      simp only [encP]; rw [← ha, ← hb, ← hc, e2]; omega
    · show ((((encP N p / (2 * N + 1) / (2 * N + 1)) % (2 * N + 1) : ℕ) : ℤ) - N) = p 2
      simp only [encP]; rw [← ha, ← hb, ← hc, e3]; omega
  · simp only [encP]; rw [← ha, ← hb, ← hc]
    have : a + (2 * N + 1) * (b + (2 * N + 1) * c) ≤
        2 * N + (2 * N + 1) * (2 * N + (2 * N + 1) * (2 * N)) := by
      have : b + (2 * N + 1) * c ≤ 2 * N + (2 * N + 1) * (2 * N) := by
        have := Nat.mul_le_mul_left (2 * N + 1) (show c ≤ 2 * N by omega); omega
      have := Nat.mul_le_mul_left (2 * N + 1) this; omega
    have e : (2 * N + 1) ^ 3 = 2 * N + (2 * N + 1) * (2 * N + (2 * N + 1) * (2 * N)) + 1 := by ring
    omega

/-- the certificate gives uniqueness: a solution vanishing at the free points vanishes. -/
theorem uniq_of_run (N : ℕ) (cls : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → Bool)
    (C : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (hcls : ∀ a b, cls a b = true → C (toF a) (toF b))
    (free : List ℕ) (steps : List (ℕ × ℕ × ℕ × ℕ))
    (hrun : run N cls (bitsOf free) steps = some (2 ^ ((2 * N + 1) ^ 3) - 1))
    (I : GP N → ℚ) (hI : I ∈ sol C N) (hfree : ∀ i ∈ free, extI I (toF (ptT N i)) = 0) : I = 0 := by
  have inv := run_sound N cls C hcls I hI steps _ _ hrun
    (fun i hi => hfree i (testBit_bitsOf free i hi))
  funext p
  obtain ⟨e1, e2⟩ := encP_spec N p.1 p.2
  have := inv (encP N p.1) (by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true e2)
  rw [e1, extI_mk] at this
  simpa using this

end RduEv
