/-
CxwData: the primal half of Certificate 1 of dep:cxmin:weak (cxweak, 11 Dec 2026).

(a) Label dep:cxmin:weak, proof "Certificate 1" (APPROACH/proofs/dep.tex). Cells: 16 uniform
cells of width w = 1/40 on [0,2/5] (centres k/80, k = 1,3,...,31, mass 21/800), 24 on [2/5,1]
(k = 33,...,79, mass 3/400) and the atom (label k = 32, mass 2/5). For each level a list of
multisets (k1,k2,k3) of cell labels with masses m/3200 (copied verbatim from the document, as in
codex2/B/dep_cxmin_weak.lean); the mass of a multiset is spread over orderings. The lifted
couplings give m_F(t1) ≤ U1 = 4501/128000 and m_F(t2) ≤ U2 = 13/8000.
For F_η (atom cell replaced by a uniform cell of width η) the same construction gives
m_{F_η}(t1) ≤ U1 + (539/1600) η and m_{F_η}(t2) ≤ U2 + (7/32) η.

(b) Lean objects.
* `rows1`, `rows2`: the two lists (k1, k2, k3, m) of the document.
* slots: slot m (m < 3 * #rows) is row m/3 with its cyclic rotation m % 3: coordinate c gets
  entry (c + m%3) % 3 of the row; its probability is m_row / 9600. The three cyclic rotations
  give each coordinate the symmetrised margin of the document (spreading over the 3 cyclic
  orderings instead of all 6 orderings: same margins, same law of the sum).
* cell index `cidx k` ∈ {0..40} (16 = the atom); cell i has left end `loI η i` and width
  `wdI η i` (1/40 for the uniform cells; η for the atom cell, η = 0 being the atom itself).
* signs `sgn`: within a row, the uniform entries get directions +,-,+ in order and so do the
  atom entries; two uniform cells in one row are thus the antithetic pair of the document.
* `Good rows T A B`: the finite facts, all checked by `decide +kernel`: positive masses, total
  9600, every label is a cell, margins (each coordinate gives cell i the mass tgt i / 9600 =
  the cell's mass), and the two exact chord sums A (stop-loss numerator, units 1/(9600*160)) and
  B (the η-sensitivity, units 1/38400).
Main result: `construct`: on every atomless probability space, for η ≥ 0, a coupling Y with
P(Y_c ≤ x) = Σ_i (tgt i/9600) cellG(loI η i, wdI η i, x) and E(S - T/80)_+ ≤ A/1536000 + η B/38400;
`good1`, `good2`; `cells_cdf_zero` (that distribution function is the one of F),
`cells_cdf_eta` (and of F_η for η > 0).

(c) Differences: the document's coupling uses, for three uniform cells, an exact joint mix, and
proves the bound U_j as an exact value (every listed multiset satisfies the sign condition). Here a
shared position with alternating directions and the chord bound are used; the resulting exact sums
are again U1 = 4501/128000 and U2 = 13/8000 (checked by `decide`). For F_η the bound is
U_j + c_j η with explicit c_j (the document instead transfers through W_1(F_η,F) = η/10).
-/
import CxwDual

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section
namespace CxwData
open DepStrong DepStrongAtomless DepStrongII CxwEngine CxwLaws

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

abbrev Row := ℕ × ℕ × ℕ × ℕ

/-- coupling for level t1 = 43/40: (k1, k2, k3, m), probability m/3200 -/
def rows1 : List Row :=
  [⟨1, 7, 79, 21⟩, ⟨1, 11, 75, 72⟩, ⟨1, 13, 73, 72⟩, ⟨1, 17, 69, 15⟩,
   ⟨1, 32, 53, 72⟩, ⟨3, 5, 79, 51⟩, ⟨3, 13, 71, 36⟩, ⟨3, 15, 69, 24⟩,
   ⟨3, 19, 65, 69⟩, ⟨3, 32, 51, 72⟩, ⟨5, 5, 77, 72⟩, ⟨5, 11, 71, 36⟩,
   ⟨5, 32, 49, 21⟩, ⟨7, 13, 67, 72⟩, ⟨7, 19, 61, 30⟩, ⟨7, 21, 59, 72⟩,
   ⟨7, 32, 47, 57⟩, ⟨9, 9, 69, 33⟩, ⟨9, 15, 63, 72⟩, ⟨9, 17, 61, 42⟩,
   ⟨9, 32, 45, 72⟩, ⟨11, 11, 65, 3⟩, ⟨11, 19, 57, 66⟩, ⟨11, 32, 43, 72⟩,
   ⟨13, 32, 41, 72⟩, ⟨15, 15, 57, 6⟩, ⟨15, 17, 55, 72⟩, ⟨15, 32, 39, 72⟩,
   ⟨17, 21, 49, 51⟩, ⟨17, 32, 37, 72⟩, ⟨19, 21, 47, 15⟩, ⟨19, 32, 35, 72⟩,
   ⟨21, 32, 32, 42⟩, ⟨21, 32, 33, 72⟩, ⟨23, 31, 32, 252⟩, ⟨25, 29, 32, 252⟩,
   ⟨27, 27, 32, 126⟩, ⟨32, 32, 32, 800⟩]

/-- coupling for level t2 = 23/20 -/
def rows2 : List Row :=
  [⟨1, 13, 73, 18⟩, ⟨1, 17, 71, 72⟩, ⟨1, 32, 57, 18⟩, ⟨1, 32, 59, 72⟩,
   ⟨1, 32, 61, 72⟩, ⟨3, 9, 77, 72⟩, ⟨3, 9, 79, 72⟩, ⟨3, 32, 47, 18⟩,
   ⟨3, 32, 53, 36⟩, ⟨3, 32, 57, 54⟩, ⟨5, 11, 75, 72⟩, ⟨5, 21, 63, 72⟩,
   ⟨5, 21, 65, 36⟩, ⟨5, 32, 55, 72⟩, ⟨7, 15, 69, 72⟩, ⟨7, 32, 49, 72⟩,
   ⟨7, 32, 51, 72⟩, ⟨7, 32, 53, 36⟩, ⟨9, 9, 73, 54⟩, ⟨11, 13, 65, 36⟩,
   ⟨11, 13, 67, 72⟩, ⟨11, 32, 45, 72⟩, ⟨13, 32, 43, 72⟩, ⟨13, 32, 47, 54⟩,
   ⟨15, 32, 32, 180⟩, ⟨17, 32, 32, 108⟩, ⟨17, 32, 39, 72⟩, ⟨19, 32, 32, 180⟩,
   ⟨19, 32, 41, 72⟩, ⟨21, 32, 35, 72⟩, ⟨21, 32, 37, 72⟩, ⟨23, 32, 32, 252⟩,
   ⟨25, 32, 32, 180⟩, ⟨25, 32, 33, 72⟩, ⟨27, 32, 32, 252⟩, ⟨29, 31, 32, 252⟩,
   ⟨32, 32, 32, 68⟩]

def row (rows : List Row) (i : ℕ) : Row := rows.getD i ⟨0, 0, 0, 0⟩
def ent (r : Row) : ℕ → ℕ
  | 0 => r.1
  | 1 => r.2.1
  | _ => r.2.2.1
def mass (r : Row) : ℕ := r.2.2.2
def isAt (k : ℕ) : Bool := k == 32
/-- direction of entry j: alternate among the entries of the same type (uniform / atom) -/
def sgn (r : Row) (j : ℕ) : Bool :=
  ((List.range j).countP fun j' => isAt (ent r j') == isAt (ent r j)) % 2 == 0
/-- cell index of a label: 0..15 lower cells, 16 the atom, 17..40 upper cells -/
def cidx (k : ℕ) : ℕ := if k = 32 then 16 else if k < 32 then (k - 1) / 2 else (k + 1) / 2

def lab (rows : List Row) (c m : ℕ) : ℕ := ent (row rows (m / 3)) ((c + m % 3) % 3)
def sg (rows : List Row) (c m : ℕ) : Bool := sgn (row rows (m / 3)) ((c + m % 3) % 3)
def cl (rows : List Row) (c m : ℕ) : ℕ := cidx (lab rows c m)
def ms (rows : List Row) (m : ℕ) : ℕ := mass (row rows (m / 3))
/-- the cell masses in units of 1/9600 -/
def tgt (i : ℕ) : ℕ := if i = 16 then 3840 else if i < 16 then 252 else 72

/-! ### integer chord data (units 1/80 for positions, 1/2 for the η-coefficient) -/

def loZ (i : ℕ) : ℤ := if i < 16 then 2 * i else if i = 16 then 32 else 2 * i - 2
def wZ (i : ℕ) : ℤ := if i = 16 then 0 else 2
def qZ (s : Bool) (r : ℕ) : ℤ := if s then r else 1 - r
def vZ (i : ℕ) (s : Bool) (r : ℕ) : ℤ := loZ i + wZ i * qZ s r
def dZ (i : ℕ) (s : Bool) (r : ℕ) : ℤ := if i = 16 then 2 * qZ s r - 1 else 0
def SZ (rows : List Row) (m r : ℕ) : ℤ :=
  vZ (cl rows 0 m) (sg rows 0 m) r + vZ (cl rows 1 m) (sg rows 1 m) r +
    vZ (cl rows 2 m) (sg rows 2 m) r
def DZ (rows : List Row) (m r : ℕ) : ℤ :=
  dZ (cl rows 0 m) (sg rows 0 m) r + dZ (cl rows 1 m) (sg rows 1 m) r +
    dZ (cl rows 2 m) (sg rows 2 m) r
def Anum (rows : List Row) (T : ℤ) : ℤ :=
  ∑ m ∈ Finset.range (3 * rows.length),
    (ms rows m : ℤ) * (max (SZ rows m 0 - T) 0 + max (SZ rows m 1 - T) 0)
def Bnum (rows : List Row) : ℤ :=
  ∑ m ∈ Finset.range (3 * rows.length), (ms rows m : ℤ) * (|DZ rows m 0| + |DZ rows m 1|)

structure Good (rows : List Row) (T A B : ℤ) : Prop where
  pos : ∀ m, m < 3 * rows.length → 0 < ms rows m
  tot : ∑ m ∈ Finset.range (3 * rows.length), ms rows m = 9600
  cl_lt : ∀ c, c < 3 → ∀ m, m < 3 * rows.length → cl rows c m < 41
  marg : ∀ c, c < 3 → ∀ i, i < 41 →
    ∑ m ∈ Finset.range (3 * rows.length) with cl rows c m = i, ms rows m = tgt i
  A_eq : Anum rows T = A
  B_eq : Bnum rows = B

theorem good1_pos : ∀ m, m < 3 * rows1.length → 0 < ms rows1 m := by decide +kernel
theorem good1_tot : ∑ m ∈ Finset.range (3 * rows1.length), ms rows1 m = 9600 := by decide +kernel
theorem good1_cl : ∀ c, c < 3 → ∀ m, m < 3 * rows1.length → cl rows1 c m < 41 := by decide +kernel
theorem good1_marg : ∀ c, c < 3 → ∀ i, i < 41 →
    ∑ m ∈ Finset.range (3 * rows1.length) with cl rows1 c m = i, ms rows1 m = tgt i := by
  decide +kernel
theorem good1_A : Anum rows1 86 = 54012 := by decide +kernel
theorem good1_B : Bnum rows1 = 12936 := by decide +kernel

theorem good2_pos : ∀ m, m < 3 * rows2.length → 0 < ms rows2 m := by decide +kernel
theorem good2_tot : ∑ m ∈ Finset.range (3 * rows2.length), ms rows2 m = 9600 := by decide +kernel
theorem good2_cl : ∀ c, c < 3 → ∀ m, m < 3 * rows2.length → cl rows2 c m < 41 := by decide +kernel
theorem good2_marg : ∀ c, c < 3 → ∀ i, i < 41 →
    ∑ m ∈ Finset.range (3 * rows2.length) with cl rows2 c m = i, ms rows2 m = tgt i := by
  decide +kernel
theorem good2_A : Anum rows2 92 = 2496 := by decide +kernel
theorem good2_B : Bnum rows2 = 8400 := by decide +kernel

theorem good1 : Good rows1 86 54012 12936 :=
  ⟨good1_pos, good1_tot, good1_cl, good1_marg, good1_A, good1_B⟩
theorem good2 : Good rows2 92 2496 8400 :=
  ⟨good2_pos, good2_tot, good2_cl, good2_marg, good2_A, good2_B⟩

/-! ### real cells and the engine parameters -/

def loI (η : ℝ) (i : ℕ) : ℝ := if i < 16 then (i : ℝ) / 40 else if i = 16 then 2/5 - η/2 else ((i : ℝ) - 1) / 40
def wdI (η : ℝ) (i : ℕ) : ℝ := if i = 16 then η else 1/40

def pp (rows : List Row) (m : ℕ) : ℝ := (ms rows m : ℝ) / 9600
def LO (rows : List Row) (η : ℝ) : Fin 3 → ℕ → ℝ := fun c m => loI η (cl rows c.val m)
def WD (rows : List Row) (η : ℝ) : Fin 3 → ℕ → ℝ := fun c m => wdI η (cl rows c.val m)
def SG (rows : List Row) : Fin 3 → ℕ → Bool := fun c m => sg rows c.val m

theorem cellV_int (η : ℝ) (i : ℕ) (s : Bool) {r : ℕ} (hr : r = 0 ∨ r = 1) :
    cellV (loI η i) (wdI η i) s (r : ℝ) = (vZ i s r : ℝ) / 80 + η * (dZ i s r : ℝ) / 2 := by
  unfold cellV loI wdI vZ dZ loZ wZ qZ
  rcases hr with rfl | rfl <;> cases s <;> by_cases h1 : i < 16 <;> by_cases h2 : i = 16 <;>
    simp only [h1, h2, if_true, if_false, Bool.false_eq_true] <;> push_cast <;>
    first | (subst h2; norm_num; ring) | ring | (exfalso; omega)

theorem stop_add_le (t a b : ℝ) : stop t (a + b) ≤ stop t a + |b| := by
  unfold stop
  apply max_le
  · linarith [le_max_left (a - t) 0, le_abs_self b]
  · linarith [le_max_right (a - t) 0, abs_nonneg b]

theorem stop_int (T z : ℤ) : stop ((T : ℝ) / 80) ((z : ℝ) / 80) = ((max (z - T) 0 : ℤ) : ℝ) / 80 := by
  unfold stop
  push_cast
  rw [← max_div_div_right (by norm_num : (0:ℝ) ≤ 80)]
  congr 1 <;> ring

theorem fch_le (rows : List Row) {η : ℝ} (hη : 0 ≤ η) (T : ℤ) (m : ℕ) {r : ℕ}
    (hr : r = 0 ∨ r = 1) :
    fch (LO rows η) (WD rows η) (SG rows) ((T : ℝ) / 80) m (r : ℝ) ≤
      ((max (SZ rows m r - T) 0 : ℤ) : ℝ) / 80 + η * |(DZ rows m r : ℝ)| / 2 := by
  unfold fch LO WD SG
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [cellV_int η _ _ hr, cellV_int η _ _ hr, cellV_int η _ _ hr]
  have e : (vZ (cl rows 0 m) (sg rows 0 m) r : ℝ) / 80 + η * (dZ (cl rows 0 m) (sg rows 0 m) r : ℝ) / 2 +
      ((vZ (cl rows 1 m) (sg rows 1 m) r : ℝ) / 80 + η * (dZ (cl rows 1 m) (sg rows 1 m) r : ℝ) / 2) +
      ((vZ (cl rows 2 m) (sg rows 2 m) r : ℝ) / 80 + η * (dZ (cl rows 2 m) (sg rows 2 m) r : ℝ) / 2) =
      (SZ rows m r : ℝ) / 80 + η * (DZ rows m r : ℝ) / 2 := by
    unfold SZ DZ; push_cast; ring
  rw [e]
  refine (stop_add_le _ _ _).trans ?_
  rw [stop_int, abs_div, abs_mul, abs_of_nonneg hη, abs_of_pos (by norm_num : (0:ℝ) < 2)]

/-! ### the construction -/

theorem construct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) {rows : List Row} {T A B : ℤ} (G : Good rows T A B) {η : ℝ}
    (hη : 0 ≤ η) :
    ∃ Y : Fin 3 → Ω → ℝ, (∀ c, Measurable (Y c)) ∧
      (∀ c x, P.real {ω | Y c ω ≤ x} =
        ∑ i ∈ Finset.range 41, (tgt i : ℝ) / 9600 * cellG (loI η i) (wdI η i) x) ∧
      stopLoss P Y ((T : ℝ) / 80) ≤ (A : ℝ) / 1536000 + η * (B : ℝ) / 38400 := by
  obtain ⟨W, hW, hW01, hWmap⟩ := CdfTransform.exists_uniform_everywhere ha
  set N := 3 * rows.length
  have hp : ∀ m < N, 0 < pp rows m := fun m hm => by
    unfold pp; have := G.pos m hm; positivity
  have hsum : cum (pp rows) N = 1 := by
    unfold cum pp
    rw [← Finset.sum_div, ← Nat.cast_sum, G.tot]; norm_num
  have hwd : ∀ c m, 0 ≤ WD rows η c m := fun c m => by
    unfold WD wdI; split_ifs <;> norm_num [hη]
  refine ⟨Xc N (pp rows) (LO rows η) (WD rows η) (SG rows) W,
    fun c => measurable_Xc _ _ _ _ _ hW c, fun c x => ?_, ?_⟩
  · rw [law_Xc hp hsum hW hW01 hWmap hwd c x]
    have hmaps : ∀ m ∈ Finset.range N, cl rows c.val m ∈ Finset.range 41 := fun m hm =>
      Finset.mem_range.2 (G.cl_lt c.val c.isLt m (Finset.mem_range.1 hm))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro i hi
    have hcg : ∀ m ∈ (Finset.range N).filter (fun m => cl rows c.val m = i),
        pp rows m * cellG (LO rows η c m) (WD rows η c m) x =
          (ms rows m : ℝ) / 9600 * cellG (loI η i) (wdI η i) x := by
      intro m hm
      rw [Finset.mem_filter] at hm
      simp only [pp, LO, WD, hm.2]
    rw [Finset.sum_congr rfl hcg, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum,
      G.marg c.val c.isLt i (Finset.mem_range.1 hi)]
  · refine (stopLoss_le hp hsum hW hW01 hWmap _).trans ?_
    have hterm : ∀ m ∈ Finset.range N,
        pp rows m * (fch (LO rows η) (WD rows η) (SG rows) ((T : ℝ) / 80) m 0 +
          fch (LO rows η) (WD rows η) (SG rows) ((T : ℝ) / 80) m 1) / 2 ≤
        ((((ms rows m : ℤ) * (max (SZ rows m 0 - T) 0 + max (SZ rows m 1 - T) 0) : ℤ) : ℝ)
            / 1536000 +
          η * ((((ms rows m : ℤ) * (|DZ rows m 0| + |DZ rows m 1|) : ℤ) : ℝ) / 38400)) := by
      intro m hm
      have f0 := fch_le rows hη T m (r := 0) (Or.inl rfl)
      have f1 := fch_le rows hη T m (r := 1) (Or.inr rfl)
      simp only [Nat.cast_zero, Nat.cast_one] at f0 f1
      have hpm : 0 ≤ pp rows m := (hp m (Finset.mem_range.1 hm)).le
      have key : pp rows m * (fch (LO rows η) (WD rows η) (SG rows) ((T : ℝ) / 80) m 0 +
          fch (LO rows η) (WD rows η) (SG rows) ((T : ℝ) / 80) m 1) / 2 ≤
          pp rows m * (((max (SZ rows m 0 - T) 0 : ℤ) : ℝ) / 80 + η * |(DZ rows m 0 : ℝ)| / 2 +
            (((max (SZ rows m 1 - T) 0 : ℤ) : ℝ) / 80 + η * |(DZ rows m 1 : ℝ)| / 2)) / 2 := by
        gcongr
      refine key.trans (le_of_eq ?_)
      unfold pp
      push_cast
      ring
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div,
      ← Int.cast_sum, ← Int.cast_sum]
    have hA : ∑ m ∈ Finset.range N,
        (ms rows m : ℤ) * (max (SZ rows m 0 - T) 0 + max (SZ rows m 1 - T) 0) = A := G.A_eq
    have hB : ∑ m ∈ Finset.range N, (ms rows m : ℤ) * (|DZ rows m 0| + |DZ rows m 1|) = B := G.B_eq
    rw [hA, hB]
    ring

/-! ### the distribution function of the cells -/

theorem sum_clamp_range (y : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, clamp01 (y - i) = min (max y 0) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rcases le_total y n with h | h
    · rw [c_zero (by linarith), min_eq_left (by rcases le_total y 0 with h' | h' <;>
        simp [max_eq_left, max_eq_right, h', h, hn] <;> linarith),
        min_eq_left (by rcases le_total y 0 with h' | h' <;>
        simp [max_eq_left, max_eq_right, h', h, hn] <;> linarith)]
      ring
    · rw [max_eq_left (by linarith), min_eq_right h]
      rcases le_total y (n + 1) with h' | h'
      · rw [c_id (by linarith) (by linarith), min_eq_left h']; ring
      · rw [c_one (by linarith), min_eq_right h']

theorem minmax_eq (y n : ℝ) (hn : 0 < n) : min (max y 0) n = n * clamp01 (y / n) := by
  unfold clamp01
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, min_eq_left hn.le, min_eq_left (by rw [div_le_one hn]; linarith),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg h hn.le)]; ring
  · rw [max_eq_left h, max_eq_right (by
      rcases le_total (y / n) 1 with h' | h'
      · rw [min_eq_left h']; positivity
      · rw [min_eq_right h']; norm_num)]
    rcases le_total y n with h' | h'
    · rw [min_eq_left h', min_eq_left (by rw [div_le_one hn]; exact h')]; field_simp
    · rw [min_eq_right h', min_eq_right (by rw [one_le_div hn]; exact h')]; ring

theorem cells_split (η x : ℝ) :
    ∑ i ∈ Finset.range 41, (tgt i : ℝ) / 9600 * cellG (loI η i) (wdI η i) x =
      21/800 * min (max (40 * x) 0) 16 + 2/5 * cellG (2/5 - η/2) η x +
        3/400 * min (max (40 * x - 16) 0) 24 := by
  rw [show 41 = 16 + (24 + 1) by norm_num, Finset.sum_range_add, Finset.sum_range_succ' _ 24]
  have e1 : ∑ i ∈ Finset.range 16, (tgt i : ℝ) / 9600 * cellG (loI η i) (wdI η i) x =
      21/800 * ∑ i ∈ Finset.range 16, clamp01 (40 * x - i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    simp only [tgt, loI, wdI, cellG, if_neg (show i ≠ 16 by omega), if_pos hi',
      show (1/40 : ℝ) ≠ 0 by norm_num, if_false]
    norm_num
    congr 1; field_simp
  have e2 : ∑ j ∈ Finset.range 24, (tgt (16 + (j + 1)) : ℝ) / 9600 *
      cellG (loI η (16 + (j + 1))) (wdI η (16 + (j + 1))) x =
      3/400 * ∑ j ∈ Finset.range 24, clamp01 ((40 * x - 16) - j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tgt, loI, wdI, cellG, if_neg (show 16 + (j + 1) ≠ 16 by omega),
      if_neg (show ¬ (16 + (j + 1) < 16) by omega), show (1/40 : ℝ) ≠ 0 by norm_num, if_false]
    norm_num
    congr 1; push_cast; field_simp; ring
  rw [e1, e2, sum_clamp_range, sum_clamp_range]
  simp only [add_zero, tgt, loI, wdI, if_true, lt_irrefl, if_false]
  push_cast
  ring

theorem cells_cdf_zero (x : ℝ) :
    ∑ i ∈ Finset.range 41, (tgt i : ℝ) / 9600 * cellG (loI 0 i) (wdI 0 i) x = cdfW x := by
  rw [cells_split, minmax_eq _ 16 (by norm_num), minmax_eq _ 24 (by norm_num)]
  unfold cdfW cellG
  simp only [if_true, zero_div, sub_zero]
  rw [show 40 * x / 16 = x / (2/5) by ring, show (40 * x - 16) / 24 = (x - 2/5) / (1 - 2/5) by ring]
  ring

theorem cells_cdf_eta {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ∑ i ∈ Finset.range 41, (tgt i : ℝ) / 9600 * cellG (loI η i) (wdI η i) x = cdfEta η x := by
  rw [cells_split, minmax_eq _ 16 (by norm_num), minmax_eq _ 24 (by norm_num)]
  unfold cdfEta cellG
  rw [if_neg hη.ne', show (2/5 + η/2) - (2/5 - η/2) = η by ring]
  rw [show 40 * x / 16 = (x - 0) / (2/5 - 0) by ring,
    show (40 * x - 16) / 24 = (x - 2/5) / (1 - 2/5) by ring]
  ring

end CxwData

#print axioms CxwData.good1
#print axioms CxwData.good2
#print axioms CxwData.construct
#print axioms CxwData.cells_cdf_zero
#print axioms CxwData.cells_cdf_eta
