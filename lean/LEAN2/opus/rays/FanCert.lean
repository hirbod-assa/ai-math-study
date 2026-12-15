import FanPT
import FanCheck

/-!
# Exact LP certificates linked to `V` and to conditions (i)-(iii)

* `sb n m` : the event `{i : bit i of m is 1}` of `Fin n` (canonical names of events);
* `PT_eval` : for an integer act `x`, `V(x) = Σ_t v⁺({x > t}) - λ Σ_t v⁻({x < -t})`, with the level
  sets given by computable bit masks (`posMasks`, `negMasks`);
* the six families of rows: `rowI1`, `rowI2` (the two inequalities of `PseudoConvex v⁺`, i.e. (i)),
  `rowII1`, `rowII2` (the two inequalities of `PseudoConvex (conj v⁻)`, i.e. (ii), multiplied by
  `λ ≥ 0`), `rowIIIa`, `rowIIIb` ((iii)(a), (iii)(b)), each an instance of the hypothesis at
  explicit events.

A certificate for a ray `g` is then a `linear_combination` of such row instances (nonnegative
rational multipliers) proving `V(X) + V(Y) ≤ V(X+Y)` at `(X, Y) = ofZ n g`, for all set functions
with `v±(∅) = 0`, `v±(S) = 1` (monotonicity is not used) and all `λ`.
-/

set_option linter.all false

open Finset

namespace FanO

/-- the event with bit mask `m` -/
def sb (n m : ℕ) : Finset (Fin n) := univ.filter (fun i => m.testBit i.val)

lemma sb_union (n a b : ℕ) : sb n a ∪ sb n b = sb n (a ||| b) := by
  ext i; simp [sb, Nat.testBit_or]

lemma sb_disj (n a b : ℕ) (h : a &&& b = 0) : Disjoint (sb n a) (sb n b) := by
  rw [Finset.disjoint_left]
  intro i ha hb
  simp only [sb, mem_filter, mem_univ, true_and] at ha hb
  have : (a &&& b).testBit i.val = true := by rw [Nat.testBit_and, ha, hb]; rfl
  rw [h] at this; simp at this

lemma sb_full (n : ℕ) : sb n (2 ^ n - 1) = univ := by
  ext i; simp [sb, Nat.testBit_two_pow_sub_one, i.isLt]

lemma sb_zero (n : ℕ) : sb n 0 = ∅ := by
  ext i; simp [sb]

lemma sb_compl (n a c : ℕ) (h1 : a ||| c = 2 ^ n - 1) (h2 : a &&& c = 0) : univ \ sb n a = sb n c := by
  rw [← sb_full n, ← h1, ← sb_union]
  have hd := sb_disj n a c h2
  ext i
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd h h'
    · exact h
  · intro h; exact ⟨Or.inr h, fun h' => Finset.disjoint_left.1 hd h' h⟩

/-! ### the six families, instantiated at events given by masks -/

section Rows
variable {n : ℕ} {vp vm : Finset (Fin n) → ℝ} {lam : ℝ}

/-- (i), first inequality: `v⁺(A) + v⁺(B) ≤ v⁺(A ∪ B)` -/
lemma rowI1 (h : LPF.PseudoConvex vp) (a b c : ℕ) (hab : a &&& b = 0) (hc : a ||| b = c) :
    vp (sb n a) + vp (sb n b) ≤ vp (sb n c) := by
  have := (h _ _ (sb_disj n a b hab)).1
  rw [sb_union, hc] at this; linarith

/-- (i), second inequality: `v⁺(A ∪ B) - v⁺(B) ≤ v⁺(S) - v⁺(S \ A)` (`F` = mask of `S`) -/
lemma rowI2 (h : LPF.PseudoConvex vp) (F : ℕ) (hF : 2 ^ n - 1 = F) (a b c ca : ℕ) (hab : a &&& b = 0)
    (hc : a ||| b = c) (h1 : a ||| ca = F) (h2 : a &&& ca = 0) :
    vp (sb n c) - vp (sb n b) ≤ vp (sb n F) - vp (sb n ca) := by
  subst hF
  have := (h _ _ (sb_disj n a b hab)).2
  rw [sb_union, hc, sb_compl n a ca h1 h2, ← sb_full n] at this; exact this

/-- (ii), first inequality, times `λ`: `λ(1 - v⁻(S\A)) ≤ λ((1 - v⁻(S\(A∪B))) - (1 - v⁻(S\B)))` -/
lemma rowII1 (h : LPF.PseudoConvex (LPF.conj vm)) (hl : 0 ≤ lam) (F : ℕ) (hF : 2 ^ n - 1 = F)
    (a b c ca cb cc : ℕ) (hab : a &&& b = 0) (hc : a ||| b = c)
    (ha1 : a ||| ca = F) (ha2 : a &&& ca = 0) (hb1 : b ||| cb = F) (hb2 : b &&& cb = 0)
    (hc1 : c ||| cc = F) (hc2 : c &&& cc = 0) :
    lam * (1 - vm (sb n ca)) ≤ lam * ((1 - vm (sb n cc)) - (1 - vm (sb n cb))) := by
  subst hF
  have := (h _ _ (sb_disj n a b hab)).1
  simp only [LPF.conj] at this
  rw [sb_union, hc, sb_compl n a ca ha1 ha2, sb_compl n b cb hb1 hb2, sb_compl n c cc hc1 hc2] at this
  exact mul_le_mul_of_nonneg_left this hl

/-- (ii), second inequality, times `λ` -/
lemma rowII2 (h : LPF.PseudoConvex (LPF.conj vm)) (hl : 0 ≤ lam) (F : ℕ) (hF : 2 ^ n - 1 = F)
    (a b c cb cc : ℕ) (hab : a &&& b = 0) (hc : a ||| b = c)
    (hb1 : b ||| cb = F) (hb2 : b &&& cb = 0) (hc1 : c ||| cc = F) (hc2 : c &&& cc = 0) :
    lam * ((1 - vm (sb n cc)) - (1 - vm (sb n cb))) ≤ lam * ((1 - vm (sb n 0)) - (1 - vm (sb n a))) := by
  subst hF
  have := (h _ _ (sb_disj n a b hab)).2
  simp only [LPF.conj, LPF.compl_compl', Finset.sdiff_self, Finset.bot_eq_empty] at this
  rw [sb_union, hc, sb_compl n b cb hb1 hb2, sb_compl n c cc hc1 hc2, ← sb_zero n] at this
  exact mul_le_mul_of_nonneg_left this hl

/-- (iii)(a) at `B`: `1 - v⁺(S \ B) ≤ λ v⁻(B)` -/
lemma rowIIIa (h : LPF.CondIII vp vm lam) (F : ℕ) (hF : 2 ^ n - 1 = F) (b cb : ℕ) (h1 : b ||| cb = F)
    (h2 : b &&& cb = 0) : 1 - vp (sb n cb) ≤ lam * vm (sb n b) := by
  subst hF
  have := h.1 (sb n b); rwa [sb_compl n b cb h1 h2] at this

/-- (iii)(b) at `A`: `v⁺(A) ≤ λ (1 - v⁻(S \ A))` -/
lemma rowIIIb (h : LPF.CondIII vp vm lam) (F : ℕ) (hF : 2 ^ n - 1 = F) (a ca : ℕ) (h1 : a ||| ca = F)
    (h2 : a &&& ca = 0) : vp (sb n a) ≤ lam * (1 - vm (sb n ca)) := by
  subst hF
  have := h.2 (sb n a); rwa [sb_compl n a ca h1 h2] at this

/-- `λ ≥ 0` from (iii)(a) at `S` -/
lemma lam_nonneg (h : LPF.CondIII vp vm lam) (hvp : vp ∅ = 0) (hvm : vm univ = 1) : 0 ≤ lam := by
  have := h.1 univ
  rw [Finset.sdiff_self] at this; simp only [Finset.bot_eq_empty, hvp, hvm] at this; linarith

lemma norm_vp0 (hvp : vp ∅ = 0) : vp (sb n 0) = 0 := by rw [sb_zero]; exact hvp
lemma norm_vp1 (F : ℕ) (hF : 2 ^ n - 1 = F) (hvp : vp univ = 1) : vp (sb n F) = 1 := by
  subst hF; rw [sb_full]; exact hvp
lemma norm_vm0 (hvm : vm ∅ = 0) : lam * vm (sb n 0) = 0 := by rw [sb_zero, hvm]; ring
lemma norm_vm1 (F : ℕ) (hF : 2 ^ n - 1 = F) (hvm : vm univ = 1) : lam * vm (sb n F) = lam := by
  subst hF; rw [sb_full, hvm]; ring

end Rows

/-! ### `V` on integer acts -/

/-- bit mask of a list of booleans -/
def maskL : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (maskL bs)

lemma testBit_maskL (l : List Bool) (j : ℕ) : (maskL l).testBit j = l.getD j false := by
  induction l generalizing j with
  | nil => simp [maskL]
  | cons b bs ih =>
    cases j with
    | zero => simp [maskL, Nat.testBit_bit_zero]
    | succ j => simp [maskL, Nat.testBit_bit_succ, ih]

def posMasks (n : ℕ) (x : Fin n → ℤ) (M : ℕ) : List ℕ :=
  (List.range M).map (fun (t : ℕ) => maskL ((List.finRange n).map (fun i => decide (((t : ℕ) : ℤ) < x i))))

def negMasks (n : ℕ) (x : Fin n → ℤ) (M : ℕ) : List ℕ :=
  (List.range M).map (fun (t : ℕ) => maskL ((List.finRange n).map (fun i => decide (((t : ℕ) : ℤ) < -x i))))

lemma sb_mask {n : ℕ} (P : Fin n → Bool) :
    sb n (maskL ((List.finRange n).map P)) = univ.filter (fun i => P i = true) := by
  ext i
  simp only [sb, mem_filter, mem_univ, true_and, testBit_maskL]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

lemma comono_of_mono {S : Type*} (w : S → ℕ) (f g : ℕ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    LPF.Comonotonic (fun s => f (w s)) (fun s => g (w s)) := by
  intro s t
  rcases le_total (w s) (w t) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hf h]) (by linarith [hg h])
  · exact mul_nonneg (by linarith [hf h]) (by linarith [hg h])

/-- layer-cake formula for a natural-valued act -/
lemma choquet_nat {S : Type*} [Fintype S] [DecidableEq S] (W : Finset S → ℝ) (hW : W ∅ = 0)
    (w : S → ℕ) : ∀ k : ℕ, LPF.choquet W (fun s => ((min (w s) k : ℕ) : ℝ)) =
      ((List.range k).map (fun t => W (univ.filter (fun s => t < w s)))).sum := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.min_zero, Nat.cast_zero, List.range_zero, List.map_nil, List.sum_nil]
    have := LPF.choquet_const W hW 0
    simpa using this
  | succ k ih =>
    have e : (fun s => ((min (w s) (k + 1) : ℕ) : ℝ)) =
        (fun s => ((min (w s) k : ℕ) : ℝ)) + (fun s => if s ∈ univ.filter (fun s => k < w s) then 1 else 0) := by
      funext s
      simp only [Pi.add_apply, mem_filter, mem_univ, true_and]
      split_ifs with h
      · rw [show min (w s) (k + 1) = min (w s) k + 1 by omega]; push_cast; ring
      · rw [show min (w s) (k + 1) = min (w s) k by omega]; ring
    have hc : LPF.Comonotonic (fun s => ((min (w s) k : ℕ) : ℝ))
        (fun s => if s ∈ univ.filter (fun s => k < w s) then (1:ℝ) else 0) := by
      have := comono_of_mono w (fun m => ((min m k : ℕ) : ℝ)) (fun m => if k < m then (1:ℝ) else 0)
        (fun a b h => by simp only; exact_mod_cast min_le_min_right k h)
        (fun a b h => by simp only; split_ifs <;> first | (exfalso; omega) | norm_num)
      simpa using this
    rw [e, LPF.choquet_comono_add W hW _ _ hc, ih, LPF.choquet_tv W hW _ 1 0 (by norm_num)]
    rw [List.range_succ, List.map_append, List.sum_append]
    simp

lemma choquet_int_pos {S : Type*} [Fintype S] [DecidableEq S] (W : Finset S → ℝ) (hW : W ∅ = 0)
    (x : S → ℤ) (M : ℕ) (hM : ∀ s, (x s).natAbs ≤ M) :
    LPF.choquet W (fun s => max ((x s : ℝ)) 0) =
      ((List.range M).map (fun (t : ℕ) => W (univ.filter (fun s => ((t : ℕ) : ℤ) < x s)))).sum := by
  have e : (fun s => max ((x s : ℝ)) 0) = fun s => (((min ((x s).toNat) M) : ℕ) : ℝ) := by
    funext s
    rw [show min (x s).toNat M = (x s).toNat by have := hM s; omega]
    rcases le_total 0 (x s) with h | h
    · rw [max_eq_left (by exact_mod_cast h)]
      have : ((x s).toNat : ℤ) = x s := Int.toNat_of_nonneg h
      exact_mod_cast this.symm
    · rw [max_eq_right (by exact_mod_cast h), Int.toNat_of_nonpos h]; simp
  rw [e, choquet_nat W hW (fun s => (x s).toNat) M]
  congr 1
  apply List.map_congr_left
  intro t _
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- **`V` on an integer act** -/
theorem PT_eval {n : ℕ} {vp vm : Finset (Fin n) → ℝ} (lam : ℝ) (hvp : vp ∅ = 0) (hvm : vm ∅ = 0)
    (x : Fin n → ℤ) (M : ℕ) (hM : ∀ i, (x i).natAbs ≤ M) :
    LPF.PT vp vm lam (fun i => (x i : ℝ)) =
      ((posMasks n x M).map (fun m => vp (sb n m))).sum - lam * ((negMasks n x M).map (fun m => vm (sb n m))).sum := by
  unfold LPF.PT
  have h1 := choquet_int_pos vp hvp x M hM
  have h2 := choquet_int_pos vm hvm (fun i => -x i) M (fun i => by have := hM i; simpa using this)
  simp only [Int.cast_neg] at h2
  rw [h1, h2]
  unfold posMasks negMasks
  simp only [List.map_map, Function.comp_def, sb_mask, decide_eq_true_eq]

/-- `F` at the integer point `ofZ n g` -/
theorem Fgap_ofZ {n : ℕ} {vp vm : Finset (Fin n) → ℝ} (lam : ℝ) (hvp : vp ∅ = 0) (hvm : vm ∅ = 0)
    (g : List ℤ) (M : ℕ) (hM' : g.all (fun x => decide (x.natAbs ≤ M)) = true)
    (hMz : ∀ i : Fin n, (g.getD i 0 + g.getD (n + i) 0).natAbs ≤ M) :
    Fgap vp vm lam (ofZ n g) =
      (((posMasks n (fun i => g.getD i 0 + g.getD (n + i) 0) M).map (fun m => vp (sb n m))).sum -
        lam * ((negMasks n (fun i => g.getD i 0 + g.getD (n + i) 0) M).map (fun m => vm (sb n m))).sum) -
      (((posMasks n (fun i => g.getD i 0) M).map (fun m => vp (sb n m))).sum -
        lam * ((negMasks n (fun i => g.getD i 0) M).map (fun m => vm (sb n m))).sum) -
      (((posMasks n (fun i => g.getD (n + i) 0) M).map (fun m => vp (sb n m))).sum -
        lam * ((negMasks n (fun i => g.getD (n + i) 0) M).map (fun m => vm (sb n m))).sum) := by
  have hM : ∀ k, (g.getD k 0).natAbs ≤ M := by
    intro k
    by_cases hk : k < g.length
    · rw [List.getD_eq_getElem _ _ hk]
      have := List.all_eq_true.1 hM' _ (List.getElem_mem hk)
      simpa using this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
  unfold Fgap
  have eZ : (fun i => (ofZ n g).1 i + (ofZ n g).2 i) = fun (i : Fin n) => (((g.getD i 0 + g.getD (n + i) 0 : ℤ)) : ℝ) := by
    funext i; simp [ofZ]
  rw [eZ, PT_eval lam hvp hvm _ M hMz]
  rw [show (ofZ n g).1 = fun (i : Fin n) => ((g.getD i 0 : ℤ) : ℝ) from rfl, PT_eval lam hvp hvm _ M (fun i => hM i)]
  rw [show (ofZ n g).2 = fun (i : Fin n) => ((g.getD (n + i) 0 : ℤ) : ℝ) from rfl,
    PT_eval lam hvp hvm _ M (fun i => hM (n + i))]

end FanO
