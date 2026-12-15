/-
rdu:ev (opus/ev), assertion (2): definitions and the generic (kernel-independent) theory.

What the scripts compare (H12team/E5/t4_ceu_convexity.py, H12team/X1/g5_t4_exhaustive.py part C,
H12team/X1/g5_partC4_fast.py), for a capacity `W` and a class `C`:
  * the finite convexity test: is there a pair `(X,Y) ∈ C` of acts in `{0,1,2}^n` and a weight `α` in the
    list such that, with `c = V(X) - V(Y)` (so `X ~ Y + c`), `V(α X + (1-α)(Y + c)) < V(X)`?
    (`viol C alphas W`; `V` = Choquet integral, CEU with utility `U = id`)
  * the characterisation (rduP:ev): `T_min`-convexity ⟺ DS (`W(A ∪ B) ≥ W A + W B`, `A ∩ B = ∅`);
    `T_max`-convexity ⟺ DDS (`W E + W F ≤ 1 + W(E ∩ F)`, `E ∪ F = Ω`); union and AC ⟺ DS ∧ DDS.
"No mismatch" = `viol C alphas W ↔ ¬ cond_C W`.

The Choquet integral of `X` is `Σ_ω X(ω) [W(A_ω) - W(A_ω \ {ω})]`, `A_ω` = the states ranked at or
above `ω` when states are ranked by decreasing `X` with ties broken by the index (exactly the stable sort
`sorted(range(n), key=lambda s: -X[s])` of the scripts, whose translation form
`min X + Σ_k (x_(k) - x_(k+1)) W(top k)` is the Abel summation of this sum when `W ∅ = 0`, `W Ω = 1`).

Kernel side: linear forms in `W` are lists of terms `(coefficient, bitmask)`; two forms are compared
through an exact packing `Σ coef · 2^(16·mask)` together with a bound on the total weight (`pack_ev`).
-/
import EvBits

namespace RduEv

open Finset

variable {n : ℕ}

/-! ### Capacities, Choquet integral, the conditions and the test -/

/-- a capacity on `Fin n`: `W ∅ = 0`, `W Ω = 1`, monotone. -/
def IsCapacity (W : Finset (Fin n) → ℚ) : Prop :=
  W ∅ = 0 ∧ W Finset.univ = 1 ∧ ∀ A B : Finset (Fin n), A ⊆ B → W A ≤ W B

/-- `ω` together with the states ranked above it (decreasing values, ties by index). -/
def upper (X : Fin n → ℚ) (ω : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => X ω < X v ∨ (X v = X ω ∧ v ≤ ω))

/-- the Choquet integral of the act `X` w.r.t. `W`. -/
def choquet (W : Finset (Fin n) → ℚ) (X : Fin n → ℚ) : ℚ :=
  ∑ ω, X ω * (W (upper X ω) - W ((upper X ω).erase ω))

/-- DS: superadditivity on disjoint events. -/
def DS (W : Finset (Fin n) → ℚ) : Prop :=
  ∀ A B : Finset (Fin n), Disjoint A B → W A + W B ≤ W (A ∪ B)

/-- DDS: `W E + W F ≤ 1 + W (E ∩ F)` whenever `E ∪ F = Ω`. -/
def DDS (W : Finset (Fin n) → ℚ) : Prop :=
  ∀ E F : Finset (Fin n), E ∪ F = Finset.univ → W E + W F ≤ 1 + W (E ∩ F)

/-- the acts of the test: `{0,1,2}^n`. -/
def actGrid (n : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => ({0, 1, 2} : Finset ℤ)

def castA (X : Fin n → ℤ) : Fin n → ℚ := fun ω => (X ω : ℚ)

/-- `α X + (1-α)(Y + c)` with `c = V(X) - V(Y)`, so that `X ~ Y + c`. -/
def mixShift (W : Finset (Fin n) → ℚ) (X Y : Fin n → ℚ) (α : ℚ) : Fin n → ℚ :=
  fun ω => α * X ω + (1 - α) * (Y ω + (choquet W X - choquet W Y))

/-- the test pair `(X, Y)` with weight `α` shows a violation of convexity. -/
def violates (W : Finset (Fin n) → ℚ) (X Y : Fin n → ℤ) (α : ℚ) : Prop :=
  choquet W (mixShift W (castA X) (castA Y) α) < choquet W (castA X)

/-- the finite test finds a violation of `C`-convexity. -/
def viol (C : (Fin n → ℤ) → (Fin n → ℤ) → Prop) (alphas : Finset ℚ) (W : Finset (Fin n) → ℚ) : Prop :=
  ∃ X ∈ actGrid n, ∃ Y ∈ actGrid n, C X Y ∧ ∃ α ∈ alphas, violates W X Y α

/-! ### Linear forms as term lists -/

/-- a linear form `W ↦ Σ c · W(setOf m)` as a list of terms `(c, m)`. -/
abbrev TL := List (ℤ × ℕ)

def evT (n : ℕ) (L : TL) (W : Finset (Fin n) → ℚ) : ℚ := (L.map (fun t => (t.1 : ℚ) * W (setOf n t.2))).sum

def pkT (L : TL) : ℤ := (L.map (fun t => t.1 * ((2 ^ (16 * t.2) : ℕ) : ℤ))).sum

def wt (L : TL) : ℕ := (L.map (fun t => t.1.natAbs)).sum

def masksLT (n : ℕ) (L : TL) : Bool := L.all (fun t => decide (t.2 < 2 ^ n))

def coefAt (L : TL) (m : ℕ) : ℤ := (L.map (fun t => if t.2 = m then t.1 else 0)).sum

def scaleT (c : ℤ) (L : TL) : TL := L.map (fun t => (c * t.1, t.2))

theorem evT_nil (W : Finset (Fin n) → ℚ) : evT n [] W = 0 := rfl

theorem evT_cons (t : ℤ × ℕ) (L : TL) (W : Finset (Fin n) → ℚ) :
    evT n (t :: L) W = t.1 * W (setOf n t.2) + evT n L W := by
  simp [evT]

theorem evT_append (L L' : TL) (W : Finset (Fin n) → ℚ) : evT n (L ++ L') W = evT n L W + evT n L' W := by
  simp [evT]

theorem evT_scale (c : ℤ) (L : TL) (W : Finset (Fin n) → ℚ) : evT n (scaleT c L) W = c * evT n L W := by
  induction L with
  | nil => simp [evT, scaleT]
  | cons t L ih =>
    simp only [scaleT, List.map_cons, evT_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem evT_flatMap {β : Type*} (l : List β) (f : β → TL) (W : Finset (Fin n) → ℚ) :
    evT n (l.flatMap f) W = (l.map (fun x => evT n (f x) W)).sum := by
  induction l with
  | nil => simp [evT]
  | cons x l ih => simp [List.flatMap_cons, evT_append, ih]

theorem masksLT_iff (L : TL) : masksLT n L = true ↔ ∀ t ∈ L, t.2 < 2 ^ n := by
  simp [masksLT]

theorem evT_eq_sum (L : TL) (hL : masksLT n L = true) (W : Finset (Fin n) → ℚ) :
    evT n L W = ∑ m ∈ Finset.range (2 ^ n), (coefAt L m : ℚ) * W (setOf n m) := by
  rw [masksLT_iff] at hL
  induction L with
  | nil => simp [evT, coefAt]
  | cons t L ih =>
    rw [evT_cons, ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))]
    have ht : t.2 ∈ Finset.range (2 ^ n) := Finset.mem_range.2 (hL t List.mem_cons_self)
    have : ∀ m, (coefAt (t :: L) m : ℚ) = (if t.2 = m then (t.1 : ℚ) else 0) + coefAt L m := by
      intro m; simp only [coefAt, List.map_cons, List.sum_cons]; push_cast; split_ifs <;> simp
    simp only [this, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single t.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd ht h

theorem pkT_eq_sum (L : TL) (hL : masksLT n L = true) :
    pkT L = ∑ m ∈ Finset.range (2 ^ n), coefAt L m * (2 ^ 16 : ℤ) ^ m := by
  rw [masksLT_iff] at hL
  induction L with
  | nil => simp [pkT, coefAt]
  | cons t L ih =>
    have ih' := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
    have ht : t.2 ∈ Finset.range (2 ^ n) := Finset.mem_range.2 (hL t List.mem_cons_self)
    have e1 : pkT (t :: L) = t.1 * (2 ^ 16 : ℤ) ^ t.2 + pkT L := by
      simp only [pkT, List.map_cons, List.sum_cons]; push_cast; rw [pow_mul]; norm_num
    have e2 : ∀ m, coefAt (t :: L) m = (if t.2 = m then t.1 else 0) + coefAt L m := by
      intro m; simp [coefAt]
    rw [e1, ih']
    simp only [e2, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single t.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd ht h

theorem abs_coefAt_le (L : TL) (m : ℕ) : |coefAt L m| ≤ wt L := by
  induction L with
  | nil => simp [coefAt, wt]
  | cons t L ih =>
    simp only [coefAt, wt, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs <;> simp

/-- exact packing: a bounded integer vector with zero pack is zero. -/
theorem pack_inj : ∀ (K : ℕ) (d : ℕ → ℤ), (∀ m, |d m| < 2 ^ 16) →
    ∑ m ∈ Finset.range K, d m * (2 ^ 16 : ℤ) ^ m = 0 → ∀ m < K, d m = 0
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | K + 1, d, hd, h, m, hm => by
    rw [Finset.sum_range_succ'] at h
    have hS : ∑ i ∈ Finset.range K, d (i + 1) * (2 ^ 16 : ℤ) ^ (i + 1) =
        2 ^ 16 * ∑ i ∈ Finset.range K, d (i + 1) * (2 ^ 16 : ℤ) ^ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hS, pow_zero, mul_one] at h
    have h0 : d 0 = 0 := by
      have hdvd : (2 ^ 16 : ℤ) ∣ d 0 := ⟨-∑ i ∈ Finset.range K, d (i + 1) * (2 ^ 16 : ℤ) ^ i, by linarith⟩
      exact Int.eq_zero_of_abs_lt_dvd hdvd (hd 0)
    have h1 : ∑ i ∈ Finset.range K, d (i + 1) * (2 ^ 16 : ℤ) ^ i = 0 := by
      rw [h0, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (by norm_num)
    rcases m with _ | m
    · exact h0
    · exact pack_inj K (fun i => d (i + 1)) (fun i => hd (i + 1)) h1 m (by omega)

/-- equal packs and small weights give equal linear forms. -/
theorem pack_ev (L L' : TL) (hL : masksLT n L = true) (hL' : masksLT n L' = true)
    (hw : wt L + wt L' < 2 ^ 16) (hp : pkT L = pkT L') (W : Finset (Fin n) → ℚ) :
    evT n L W = evT n L' W := by
  have hc : ∀ m < 2 ^ n, coefAt L m = coefAt L' m := by
    have h := pack_inj (2 ^ n) (fun m => coefAt L m - coefAt L' m) ?_ ?_
    · intro m hm; exact sub_eq_zero.1 (h m hm)
    · intro m
      have a1 := abs_coefAt_le L m
      have a2 := abs_coefAt_le L' m
      calc |coefAt L m - coefAt L' m| ≤ |coefAt L m| + |coefAt L' m| := abs_sub _ _
        _ ≤ (wt L : ℤ) + wt L' := add_le_add a1 a2
        _ < 2 ^ 16 := by exact_mod_cast hw
    · simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← pkT_eq_sum L hL, ← pkT_eq_sum L' hL', hp, sub_self]
  rw [evT_eq_sum L hL, evT_eq_sum L' hL']
  apply Finset.sum_congr rfl
  intro m hm
  rw [hc m (Finset.mem_range.1 hm)]

/-! ### The Choquet integral of an integer act as a term list -/

def upB (Z : Fin n → ℤ) (ω : Fin n) : Fin n → Bool :=
  fun v => decide (Z ω < Z v) || (decide (Z v = Z ω) && decide (v ≤ ω))

def ua (Z : Fin n → ℤ) (ω : Fin n) : ℕ := bm (upB Z ω)

def ub (Z : Fin n → ℤ) (ω : Fin n) : ℕ := ua Z ω ^^^ (1 <<< ω.val)

/-- the Choquet integral of `Z` as a linear form in `W`. -/
def chT (Z : Fin n → ℤ) : TL := (List.finRange n).flatMap (fun ω => [(Z ω, ua Z ω), (-Z ω, ub Z ω)])

/-- `Σ_ω [W(A_ω) - W(A_ω \ {ω})]`. -/
def tvT (Z : Fin n → ℤ) : TL := (List.finRange n).flatMap (fun ω => [(1, ua Z ω), (-1, ub Z ω)])

theorem setOf_ua (Z : Fin n → ℤ) (ω : Fin n) : setOf n (ua Z ω) = upper (castA Z) ω := by
  rw [ua, setOf_bm]
  ext v
  simp [upB, upper, castA]

theorem testBit_ua (Z : Fin n → ℤ) (ω : Fin n) : (ua Z ω).testBit ω.val = true := by
  rw [ua, testBit_bm]
  exact ⟨ω, by simp [upB], rfl⟩

theorem setOf_ub (Z : Fin n → ℤ) (ω : Fin n) : setOf n (ub Z ω) = (upper (castA Z) ω).erase ω := by
  rw [ub, setOf_xor n _ ω (testBit_ua Z ω), setOf_ua]

theorem ua_lt (Z : Fin n → ℤ) (ω : Fin n) : ua Z ω < 2 ^ n := bm_lt _

theorem ub_lt (Z : Fin n → ℤ) (ω : Fin n) : ub Z ω < 2 ^ n := by
  apply Nat.xor_lt_two_pow (ua_lt Z ω)
  rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) ω.2

theorem masksLT_chT (Z : Fin n → ℤ) : masksLT n (chT Z) = true := by
  rw [masksLT_iff]
  intro t ht
  simp only [chT, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at ht
  obtain ⟨ω, _, h | h⟩ := ht <;> subst h
  · exact ua_lt Z ω
  · exact ub_lt Z ω

theorem masksLT_tvT (Z : Fin n → ℤ) : masksLT n (tvT Z) = true := by
  rw [masksLT_iff]
  intro t ht
  simp only [tvT, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at ht
  obtain ⟨ω, _, h | h⟩ := ht <;> subst h
  · exact ua_lt Z ω
  · exact ub_lt Z ω

theorem masksLT_append (L L' : TL) : masksLT n (L ++ L') = (masksLT n L && masksLT n L') := by
  simp [masksLT, List.all_append]

theorem masksLT_scale (c : ℤ) (L : TL) : masksLT n (scaleT c L) = masksLT n L := by
  simp only [masksLT, scaleT, List.all_map]; rfl

theorem sum_finRange (f : Fin n → ℚ) : ((List.finRange n).map f).sum = ∑ ω, f ω := by
  rw [Fin.sum_univ_def]

theorem choquet_eq_evT (W : Finset (Fin n) → ℚ) (Z : Fin n → ℤ) :
    choquet W (castA Z) = evT n (chT Z) W := by
  rw [chT, evT_flatMap, sum_finRange, choquet]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [evT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, setOf_ua, setOf_ub, castA]
  push_cast; ring

/-- the act `a · Z + b` (`a > 0`) has the same ranking sets as `Z`. -/
theorem upper_affine (Z : Fin n → ℤ) (a b : ℚ) (ha : 0 < a) (ω : Fin n) :
    upper (fun v => a * castA Z v + b) ω = upper (castA Z) ω := by
  ext v
  simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · left; nlinarith
    · right; refine ⟨?_, h'⟩
      have : a * (castA Z v - castA Z ω) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · linarith
  · rintro (h | ⟨h, h'⟩)
    · left; nlinarith
    · right; exact ⟨by rw [h], h'⟩

theorem choquet_affine (W : Finset (Fin n) → ℚ) (Z : Fin n → ℤ) (a b : ℚ) (ha : 0 < a) :
    choquet W (fun v => a * castA Z v + b) = a * choquet W (castA Z) + b * evT n (tvT Z) W := by
  rw [tvT, evT_flatMap, sum_finRange, choquet, choquet, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  rw [upper_affine Z a b ha ω]
  simp only [evT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, setOf_ua, setOf_ub]
  push_cast; ring

/-- the combined act `p X + q Y`. -/
def zAct (X Y : Fin n → ℤ) (p q : ℕ) : Fin n → ℤ := fun ω => (p : ℤ) * X ω + (q : ℤ) * Y ω

/-- `V(pX + qY) - p V(X) - q V(Y)` as a term list. -/
def ellT (X Y : Fin n → ℤ) (p q : ℕ) : TL :=
  chT (zAct X Y p q) ++ scaleT (-(p : ℤ)) (chT X) ++ scaleT (-(q : ℤ)) (chT Y)

theorem masksLT_ellT (X Y : Fin n → ℤ) (p q : ℕ) : masksLT n (ellT X Y p q) = true := by
  simp [ellT, masksLT_append, masksLT_scale, masksLT_chT]

/-- **Core identity.** With `α = p/6`, `p + q = 6`, and `Σ_ω [W(A_ω) - W(A_ω \ {ω})] = 1` for `pX+qY`:
`6 (V(α X + (1-α)(Y + c)) - V(X)) = V(pX+qY) - p V(X) - q V(Y)`, `c = V(X) - V(Y)`. -/
theorem core (W : Finset (Fin n) → ℚ) (X Y : Fin n → ℤ) (p q : ℕ) (hpq : p + q = 6)
    (htv : evT n (tvT (zAct X Y p q)) W = 1) :
    6 * (choquet W (mixShift W (castA X) (castA Y) ((p : ℚ) / 6)) - choquet W (castA X)) =
      evT n (ellT X Y p q) W := by
  have hq : (q : ℚ) = 6 - p := by
    have : ((p + q : ℕ) : ℚ) = 6 := by exact_mod_cast hpq
    push_cast at this; linarith
  set c := choquet W (castA X) - choquet W (castA Y)
  have hmix : mixShift W (castA X) (castA Y) ((p : ℚ) / 6) =
      fun v => (1 / 6 : ℚ) * castA (zAct X Y p q) v + (q / 6 * c) := by
    funext v
    simp only [mixShift, castA, zAct]
    push_cast
    rw [hq]; ring
  rw [hmix, choquet_affine W _ _ _ (by norm_num), htv, ellT, evT_append, evT_append, evT_scale, evT_scale,
    ← choquet_eq_evT, ← choquet_eq_evT, ← choquet_eq_evT]
  simp only [c]
  push_cast; rw [hq]; ring

/-! ### Certificates of non-negativity -/

/-- constraint term lists: kind 0 = `W(set b) - W(set a)` (monotonicity, `a ⊆ b`), kind 1 =
`W(set (a ∪ b)) - W(set a) - W(set b)` (DS), otherwise `W Ω + W(set (a ∩ b)) - W(set a) - W(set b)` (DDS). -/
def conTL (n k a b : ℕ) : TL :=
  if k = 0 then [(1, b), (-1, a)]
  else if k = 1 then [(1, a ||| b), (-1, a), (-1, b)]
  else [(1, 2 ^ n - 1), (1, a &&& b), (-1, a), (-1, b)]

def conOK (n : ℕ) (ds dds : Bool) (k a b : ℕ) : Bool :=
  decide (a < 2 ^ n) && decide (b < 2 ^ n) &&
    (if k = 0 then decide (a &&& b = a)
     else if k = 1 then ds && decide (a &&& b = 0)
     else dds && decide (a ||| b = 2 ^ n - 1))

/-- a certificate: terms `(λ, kind, a, b)` with `λ ≥ 0`, a free multiple `μ` of `W ∅` and `κ ≥ 0` times `W Ω`. -/
structure Cert where
  terms : List (ℕ × ℕ × ℕ × ℕ)
  mu : ℤ
  kappa : ℕ

def certTL (n : ℕ) (c : Cert) : TL :=
  c.terms.flatMap (fun t => scaleT (t.1 : ℤ) (conTL n t.2.1 t.2.2.1 t.2.2.2)) ++
    [(c.mu, 0), ((c.kappa : ℤ), 2 ^ n - 1)]

def certOK (n : ℕ) (ds dds : Bool) (c : Cert) : Bool :=
  c.terms.all (fun t => conOK n ds dds t.2.1 t.2.2.1 t.2.2.2) && masksLT n (certTL n c)

theorem setOf_full_of_or {a b : ℕ} (h : a ||| b = 2 ^ n - 1) : setOf n a ∪ setOf n b = Finset.univ := by
  rw [← setOf_or, h, setOf_full]

theorem conTL_nonneg (W : Finset (Fin n) → ℚ) (hW : IsCapacity W) (ds dds : Bool)
    (hds : ds = true → DS W) (hdds : dds = true → DDS W) (k a b : ℕ)
    (h : conOK n ds dds k a b = true) : 0 ≤ evT n (conTL n k a b) W := by
  obtain ⟨_, hW1, hmono⟩ := hW
  simp only [conOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, _⟩, h⟩ := h
  by_cases k0 : k = 0
  · simp only [k0, if_true, decide_eq_true_eq] at h
    simp only [conTL, k0, if_true, evT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have := hmono _ _ (setOf_sub n a b h)
    push_cast; linarith
  · by_cases k1 : k = 1
    · simp only [k1, if_true, if_false, Bool.and_eq_true, decide_eq_true_eq, one_ne_zero] at h
      simp only [conTL, k1, if_true, if_false, one_ne_zero, evT, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      have := hds h.1 _ _ (disjoint_setOf n a b h.2)
      rw [setOf_or]; push_cast; linarith
    · simp only [k0, k1, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [conTL, k0, k1, if_false, evT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have := hdds h.1 _ _ (setOf_full_of_or h.2)
      rw [setOf_full, hW1, setOf_and]; push_cast; linarith

theorem certTL_nonneg (W : Finset (Fin n) → ℚ) (hW : IsCapacity W) (ds dds : Bool)
    (hds : ds = true → DS W) (hdds : dds = true → DDS W) (c : Cert)
    (h : certOK n ds dds c = true) : 0 ≤ evT n (certTL n c) W := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h, _⟩ := h
  rw [certTL, evT_append, evT_flatMap]
  have h1 : 0 ≤ (c.terms.map (fun t => evT n (scaleT (t.1 : ℤ) (conTL n t.2.1 t.2.2.1 t.2.2.2)) W)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    rw [evT_scale]
    exact mul_nonneg (by exact_mod_cast Nat.zero_le _)
      (conTL_nonneg W hW ds dds hds hdds _ _ _ (h t ht))
  have h2 : 0 ≤ evT n [(c.mu, 0), ((c.kappa : ℤ), 2 ^ n - 1)] W := by
    simp only [evT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, setOf_zero, setOf_full,
      hW.1, hW.2.1]
    push_cast; simp
  linarith

/-! ### Class tests as Boolean functions -/

def allF (n : ℕ) (f : Fin n → Bool) : Bool := (List.finRange n).all f

theorem allF_iff (f : Fin n → Bool) : allF n f = true ↔ ∀ i, f i = true := by
  simp [allF]

def tminF (X Y : Fin n → ℤ) : Bool :=
  allF n (fun w => allF n (fun v => decide (X w ≤ X v)) || allF n (fun v => decide (Y w ≤ Y v)))

def tmaxF (X Y : Fin n → ℤ) : Bool :=
  allF n (fun w => allF n (fun v => decide (X v ≤ X w)) || allF n (fun v => decide (Y v ≤ Y w)))

def acF (X Y : Fin n → ℤ) : Bool :=
  allF n (fun w => allF n (fun v => !(decide (X v < X w) && decide (Y v < Y w))))

theorem tminF_iff (X Y : Fin n → ℤ) : tminF X Y = true ↔ Tmin X Y := by
  simp [tminF, allF_iff, Tmin, IsArgmin]

theorem tmaxF_iff (X Y : Fin n → ℤ) : tmaxF X Y = true ↔ Tmax X Y := by
  simp [tmaxF, allF_iff, Tmax, IsArgmax]

theorem acF_iff (X Y : Fin n → ℤ) : acF X Y = true ↔ AC X Y := by
  have : acF X Y = true ↔ ∀ w v, ¬ (X v < X w ∧ Y v < Y w) := by
    simp only [acF, allF_iff]
    apply forall_congr'; intro w; apply forall_congr'; intro v
    by_cases h1 : X v < X w <;> by_cases h2 : Y v < Y w <;> simp [h1, h2]
  rw [this, AC]
  constructor
  · rintro h ⟨w, v, h1, h2⟩; exact h w v ⟨h1, h2⟩
  · intro h w v hc; exact h ⟨w, v, hc⟩

/-! ### The test enumeration and its checker -/

/-- the act with digits of `x` in base 3. -/
def decA (n x : ℕ) : Fin n → ℤ := fun i => (((x / 3 ^ i.val) % 3 : ℕ) : ℤ)

/-- the tests `(X, Y, p)` whose first act has its code in `xs` (all second acts, all `p ∈ ps`), in the
order of the scripts' loops. -/
def testsOf (n : ℕ) (cls : (Fin n → ℤ) → (Fin n → ℤ) → Bool) (ps : List ℕ) (xs : List ℕ) :
    List ((Fin n → ℤ) × (Fin n → ℤ) × ℕ) :=
  xs.flatMap (fun x => ((List.range (3 ^ n)).filter (fun y => cls (decA n x) (decA n y))).flatMap
    (fun y => ps.map (fun p => (decA n x, decA n y, p))))

/-- `Σ_ω [W(A_ω) - W(A_ω \ {ω})] = W Ω - W ∅` checked on the packs. -/
def tvGood (n : ℕ) (Z : Fin n → ℤ) : Bool :=
  decide (pkT (tvT Z) = pkT [(1, 2 ^ n - 1), (-1, 0)]) && decide (wt (tvT Z) + 2 < 2 ^ 16)

def defaultCert : Cert := ⟨[], 0, 0⟩

/-- one test `(X, Y, p)` with the certificate number `i` of the table. -/
def testOK (n : ℕ) (ds dds : Bool) (tab : List Cert) (X Y : Fin n → ℤ) (p i : ℕ) : Bool :=
  decide (p ≤ 6) && tvGood n (zAct X Y p (6 - p)) && certOK n ds dds (tab.getD i defaultCert) &&
    decide (wt (ellT X Y p (6 - p)) + wt (certTL n (tab.getD i defaultCert)) < 2 ^ 16) &&
    decide (pkT (ellT X Y p (6 - p)) = pkT (certTL n (tab.getD i defaultCert)))

def allOK (n : ℕ) (ds dds : Bool) (tab : List Cert) :
    List ((Fin n → ℤ) × (Fin n → ℤ) × ℕ) → List ℕ → Bool
  | [], [] => true
  | t :: ts, i :: is => testOK n ds dds tab t.1 t.2.1 t.2.2 i && allOK n ds dds tab ts is
  | _, _ => false

theorem allOK_mem (ds dds : Bool) (tab : List Cert) :
    ∀ (ts : List ((Fin n → ℤ) × (Fin n → ℤ) × ℕ)) (is : List ℕ), allOK n ds dds tab ts is = true →
      ∀ t ∈ ts, ∃ i, testOK n ds dds tab t.1 t.2.1 t.2.2 i = true
  | [], _, _, t, ht => absurd ht (List.not_mem_nil)
  | _ :: _, [], h, _, _ => by simp [allOK] at h
  | s :: ts, i :: is, h, t, ht => by
    simp only [allOK, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨i, h.1⟩
    · exact allOK_mem ds dds tab ts is h.2 t ht

theorem tv_of_good (W : Finset (Fin n) → ℚ) (hW : IsCapacity W) (Z : Fin n → ℤ) (h : tvGood n Z = true) :
    evT n (tvT Z) W = 1 := by
  simp only [tvGood, Bool.and_eq_true, decide_eq_true_eq] at h
  have hm : masksLT n [(1, 2 ^ n - 1), (-1, 0)] = true := by
    simp [masksLT, Nat.two_pow_pos]
  have hw : wt (tvT Z) + wt [(1, 2 ^ n - 1), (-1, 0)] < 2 ^ 16 := by
    have e : wt ([(1, 2 ^ n - 1), (-1, 0)] : TL) = 2 := by simp [wt]
    omega
  rw [pack_ev _ _ (masksLT_tvT Z) hm hw h.1]
  simp [evT, setOf_full, setOf_zero, hW.1, hW.2.1]

/-- a passed test: no violation for this pair and weight, whenever the condition holds. -/
theorem noviol_of_testOK (W : Finset (Fin n) → ℚ) (hW : IsCapacity W) (ds dds : Bool)
    (hds : ds = true → DS W) (hdds : dds = true → DDS W) (tab : List Cert) (X Y : Fin n → ℤ) (p i : ℕ)
    (h : testOK n ds dds tab X Y p i = true) : ¬ violates W X Y ((p : ℚ) / 6) := by
  simp only [testOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, htv⟩, hc⟩, hw⟩, hpk⟩ := h
  have hcore := core W X Y p (6 - p) (by omega) (tv_of_good W hW _ htv)
  have hcm : masksLT n (certTL n (tab.getD i defaultCert)) = true := by
    simp only [certOK, Bool.and_eq_true] at hc; exact hc.2
  rw [pack_ev _ _ (masksLT_ellT X Y p (6 - p)) hcm hw hpk] at hcore
  have := certTL_nonneg W hW ds dds hds hdds _ hc
  unfold violates
  intro hv
  linarith

/-- **Direction "condition ⟹ no violation"** for all pairs of a class (via a passing checker). -/
theorem noViol (ds dds : Bool) (tab : List Cert) (cls : (Fin n → ℤ) → (Fin n → ℤ) → Bool)
    (C : (Fin n → ℤ) → (Fin n → ℤ) → Prop) (ps : List ℕ) (chunks : List (List ℕ × List ℕ))
    (hcls : ∀ X Y, C X Y → cls X Y = true) (hgrid : ∀ X ∈ actGrid n, ∃ x < 3 ^ n, decA n x = X)
    (hcov : ∀ x < 3 ^ n, ∃ ch ∈ chunks, x ∈ ch.1)
    (hall : ∀ ch ∈ chunks, allOK n ds dds tab (testsOf n cls ps ch.1) ch.2 = true)
    (W : Finset (Fin n) → ℚ) (hW : IsCapacity W) (hds : ds = true → DS W) (hdds : dds = true → DDS W) :
    ∀ X ∈ actGrid n, ∀ Y ∈ actGrid n, C X Y → ∀ p ∈ ps, ¬ violates W X Y ((p : ℚ) / 6) := by
  intro X hX Y hY hC p hp
  obtain ⟨x, hx, rfl⟩ := hgrid X hX
  obtain ⟨y, hy, rfl⟩ := hgrid Y hY
  obtain ⟨ch, hch, hxch⟩ := hcov x hx
  have hmem : (decA n x, decA n y, p) ∈ testsOf n cls ps ch.1 := by
    simp only [testsOf, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨x, hxch, y, ⟨hy, hcls _ _ hC⟩, p, hp, rfl⟩
  obtain ⟨i, hi⟩ := allOK_mem ds dds tab _ ch.2 (hall ch hch) _ hmem
  exact noviol_of_testOK W hW ds dds hds hdds tab _ _ p i hi

/-! ### Direction "condition fails ⟹ violation" -/

/-- indicator act of a bitmask. -/
def indM (n a : ℕ) : Fin n → ℤ := fun i => if a.testBit i.val then 1 else 0

theorem indM_mem (a : ℕ) : indM n a ∈ actGrid n := by
  simp only [actGrid, Fintype.mem_piFinset, indM]
  intro i; split_ifs <;> simp

/-- the kernel check behind DS-failures: for disjoint masks `a, b`, the test `(1_A, 1_B, 1/2)` measures
`3 (W(A ∪ B) - W A - W B + W ∅)`. -/
def dsWitOK (n : ℕ) : Bool :=
  (List.range (2 ^ n)).all (fun a => (List.range (2 ^ n)).all (fun b =>
    !(decide (a &&& b = 0)) ||
      (tvGood n (zAct (indM n a) (indM n b) 3 3) &&
        decide (wt (ellT (indM n a) (indM n b) 3 3) + 12 < 2 ^ 16) &&
        decide (pkT (ellT (indM n a) (indM n b) 3 3) = pkT [(3, a ||| b), (-3, a), (-3, b), (3, 0)]))))

/-- the same for DDS-failures: for `a ∪ b = Ω`, `3 (W Ω + W(A ∩ B) - W A - W B)`. -/
def ddsWitOK (n : ℕ) : Bool :=
  (List.range (2 ^ n)).all (fun a => (List.range (2 ^ n)).all (fun b =>
    !(decide (a ||| b = 2 ^ n - 1)) ||
      (tvGood n (zAct (indM n a) (indM n b) 3 3) &&
        decide (wt (ellT (indM n a) (indM n b) 3 3) + 12 < 2 ^ 16) &&
        decide (pkT (ellT (indM n a) (indM n b) 3 3) =
          pkT [(3, 2 ^ n - 1), (3, a &&& b), (-3, a), (-3, b)]))))

theorem and_eq_zero_of_disjoint {a b : ℕ} (ha : a < 2 ^ n) (hd : Disjoint (setOf n a) (setOf n b)) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < n
  · cases ha' : a.testBit i
    · simp
    · have hmem : (⟨i, hi⟩ : Fin n) ∈ setOf n a := mem_setOf.2 ha'
      have := Finset.disjoint_left.1 hd hmem
      rw [mem_setOf] at this
      simpa using this
  · push_neg at hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hi))]
    simp

theorem or_eq_full_of_union {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hu : setOf n a ∪ setOf n b = Finset.univ) : a ||| b = 2 ^ n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · have := Finset.ext_iff.1 hu ⟨i, hi⟩
    simp only [Finset.mem_union, mem_setOf, Finset.mem_univ, iff_true] at this
    simp only [hi, decide_true]
    rcases this with h | h <;> simp [h]
  · push_neg at hi
    have hl : ∀ c < 2 ^ n, c.testBit i = false := fun c hc =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hi))
    rw [hl a ha, hl b hb]; simp; omega

theorem indM_Tmin {a b : ℕ} (h : a &&& b = 0) : Tmin (indM n a) (indM n b) := by
  intro ω
  have := congrArg (fun x => x.testBit ω.val) h
  simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at this
  rcases this with h1 | h1
  · left; intro v; simp only [indM, h1, Bool.false_eq_true, if_false]; split_ifs <;> norm_num
  · right; intro v; simp only [indM, h1, Bool.false_eq_true, if_false]; split_ifs <;> norm_num

theorem indM_Tmax {a b : ℕ} (h : a ||| b = 2 ^ n - 1) : Tmax (indM n a) (indM n b) := by
  intro ω
  have := congrArg (fun x => x.testBit ω.val) h
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, ω.2, decide_true, Bool.or_eq_true] at this
  rcases this with h1 | h1
  · left; intro v; simp only [indM, h1, if_true]; split_ifs <;> norm_num
  · right; intro v; simp only [indM, h1, if_true]; split_ifs <;> norm_num

theorem viol_of_notDS (alphas : Finset ℚ) (hal : (1 / 2 : ℚ) ∈ alphas) (hk : dsWitOK n = true)
    (W : Finset (Fin n) → ℚ) (hW : IsCapacity W) (h : ¬ DS W) : viol Tmin alphas W := by
  simp only [DS, not_forall, not_le] at h
  obtain ⟨A, B, hAB, hlt⟩ := h
  obtain ⟨a, ha, rfl⟩ := exists_mask A
  obtain ⟨b, hb, rfl⟩ := exists_mask B
  have hab := and_eq_zero_of_disjoint ha hAB
  simp only [dsWitOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases hk a ha b hb with hk | ⟨⟨htv, hw⟩, hpk⟩
  · exact absurd hab hk
  refine ⟨indM n a, indM_mem a, indM n b, indM_mem b, indM_Tmin hab, 1 / 2, hal, ?_⟩
  have hcore := core W (indM n a) (indM n b) 3 3 rfl (tv_of_good W hW _ htv)
  have hm : masksLT n [((3 : ℤ), a ||| b), (-3, a), (-3, b), (3, 0)] = true := by
    simp [masksLT, ha, hb, Nat.or_lt_two_pow ha hb, Nat.two_pow_pos]
  rw [pack_ev _ _ (masksLT_ellT _ _ 3 3) hm (by simpa [wt] using hw) hpk] at hcore
  simp only [evT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, setOf_or, setOf_zero,
    hW.1] at hcore
  unfold violates
  have e : ((3 : ℕ) : ℚ) / 6 = 1 / 2 := by norm_num
  rw [e] at hcore
  push_cast at hcore
  linarith

theorem viol_of_notDDS (alphas : Finset ℚ) (hal : (1 / 2 : ℚ) ∈ alphas) (hk : ddsWitOK n = true)
    (W : Finset (Fin n) → ℚ) (hW : IsCapacity W) (h : ¬ DDS W) : viol Tmax alphas W := by
  simp only [DDS, not_forall, not_le] at h
  obtain ⟨E, F, hEF, hlt⟩ := h
  obtain ⟨a, ha, rfl⟩ := exists_mask E
  obtain ⟨b, hb, rfl⟩ := exists_mask F
  have hab := or_eq_full_of_union ha hb hEF
  simp only [ddsWitOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases hk a ha b hb with hk | ⟨⟨htv, hw⟩, hpk⟩
  · exact absurd hab hk
  refine ⟨indM n a, indM_mem a, indM n b, indM_mem b, indM_Tmax hab, 1 / 2, hal, ?_⟩
  have hcore := core W (indM n a) (indM n b) 3 3 rfl (tv_of_good W hW _ htv)
  have hm : masksLT n [((3 : ℤ), 2 ^ n - 1), (3, a &&& b), (-3, a), (-3, b)] = true := by
    simp [masksLT, ha, hb, Nat.two_pow_pos, lt_of_le_of_lt Nat.and_le_left ha]
  rw [pack_ev _ _ (masksLT_ellT _ _ 3 3) hm (by simpa [wt] using hw) hpk] at hcore
  simp only [evT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, setOf_and, setOf_full,
    hW.2.1] at hcore
  unfold violates
  have e : ((3 : ℕ) : ℚ) / 6 = 1 / 2 := by norm_num
  rw [e] at hcore
  push_cast at hcore
  linarith

theorem viol_mono {C C' : (Fin n → ℤ) → (Fin n → ℤ) → Prop} (h : ∀ X Y, C X Y → C' X Y)
    (alphas : Finset ℚ) (W : Finset (Fin n) → ℚ) : viol C alphas W → viol C' alphas W := by
  rintro ⟨X, hX, Y, hY, hC, α, hα, hv⟩
  exact ⟨X, hX, Y, hY, h X Y hC, α, hα, hv⟩

/-! ### The four equivalences from the kernel checks -/

/-- **No mismatch**, generic form: given the passing kernel checks for `T_min`, `T_max` and the AC pairs
outside `T_min ∪ T_max`, and the two witness checks, for every capacity `W` the finite test agrees with
the characterisation for the four classes. -/
theorem no_mismatch (alphas : Finset ℚ) (ps : List ℕ) (hal : (1 / 2 : ℚ) ∈ alphas)
    (hps : ∀ α ∈ alphas, ∃ p ∈ ps, α = (p : ℚ) / 6)
    (hgrid : ∀ X ∈ actGrid n, ∃ x < 3 ^ n, decA n x = X)
    (tab1 tab2 tab3 : List Cert) (c1 c2 c3 : List (List ℕ × List ℕ))
    (v1 : ∀ x < 3 ^ n, ∃ ch ∈ c1, x ∈ ch.1) (v2 : ∀ x < 3 ^ n, ∃ ch ∈ c2, x ∈ ch.1)
    (v3 : ∀ x < 3 ^ n, ∃ ch ∈ c3, x ∈ ch.1)
    (k1 : ∀ ch ∈ c1, allOK n true false tab1 (testsOf n tminF ps ch.1) ch.2 = true)
    (k2 : ∀ ch ∈ c2, allOK n false true tab2 (testsOf n tmaxF ps ch.1) ch.2 = true)
    (k3 : ∀ ch ∈ c3, allOK n true true tab3
      (testsOf n (fun X Y => acF X Y && !(tminF X Y || tmaxF X Y)) ps ch.1) ch.2 = true)
    (k4 : dsWitOK n = true) (k5 : ddsWitOK n = true)
    (W : Finset (Fin n) → ℚ) (hW : IsCapacity W) :
    (viol Tmin alphas W ↔ ¬ DS W) ∧ (viol Tmax alphas W ↔ ¬ DDS W) ∧
      (viol TUnion alphas W ↔ ¬ (DS W ∧ DDS W)) ∧ (viol AC alphas W ↔ ¬ (DS W ∧ DDS W)) := by
  have A1 : DS W → ∀ X ∈ actGrid n, ∀ Y ∈ actGrid n, Tmin X Y → ∀ α ∈ alphas, ¬ violates W X Y α := by
    intro hds X hX Y hY hC α hα
    obtain ⟨p, hp, rfl⟩ := hps α hα
    exact noViol true false tab1 tminF Tmin ps c1 (fun X Y h => (tminF_iff X Y).2 h) hgrid v1 k1 W hW
      (fun _ => hds) (fun h => absurd h (by simp)) X hX Y hY hC p hp
  have A2 : DDS W → ∀ X ∈ actGrid n, ∀ Y ∈ actGrid n, Tmax X Y → ∀ α ∈ alphas, ¬ violates W X Y α := by
    intro hdds X hX Y hY hC α hα
    obtain ⟨p, hp, rfl⟩ := hps α hα
    exact noViol false true tab2 tmaxF Tmax ps c2 (fun X Y h => (tmaxF_iff X Y).2 h) hgrid v2 k2 W hW
      (fun h => absurd h (by simp)) (fun _ => hdds) X hX Y hY hC p hp
  have A3 : DS W → DDS W → ∀ X ∈ actGrid n, ∀ Y ∈ actGrid n, AC X Y → ¬ TUnion X Y →
      ∀ α ∈ alphas, ¬ violates W X Y α := by
    intro hds hdds X hX Y hY hC hU α hα
    obtain ⟨p, hp, rfl⟩ := hps α hα
    refine noViol true true tab3 _ (fun X Y => AC X Y ∧ ¬ TUnion X Y) ps c3 ?_ hgrid v3 k3 W hW
      (fun _ => hds) (fun _ => hdds) X hX Y hY ⟨hC, hU⟩ p hp
    intro X Y ⟨h1, h2⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
    refine ⟨(acF_iff X Y).2 h1, ?_, ?_⟩
    · by_contra h; exact h2 (Or.inl ((tminF_iff X Y).1 (by simpa using h)))
    · by_contra h; exact h2 (Or.inr ((tmaxF_iff X Y).1 (by simpa using h)))
  have B1 := viol_of_notDS alphas hal k4 W hW
  have B2 := viol_of_notDDS alphas hal k5 W hW
  refine ⟨⟨?_, B1⟩, ⟨?_, B2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨X, hX, Y, hY, hC, α, hα, hv⟩ hds; exact A1 hds X hX Y hY hC α hα hv
  · rintro ⟨X, hX, Y, hY, hC, α, hα, hv⟩ hdds; exact A2 hdds X hX Y hY hC α hα hv
  · rintro ⟨X, hX, Y, hY, hC, α, hα, hv⟩ ⟨hds, hdds⟩
    rcases hC with hC | hC
    · exact A1 hds X hX Y hY hC α hα hv
    · exact A2 hdds X hX Y hY hC α hα hv
  · intro h
    by_cases hds : DS W
    · have hdds : ¬ DDS W := fun h' => h ⟨hds, h'⟩
      exact viol_mono (fun X Y h => Or.inr h) alphas W (B2 hdds)
    · exact viol_mono (fun X Y h => Or.inl h) alphas W (B1 hds)
  · rintro ⟨X, hX, Y, hY, hC, α, hα, hv⟩ ⟨hds, hdds⟩
    by_cases hU : TUnion X Y
    · rcases hU with hU | hU
      · exact A1 hds X hX Y hY hU α hα hv
      · exact A2 hdds X hX Y hY hU α hα hv
    · exact A3 hds hdds X hX Y hY hC hU α hα hv
  · intro h
    by_cases hds : DS W
    · have hdds : ¬ DDS W := fun h' => h ⟨hds, h'⟩
      exact viol_mono (fun X Y h => TUnion_AC (Or.inr h)) alphas W (B2 hdds)
    · exact viol_mono (fun X Y h => TUnion_AC (Or.inl h)) alphas W (B1 hds)

end RduEv
