/-
rdu wave 2.  CLAIM rdu:winst (Theorem, explicit pairs for k <= 7).
In words: for each k in {3,..,7} there are a PL utility u_k on [0,1] with 2k-1 pieces and rational
data, a right-continuous step weighting h_k with k+1 jumps, the last at 1, and a lottery with k+1
values such that (u_k,h_k) is k-WRA and gap_{h_k}(X) > 0.  Consequently no k <= 7 is universal.
THIS FILE: k = 7 (`LPB1.W7.pair`, `W7.pieces`) and `LPB1.no_universal_le_7`, which with
k = 7 alone gives "no k <= 7 is universal".  k = 3..6 are in rduwinst.lean.
Definitions against the document (APPROACH/claims/rdu.tex, "Definitions" of rdu:sub0 and rdu:sub1):
  * `Lottery` (finite set of values with positive masses summing to 1), `X.InI a b`, `X.S t = P(X>=t)`,
    `X.Sgt t = P(X>t)`, `X.mean`, `V u h X = sum_x [h(S x) - h(Sgt x)] u x`, `gap u h X = V - u(E X)`,
    `WRA a b u h`, `kWRA k a b u h`, `IsUtility a b u` (continuous, strictly increasing on [a,b]),
    `IsWeighting h` (non-decreasing [0,1] -> [0,1], h 0 = 0, h 1 = 1): shared definitions of LP-B1
    (the bridge theorems `V_eq_credit`, `V_ofCredit` below show V is the indexed formula of the text).
  * `Cert.Inst`: the integer data of a pair.  `I.u = plOf ...` is the piecewise-linear interpolation of
    the knots (C_i/Dc, U_i/Du); `I.h s = sum_{i : level i <= s} jump i` is the right-continuous step
    weighting (`jump i = g_i/Dg`, `level i = sum_{j>=i} Delta_j/Dp`; `Inst.rightCont`), with
    `Inst.J = number of jumps`, the largest level being 1.  The list `rem` stores (g, Delta) in
    increasing order of the values of the bad lottery, i.e. in decreasing order of the jump points.
Proof of k-WRA (a different route from the text, which enumerates the set E_k of Lemma rdu:red):
  for a lottery with at most k values, V_h = sum_j gamma_j u(z_j) with z_j the quantiles
  (`V_step`), E X >= sum_j (tau_j - tau_{j-1}) z_j (`mean_quant`), and two adjacent z_j coincide
  (`Inst.kWRA_of`).  Each of the k merged problems is a maximum over a compact set of ordered
  vectors; a maximiser of largest norm has all coordinates at knots except at most one block, whose
  mean is then a convex kink (`Cert.check_sound`).  These finitely many cases are checked by the
  kernel (`decide +kernel`, natural-number arithmetic; no native_decide).  The data were parsed from
  APPROACH/proofs/rdu.tex by script (gen/data.py), which also re-checked the printed gaps.
Differences from the document: none in the statement.
-/
import Mathlib

open Finset

namespace LPB1

/-! ## Definitions -/

/-- A finite lottery: a finite set of values `supp`, each with a positive mass `p x`,
total mass `1`.  (CREDIT partB l.17: values `x_1 < ... < x_n`, masses `p_i > 0`.) -/
structure Lottery where
  supp : Finset ℝ
  p : ℝ → ℝ
  pos : ∀ x ∈ supp, 0 < p x
  total : ∑ x ∈ supp, p x = 1

namespace Lottery

variable (X : Lottery)

/-- `S t = P(X ≥ t)`.  At a value `x_i` this is the level `S_i` of CREDIT. -/
noncomputable def S (t : ℝ) : ℝ := ∑ x ∈ X.supp.filter (fun x => t ≤ x), X.p x

/-- `Sgt t = P(X > t)`.  At a value `x_i` this is `S_{i+1}` (and `S_{n+1} = 0` at `x_n`). -/
noncomputable def Sgt (t : ℝ) : ℝ := ∑ x ∈ X.supp.filter (fun x => t < x), X.p x

/-- `E X`. -/
noncomputable def mean : ℝ := ∑ x ∈ X.supp, X.p x * x

/-- All values lie in `I = [a,b]`. -/
def InI (a b : ℝ) : Prop := ∀ x ∈ X.supp, x ∈ Set.Icc a b

/-- Predecessor of `t` in the support (the largest value `< t`); `t` itself if there is none. -/
noncomputable def prev (t : ℝ) : ℝ :=
  if hne : (X.supp.filter (fun x => x < t)).Nonempty then
    (X.supp.filter (fun x => x < t)).max' hne else t

/-- Law of `f(X)` (push-forward). -/
noncomputable def map (f : ℝ → ℝ) : Lottery where
  supp := X.supp.image f
  p := fun y => ∑ x ∈ X.supp.filter (fun x => f x = y), X.p x
  pos := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    apply Finset.sum_pos
    · intro z hz; exact X.pos z (Finset.mem_filter.1 hz).1
    · exact ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  total := by
    rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx)]
    exact X.total

end Lottery

/-- Rank-dependent utility, weighting applied to survival levels (CREDIT partB l.17):
`V_h(X) = Σ_i [h(S_i) - h(S_{i+1})] u(x_i)`, written with `S_i = P(X ≥ x_i)`,
`S_{i+1} = P(X > x_i)`. -/
noncomputable def V (u h : ℝ → ℝ) (X : Lottery) : ℝ :=
  ∑ x ∈ X.supp, (h (X.S x) - h (X.Sgt x)) * u x

/-- `gap_h(X) = V_h(X) - u(E X)`. -/
noncomputable def gap (u h : ℝ → ℝ) (X : Lottery) : ℝ := V u h X - u X.mean

/-- A utility on `I = [a,b]`: continuous and strictly increasing. -/
def IsUtility (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc a b) ∧ StrictMonoOn u (Set.Icc a b)

/-- A weighting: non-decreasing `[0,1] → [0,1]` with `h 0 = 0`, `h 1 = 1`. -/
def IsWeighting (h : ℝ → ℝ) : Prop :=
  MonotoneOn h (Set.Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧ Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1)

/-- Weak risk aversion on `I = [a,b]`. -/
def WRA (a b : ℝ) (u h : ℝ → ℝ) : Prop :=
  ∀ X : Lottery, X.InI a b → gap u h X ≤ 0

/-- `k`-WRA: gap `≤ 0` for every lottery in `I` with at most `k` values. -/
def kWRA (k : ℕ) (a b : ℝ) (u h : ℝ → ℝ) : Prop :=
  ∀ X : Lottery, X.InI a b → X.supp.card ≤ k → gap u h X ≤ 0

/-! ## Basic facts -/

namespace Lottery

variable (X : Lottery)

lemma supp_nonempty : X.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := X.total
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

lemma p_nonneg {x : ℝ} (hx : x ∈ X.supp) : 0 ≤ X.p x := (X.pos x hx).le

lemma sum_filter_nonneg (P : ℝ → Prop) [DecidablePred P] :
    0 ≤ ∑ x ∈ X.supp.filter P, X.p x :=
  Finset.sum_nonneg (fun x hx => X.p_nonneg (Finset.mem_filter.1 hx).1)

lemma sum_filter_le_one (P : ℝ → Prop) [DecidablePred P] :
    ∑ x ∈ X.supp.filter P, X.p x ≤ 1 := by
  rw [← X.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ hx _ => X.p_nonneg hx)

lemma S_nonneg (t : ℝ) : 0 ≤ X.S t := X.sum_filter_nonneg _
lemma Sgt_nonneg (t : ℝ) : 0 ≤ X.Sgt t := X.sum_filter_nonneg _
lemma S_le_one (t : ℝ) : X.S t ≤ 1 := X.sum_filter_le_one _
lemma Sgt_le_one (t : ℝ) : X.Sgt t ≤ 1 := X.sum_filter_le_one _
lemma S_mem (t : ℝ) : X.S t ∈ Set.Icc (0:ℝ) 1 := ⟨X.S_nonneg t, X.S_le_one t⟩
lemma Sgt_mem (t : ℝ) : X.Sgt t ∈ Set.Icc (0:ℝ) 1 := ⟨X.Sgt_nonneg t, X.Sgt_le_one t⟩

/-- Monotonicity of sums over filters with nested predicates. -/
lemma sum_filter_mono {P Q : ℝ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x ∈ X.supp, P x → Q x) :
    ∑ x ∈ X.supp.filter P, X.p x ≤ ∑ x ∈ X.supp.filter Q, X.p x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hPQ x hx.1 hx.2⟩
  · intro x hx _
    exact X.p_nonneg (Finset.mem_filter.1 hx).1

lemma Sgt_le_S (t : ℝ) : X.Sgt t ≤ X.S t :=
  X.sum_filter_mono (fun _ _ h => h.le)

lemma S_antitone {t t' : ℝ} (h : t ≤ t') : X.S t' ≤ X.S t :=
  X.sum_filter_mono (fun _ _ hx => le_trans h hx)

lemma Sgt_antitone {t t' : ℝ} (h : t ≤ t') : X.Sgt t' ≤ X.Sgt t :=
  X.sum_filter_mono (fun _ _ hx => lt_of_le_of_lt h hx)

lemma S_le_Sgt_of_lt {t t' : ℝ} (h : t < t') : X.S t' ≤ X.Sgt t :=
  X.sum_filter_mono (fun _ _ hx => lt_of_lt_of_le h hx)

/-- `S x - Sgt x = p x` on the support. -/
lemma S_sub_Sgt {x : ℝ} (hx : x ∈ X.supp) : X.S x - X.Sgt x = X.p x := by
  unfold S Sgt
  have hfilt : X.supp.filter (fun y => x ≤ y) = insert x (X.supp.filter (fun y => x < y)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hy, hxy⟩
      rcases eq_or_lt_of_le hxy with h | h
      · left; exact h.symm
      · right; exact ⟨hy, h⟩
    · rintro (rfl | ⟨hy, h⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hy, h.le⟩
  rw [hfilt, Finset.sum_insert (by simp)]
  ring

/-- Off the support, `S t = Sgt t`. -/
lemma S_eq_Sgt_of_not_mem {t : ℝ} (ht : t ∉ X.supp) : X.S t = X.Sgt t := by
  unfold S Sgt
  congr 1
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, lt_of_le_of_ne h ?_⟩
    rintro rfl; exact ht hy
  · rintro ⟨hy, h⟩; exact ⟨hy, h.le⟩

/-- If no value lies in `(t, z)` and `t < z`, then `P(X > t) = P(X ≥ z)`. -/
lemma Sgt_eq_S_of_gap {t z : ℝ} (htz : t < z) (hgap : ∀ w ∈ X.supp, t < w → z ≤ w) :
    X.Sgt t = X.S z := by
  unfold S Sgt
  congr 1
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩; exact ⟨hy, hgap y hy h⟩
  · rintro ⟨hy, h⟩; exact ⟨hy, lt_of_lt_of_le htz h⟩

lemma S_eq_one_of_le {t : ℝ} (ht : ∀ x ∈ X.supp, t ≤ x) : X.S t = 1 := by
  unfold S
  rw [Finset.filter_true_of_mem ht]
  exact X.total

lemma Sgt_eq_zero_of_ge {t : ℝ} (ht : ∀ x ∈ X.supp, x ≤ t) : X.Sgt t = 0 := by
  unfold Sgt
  rw [Finset.filter_false_of_mem (fun x hx => not_lt.2 (ht x hx))]
  simp

lemma Sgt_eq_one_of_lt {t : ℝ} (ht : ∀ x ∈ X.supp, t < x) : X.Sgt t = 1 := by
  unfold Sgt
  rw [Finset.filter_true_of_mem ht]
  exact X.total

/-! ### Tail telescoping -/

/-- `Σ_{x > t} [H(S x) - H(Sgt x)] = H(P(X>t)) - H(0)`, for any function `H`. -/
lemma tail_gt (H : ℝ → ℝ) (t : ℝ) :
    ∑ x ∈ X.supp.filter (fun x => t < x), (H (X.S x) - H (X.Sgt x)) = H (X.Sgt t) - H 0 := by
  suffices key : ∀ n : ℕ, ∀ t : ℝ, (X.supp.filter (fun x => t < x)).card = n →
      ∑ x ∈ X.supp.filter (fun x => t < x), (H (X.S x) - H (X.Sgt x)) = H (X.Sgt t) - H 0 from
    key _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hcard
    by_cases hne : (X.supp.filter (fun x => t < x)).Nonempty
    · set F := X.supp.filter (fun x => t < x) with hF
      set z := F.min' hne with hz
      have hzF : z ∈ F := Finset.min'_mem F hne
      have hzsupp : z ∈ X.supp := (Finset.mem_filter.1 hzF).1
      have htz : t < z := (Finset.mem_filter.1 hzF).2
      have hzmin : ∀ w ∈ X.supp, t < w → z ≤ w := fun w hw htw =>
        Finset.min'_le F w (Finset.mem_filter.2 ⟨hw, htw⟩)
      have hsplit : F = insert z (X.supp.filter (fun x => z < x)) := by
        ext w
        simp only [hF, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hw, htw⟩
          rcases eq_or_lt_of_le (hzmin w hw htw) with h | h
          · left; exact h.symm
          · right; exact ⟨hw, h⟩
        · rintro (rfl | ⟨hw, h⟩)
          · exact ⟨hzsupp, htz⟩
          · exact ⟨hw, lt_trans htz h⟩
      have hznot : z ∉ X.supp.filter (fun x => z < x) := by simp
      have hcard' : (X.supp.filter (fun x => z < x)).card < n := by
        rw [← hcard, hsplit, Finset.card_insert_of_notMem hznot]
        omega
      rw [hsplit, Finset.sum_insert hznot, ih _ hcard' z rfl, X.Sgt_eq_S_of_gap htz hzmin]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : X.Sgt t = 0 := by unfold Sgt; rw [hne, Finset.sum_empty]
      rw [hne, Finset.sum_empty, h0]
      ring

/-- `Σ_{x ≥ t} [H(S x) - H(Sgt x)] = H(P(X≥t)) - H(0)`. -/
lemma tail_ge (H : ℝ → ℝ) (t : ℝ) :
    ∑ x ∈ X.supp.filter (fun x => t ≤ x), (H (X.S x) - H (X.Sgt x)) = H (X.S t) - H 0 := by
  by_cases ht : t ∈ X.supp
  · have hfilt : X.supp.filter (fun y => t ≤ y) = insert t (X.supp.filter (fun y => t < y)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hxy⟩
        rcases eq_or_lt_of_le hxy with h | h
        · left; exact h.symm
        · right; exact ⟨hy, h⟩
      · rintro (rfl | ⟨hy, h⟩)
        · exact ⟨ht, le_rfl⟩
        · exact ⟨hy, h.le⟩
    rw [hfilt, Finset.sum_insert (by simp), X.tail_gt H t]
    ring
  · have hfilt : X.supp.filter (fun y => t ≤ y) = X.supp.filter (fun y => t < y) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hy, h⟩
        refine ⟨hy, lt_of_le_of_ne h ?_⟩
        rintro rfl; exact ht hy
      · rintro ⟨hy, h⟩; exact ⟨hy, h.le⟩
    rw [hfilt, X.tail_gt H t, X.S_eq_Sgt_of_not_mem ht]

/-- The rank weights sum to `H 1 - H 0`. -/
lemma sum_rank (H : ℝ → ℝ) :
    ∑ x ∈ X.supp, (H (X.S x) - H (X.Sgt x)) = H 1 - H 0 := by
  set t := X.supp.min' X.supp_nonempty - 1
  have ht : ∀ x ∈ X.supp, t < x := fun x hx => by
    have := Finset.min'_le X.supp x hx
    simp only [t]; linarith
  have := X.tail_gt H t
  rwa [Finset.filter_true_of_mem ht, X.Sgt_eq_one_of_lt ht] at this


/-! ### Push-forward -/

lemma map_supp (f : ℝ → ℝ) : (X.map f).supp = X.supp.image f := rfl

lemma map_p (f : ℝ → ℝ) (y : ℝ) :
    (X.map f).p y = ∑ x ∈ X.supp.filter (fun x => f x = y), X.p x := rfl

/-- Sums over a filter of the push-forward, pulled back. -/
lemma map_sum_filter (f : ℝ → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    ∑ y ∈ (X.map f).supp.filter P, (X.map f).p y = ∑ x ∈ X.supp.filter (fun x => P (f x)), X.p x := by
  rw [map_supp]
  simp only [map_p]
  rw [← Finset.sum_fiberwise_of_maps_to (s := X.supp.filter (fun x => P (f x)))
    (t := (X.supp.image f).filter P) (g := f)]
  · apply Finset.sum_congr rfl
    intro y hy
    have hPy : P y := (Finset.mem_filter.1 hy).2
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hfx⟩; exact ⟨⟨hx, hfx ▸ hPy⟩, hfx⟩
    · rintro ⟨⟨hx, _⟩, hfx⟩; exact ⟨hx, hfx⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_image_of_mem f hx.1, hx.2⟩

lemma map_S (f : ℝ → ℝ) (y : ℝ) :
    (X.map f).S y = ∑ x ∈ X.supp.filter (fun x => y ≤ f x), X.p x :=
  X.map_sum_filter f (fun z => y ≤ z)

lemma map_Sgt (f : ℝ → ℝ) (y : ℝ) :
    (X.map f).Sgt y = ∑ x ∈ X.supp.filter (fun x => y < f x), X.p x :=
  X.map_sum_filter f (fun z => y < z)

/-- Sum of a function of the value against the push-forward masses. -/
lemma map_sum_mul (f : ℝ → ℝ) (g : ℝ → ℝ) :
    ∑ y ∈ (X.map f).supp, (X.map f).p y * g y = ∑ x ∈ X.supp, X.p x * g (f x) := by
  rw [map_supp]
  simp only [map_p, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := X.supp) (t := X.supp.image f) (g := f)
    (fun x hx => Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.1 hx).2]

lemma map_mean (f : ℝ → ℝ) : (X.map f).mean = ∑ x ∈ X.supp, X.p x * f x :=
  X.map_sum_mul f id

lemma map_card_le (f : ℝ → ℝ) : (X.map f).supp.card ≤ X.supp.card := Finset.card_image_le

lemma map_InI {a b : ℝ} (f : ℝ → ℝ) (hf : ∀ x ∈ X.supp, f x ∈ Set.Icc a b) :
    (X.map f).InI a b := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact hf x hx

/-- **Transport lemma** (CREDIT/H8-note Lemma "layer form on a weakly ordered list", in
push-forward form): if `f` is monotone on the support, then
`V_h(f(X)) = Σ_x [h(S x) - h(Sgt x)] u(f x)`, for arbitrary functions `u`, `h`. -/
lemma V_map (u h f : ℝ → ℝ) (hf : MonotoneOn f X.supp) :
    V u h (X.map f) = ∑ x ∈ X.supp, (h (X.S x) - h (X.Sgt x)) * u (f x) := by
  unfold V
  rw [map_supp]
  rw [← Finset.sum_fiberwise_of_maps_to (s := X.supp) (t := X.supp.image f) (g := f)
    (fun x hx => Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro y hy
  have hfib : ∀ x ∈ X.supp.filter (fun x => f x = y),
      (h (X.S x) - h (X.Sgt x)) * u (f x) = (h (X.S x) - h (X.Sgt x)) * u y := by
    intro x hx; rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul]
  congr 1
  -- the fibre
  set B := X.supp.filter (fun x => f x = y) with hB
  have hBne : B.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  set lo := B.min' hBne
  set hi := B.max' hBne
  have hloB : lo ∈ B := Finset.min'_mem B hBne
  have hhiB : hi ∈ B := Finset.max'_mem B hBne
  have hlo : lo ∈ X.supp ∧ f lo = y := Finset.mem_filter.1 hloB
  have hhi : hi ∈ X.supp ∧ f hi = y := Finset.mem_filter.1 hhiB
  have hge : ∀ x ∈ X.supp, (y ≤ f x ↔ lo ≤ x) := by
    intro x hx
    constructor
    · intro hyx
      by_contra hlt
      push Not at hlt
      have h1 : f x ≤ f lo := hf hx hlo.1 hlt.le
      have hfx : f x = y := le_antisymm (hlo.2 ▸ h1) hyx
      have := Finset.min'_le B x (Finset.mem_filter.2 ⟨hx, hfx⟩)
      exact absurd this (not_le.2 hlt)
    · intro hlox
      rw [← hlo.2]; exact hf hlo.1 hx hlox
  have hgt : ∀ x ∈ X.supp, (y < f x ↔ hi < x) := by
    intro x hx
    constructor
    · intro hyx
      by_contra hle
      push Not at hle
      have h1 : f x ≤ f hi := hf hx hhi.1 hle
      rw [hhi.2] at h1
      exact absurd hyx (not_lt.2 h1)
    · intro hhix
      have h1 : f hi ≤ f x := hf hhi.1 hx hhix.le
      rw [hhi.2] at h1
      rcases eq_or_lt_of_le h1 with h | h
      · have := Finset.le_max' B x (Finset.mem_filter.2 ⟨hx, h.symm⟩)
        exact absurd this (not_le.2 hhix)
      · exact h
  have hS : (X.map f).S y = X.S lo := by
    rw [map_S]; unfold S
    congr 1; ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, (hge x hx).1 h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, (hge x hx).2 h⟩
  have hSgt : (X.map f).Sgt y = X.Sgt hi := by
    rw [map_Sgt]; unfold Sgt
    congr 1; ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, (hgt x hx).1 h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, (hgt x hx).2 h⟩
  rw [hS, hSgt]
  -- split the tail `x ≥ lo` into the fibre and the tail `x > hi`
  have hsplit := Finset.sum_filter_add_sum_filter_not (X.supp.filter (fun x => lo ≤ x))
    (fun x => hi < x) (fun x => h (X.S x) - h (X.Sgt x))
  rw [X.tail_ge h lo] at hsplit
  simp only [Finset.filter_filter] at hsplit
  have e1 : X.supp.filter (fun x => lo ≤ x ∧ hi < x) = X.supp.filter (fun x => hi < x) := by
    ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, _, h⟩; exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, le_trans (Finset.min'_le B hi hhiB) h.le, h⟩
  have e2 : X.supp.filter (fun x => lo ≤ x ∧ ¬ hi < x) = B := by
    ext x; simp only [Finset.mem_filter, hB]
    constructor
    · rintro ⟨hx, hlox, hxhi⟩
      push Not at hxhi
      refine ⟨hx, le_antisymm ?_ ?_⟩
      · rw [← hhi.2]; exact hf hx hhi.1 hxhi
      · rw [← hlo.2]; exact hf hlo.1 hx hlox
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, Finset.min'_le B x (Finset.mem_filter.2 ⟨hx, hfx⟩),
        not_lt.2 (Finset.le_max' B x (Finset.mem_filter.2 ⟨hx, hfx⟩))⟩
  rw [e1, e2, X.tail_gt h hi] at hsplit
  linarith

/-! ### Layer form -/

lemma prev_eq_of_gap {t z : ℝ} (ht : t ∈ X.supp) (htz : t < z)
    (hgap : ∀ w ∈ X.supp, t < w → z ≤ w) : X.prev z = t := by
  unfold prev
  have hne : (X.supp.filter (fun x => x < z)).Nonempty := ⟨t, Finset.mem_filter.2 ⟨ht, htz⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  apply le_antisymm
  · apply Finset.max'_le
    intro w hw
    rw [Finset.mem_filter] at hw
    by_contra h
    push Not at h
    exact absurd (hgap w hw.1 h) (not_le.2 hw.2)
  · exact Finset.le_max' _ t (Finset.mem_filter.2 ⟨ht, htz⟩)

lemma prev_le (t : ℝ) : X.prev t ≤ t := by
  unfold prev
  split_ifs with hne
  · have := Finset.max'_mem _ hne
    exact (Finset.mem_filter.1 this).2.le
  · exact le_rfl

lemma prev_mem_or_eq (t : ℝ) : X.prev t ∈ X.supp ∨ X.prev t = t := by
  unfold prev
  split_ifs with hne
  · left; exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).1
  · right; rfl

/-- Top value `x_n`. -/
noncomputable def top : ℝ := X.supp.max' X.supp_nonempty
/-- Bottom value `x_1`. -/
noncomputable def bot : ℝ := X.supp.min' X.supp_nonempty

lemma le_top {x : ℝ} (hx : x ∈ X.supp) : x ≤ X.top := Finset.le_max' _ x hx
lemma bot_le {x : ℝ} (hx : x ∈ X.supp) : X.bot ≤ x := Finset.min'_le _ x hx
lemma top_mem : X.top ∈ X.supp := Finset.max'_mem _ _
lemma bot_mem : X.bot ∈ X.supp := Finset.min'_mem _ _

/-- Partial layer form from a value `t` upward. -/
lemma layer_from (H φ : ℝ → ℝ) (t : ℝ) (ht : t ∈ X.supp) :
    ∑ x ∈ X.supp.filter (fun x => t ≤ x), (H (X.S x) - H (X.Sgt x)) * φ x =
      H (X.S t) * φ t - H 0 * φ X.top +
        ∑ x ∈ X.supp.filter (fun x => t < x), H (X.S x) * (φ x - φ (X.prev x)) := by
  suffices key : ∀ n : ℕ, ∀ t ∈ X.supp, (X.supp.filter (fun x => t < x)).card = n →
      ∑ x ∈ X.supp.filter (fun x => t ≤ x), (H (X.S x) - H (X.Sgt x)) * φ x =
      H (X.S t) * φ t - H 0 * φ X.top +
        ∑ x ∈ X.supp.filter (fun x => t < x), H (X.S x) * (φ x - φ (X.prev x)) from
    key _ t ht rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hcard
    have hfilt : X.supp.filter (fun y => t ≤ y) = insert t (X.supp.filter (fun y => t < y)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hxy⟩
        rcases eq_or_lt_of_le hxy with h | h
        · left; exact h.symm
        · right; exact ⟨hy, h⟩
      · rintro (rfl | ⟨hy, h⟩)
        · exact ⟨ht, le_rfl⟩
        · exact ⟨hy, h.le⟩
    rw [hfilt, Finset.sum_insert (by simp)]
    by_cases hne : (X.supp.filter (fun x => t < x)).Nonempty
    · set F := X.supp.filter (fun x => t < x) with hF
      set z := F.min' hne with hz
      have hzF : z ∈ F := Finset.min'_mem F hne
      have hzsupp : z ∈ X.supp := (Finset.mem_filter.1 hzF).1
      have htz : t < z := (Finset.mem_filter.1 hzF).2
      have hzmin : ∀ w ∈ X.supp, t < w → z ≤ w := fun w hw htw =>
        Finset.min'_le F w (Finset.mem_filter.2 ⟨hw, htw⟩)
      have hFz : F = X.supp.filter (fun x => z ≤ x) := by
        ext w
        simp only [hF, Finset.mem_filter]
        constructor
        · rintro ⟨hw, htw⟩; exact ⟨hw, hzmin w hw htw⟩
        · rintro ⟨hw, h⟩; exact ⟨hw, lt_of_lt_of_le htz h⟩
      have hsplit : F = insert z (X.supp.filter (fun x => z < x)) := by
        rw [hFz]
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hw, h⟩
          rcases eq_or_lt_of_le h with h | h
          · left; exact h.symm
          · right; exact ⟨hw, h⟩
        · rintro (rfl | ⟨hw, h⟩)
          · exact ⟨hzsupp, le_rfl⟩
          · exact ⟨hw, h.le⟩
      have hznot : z ∉ X.supp.filter (fun x => z < x) := by simp
      have hcard' : (X.supp.filter (fun x => z < x)).card < n := by
        rw [← hcard, hsplit, Finset.card_insert_of_notMem hznot]
        omega
      have IH := ih _ hcard' z hzsupp rfl
      have hprev : X.prev z = t := X.prev_eq_of_gap ht htz hzmin
      have hSgt : X.Sgt t = X.S z := X.Sgt_eq_S_of_gap htz hzmin
      -- rewrite the remaining sums
      have e1 : ∑ x ∈ F, (H (X.S x) - H (X.Sgt x)) * φ x =
          ∑ x ∈ X.supp.filter (fun x => z ≤ x), (H (X.S x) - H (X.Sgt x)) * φ x := by
        rw [hFz]
      rw [e1, IH, hsplit, Finset.sum_insert hznot, hprev, hSgt]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have htop : X.top = t := by
        apply le_antisymm _ (X.le_top ht)
        by_contra h
        push Not at h
        have : X.top ∈ X.supp.filter (fun x => t < x) := Finset.mem_filter.2 ⟨X.top_mem, h⟩
        rw [hne] at this
        exact absurd this (Finset.notMem_empty _)
      have h0 : X.Sgt t = 0 := by unfold Sgt; rw [hne, Finset.sum_empty]
      rw [hne, Finset.sum_empty, Finset.sum_empty, h0, htop]
      ring

/-- **Layer form**: `Σ_x [H(S x) - H(Sgt x)] φ(x) = H(1) φ(x_1) - H(0) φ(x_n)
+ Σ_{x > x_1} H(S x) (φ x - φ(prev x))`. -/
lemma layer (H φ : ℝ → ℝ) :
    ∑ x ∈ X.supp, (H (X.S x) - H (X.Sgt x)) * φ x =
      H 1 * φ X.bot - H 0 * φ X.top +
        ∑ x ∈ X.supp.filter (fun x => X.bot < x), H (X.S x) * (φ x - φ (X.prev x)) := by
  have h1 := X.layer_from H φ X.bot X.bot_mem
  have hall : X.supp.filter (fun x => X.bot ≤ x) = X.supp :=
    Finset.filter_true_of_mem (fun x hx => X.bot_le hx)
  rwa [hall, X.S_eq_one_of_le (fun x hx => X.bot_le hx)] at h1

lemma prev_lt_of_bot_lt {x : ℝ} (hx : x ∈ X.supp) (hb : X.bot < x) : X.prev x < x := by
  unfold prev
  have hne : (X.supp.filter (fun y => y < x)).Nonempty :=
    ⟨X.bot, Finset.mem_filter.2 ⟨X.bot_mem, hb⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2

lemma prev_mem_of_bot_lt {x : ℝ} (hb : X.bot < x) : X.prev x ∈ X.supp := by
  unfold prev
  have hne : (X.supp.filter (fun y => y < x)).Nonempty :=
    ⟨X.bot, Finset.mem_filter.2 ⟨X.bot_mem, hb⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).1

/-- Telescoping of the increments: `Σ_{x > x_1} (φ x - φ(prev x)) = φ(x_n) - φ(x_1)`. -/
lemma sum_increments (φ : ℝ → ℝ) :
    ∑ x ∈ X.supp.filter (fun x => X.bot < x), (φ x - φ (X.prev x)) = φ X.top - φ X.bot := by
  have := X.layer (fun _ => 1) φ
  simp only [sub_self, zero_mul, Finset.sum_const_zero, one_mul] at this
  linarith

/-- The masses as rank weights of the identity weighting. -/
lemma sum_filter_p_eq (P : ℝ → Prop) [DecidablePred P] :
    ∑ x ∈ X.supp.filter P, X.p x = ∑ x ∈ X.supp.filter P, (X.S x - X.Sgt x) :=
  Finset.sum_congr rfl (fun x hx => (X.S_sub_Sgt (Finset.mem_filter.1 hx).1).symm)

end Lottery

namespace Lottery
variable (X : Lottery)

/-- Right neighbour of `z` capped by `c > z`. -/
lemma exists_right_nbr (z c : ℝ) (hzc : z < c) :
    ∃ R, z < R ∧ R ≤ c ∧ (∀ w ∈ X.supp, z < w → R ≤ w) ∧ (R = c ∨ R ∈ X.supp) := by
  classical
  set T := insert c (X.supp.filter (fun w => z < w))
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.min' hT, ?_, Finset.min'_le T c (Finset.mem_insert_self _ _), ?_, ?_⟩
  · have hm := Finset.min'_mem T hT
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]; exact hzc
    · exact (Finset.mem_filter.1 h).2
  · intro w hw hzw
    exact Finset.min'_le T w (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, hzw⟩))
  · have hm := Finset.min'_mem T hT
    rcases Finset.mem_insert.1 hm with h | h
    · left; exact h
    · right; exact (Finset.mem_filter.1 h).1

/-- Left neighbour of `z` capped by `c < z`. -/
lemma exists_left_nbr (z c : ℝ) (hcz : c < z) :
    ∃ L, L < z ∧ c ≤ L ∧ (∀ w ∈ X.supp, w < z → w ≤ L) ∧ (L = c ∨ L ∈ X.supp) := by
  classical
  set T := insert c (X.supp.filter (fun w => w < z))
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.max' hT, ?_, Finset.le_max' T c (Finset.mem_insert_self _ _), ?_, ?_⟩
  · have hm := Finset.max'_mem T hT
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]; exact hcz
    · exact (Finset.mem_filter.1 h).2
  · intro w hw hwz
    exact Finset.le_max' T w (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, hwz⟩))
  · have hm := Finset.max'_mem T hT
    rcases Finset.mem_insert.1 hm with h | h
    · left; exact h
    · right; exact (Finset.mem_filter.1 h).1

end Lottery

/-! ### Consequences for `V` -/

lemma V_layer (u h : ℝ → ℝ) (X : Lottery) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    V u h X = u X.bot + ∑ x ∈ X.supp.filter (fun x => X.bot < x), h (X.S x) * (u x - u (X.prev x)) := by
  unfold V
  rw [X.layer h u, h0, h1]
  ring

/-- Lemma "monotone in h" (H8-note Lemma lem:monlin, first half). -/
lemma V_mono_h (a b : ℝ) (u h₁ h₂ : ℝ → ℝ) (X : Lottery) (hX : X.InI a b)
    (hu : MonotoneOn u (Set.Icc a b))
    (h₁0 : h₁ 0 = 0) (h₁1 : h₁ 1 = 1) (h₂0 : h₂ 0 = 0) (h₂1 : h₂ 1 = 1)
    (hle : ∀ s ∈ Set.Icc (0:ℝ) 1, h₁ s ≤ h₂ s) : V u h₁ X ≤ V u h₂ X := by
  rw [V_layer u h₁ X h₁0 h₁1, V_layer u h₂ X h₂0 h₂1]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro x hx
  have hx' := Finset.mem_filter.1 hx
  have hpm := X.prev_mem_of_bot_lt hx'.2
  have hinc : 0 ≤ u x - u (X.prev x) :=
    sub_nonneg.2 (hu (hX _ hpm) (hX _ hx'.1) (X.prev_le x))
  exact mul_le_mul_of_nonneg_right (hle _ (X.S_mem x)) hinc

/-- Lemma "affine in h" (H8-note Lemma lem:monlin, second half). -/
lemma gap_affine (u h₁ h₂ : ℝ → ℝ) (X : Lottery) (δ : ℝ) :
    gap u (fun s => (1 - δ) * h₁ s + δ * h₂ s) X = (1 - δ) * gap u h₁ X + δ * gap u h₂ X := by
  unfold gap V
  have : ∀ x ∈ X.supp, ((1 - δ) * h₁ (X.S x) + δ * h₂ (X.S x) -
      ((1 - δ) * h₁ (X.Sgt x) + δ * h₂ (X.Sgt x))) * u x =
      (1 - δ) * ((h₁ (X.S x) - h₁ (X.Sgt x)) * u x) + δ * ((h₂ (X.S x) - h₂ (X.Sgt x)) * u x) := by
    intro x _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end LPB1


namespace LPB1

/-! ## Fidelity bridge: the CREDIT indexed formulas (partB l.17) -/

/-- CREDIT levels for an enumeration `e` of the values (0-indexed):
`S_i = Σ_{j ≥ i} p(e j)`, so `S_0 = 1` and `S_n = 0`. -/
noncomputable def Sidx (X : Lottery) {n : ℕ} (e : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j.val), X.p (e j)

/-- For any strictly increasing enumeration `x_1 < ... < x_n` of the values of `X`, `V_h(X)`
equals CREDIT's `Σ_i [h(S_i) - h(S_{i+1})] u(x_i)`, `E X = Σ_i p_i x_i`, and `X` has `n`
values. -/
theorem V_eq_credit (u h : ℝ → ℝ) (X : Lottery) {n : ℕ} (e : Fin n → ℝ) (he : StrictMono e)
    (himg : Finset.univ.image e = X.supp) :
    V u h X = ∑ i : Fin n, (h (Sidx X e i) - h (Sidx X e (i + 1))) * u (e i) ∧
      X.mean = ∑ i : Fin n, X.p (e i) * e i ∧ X.supp.card = n := by
  classical
  have hinj : Function.Injective e := he.injective
  have hsum : ∀ F : ℝ → ℝ, ∑ y ∈ X.supp, F y = ∑ i : Fin n, F (e i) := by
    intro F; rw [← himg, Finset.sum_image (fun i _ j _ hij => hinj hij)]
  have hS : ∀ i : Fin n, X.S (e i) = Sidx X e i := by
    intro i
    unfold Lottery.S Sidx
    rw [← himg, Finset.filter_image, Finset.sum_image (fun i _ j _ hij => hinj hij)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he.le_iff_le, Fin.le_iff_val_le_val]
  have hSgt : ∀ i : Fin n, X.Sgt (e i) = Sidx X e (i + 1) := by
    intro i
    unfold Lottery.Sgt Sidx
    rw [← himg, Finset.filter_image, Finset.sum_image (fun i _ j _ hij => hinj hij)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he.lt_iff_lt, Fin.lt_iff_val_lt_val]
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold V
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hS, hSgt]
  · unfold Lottery.mean; exact hsum _
  · rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Every lottery has a strictly increasing enumeration of its values. -/
theorem exists_enum (X : Lottery) :
    ∃ (n : ℕ) (e : Fin n → ℝ), StrictMono e ∧ Finset.univ.image e = X.supp :=
  ⟨_, X.supp.orderEmbOfFin rfl, (X.supp.orderEmbOfFin rfl).strictMono,
    Finset.image_orderEmbOfFin_univ X.supp rfl⟩

/-- Conversely, CREDIT data `x_1 < ... < x_n`, `p_i > 0`, `Σ p_i = 1` define a lottery with
these values and masses. -/
noncomputable def ofCredit {n : ℕ} (x : Fin n → ℝ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (h1 : ∑ i, p i = 1) : Lottery where
  supp := Finset.univ.image x
  p := fun y => ∑ i ∈ Finset.univ.filter (fun i => x i = y), p i
  pos := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.sum_pos (fun j _ => hp j) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  total := by
    rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem x (Finset.mem_univ i))]
    exact h1

lemma ofCredit_p {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (i : Fin n) : (ofCredit x p hp h1).p (x i) = p i := by
  show ∑ j ∈ Finset.univ.filter (fun j => x j = x i), p j = p i
  rw [Finset.sum_eq_single i]
  · intro j hj hji; exact absurd (hx.injective (Finset.mem_filter.1 hj).2) hji
  · intro hc; exact absurd (by simp : i ∈ Finset.univ.filter (fun j => x j = x i)) hc

/-- `V` of the lottery built from CREDIT data is CREDIT's formula. -/
theorem V_ofCredit (u h : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
    V u h (ofCredit x p hp h1) = ∑ i : Fin n,
      (h (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val ≤ j.val), p j) -
        h (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val + 1 ≤ j.val), p j)) * u (x i) := by
  rw [(V_eq_credit u h (ofCredit x p hp h1) x hx rfl).1]
  unfold Sidx
  simp only [ofCredit_p x hx p hp h1]

end LPB1


namespace LPB1

/-! ## Lotteries given by a weakly ordered vector (proofs.tex, Lemma "layer form on a weakly
ordered list") -/

/-- `sig p n i = p_i + ... + p_{n-1}`, the level of the `i`-th point (0-indexed). -/
noncomputable def sig (p : ℕ → ℝ) (n i : ℕ) : ℝ := ∑ j ∈ Finset.Ico i n, p j

/-- A weakly ordered list `x 0 ≤ ... ≤ x (n-1)` with masses `p i ≥ 0` of total mass one. -/
structure IsVec (n : ℕ) (x p : ℕ → ℝ) : Prop where
  mono : ∀ i j, i ≤ j → j < n → x i ≤ x j
  nonneg : ∀ i < n, 0 ≤ p i
  total : ∑ i ∈ Finset.range n, p i = 1

/-- The law of the vector: equal points are added, points of mass zero are dropped. -/
noncomputable def ofVec (n : ℕ) (x p : ℕ → ℝ) (h : IsVec n x p) : Lottery where
  supp := ((Finset.range n).filter (fun i => 0 < p i)).image x
  p := fun y => ∑ i ∈ (Finset.range n).filter (fun i => x i = y), p i
  pos := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    refine lt_of_lt_of_le hi2 (Finset.single_le_sum (f := p) ?_ (Finset.mem_filter.2 ⟨hi1, rfl⟩))
    intro j hj
    exact h.nonneg j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
  total := by
    have key : ∀ y ∈ ((Finset.range n).filter (fun i => 0 < p i)).image x,
        ∑ i ∈ (Finset.range n).filter (fun i => x i = y), p i
          = ∑ i ∈ ((Finset.range n).filter (fun i => 0 < p i)).filter (fun i => x i = y), p i := by
      intro y _
      rw [Finset.filter_comm]
      refine (Finset.sum_filter_of_ne ?_).symm
      intro i hi hne
      exact lt_of_le_of_ne (h.nonneg i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)) (Ne.symm hne)
    rw [Finset.sum_congr rfl key,
      Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem x hi),
      Finset.sum_filter_of_ne, h.total]
    intro i hi hne
    exact lt_of_le_of_ne (h.nonneg i (Finset.mem_range.1 hi)) (Ne.symm hne)

variable {n : ℕ} {x p : ℕ → ℝ}

/-- Sums over the support of the law, pulled back to indices. -/
lemma ofVec_sum (h : IsVec n x p) (P : ℝ → Prop) [DecidablePred P] (g : ℝ → ℝ) :
    ∑ y ∈ (ofVec n x p h).supp.filter P, (ofVec n x p h).p y * g y
      = ∑ i ∈ (Finset.range n).filter (fun i => P (x i)), p i * g (x i) := by
  have hsupp : (ofVec n x p h).supp = ((Finset.range n).filter (fun i => 0 < p i)).image x := rfl
  have hp : ∀ y, (ofVec n x p h).p y = ∑ i ∈ (Finset.range n).filter (fun i => x i = y), p i :=
    fun _ => rfl
  set A := (Finset.range n).filter (fun i => 0 < p i ∧ P (x i)) with hA
  have h1 : (ofVec n x p h).supp.filter P = A.image x := by
    rw [hsupp, Finset.filter_image, Finset.filter_filter]
  have hnz : ∀ i ∈ Finset.range n, p i ≠ 0 → 0 < p i := fun i hi hne =>
    lt_of_le_of_ne (h.nonneg i (Finset.mem_range.1 hi)) (Ne.symm hne)
  have h2 : ∀ y ∈ A.image x, (ofVec n x p h).p y * g y
      = ∑ i ∈ A.filter (fun i => x i = y), p i * g (x i) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    have hPk : P (x k) := (Finset.mem_filter.1 hk).2.2
    rw [hp, Finset.sum_mul]
    have : ∑ i ∈ (Finset.range n).filter (fun i => x i = x k), p i * g (x k)
        = ∑ i ∈ A.filter (fun i => x i = x k), p i * g (x k) := by
      symm
      apply Finset.sum_subset
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨(Finset.mem_filter.1 hi.1).1, hi.2⟩
      · intro i hi hni
        rw [Finset.mem_filter] at hi
        by_contra hc
        apply hni
        have : p i ≠ 0 := fun h0 => hc (by rw [h0, zero_mul])
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hi.1, hnz i hi.1 this, by rw [hi.2]; exact hPk⟩, hi.2⟩
    rw [this]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.1 hi).2]
  rw [h1, Finset.sum_congr rfl h2,
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem x hi)]
  apply Finset.sum_subset
  · intro i hi
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2.2⟩
  · intro i hi hni
    rw [Finset.mem_filter] at hi
    by_contra hc
    apply hni
    have : p i ≠ 0 := fun h0 => hc (by rw [h0, zero_mul])
    exact Finset.mem_filter.2 ⟨hi.1, hnz i hi.1 this, hi.2⟩

lemma ofVec_mean (h : IsVec n x p) : (ofVec n x p h).mean = ∑ i ∈ Finset.range n, p i * x i := by
  have := ofVec_sum h (fun _ => True) id
  simpa [Lottery.mean] using this

lemma ofVec_S (h : IsVec n x p) (t : ℝ) :
    (ofVec n x p h).S t = ∑ i ∈ (Finset.range n).filter (fun i => t ≤ x i), p i := by
  have := ofVec_sum h (fun y => t ≤ y) (fun _ => 1)
  simpa [Lottery.S] using this

lemma ofVec_Sgt (h : IsVec n x p) (t : ℝ) :
    (ofVec n x p h).Sgt t = ∑ i ∈ (Finset.range n).filter (fun i => t < x i), p i := by
  have := ofVec_sum h (fun y => t < y) (fun _ => 1)
  simpa [Lottery.Sgt] using this

/-- Telescoping over an upper set of indices. -/
lemma upper_tele (H : ℝ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ i j, i ≤ j → j < n → P i → P j) :
    ∑ i ∈ (Finset.range n).filter P, (H (sig p n i) - H (sig p n (i+1)))
      = H (∑ i ∈ (Finset.range n).filter P, p i) - H 0 := by
  by_cases hne : ((Finset.range n).filter P).Nonempty
  · set k := ((Finset.range n).filter P).min' hne with hk
    have hkm := Finset.min'_mem _ hne
    rw [← hk, Finset.mem_filter, Finset.mem_range] at hkm
    have hset : (Finset.range n).filter P = Finset.Ico k n := by
      ext i
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hi, hPi⟩
        exact ⟨Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hPi⟩), hi⟩
      · rintro ⟨hki, hi⟩
        exact ⟨hi, hP k i hki hi hkm.2⟩
    rw [hset]
    have tele : ∀ m, k ≤ m →
        ∑ i ∈ Finset.Ico k m, (H (sig p n i) - H (sig p n (i+1))) = H (sig p n k) - H (sig p n m) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
    rw [tele n hkm.1.le]
    simp [sig]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- **Layer form on a weakly ordered list.**  `V_h` of the law of the vector is
`Σ_i [h(σ_i) - h(σ_{i+1})] u(x_i)`. -/
lemma ofVec_V (h : IsVec n x p) (u H : ℝ → ℝ) :
    V u H (ofVec n x p h)
      = ∑ i ∈ Finset.range n, (H (sig p n i) - H (sig p n (i+1))) * u (x i) := by
  have hw0 : ∀ i < n, p i = 0 → H (sig p n i) - H (sig p n (i+1)) = 0 := by
    intro i hi h0
    have : sig p n i = sig p n (i+1) := by
      unfold sig
      rw [Finset.sum_eq_sum_Ico_succ_bot hi, h0, zero_add]
    rw [this, sub_self]
  have hfib : ∀ y, H ((ofVec n x p h).S y) - H ((ofVec n x p h).Sgt y)
      = ∑ i ∈ (Finset.range n).filter (fun i => x i = y), (H (sig p n i) - H (sig p n (i+1))) := by
    intro y
    have e1 := upper_tele (n := n) (p := p) H (fun i => y ≤ x i)
      (fun i j hij hj hy => le_trans hy (h.mono i j hij hj))
    have e2 := upper_tele (n := n) (p := p) H (fun i => y < x i)
      (fun i j hij hj hy => lt_of_lt_of_le hy (h.mono i j hij hj))
    have hsplit : (Finset.range n).filter (fun i => y ≤ x i)
        = (Finset.range n).filter (fun i => x i = y) ∪ (Finset.range n).filter (fun i => y < x i) := by
      rw [← Finset.filter_or]
      refine Finset.filter_congr (fun i _ => ?_)
      rw [le_iff_eq_or_lt, eq_comm]
    have hdisj : Disjoint ((Finset.range n).filter (fun i => x i = y))
        ((Finset.range n).filter (fun i => y < x i)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; exact lt_irrefl _ h2
    have e3 : ∑ i ∈ (Finset.range n).filter (fun i => y ≤ x i), (H (sig p n i) - H (sig p n (i+1)))
        = ∑ i ∈ (Finset.range n).filter (fun i => x i = y), (H (sig p n i) - H (sig p n (i+1)))
          + ∑ i ∈ (Finset.range n).filter (fun i => y < x i), (H (sig p n i) - H (sig p n (i+1))) := by
      rw [hsplit, Finset.sum_union hdisj]
    rw [ofVec_S, ofVec_Sgt]
    linarith
  unfold V
  have hsupp : (ofVec n x p h).supp = ((Finset.range n).filter (fun i => 0 < p i)).image x := rfl
  set A := (Finset.range n).filter (fun i => x i ∈ (ofVec n x p h).supp) with hA
  have step : ∀ y ∈ (ofVec n x p h).supp,
      (H ((ofVec n x p h).S y) - H ((ofVec n x p h).Sgt y)) * u y
        = ∑ i ∈ A.filter (fun i => x i = y), (H (sig p n i) - H (sig p n (i+1))) * u (x i) := by
    intro y hy
    rw [hfib y, Finset.sum_mul]
    have : (Finset.range n).filter (fun i => x i = y) = A.filter (fun i => x i = y) := by
      rw [hA, Finset.filter_filter]
      refine Finset.filter_congr (fun i _ => ?_)
      constructor
      · intro e; exact ⟨e ▸ hy, e⟩
      · intro e; exact e.2
    rw [this]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl step,
    Finset.sum_fiberwise_of_maps_to (fun i hi => (Finset.mem_filter.1 hi).2)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hni
  have hp0 : p i = 0 := by
    by_contra hc
    apply hni
    refine Finset.mem_filter.2 ⟨hi, ?_⟩
    rw [hsupp]
    exact Finset.mem_image_of_mem x (Finset.mem_filter.2
      ⟨hi, lt_of_le_of_ne (h.nonneg i (Finset.mem_range.1 hi)) (Ne.symm hc)⟩)
  rw [hw0 i (Finset.mem_range.1 hi) hp0, zero_mul]

lemma ofVec_supp_mem (h : IsVec n x p) {y : ℝ} (hy : y ∈ (ofVec n x p h).supp) :
    ∃ i < n, x i = y := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨i, Finset.mem_range.1 (Finset.mem_filter.1 hi).1, rfl⟩

lemma ofVec_InI (h : IsVec n x p) {a b : ℝ} (hx : ∀ i < n, x i ∈ Set.Icc a b) :
    (ofVec n x p h).InI a b := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := ofVec_supp_mem h hy
  exact hx i hi

lemma ofVec_card (h : IsVec n x p) : (ofVec n x p h).supp.card ≤ ((Finset.range n).image x).card :=
  Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

/-- Every lottery with at most `k` values is the law of a weakly ordered list of length `k`. -/
lemma exists_vec (X : Lottery) (k : ℕ) (hk : X.supp.card ≤ k) :
    ∃ (x p : ℕ → ℝ), IsVec k x p ∧ (∀ i < k, x i ∈ X.supp) ∧
      X.mean = ∑ i ∈ Finset.range k, p i * x i ∧
      ∀ u H : ℝ → ℝ, V u H X
        = ∑ i ∈ Finset.range k, (H (sig p k i) - H (sig p k (i+1))) * u (x i) := by
  classical
  set m := X.supp.card with hm
  have hm0 : 0 < m := Finset.card_pos.2 X.supp_nonempty
  set e := X.supp.orderEmbOfFin hm.symm with he
  set x : ℕ → ℝ := fun i => e ⟨min i (m-1), by omega⟩ with hx
  set p : ℕ → ℝ := fun i => if i < m then X.p (x i) else 0 with hp
  have hmem : ∀ i, x i ∈ X.supp := fun i => Finset.orderEmbOfFin_mem _ _ _
  have himg : (Finset.range m).image x = X.supp := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
      exact hmem i
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      have hi' : i < m := by simpa using hi
      have hj' : j < m := by simpa using hj
      have := e.injective hij
      rw [Fin.mk.injEq] at this
      omega
  have hinj : Set.InjOn x (Finset.range m) :=
    Finset.injOn_of_card_image_eq (by rw [himg, Finset.card_range])
  have hsum : ∀ g : ℝ → ℝ, ∑ i ∈ Finset.range k, p i * g (x i) = ∑ y ∈ X.supp, X.p y * g y := by
    intro g
    have : ∑ i ∈ Finset.range k, p i * g (x i) = ∑ i ∈ Finset.range m, X.p (x i) * g (x i) := by
      rw [← Finset.sum_subset (Finset.range_mono hk)]
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [hp, if_pos (Finset.mem_range.1 hi)]
      · intro i _ hi
        simp only [hp, if_neg (show ¬ i < m by simpa using hi), zero_mul]
    rw [this, ← himg, Finset.sum_image hinj]
  have hvec : IsVec k x p := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij _
      apply e.monotone
      show min i (m-1) ≤ min j (m-1)
      omega
    · intro i _
      simp only [hp]
      split
      · exact (X.pos _ (hmem i)).le
      · exact le_rfl
    · have := hsum (fun _ => 1)
      simpa [X.total] using this
  have hX : ∀ y ∈ (ofVec k x p hvec).supp, y ∈ X.supp := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := ofVec_supp_mem hvec hy
    exact hmem i
  have hpeq : ∀ y ∈ X.supp, (ofVec k x p hvec).p y = X.p y := by
    intro y hy
    have h1 := hsum (fun z => if z = y then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h1
    rw [← Finset.sum_filter, Finset.sum_ite_eq' X.supp y, if_pos hy] at h1
    exact h1
  have hsupp : (ofVec k x p hvec).supp = X.supp := by
    apply Finset.Subset.antisymm hX
    intro y hy
    have h0 : 0 < (ofVec k x p hvec).p y := by rw [hpeq y hy]; exact X.pos y hy
    have : ∃ i ∈ (Finset.range k).filter (fun i => x i = y), 0 < p i := by
      by_contra hc
      push Not at hc
      exact absurd (Finset.sum_nonpos hc) (not_le.2 h0)
    obtain ⟨i, hi, hpi⟩ := this
    obtain ⟨hik, rfl⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_image_of_mem x (Finset.mem_filter.2 ⟨hik, hpi⟩)
  have hS : ∀ t, (ofVec k x p hvec).S t = X.S t := by
    intro t
    unfold Lottery.S
    rw [hsupp]
    exact Finset.sum_congr rfl (fun y hy => hpeq y (Finset.mem_filter.1 hy).1)
  have hSgt : ∀ t, (ofVec k x p hvec).Sgt t = X.Sgt t := by
    intro t
    unfold Lottery.Sgt
    rw [hsupp]
    exact Finset.sum_congr rfl (fun y hy => hpeq y (Finset.mem_filter.1 hy).1)
  refine ⟨x, p, hvec, fun i _ => hmem i, ?_, ?_⟩
  · have := hsum id
    simpa [Lottery.mean] using this.symm
  · intro u H
    rw [← ofVec_V hvec]
    unfold V
    rw [hsupp]
    exact Finset.sum_congr rfl (fun y _ => by rw [hS, hSgt])

end LPB1


namespace LPB1

/-! ## Quantiles and step weightings (proofs.tex, Lemma "step reduction") -/

namespace Lottery
variable (X : Lottery)

lemma quant_nonempty {t : ℝ} (ht : t ≤ 1) : (X.supp.filter (fun x => t ≤ X.S x)).Nonempty := by
  refine ⟨X.bot, Finset.mem_filter.2 ⟨X.bot_mem, ?_⟩⟩
  rw [X.S_eq_one_of_le (fun x hx => X.bot_le hx)]; exact ht

/-- `q t` = the largest value `x` with `P(X ≥ x) ≥ t`. -/
noncomputable def quant (t : ℝ) : ℝ :=
  if h : (X.supp.filter (fun x => t ≤ X.S x)).Nonempty then
    (X.supp.filter (fun x => t ≤ X.S x)).max' h else 0

lemma quant_spec {t : ℝ} (ht : t ≤ 1) : X.quant t ∈ X.supp ∧ t ≤ X.S (X.quant t) := by
  have h := X.quant_nonempty ht
  unfold quant
  rw [dif_pos h]
  exact Finset.mem_filter.1 (Finset.max'_mem _ h)

lemma le_quant {t x : ℝ} (ht : t ≤ 1) (hx : x ∈ X.supp) (h : t ≤ X.S x) : x ≤ X.quant t := by
  have hne := X.quant_nonempty ht
  unfold quant
  rw [dif_pos hne]
  exact Finset.le_max' _ x (Finset.mem_filter.2 ⟨hx, h⟩)

lemma Sgt_quant_lt {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) : X.Sgt (X.quant t) < t := by
  by_contra hc
  push Not at hc
  have hpos : 0 < X.Sgt (X.quant t) := lt_of_lt_of_le ht0 hc
  have hne : (X.supp.filter (fun x => X.quant t < x)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    unfold Lottery.Sgt at hpos
    rw [h, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  set y := (X.supp.filter (fun x => X.quant t < x)).min' hne with hy
  have hym := Finset.min'_mem _ hne
  rw [← hy, Finset.mem_filter] at hym
  have e : X.Sgt (X.quant t) = X.S y := X.Sgt_eq_S_of_gap hym.2
    (fun w hw h => Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, h⟩))
  have := X.le_quant ht hym.1 (e ▸ hc)
  exact absurd hym.2 (not_lt.2 this)

lemma window_iff {t x : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) (hx : x ∈ X.supp) :
    (X.Sgt x < t ∧ t ≤ X.S x) ↔ x = X.quant t := by
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm (X.le_quant ht hx h2)
    by_contra hc
    push Not at hc
    have := X.S_le_Sgt_of_lt hc
    linarith [(X.quant_spec ht).2]
  · intro h
    subst h
    exact ⟨X.Sgt_quant_lt ht0 ht, (X.quant_spec ht).2⟩

lemma quant_antitone {t t' : ℝ} (h : t ≤ t') (ht' : t' ≤ 1) : X.quant t' ≤ X.quant t :=
  X.le_quant (le_trans h ht') (X.quant_spec ht').1 (le_trans h (X.quant_spec ht').2)

end Lottery

/-- `V_h(X) = Σ_j γ_j u(q(τ_j))` for the step weighting `h(s) = Σ_{τ_j ≤ s} γ_j`. -/
lemma V_step (u h : ℝ → ℝ) (X : Lottery) (J : ℕ) (τ γ : ℕ → ℝ)
    (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1)
    (hh : ∀ s, h s = ∑ j ∈ Finset.range J, if τ j ≤ s then γ j else 0) :
    V u h X = ∑ j ∈ Finset.range J, γ j * u (X.quant (τ j)) := by
  unfold V
  have step : ∀ x ∈ X.supp, (h (X.S x) - h (X.Sgt x)) * u x
      = ∑ j ∈ Finset.range J, if x = X.quant (τ j) then γ j * u x else 0 := by
    intro x hx
    rw [hh, hh, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := hτ j (Finset.mem_range.1 hj)
    have hw := X.window_iff hj'.1 hj'.2 hx
    by_cases hx' : x = X.quant (τ j)
    · obtain ⟨h1, h2⟩ := hw.2 hx'
      rw [if_pos h2, if_neg (not_le.2 h1), if_pos hx', sub_zero]
    · rw [if_neg hx']
      by_cases h2 : τ j ≤ X.S x
      · have h1 : τ j ≤ X.Sgt x := by
          by_contra hc
          exact hx' (hw.1 ⟨not_le.1 hc, h2⟩)
        rw [if_pos h2, if_pos h1, sub_self, zero_mul]
      · have h1 : ¬ τ j ≤ X.Sgt x := fun hc => h2 (le_trans hc (X.Sgt_le_S x))
        rw [if_neg h2, if_neg h1, sub_self, zero_mul]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := hτ j (Finset.mem_range.1 hj)
  rw [Finset.sum_ite_eq' X.supp, if_pos (X.quant_spec hj'.2).1]

lemma clamp_tele (τ : ℕ → ℝ) (J : ℕ) (h0 : τ 0 = 0) (hm : ∀ j < J, τ j ≤ τ (j+1)) (s : ℝ)
    (hs : 0 ≤ s) :
    ∑ j ∈ Finset.range J, (max (τ j) (min (τ (j+1)) s) - τ j) = min (τ J) s := by
  induction J with
  | zero => simp [h0, hs]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hm j (Nat.lt_succ_of_lt hj))]
    have := hm J (Nat.lt_succ_self J)
    rcases le_total s (τ J) with h | h
    · rw [min_eq_right h, min_eq_right (le_trans h this), max_eq_left h]; ring
    · rw [min_eq_left h, max_eq_right (le_min this h)]; ring

/-- Mean bound: `Σ_j (τ_{j+1} - τ_j) q(τ_{j+1}) ≤ E X` for `0 = τ_0 ≤ ... ≤ τ_J = 1`. -/
lemma mean_quant (X : Lottery) (J : ℕ) (τ : ℕ → ℝ) (h0 : τ 0 = 0) (h1 : τ J = 1)
    (hm : ∀ j < J, τ j ≤ τ (j+1)) (hle : ∀ j ≤ J, τ j ≤ 1) :
    ∑ j ∈ Finset.range J, (τ (j+1) - τ j) * X.quant (τ (j+1)) ≤ X.mean := by
  set c : ℕ → ℝ → ℝ := fun j s => max (τ j) (min (τ (j+1)) s) with hc
  have hmean : X.mean = ∑ j ∈ Finset.range J, ∑ x ∈ X.supp, (c j (X.S x) - c j (X.Sgt x)) * x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← Finset.sum_mul]
    congr 1
    have e1 := clamp_tele τ J h0 hm (X.S x) (X.S_nonneg x)
    have e2 := clamp_tele τ J h0 hm (X.Sgt x) (X.Sgt_nonneg x)
    rw [h1, min_eq_right (X.S_le_one x)] at e1
    rw [h1, min_eq_right (X.Sgt_le_one x)] at e2
    have e3 : ∑ j ∈ Finset.range J, (c j (X.S x) - c j (X.Sgt x))
        = ∑ j ∈ Finset.range J, (max (τ j) (min (τ (j+1)) (X.S x)) - τ j)
          - ∑ j ∈ Finset.range J, (max (τ j) (min (τ (j+1)) (X.Sgt x)) - τ j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by simp only [hc]; ring)
    rw [e3, e1, e2, X.S_sub_Sgt hx]
  rw [hmean]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hjJ := Finset.mem_range.1 hj
  have hmj := hm j hjJ
  have h1j : τ (j+1) ≤ 1 := hle _ (Nat.succ_le_of_lt hjJ)
  have hj0 : 0 ≤ τ j := by
    have : ∀ k ≤ J, 0 ≤ τ k := by
      intro k hk
      induction k with
      | zero => exact h0.ge
      | succ k ih => exact le_trans (ih (Nat.le_of_succ_le hk)) (hm k hk)
    exact this j hjJ.le
  have htot : ∑ x ∈ X.supp, (c j (X.S x) - c j (X.Sgt x)) = τ (j+1) - τ j := by
    rw [X.sum_rank (c j)]
    have a : c j 1 = τ (j+1) := by simp only [hc]; rw [min_eq_left h1j, max_eq_right hmj]
    have b : c j 0 = τ j := by
      simp only [hc]
      rw [min_eq_right (le_trans hj0 hmj), max_eq_left hj0]
    rw [a, b]
  rw [← htot, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x hx => ?_)
  have hnn : 0 ≤ c j (X.S x) - c j (X.Sgt x) :=
    sub_nonneg.2 (max_le_max le_rfl (min_le_min le_rfl (X.Sgt_le_S x)))
  rcases eq_or_lt_of_le hnn with h | h
  · rw [← h, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ hnn
    have hlt : X.Sgt x < τ (j+1) := by
      by_contra hcon
      push Not at hcon
      have a : c j (X.Sgt x) = τ (j+1) := by simp only [hc]; rw [min_eq_left hcon, max_eq_right hmj]
      have b : c j (X.S x) = τ (j+1) := by
        simp only [hc]; rw [min_eq_left (le_trans hcon (X.Sgt_le_S x)), max_eq_right hmj]
      rw [a, b, sub_self] at h
      exact lt_irrefl _ h
    by_contra hcon
    push Not at hcon
    have := X.S_le_Sgt_of_lt hcon
    linarith [(X.quant_spec h1j).2]

end LPB1


namespace LPB1

/-! ## An extremal maximiser (replaces the vertex arguments) -/

/-- A continuous function on a nonempty compact set of vectors has a maximiser `x` which, in any
direction `v` along which both `x+v` and `x-v` stay in the set and `f x` is at most their average,
has `v = 0`.  (Take the maximiser of largest Euclidean norm.) -/
lemma exists_extremal_max {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) (hK : IsCompact K)
    (hne : K.Nonempty) (f : (ι → ℝ) → ℝ) (hf : ContinuousOn f K) :
    ∃ x ∈ K, (∀ y ∈ K, f y ≤ f x) ∧
      ∀ v : ι → ℝ, x + v ∈ K → x - v ∈ K → 2 * f x ≤ f (x + v) + f (x - v) → v = 0 := by
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn hne hf
  set M := K ∩ f ⁻¹' {f x0} with hM
  have hMc : IsCompact M := by
    have : IsClosed (K ∩ f ⁻¹' {f x0}) :=
      hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
    exact hK.of_isClosed_subset this Set.inter_subset_left
  have hMne : M.Nonempty := ⟨x0, hx0, rfl⟩
  have hn : Continuous (fun y : ι → ℝ => ∑ i, y i ^ 2) := by fun_prop
  obtain ⟨x, hx, hxmax⟩ := hMc.exists_isMaxOn hMne hn.continuousOn
  have hfx : f x = f x0 := hx.2
  refine ⟨x, hx.1, fun y hy => hfx ▸ hmax hy, ?_⟩
  intro v hp hm havg
  have h1 : f (x+v) ≤ f x0 := hmax hp
  have h2 : f (x-v) ≤ f x0 := hmax hm
  have e1 : x + v ∈ M := ⟨hp, by show f (x+v) = f x0; linarith⟩
  have e2 : x - v ∈ M := ⟨hm, by show f (x-v) = f x0; linarith⟩
  have n1 : ∑ i, (x+v) i ^ 2 ≤ ∑ i, x i ^ 2 := hxmax e1
  have n2 : ∑ i, (x-v) i ^ 2 ≤ ∑ i, x i ^ 2 := hxmax e2
  have hid : ∑ i, (x+v) i ^ 2 + ∑ i, (x-v) i ^ 2 = 2 * ∑ i, x i ^ 2 + 2 * ∑ i, v i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hv0 : ∑ i, v i ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).1 hv0 i (Finset.mem_univ i)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- The compact set of weakly increasing vectors of `[a,b]^n`. -/
def MonoBox (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) := {x | Monotone x ∧ ∀ i, x i ∈ Set.Icc a b}

lemma isCompact_monoBox (n : ℕ) (a b : ℝ) : IsCompact (MonoBox n a b) := by
  have h1 : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc a b)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have h2 : IsClosed {x : Fin n → ℝ | Monotone x} := isClosed_monotone
  have : MonoBox n a b = Set.pi Set.univ (fun _ : Fin n => Set.Icc a b) ∩ {x | Monotone x} := by
    ext x
    simp [MonoBox, and_comm, Pi.le_def, forall_and]
  rw [this]
  exact h1.inter_right h2

/-- Moving the blocks of equal coordinates with interior values by small amounts keeps the vector
in the box. -/
lemma blocks_move {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} (hx : x ∈ MonoBox n a b) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, z ∈ Set.Ioo a b) :
    ∃ δ > 0, ∀ τ : ℝ → ℝ, (∀ y, y ∉ Z → τ y = 0) → (∀ y, |τ y| < δ) →
      (fun i => x i + τ (x i)) ∈ MonoBox n a b := by
  classical
  set T : Finset ℝ := insert 1 (Z.image (fun z => z - a) ∪ Z.image (fun z => b - z) ∪
    ((Finset.univ ×ˢ Finset.univ).filter (fun q : Fin n × Fin n => x q.1 < x q.2)).image
      (fun q => (x q.2 - x q.1) / 2)) with hT
  have hTne : T.Nonempty := Finset.insert_nonempty _ _
  have hTpos : ∀ d ∈ T, 0 < d := by
    intro d hd
    rw [hT, Finset.mem_insert, Finset.mem_union, Finset.mem_union, Finset.mem_image,
      Finset.mem_image, Finset.mem_image] at hd
    rcases hd with rfl | (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨q, hq, rfl⟩
    · exact one_pos
    · linarith [(hZ z hz).1]
    · linarith [(hZ z hz).2]
    · linarith [(Finset.mem_filter.1 hq).2]
  refine ⟨T.min' hTne, hTpos _ (Finset.min'_mem _ _), fun τ h0 hsmall => ⟨?_, ?_⟩⟩
  · intro i j hij
    have hm := hx.1 hij
    rcases eq_or_lt_of_le hm with he | hlt
    · simp only [he, le_refl]
    · have hd : T.min' hTne ≤ (x j - x i) / 2 := by
        refine Finset.min'_le _ _ ?_
        rw [hT]
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i,j), ?_, rfl⟩))
        simpa using hlt
      have h1 := abs_lt.1 (lt_of_lt_of_le (hsmall (x i)) hd)
      have h2 := abs_lt.1 (lt_of_lt_of_le (hsmall (x j)) hd)
      dsimp only; linarith [h1.2, h2.1]
  · intro i
    dsimp only
    by_cases hi : x i ∈ Z
    · have d1 : T.min' hTne ≤ x i - a := by
        refine Finset.min'_le _ _ ?_
        rw [hT]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨_, hi, rfl⟩)))
      have d2 : T.min' hTne ≤ b - x i := by
        refine Finset.min'_le _ _ ?_
        rw [hT]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨_, hi, rfl⟩)))
      have h1 := abs_lt.1 (lt_of_lt_of_le (hsmall (x i)) d1)
      have h2 := abs_lt.1 (lt_of_lt_of_le (hsmall (x i)) d2)
      exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
    · rw [h0 _ hi, add_zero]; exact hx.2 i

end LPB1


namespace LPB1
namespace Cert

/-! ## A verified exact certificate for `Σ γ_i u(w_i) ≤ u(Σ p_i w_i)` over weakly increasing `w`

`u` is piecewise linear with knots `(C/Dc, U/Du)`, `γ_i = g_i/Dg`, `p_i = p_i/Dp`; all data are
natural numbers, so that the check runs in the kernel. -/

abbrev Pt := ℕ × ℕ

/- The leaf checks use `Nat.add`, `Nat.mul`, `Nat.sub`, `Nat.ble` directly (the kernel evaluates
these on numerals natively). -/

/-- Find the piece `[a,b]` containing `num/den` and apply `f` to it. -/
noncomputable def onPiece (l : List Pt) (num den : ℕ) (f : Pt → Pt → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t ih => List.casesOn (motive := fun _ => Bool) t false
      (fun b _ => cond (Nat.ble num (Nat.mul b.1 den)) (f a b) ih)) l

lemma onPiece_cons (a b : Pt) (t : List Pt) (num den : ℕ) (f : Pt → Pt → Bool) :
    onPiece (a :: b :: t) num den f =
      cond (Nat.ble num (b.1 * den)) (f a b) (onPiece (b :: t) num den f) := rfl

/-- All values knots: `V/(Dg Du) ≤ u(M/(Dp Dc))`. -/
noncomputable def final1 (K : List Pt) (Dg Dp V M : ℕ) : Bool :=
  onPiece K M Dp (fun a b =>
    Nat.ble (Nat.mul (Nat.mul V (Nat.sub b.1 a.1)) Dp)
      (Nat.mul Dg (Nat.add (Nat.mul (Nat.mul a.2 (Nat.sub b.1 a.1)) Dp)
        (Nat.mul (Nat.sub M (Nat.mul a.1 Dp)) (Nat.sub b.2 a.2)))))

/-- the inequality of the free-block leaf, `N = q.1*Dp - M` -/
noncomputable def finV (K : List Pt) (Dg V G P R N : ℕ) : Bool :=
  onPiece K N P (fun a b =>
    Nat.ble (Nat.add (Nat.mul (Nat.mul V P) (Nat.sub b.1 a.1))
        (Nat.mul G (Nat.add (Nat.mul (Nat.mul a.2 P) (Nat.sub b.1 a.1))
          (Nat.mul (Nat.sub N (Nat.mul a.1 P)) (Nat.sub b.2 a.2)))))
      (Nat.mul (Nat.mul R P) (Nat.sub b.1 a.1)))

/-- One free block of rank weight `G`, mass `P`, value in `[lo,hi]`, mean at the knot `q`. -/
noncomputable def finQ (K : List Pt) (Dg Dp V M G P lo hi : ℕ) (q : Pt) : Bool :=
  cond (Nat.ble M (Nat.mul q.1 Dp))
    (cond (Nat.ble (Nat.mul lo P) (Nat.sub (Nat.mul q.1 Dp) M))
      (cond (Nat.ble (Nat.sub (Nat.mul q.1 Dp) M) (Nat.mul hi P))
        (cond (Nat.ble 1 P) (finV K Dg V G P (Nat.mul Dg q.2) (Nat.sub (Nat.mul q.1 Dp) M)) true)
        true) true) true

/-- The convex kinks. -/
def convs : List Pt → List Pt
  | a :: b :: c :: t =>
      (if (b.2 - a.2) * (c.1 - b.1) < (c.2 - b.2) * (b.1 - a.1) then [b] else []) ++
        convs (b :: c :: t)
  | _ => []

noncomputable def finish (K Q : List Pt) (Dg Dp V M G P lo hi : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun q _ ih => Bool.and (finQ K Dg Dp V M G P lo hi q) ih) Q

lemma finish_mem (K Q : List Pt) (Dg Dp V M G P lo hi : ℕ)
    (h : finish K Q Dg Dp V M G P lo hi = true) : ∀ q ∈ Q, finQ K Dg Dp V M G P lo hi q = true := by
  induction Q with
  | nil => intro q hq; cases hq
  | cons a t ih =>
    have e : finish K (a :: t) Dg Dp V M G P lo hi
        = (finQ K Dg Dp V M G P lo hi a && finish K t Dg Dp V M G P lo hi) := rfl
    rw [e, Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

/-- `Nat` arguments are forced to numerals before they are passed on (kernel performance). -/
def force (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with
  | 0 => k 0
  | m+1 => k (m+1)

lemma force_eq (n : ℕ) (k : ℕ → Bool) : force n k = k n := by cases n <;> rfl

/- The search functions are written with the recursor `List.rec`, which the kernel evaluates
quickly; they are only used in proofs. -/

noncomputable def forTails (ks : List Pt) (f : Pt → List Pt → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a t ih => Bool.and (f a (a :: t)) ih) ks

lemma forTails_nil (f : Pt → List Pt → Bool) : forTails [] f = true := rfl
lemma forTails_cons (a : Pt) (t : List Pt) (f : Pt → List Pt → Bool) :
    forTails (a :: t) f = (f a (a :: t) && forTails t f) := rfl

variable (K Q : List Pt) (Dg Dp top : ℕ)

/-- after the free block -/
noncomputable def dfsC (G P lo hi : ℕ) (rem : List Pt) : List Pt → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List Pt → ℕ → ℕ → Bool)
    (fun _ V M => finish K Q Dg Dp V M G P lo hi)
    (fun gp _ ih ks V M => forTails ks (fun a ks' =>
      force (Nat.add V (Nat.mul gp.1 a.2)) (fun V' =>
        force (Nat.add M (Nat.mul gp.2 a.1)) (fun M' => ih ks' V' M')))) rem

lemma dfsC_nil (G P lo hi : ℕ) (ks : List Pt) (V M : ℕ) :
    dfsC K Q Dg Dp G P lo hi [] ks V M = finish K Q Dg Dp V M G P lo hi := rfl

lemma dfsC_cons (G P lo hi : ℕ) (gp : Pt) (rest ks : List Pt) (V M : ℕ) :
    dfsC K Q Dg Dp G P lo hi (gp :: rest) ks V M = forTails ks (fun a ks' =>
      dfsC K Q Dg Dp G P lo hi rest ks' (V + gp.1 * a.2) (M + gp.2 * a.1)) := by
  have e : dfsC K Q Dg Dp G P lo hi (gp :: rest) ks V M = forTails ks (fun a ks' =>
      force (Nat.add V (Nat.mul gp.1 a.2)) (fun V' =>
        force (Nat.add M (Nat.mul gp.2 a.1)) (fun M' =>
          dfsC K Q Dg Dp G P lo hi rest ks' V' M'))) := rfl
  rw [e]
  congr 1
  funext a ks'
  rw [force_eq, force_eq]
  rfl

/-- inside the free block -/
noncomputable def dfsB (lo : ℕ) (rem : List Pt) : List Pt → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List Pt → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ V M G P => finish K Q Dg Dp V M G P lo top)
    (fun gp rest ih ks V M G P =>
      Bool.and (ih ks V M (Nat.add G gp.1) (Nat.add P gp.2))
        (forTails ks (fun a ks' =>
          force (Nat.add V (Nat.mul gp.1 a.2)) (fun V' =>
            force (Nat.add M (Nat.mul gp.2 a.1)) (fun M' =>
              dfsC K Q Dg Dp G P lo a.1 rest ks' V' M'))))) rem

lemma dfsB_nil (lo : ℕ) (ks : List Pt) (V M G P : ℕ) :
    dfsB K Q Dg Dp top lo [] ks V M G P = finish K Q Dg Dp V M G P lo top := rfl

lemma dfsB_cons (lo : ℕ) (gp : Pt) (rest ks : List Pt) (V M G P : ℕ) :
    dfsB K Q Dg Dp top lo (gp :: rest) ks V M G P =
      (dfsB K Q Dg Dp top lo rest ks V M (G + gp.1) (P + gp.2) &&
      forTails ks (fun a ks' =>
        dfsC K Q Dg Dp G P lo a.1 rest ks' (V + gp.1 * a.2) (M + gp.2 * a.1))) := by
  have e : dfsB K Q Dg Dp top lo (gp :: rest) ks V M G P =
      (dfsB K Q Dg Dp top lo rest ks V M (G + gp.1) (P + gp.2) &&
      forTails ks (fun a ks' =>
        force (Nat.add V (Nat.mul gp.1 a.2)) (fun V' =>
          force (Nat.add M (Nat.mul gp.2 a.1)) (fun M' =>
            dfsC K Q Dg Dp G P lo a.1 rest ks' V' M')))) := rfl
  rw [e]
  congr 2
  funext a ks'
  rw [force_eq, force_eq]
  rfl

/-- before the free block -/
noncomputable def dfsA (rem : List Pt) : List Pt → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List Pt → ℕ → ℕ → Bool)
    (fun _ V M => final1 K Dg Dp V M)
    (fun gp rest ih ks V M =>
      Bool.and (forTails ks (fun a ks' =>
          force (Nat.add V (Nat.mul gp.1 a.2)) (fun V' =>
            force (Nat.add M (Nat.mul gp.2 a.1)) (fun M' => ih ks' V' M'))))
        (dfsB K Q Dg Dp top (ks.headD (0,0)).1 rest ks V M gp.1 gp.2)) rem

lemma dfsA_nil (ks : List Pt) (V M : ℕ) : dfsA K Q Dg Dp top [] ks V M = final1 K Dg Dp V M := rfl

lemma dfsA_cons (gp : Pt) (rest ks : List Pt) (V M : ℕ) :
    dfsA K Q Dg Dp top (gp :: rest) ks V M =
      (forTails ks (fun a ks' => dfsA K Q Dg Dp top rest ks' (V + gp.1 * a.2) (M + gp.2 * a.1)) &&
      dfsB K Q Dg Dp top (ks.headD (0,0)).1 rest ks V M gp.1 gp.2) := by
  have e : dfsA K Q Dg Dp top (gp :: rest) ks V M =
      (forTails ks (fun a ks' =>
        force (Nat.add V (Nat.mul gp.1 a.2)) (fun V' =>
          force (Nat.add M (Nat.mul gp.2 a.1)) (fun M' => dfsA K Q Dg Dp top rest ks' V' M'))) &&
      dfsB K Q Dg Dp top (ks.headD (0,0)).1 rest ks V M gp.1 gp.2) := rfl
  rw [e]
  congr 2
  funext a ks'
  rw [force_eq, force_eq]
  rfl

/-! ### Soundness of the search -/

abbrev SortedK (l : List Pt) : Prop := l.Pairwise (fun a b => a.1 < b.1)

/-- `Σ g_i U(a_i)` -/
def sV : List Pt → List Pt → ℕ
  | gp :: r, a :: as => gp.1 * a.2 + sV r as
  | _, _ => 0

def sM : List Pt → List Pt → ℕ
  | gp :: r, a :: as => gp.2 * a.1 + sM r as
  | _, _ => 0

def sG (l : List Pt) : ℕ := (l.map Prod.fst).sum
def sP (l : List Pt) : ℕ := (l.map Prod.snd).sum

lemma forTails_sound (f : Pt → List Pt → Bool) :
    ∀ ks : List Pt, forTails ks f = true → SortedK ks → ∀ a ∈ ks,
      ∃ s : List Pt, f a s = true ∧ SortedK s ∧ s.head? = some a ∧
        (∀ b ∈ ks, a.1 ≤ b.1 → b ∈ s) ∧ (∀ b ∈ s, b ∈ ks) := by
  intro ks
  induction ks with
  | nil => intro _ _ a ha; cases ha
  | cons c t ih =>
    intro h hs a ha
    rw [forTails_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | hat
    · exact ⟨a :: t, h.1, hs, rfl, fun b hb _ => hb, fun b hb => hb⟩
    · obtain ⟨s, h1, h2, h3, h4, h5⟩ := ih h.2 (List.pairwise_cons.1 hs).2 a hat
      refine ⟨s, h1, h2, h3, ?_, fun b hb => List.mem_cons_of_mem _ (h5 b hb)⟩
      intro b hb hab
      rcases List.mem_cons.1 hb with rfl | hbt
      · exact absurd ((List.pairwise_cons.1 hs).1 a hat) (not_lt.2 hab)
      · exact h4 b hbt hab

abbrev Chosen (as ks : List Pt) : Prop :=
  as.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ a ∈ as, a ∈ ks

lemma chosen_cons {a : Pt} {as ks : List Pt} (h : Chosen (a :: as) ks) {s : List Pt}
    (hs : ∀ b ∈ ks, a.1 ≤ b.1 → b ∈ s) : Chosen as s := by
  obtain ⟨h1, h2⟩ := h
  rw [List.pairwise_cons] at h1
  exact ⟨h1.2, fun b hb => hs b (h2 b (List.mem_cons_of_mem _ hb)) (h1.1 b hb)⟩

lemma dfsC_sound (G P lo hi : ℕ) :
    ∀ (rem ks : List Pt) (V M : ℕ), dfsC K Q Dg Dp G P lo hi rem ks V M = true → SortedK ks →
      ∀ as : List Pt, as.length = rem.length → Chosen as ks →
        finish K Q Dg Dp (V + sV rem as) (M + sM rem as) G P lo hi = true := by
  intro rem
  induction rem with
  | nil =>
    intro ks V M h _ as hl _
    rw [dfsC_nil] at h
    simpa [sV, sM] using h
  | cons gp rest ih =>
    intro ks V M h hs as hl hc
    cases as with
    | nil => simp at hl
    | cons a as =>
      rw [dfsC_cons] at h
      obtain ⟨s, h1, h2, _, h4, _⟩ := forTails_sound _ ks h hs a (hc.2 a (List.mem_cons_self ..))
      have := ih s _ _ h1 h2 as (by simpa using hl) (chosen_cons hc h4)
      simpa [sV, sM, Nat.add_assoc] using this

lemma dfsB_sound (lo : ℕ) :
    ∀ (rem ks : List Pt) (V M G P : ℕ), dfsB K Q Dg Dp top lo rem ks V M G P = true → SortedK ks →
      ∀ n ≤ rem.length, ∀ as : List Pt, as.length = (rem.drop n).length → Chosen as ks →
        ∃ hi, (hi = top ∨ ∃ a ∈ as.head?, hi = a.1) ∧ (as = [] → hi = top) ∧
          (∀ a ∈ as.head?, hi = a.1) ∧
          finish K Q Dg Dp (V + sV (rem.drop n) as) (M + sM (rem.drop n) as)
            (G + sG (rem.take n)) (P + sP (rem.take n)) lo hi = true := by
  intro rem
  induction rem with
  | nil =>
    intro ks V M G P h _ n hn as hl _
    have : n = 0 := by simpa using hn
    subst this
    have : as = [] := by simpa using hl
    subst this
    rw [dfsB_nil] at h
    exact ⟨top, Or.inl rfl, fun _ => rfl, by simp, by simpa [sV, sM, sG, sP] using h⟩
  | cons gp rest ih =>
    intro ks V M G P h hs n hn as hl hc
    rw [dfsB_cons, Bool.and_eq_true] at h
    cases n with
    | zero =>
      cases as with
      | nil => simp at hl
      | cons a as =>
        obtain ⟨s, h1, h2, _, h4, _⟩ := forTails_sound _ ks h.2 hs a (hc.2 a (List.mem_cons_self ..))
        have := dfsC_sound K Q Dg Dp G P lo a.1 rest s _ _ h1 h2 as (by simpa using hl)
          (chosen_cons hc h4)
        refine ⟨a.1, Or.inr ⟨a, rfl, rfl⟩, by simp, by simp, ?_⟩
        simpa [sV, sM, sG, sP, Nat.add_assoc] using this
    | succ n =>
      have hn' : n ≤ rest.length := by simpa using hn
      obtain ⟨hi, k1, k2, k3, k4⟩ := ih ks V M _ _ h.1 hs n hn' as (by simpa using hl) hc
      refine ⟨hi, k1, k2, k3, ?_⟩
      simpa [sG, sP, Nat.add_assoc] using k4

lemma dfsA_knots :
    ∀ (rem ks : List Pt) (V M : ℕ), dfsA K Q Dg Dp top rem ks V M = true → SortedK ks →
      ∀ as : List Pt, as.length = rem.length → Chosen as ks →
        final1 K Dg Dp (V + sV rem as) (M + sM rem as) = true := by
  intro rem
  induction rem with
  | nil =>
    intro ks V M h _ as hl _
    rw [dfsA_nil] at h
    simpa [sV, sM] using h
  | cons gp rest ih =>
    intro ks V M h hs as hl hc
    cases as with
    | nil => simp at hl
    | cons a as =>
      rw [dfsA_cons, Bool.and_eq_true] at h
      obtain ⟨s, h1, h2, _, h4, _⟩ := forTails_sound _ ks h.1 hs a (hc.2 a (List.mem_cons_self ..))
      have := ih s _ _ h1 h2 as (by simpa using hl) (chosen_cons hc h4)
      simpa [sV, sM, Nat.add_assoc] using this

lemma dfsA_block :
    ∀ (r1 : List Pt) (g : Pt) (r2 r3 ks : List Pt) (V M : ℕ),
      dfsA K Q Dg Dp top (r1 ++ g :: (r2 ++ r3)) ks V M = true → SortedK ks →
      ∀ as1 as3 : List Pt, as1.length = r1.length → as3.length = r3.length →
        Chosen (as1 ++ as3) ks →
        ∃ lo hi,
          ((lo = (ks.headD (0,0)).1 ∨ ∃ a ∈ as1, lo = a.1)) ∧
          (hi = top ∨ ∃ a ∈ as3, hi = a.1) ∧
          finish K Q Dg Dp (V + sV r1 as1 + sV r3 as3) (M + sM r1 as1 + sM r3 as3)
            (g.1 + sG r2) (g.2 + sP r2) lo hi = true := by
  intro r1
  induction r1 with
  | nil =>
    intro g r2 r3 ks V M h hs as1 as3 h1 h3 hc
    have : as1 = [] := by simpa using h1
    subst this
    rw [List.nil_append, dfsA_cons, Bool.and_eq_true] at h
    obtain ⟨hi, k1, k2, k3, k4⟩ := dfsB_sound K Q Dg Dp top _ _ ks V M _ _ h.2 hs r2.length
      (by simp) as3 (by simpa using h3) (by simpa using hc)
    refine ⟨_, hi, Or.inl rfl, ?_, ?_⟩
    · rcases k1 with k | ⟨a, ha, k⟩
      · exact Or.inl k
      · exact Or.inr ⟨a, List.mem_of_mem_head? ha, k⟩
    · simpa [sV, sM] using k4
  | cons gp r1 ih =>
    intro g r2 r3 ks V M h hs as1 as3 h1 h3 hc
    cases as1 with
    | nil => simp at h1
    | cons a as1 =>
      rw [List.cons_append, dfsA_cons, Bool.and_eq_true] at h
      rw [List.cons_append] at hc
      obtain ⟨s, k1, k2, k3, k4, _⟩ := forTails_sound _ ks h.1 hs a (hc.2 a (List.mem_cons_self ..))
      obtain ⟨lo, hi, m1, m2, m3⟩ := ih g r2 r3 s _ _ k1 k2 as1 as3 (by simpa using h1) h3
        (chosen_cons hc k4)
      refine ⟨lo, hi, ?_, m2, ?_⟩
      · rcases m1 with m | ⟨b, hb, m⟩
        · right
          refine ⟨a, List.mem_cons_self .., ?_⟩
          rw [m, List.headD_eq_head?_getD, k3]
          rfl
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, m⟩
      · simpa [sV, sM, Nat.add_assoc] using m3

/-! ### The piecewise linear function -/

variable (u : ℝ → ℝ) (Dc Du : ℕ)

noncomputable def rc (a : Pt) : ℝ := (a.1 : ℝ) / Dc
noncomputable def rv (a : Pt) : ℝ := (a.2 : ℝ) / Du
noncomputable def slope (a b : Pt) : ℝ := (rv Du b - rv Du a) / (rc Dc b - rc Dc a)

/-- `u` interpolates the knots affinely. -/
def PLon : List Pt → Prop
  | a :: b :: t =>
      a.1 < b.1 ∧ a.2 ≤ b.2 ∧
        (∀ x ∈ Set.Icc (rc Dc a) (rc Dc b), u x = rv Du a + slope Dc Du a b * (x - rc Dc a)) ∧
        PLon (b :: t)
  | [a] => u (rc Dc a) = rv Du a
  | [] => False

def lastC : List Pt → ℕ
  | [] => 0
  | [a] => a.1
  | _ :: b :: t => lastC (b :: t)

variable {u Dc Du}

lemma rc_lt (hDc : 0 < Dc) {a b : Pt} (h : a.1 < b.1) : rc Dc a < rc Dc b := by
  unfold rc
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hDc)

lemma rc_le {a b : Pt} (h : a.1 ≤ b.1) : rc Dc a ≤ rc Dc b := by
  unfold rc
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma PLon_head : ∀ (a : Pt) (t : List Pt), PLon u Dc Du (a :: t) → u (rc Dc a) = rv Du a := by
  intro a t h
  cases t with
  | nil => exact h
  | cons b t =>
    have := h.2.2.1 (rc Dc a) ⟨le_rfl, rc_le h.1.le⟩
    simpa using this

lemma PLon_sorted : ∀ l : List Pt, PLon u Dc Du l → SortedK l := by
  intro l
  induction l with
  | nil => intro h; exact h.elim
  | cons a t ih =>
    intro h
    cases t with
    | nil => exact List.pairwise_singleton _ _
    | cons b t =>
      have hs := ih h.2.2.2
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, hs⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.1 hs).1 c hc)

lemma PLon_mem : ∀ l : List Pt, PLon u Dc Du l → ∀ a ∈ l, u (rc Dc a) = rv Du a ∧
    a.1 ≤ lastC l := by
  intro l
  induction l with
  | nil => intro h; exact h.elim
  | cons a t ih =>
    intro h c hc
    cases t with
    | nil =>
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨h, le_rfl⟩
    | cons b t =>
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨PLon_head _ _ h, le_trans h.1.le (ih h.2.2.2 b (List.mem_cons_self ..)).2⟩
      · exact ih h.2.2.2 c hc

lemma lastC_ge (a : Pt) (t : List Pt) (h : PLon u Dc Du (a :: t)) : a.1 ≤ lastC (a :: t) :=
  (PLon_mem _ h a (List.mem_cons_self ..)).2

lemma PLon_cont (hDc : 0 < Dc) : ∀ (t : List Pt) (a : Pt), PLon u Dc Du (a :: t) →
    ContinuousOn u (Set.Icc (rc Dc a) ((lastC (a :: t) : ℝ) / Dc)) := by
  intro t
  induction t with
  | nil =>
    intro a _
    have : ((lastC [a] : ℕ) : ℝ) / Dc = rc Dc a := rfl
    rw [this, Set.Icc_self]
    exact continuousOn_singleton _ _
  | cons b t ih =>
    intro a h
    have hb := ih b h.2.2.2
    have hab : rc Dc a ≤ rc Dc b := rc_le h.1.le
    have hbl : rc Dc b ≤ ((lastC (b :: t) : ℕ) : ℝ) / Dc :=
      rc_le (a := b) (b := (lastC (b :: t), 0)) (lastC_ge b t h.2.2.2)
    have h1 : ContinuousOn u (Set.Icc (rc Dc a) (rc Dc b)) := by
      refine ContinuousOn.congr (f := fun x => rv Du a + slope Dc Du a b * (x - rc Dc a)) ?_
        (fun x hx => h.2.2.1 x hx)
      fun_prop
    have := h1.union_of_isClosed hb isClosed_Icc isClosed_Icc
    rwa [Set.Icc_union_Icc_eq_Icc hab hbl] at this

/-- Local shape of `u` at an interior point: one-sided slopes. -/
lemma PLon_local (hDc : 0 < Dc) : ∀ (t : List Pt) (a : Pt), PLon u Dc Du (a :: t) →
    ∀ z : ℝ, rc Dc a < z → z < ((lastC (a :: t) : ℕ) : ℝ) / Dc →
      ∃ δ > 0, ∃ sL sR : ℝ,
        (∀ s, 0 ≤ s → s < δ → u (z + s) = u z + sR * s ∧ u (z - s) = u z - sL * s) ∧
        (sL = sR ∨ ∃ p b q : Pt, b ∈ a :: t ∧ z = rc Dc b ∧ sL = slope Dc Du p b ∧
          sR = slope Dc Du b q ∧ p.1 < b.1 ∧ b.1 < q.1 ∧ p.2 ≤ b.2 ∧ b.2 ≤ q.2 ∧
          ((b.2 - p.2) * (q.1 - b.1) < (q.2 - b.2) * (b.1 - p.1) → b ∈ convs (a :: t))) := by
  intro t
  induction t with
  | nil =>
    intro a _ z h1 h2
    have : ((lastC [a] : ℕ) : ℝ) / Dc = rc Dc a := rfl
    rw [this] at h2
    exact absurd h2 (not_lt.2 h1.le)
  | cons b t ih =>
    intro a h z h1 h2
    have hab := h.1
    have habr : rc Dc a < rc Dc b := rc_lt hDc hab
    have haff := h.2.2.1
    rcases lt_trichotomy z (rc Dc b) with hz | hz | hz
    · -- inside the first piece
      refine ⟨min (z - rc Dc a) (rc Dc b - z), lt_min (by linarith) (by linarith),
        slope Dc Du a b, slope Dc Du a b, ?_, Or.inl rfl⟩
      intro s hs0 hs
      have s1 : s < z - rc Dc a := lt_of_lt_of_le hs (min_le_left _ _)
      have s2 : s < rc Dc b - z := lt_of_lt_of_le hs (min_le_right _ _)
      rw [haff z ⟨h1.le, hz.le⟩, haff (z+s) ⟨by linarith, by linarith⟩,
        haff (z-s) ⟨by linarith, by linarith⟩]
      constructor <;> ring
    · -- at the knot b
      cases t with
      | nil =>
        have : ((lastC [a, b] : ℕ) : ℝ) / Dc = rc Dc b := rfl
        rw [this, hz] at h2
        exact absurd h2 (lt_irrefl _)
      | cons c t =>
        have htail := h.2.2.2
        have hbc := htail.1
        have hbcr : rc Dc b < rc Dc c := rc_lt hDc hbc
        have haff2 := htail.2.2.1
        refine ⟨min (rc Dc b - rc Dc a) (rc Dc c - rc Dc b), lt_min (by linarith) (by linarith),
          slope Dc Du a b, slope Dc Du b c, ?_, Or.inr ⟨a, b, c, ?_, hz, rfl, rfl, hab, hbc,
            h.2.1, htail.2.1, ?_⟩⟩
        · intro s hs0 hs
          have s1 : s < rc Dc b - rc Dc a := lt_of_lt_of_le hs (min_le_left _ _)
          have s2 : s < rc Dc c - rc Dc b := lt_of_lt_of_le hs (min_le_right _ _)
          have ub : u (rc Dc b) = rv Du b := PLon_head _ _ htail
          subst hz
          constructor
          · rw [haff2 _ ⟨by linarith, by linarith⟩, ub]; ring
          · rw [haff _ ⟨by linarith, by linarith⟩, ub]
            have : rv Du b = rv Du a + slope Dc Du a b * (rc Dc b - rc Dc a) := by
              unfold slope
              have : rc Dc b - rc Dc a ≠ 0 := by linarith
              field_simp
              ring
            rw [this]; ring
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · intro hc
          show b ∈ convs (a :: b :: c :: t)
          rw [convs, if_pos hc]
          exact List.mem_append_left _ (List.mem_singleton_self _)
    · -- beyond b
      have : ((lastC (a :: b :: t) : ℕ) : ℝ) = ((lastC (b :: t) : ℕ) : ℝ) := rfl
      rw [this] at h2
      obtain ⟨δ, hδ, sL, sR, k1, k2⟩ := ih b h.2.2.2 z hz h2
      refine ⟨δ, hδ, sL, sR, k1, ?_⟩
      rcases k2 with k | ⟨p, b', q, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩
      · exact Or.inl k
      · refine Or.inr ⟨p, b', q, List.mem_cons_of_mem _ m1, m2, m3, m4, m5, m6, m7, m8, ?_⟩
        intro hc
        have := m9 hc
        cases t with
        | nil => simp [convs] at this
        | cons c t =>
          show b' ∈ convs (a :: b :: c :: t)
          rw [convs]
          exact List.mem_append_right _ this

lemma slope_cross (hDc : 0 < Dc) (hDu : 0 < Du) {p b q : Pt} (h1 : p.1 < b.1) (h2 : b.1 < q.1)
    (h3 : p.2 ≤ b.2) (h4 : b.2 ≤ q.2) (h : slope Dc Du p b < slope Dc Du b q) :
    (b.2 - p.2) * (q.1 - b.1) < (q.2 - b.2) * (b.1 - p.1) := by
  have c1 : (0:ℝ) < rc Dc b - rc Dc p := sub_pos.2 (rc_lt hDc h1)
  have c2 : (0:ℝ) < rc Dc q - rc Dc b := sub_pos.2 (rc_lt hDc h2)
  unfold slope at h
  rw [div_lt_div_iff₀ c1 c2] at h
  have hDcr : (0:ℝ) < Dc := by exact_mod_cast hDc
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  unfold rc rv at h
  have key : ((b.2:ℝ) - p.2) * ((q.1:ℝ) - b.1) < ((q.2:ℝ) - b.2) * ((b.1:ℝ) - p.1) := by
    have e : ∀ x y z w : ℝ, (x / (Du:ℝ) - y / Du) * (z / (Dc:ℝ) - w / Dc)
        = (x - y) * (z - w) / (Du * Dc) := by
      intros; field_simp
    rw [e, e] at h
    exact (div_lt_div_iff_of_pos_right (mul_pos hDur hDcr)).1 h
  have : (((b.2 - p.2) * (q.1 - b.1) : ℕ) : ℝ) < (((q.2 - b.2) * (b.1 - p.1) : ℕ) : ℝ) := by
    push_cast [h3, h2.le, h4, h1.le]
    exact key
  exact_mod_cast this

/-! ### From the integer checks to real inequalities -/

lemma onPiece_sound (num den : ℕ) (f : Pt → Pt → Bool) :
    ∀ (t : List Pt) (a : Pt), PLon u Dc Du (a :: t) → a.1 * den ≤ num →
      onPiece (a :: t) num den f = true →
      ∃ p q : Pt, f p q = true ∧ p.1 < q.1 ∧ p.2 ≤ q.2 ∧ p.1 * den ≤ num ∧ num ≤ q.1 * den ∧
        (∀ x ∈ Set.Icc (rc Dc p) (rc Dc q), u x = rv Du p + slope Dc Du p q * (x - rc Dc p)) := by
  intro t
  induction t with
  | nil => intro a _ _ h; simp [onPiece] at h
  | cons b t ih =>
    intro a hP hlo h
    rw [onPiece_cons] at h
    by_cases hle : num ≤ b.1 * den
    · rw [Nat.ble_eq_true_of_le hle] at h
      exact ⟨a, b, h, hP.1, hP.2.1, hlo, hle, hP.2.2.1⟩
    · have : Nat.ble num (b.1 * den) = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; exact hle
      rw [this] at h
      exact ih b hP.2.2.2 (by omega) h

/-- Value of `u` at `num/(den*Dc)` on the piece found. -/
lemma piece_value (hDc : 0 < Dc) (hDu : 0 < Du) {p q : Pt} {num den : ℕ} (hden : 0 < den)
    (h1 : p.1 < q.1) (h2 : p.2 ≤ q.2) (h3 : p.1 * den ≤ num) (h4 : num ≤ q.1 * den)
    (haff : ∀ x ∈ Set.Icc (rc Dc p) (rc Dc q), u x = rv Du p + slope Dc Du p q * (x - rc Dc p)) :
    u ((num:ℝ) / den / Dc)
      = (((p.2 * den * (q.1 - p.1) + (num - p.1 * den) * (q.2 - p.2) : ℕ)) : ℝ)
          / (den * (q.1 - p.1 : ℕ) * Du) := by
  have hDcr : (0:ℝ) < Dc := by exact_mod_cast hDc
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  have hdr : (0:ℝ) < den := by exact_mod_cast hden
  have hpq : (0:ℝ) < (q.1:ℝ) - p.1 := sub_pos.2 (by exact_mod_cast h1)
  have hx : (num:ℝ) / den / Dc ∈ Set.Icc (rc Dc p) (rc Dc q) := by
    unfold rc
    constructor
    · apply div_le_div_of_nonneg_right _ hDcr.le
      rw [le_div_iff₀ hdr]; exact_mod_cast h3
    · apply div_le_div_of_nonneg_right _ hDcr.le
      rw [div_le_iff₀ hdr]; exact_mod_cast h4
  rw [haff _ hx]
  unfold slope rc rv
  push_cast [h1.le, h2, h3]
  have : (q.1:ℝ) - p.1 ≠ 0 := hpq.ne'
  have : (q.1:ℝ) / Dc - p.1 / Dc ≠ 0 := by
    rw [← sub_div]; exact (div_pos hpq hDcr).ne'
  field_simp

lemma final1_sound (hDc : 0 < Dc) (hDu : 0 < Du) (hDg : 0 < Dg) (hDp : 0 < Dp)
    (a : Pt) (t : List Pt) (hP : PLon u Dc Du (a :: t)) (V M : ℕ) (hM : a.1 * Dp ≤ M)
    (h : final1 (a :: t) Dg Dp V M = true) :
    (V:ℝ) / Dg / Du ≤ u ((M:ℝ) / Dp / Dc) := by
  obtain ⟨p, q, hf, h1, h2, h3, h4, haff⟩ := onPiece_sound (u := u) (Dc := Dc) (Du := Du)
    M Dp _ t a hP hM h
  rw [piece_value hDc hDu hDp h1 h2 h3 h4 haff]
  rw [Nat.ble_eq] at hf
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at hf
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  have hDgr : (0:ℝ) < Dg := by exact_mod_cast hDg
  have hDpr : (0:ℝ) < Dp := by exact_mod_cast hDp
  have hpq : (0:ℝ) < ((q.1 - p.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt h1
  rw [div_div, div_le_div_iff₀ (mul_pos hDgr hDur) (mul_pos (mul_pos hDpr hpq) hDur)]
  have hc : ((V * (q.1 - p.1) * Dp : ℕ) : ℝ)
      ≤ ((Dg * (p.2 * (q.1 - p.1) * Dp + (M - p.1 * Dp) * (q.2 - p.2)) : ℕ) : ℝ) := by
    exact_mod_cast hf
  have := mul_le_mul_of_nonneg_right hc hDur.le
  have e1 : ((p.2 * Dp * (q.1 - p.1) + (M - p.1 * Dp) * (q.2 - p.2) : ℕ) : ℝ)
      = ((p.2 * (q.1 - p.1) * Dp + (M - p.1 * Dp) * (q.2 - p.2) : ℕ) : ℝ) := by
    congr 1; ring
  rw [e1]
  simp only [Nat.cast_mul] at this ⊢
  linarith

lemma finQ_sound (hDc : 0 < Dc) (hDu : 0 < Du) (hDg : 0 < Dg) (hDp : 0 < Dp)
    (a : Pt) (t : List Pt) (hP : PLon u Dc Du (a :: t)) (V M G P lo hi : ℕ) (q : Pt)
    (hMq : M ≤ q.1 * Dp) (hlo : lo * P ≤ q.1 * Dp - M) (hhi : q.1 * Dp - M ≤ hi * P)
    (hPpos : 0 < P) (halo : a.1 ≤ lo)
    (h : finQ (a :: t) Dg Dp V M G P lo hi q = true) :
    (V:ℝ) / Dg / Du + (G:ℝ) / Dg * u (((q.1 * Dp - M : ℕ) : ℝ) / P / Dc) ≤ (q.2:ℝ) / Du := by
  rw [finQ] at h
  simp only [Nat.mul_eq, Nat.sub_eq] at h
  rw [Nat.ble_eq_true_of_le hMq, cond_true, Nat.ble_eq_true_of_le hlo, cond_true,
    Nat.ble_eq_true_of_le hhi, cond_true, Nat.ble_eq_true_of_le (show 1 ≤ P from hPpos), cond_true,
    finV] at h
  have haN : a.1 * P ≤ q.1 * Dp - M := le_trans (Nat.mul_le_mul_right _ halo) hlo
  obtain ⟨p, r, hf, h1, h2, h3, h4, haff⟩ := onPiece_sound (u := u) (Dc := Dc) (Du := Du)
    (q.1 * Dp - M) P _ t a hP haN h
  rw [piece_value hDc hDu hPpos h1 h2 h3 h4 haff]
  rw [Nat.ble_eq] at hf
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at hf
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  have hDgr : (0:ℝ) < Dg := by exact_mod_cast hDg
  have hPr : (0:ℝ) < P := by exact_mod_cast hPpos
  have hpq : (0:ℝ) < ((r.1 - p.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h1
  set N0 := q.1 * Dp - M with hN0
  set W := ((p.2 * P * (r.1 - p.1) + (N0 - p.1 * P) * (r.2 - p.2) : ℕ) : ℝ) with hW
  set d := ((r.1 - p.1 : ℕ) : ℝ) with hd
  have hc : (V:ℝ) * P * d + G * W ≤ Dg * q.2 * P * d := by
    have : ((V * P * (r.1 - p.1) + G * (p.2 * P * (r.1 - p.1) + (N0 - p.1 * P) * (r.2 - p.2)) : ℕ) : ℝ)
        ≤ ((Dg * q.2 * P * (r.1 - p.1) : ℕ) : ℝ) := by exact_mod_cast hf
    rw [hW, hd]
    simp only [Nat.cast_add, Nat.cast_mul] at this ⊢
    exact this
  have e : (V:ℝ) / Dg / Du + (G:ℝ) / Dg * (W / (P * d * Du))
      = ((V:ℝ) * P * d + G * W) / (Dg * P * d * Du) := by
    field_simp
  rw [e, div_le_div_iff₀ (mul_pos (mul_pos (mul_pos hDgr hPr) hpq) hDur) hDur]
  have := mul_le_mul_of_nonneg_right hc hDur.le
  linarith

end Cert
end LPB1


namespace LPB1
namespace Cert

variable {u : ℝ → ℝ} {Dc Du Dg Dp : ℕ}

lemma sV_range (r a : ℕ → Pt) (s len : ℕ) :
    sV ((List.range' s len).map r) ((List.range' s len).map a)
      = ∑ j ∈ Finset.Ico s (s+len), (r j).1 * (a j).2 := by
  induction len generalizing s with
  | zero => simp [sV]
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, sV, ih,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (len+1))]
    congr 2
    rw [show s + 1 + len = s + (len + 1) by omega]

lemma sM_range (r a : ℕ → Pt) (s len : ℕ) :
    sM ((List.range' s len).map r) ((List.range' s len).map a)
      = ∑ j ∈ Finset.Ico s (s+len), (r j).2 * (a j).1 := by
  induction len generalizing s with
  | zero => simp [sM]
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, sM, ih,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (len+1))]
    congr 2
    rw [show s + 1 + len = s + (len + 1) by omega]

lemma sG_range (r : ℕ → Pt) (s len : ℕ) :
    sG ((List.range' s len).map r) = ∑ j ∈ Finset.Ico s (s+len), (r j).1 := by
  induction len generalizing s with
  | zero => simp [sG]
  | succ len ih =>
    rw [List.range'_succ, Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (len+1))]
    show (r s).1 + sG ((List.range' (s+1) len).map r) = _
    rw [ih, show s + 1 + len = s + (len + 1) by omega]

lemma sP_range (r : ℕ → Pt) (s len : ℕ) :
    sP ((List.range' s len).map r) = ∑ j ∈ Finset.Ico s (s+len), (r j).2 := by
  induction len generalizing s with
  | zero => simp [sP]
  | succ len ih =>
    rw [List.range'_succ, Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (len+1))]
    show (r s).2 + sP ((List.range' (s+1) len).map r) = _
    rw [ih, show s + 1 + len = s + (len + 1) by omega]

/-- The check of one instance. -/
noncomputable def check (K : List Pt) (Dg Dp : ℕ) (rem : List Pt) : Bool :=
  dfsA K (convs K) Dg Dp (lastC K) rem K 0 0

/-- **Soundness of the certificate.** -/
theorem check_sound (hDc : 0 < Dc) (hDu : 0 < Du) (hDg : 0 < Dg) (hDp : 0 < Dp)
    (a0 : Pt) (t : List Pt) (hP : PLon u Dc Du (a0 :: t)) (r : ℕ → Pt) (n : ℕ)
    (hg : ∑ j ∈ Finset.range n, (r j).1 = Dg) (hp : ∑ j ∈ Finset.range n, (r j).2 = Dp)
    (hchk : check (a0 :: t) Dg Dp ((List.range' 0 n).map r) = true)
    (w : ℕ → ℝ) (hw : ∀ i j, i ≤ j → j < n → w i ≤ w j)
    (hwI : ∀ i < n, w i ∈ Set.Icc (rc Dc a0) ((lastC (a0 :: t) : ℝ) / Dc)) :
    ∑ j ∈ Finset.range n, ((r j).1 : ℝ) / Dg * u (w j)
      ≤ u (∑ j ∈ Finset.range n, ((r j).2 : ℝ) / Dp * w j) := by
  classical
  set K := a0 :: t with hK
  set c0 := rc Dc a0 with hc0
  set c1 := ((lastC K : ℕ) : ℝ) / Dc with hc1
  set γ : Fin n → ℝ := fun i => ((r i).1 : ℝ) / Dg with hγ
  set π : Fin n → ℝ := fun i => ((r i).2 : ℝ) / Dp with hπ
  have hDgr : (0:ℝ) < Dg := by exact_mod_cast hDg
  have hDpr : (0:ℝ) < Dp := by exact_mod_cast hDp
  have hDcr : (0:ℝ) < Dc := by exact_mod_cast hDc
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  have hπ0 : ∀ i, 0 ≤ π i := fun i => by simp only [hπ]; positivity
  have hπ1 : ∑ i, π i = 1 := by
    simp only [hπ]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((r i).2 : ℝ) / Dp), ← Finset.sum_div,
      ← Nat.cast_sum, hp, div_self hDpr.ne']
  have hmeanI : ∀ x : Fin n → ℝ, x ∈ MonoBox n c0 c1 → ∑ i, π i * x i ∈ Set.Icc c0 c1 := by
    intro x hx
    constructor
    · calc c0 = ∑ i, π i * c0 := by rw [← Finset.sum_mul, hπ1, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).1 (hπ0 i))
    · calc ∑ i, π i * x i ≤ ∑ i, π i * c1 :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).2 (hπ0 i))
        _ = c1 := by rw [← Finset.sum_mul, hπ1, one_mul]
  have hucont : ContinuousOn u (Set.Icc c0 c1) := PLon_cont hDc t a0 hP
  set f : (Fin n → ℝ) → ℝ := fun x => ∑ i, γ i * u (x i) - u (∑ i, π i * x i) with hf
  have hfc : ContinuousOn f (MonoBox n c0 c1) := by
    apply ContinuousOn.sub
    · refine continuousOn_finset_sum _ (fun i _ => continuousOn_const.mul ?_)
      exact hucont.comp (continuous_apply i).continuousOn (fun x hx => hx.2 i)
    · refine hucont.comp (Continuous.continuousOn (by fun_prop)) (fun x hx => hmeanI x hx)
  set wv : Fin n → ℝ := fun i => w i with hwv
  have hwv_mem : wv ∈ MonoBox n c0 c1 :=
    ⟨fun i j hij => hw i j hij j.2, fun i => hwI i i.2⟩
  have hgoal : f wv = ∑ j ∈ Finset.range n, ((r j).1 : ℝ) / Dg * u (w j)
      - u (∑ j ∈ Finset.range n, ((r j).2 : ℝ) / Dp * w j) := by
    simp only [hf, hγ, hπ, hwv]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((r i).1 : ℝ) / Dg * u (w i)),
      Fin.sum_univ_eq_sum_range (fun i => ((r i).2 : ℝ) / Dp * w i)]
  suffices h : f wv ≤ 0 by rw [hgoal] at h; linarith
  obtain ⟨x, hxK, hxmax, hxext⟩ := exists_extremal_max _ (isCompact_monoBox n c0 c1)
    ⟨wv, hwv_mem⟩ f hfc
  refine le_trans (hxmax wv hwv_mem) ?_
  set m := ∑ i, π i * x i with hm
  let IsKnot : ℝ → Prop := fun z => ∃ b ∈ K, z = rc Dc b
  have hc0K : IsKnot c0 := ⟨a0, List.mem_cons_self .., rfl⟩
  have hlast : ∀ (s : List Pt) (a : Pt), ∃ b ∈ a :: s, b.1 = lastC (a :: s) := by
    intro s
    induction s with
    | nil => intro a; exact ⟨a, List.mem_cons_self .., rfl⟩
    | cons b s ih =>
      intro a
      obtain ⟨c, hc, e⟩ := ih b
      exact ⟨c, List.mem_cons_of_mem _ hc, e⟩
  have hc1K : IsKnot c1 := by
    obtain ⟨b, hb, e⟩ := hlast t a0
    refine ⟨b, hb, ?_⟩
    rw [hc1, rc, e]
  have hint : ∀ i, ¬ IsKnot (x i) → x i ∈ Set.Ioo c0 c1 := by
    intro i hi
    refine ⟨lt_of_le_of_ne (hxK.2 i).1 ?_, lt_of_le_of_ne (hxK.2 i).2 ?_⟩
    · intro e; exact hi (e ▸ hc0K)
    · intro e; exact hi (e ▸ hc1K)
  -- affine shape at a non-knot value
  have haff : ∀ i, ¬ IsKnot (x i) → ∃ δ > 0, ∃ s : ℝ, ∀ e : ℝ, |e| < δ → u (x i + e) = u (x i) + s * e := by
    intro i hi
    obtain ⟨δ, hδ, sL, sR, k1, k2⟩ := PLon_local hDc t a0 hP (x i) (hint i hi).1 (hint i hi).2
    have hs : sL = sR := by
      rcases k2 with k | ⟨p, b, q, m1, m2, _⟩
      · exact k
      · exact absurd ⟨b, m1, m2⟩ hi
    refine ⟨δ, hδ, sR, fun e he => ?_⟩
    rcases le_total 0 e with h0 | h0
    · exact (k1 e h0 (by rwa [abs_of_nonneg h0] at he)).1
    · have := (k1 (-e) (by linarith) (by rwa [abs_of_nonpos h0] at he)).2
      rw [sub_neg_eq_add] at this
      rw [this, hs]; ring
  set B : ℝ → Finset (Fin n) := fun z => Finset.univ.filter (fun i => x i = z) with hB
  set PB : ℝ → ℝ := fun z => ∑ i ∈ B z, π i with hPB
  set GB : ℝ → ℝ := fun z => ∑ i ∈ B z, γ i with hGB
  have hPB0 : ∀ z, 0 ≤ PB z := fun z => Finset.sum_nonneg (fun i _ => hπ0 i)
  -- effect of moving blocks
  have hmoveV : ∀ (z : ℝ) (s e : ℝ), (u (z + e) = u z + s * e) →
      ∑ i, γ i * u (x i + if x i = z then e else 0) = ∑ i, γ i * u (x i) + GB z * (s * e) := by
    intro z s e he
    have : ∀ i, γ i * u (x i + if x i = z then e else 0)
        = γ i * u (x i) + (if x i = z then γ i * (s * e) else 0) := by
      intro i
      split
      · next h => rw [h, he]; ring
      · simp
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_mul]
  have hmoveM : ∀ (z e : ℝ), ∑ i, π i * (x i + if x i = z then e else 0) = m + PB z * e := by
    intro z e
    have : ∀ i, π i * (x i + if x i = z then e else 0) = π i * x i + (if x i = z then π i * e else 0) := by
      intro i
      split <;> ring
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_mul]
  -- (1) every non-knot block has positive mass and the mean is a convex kink
  have hcl : ∀ i0, ¬ IsKnot (x i0) → 0 < PB (x i0) ∧ ∃ q ∈ convs K, m = rc Dc q := by
    intro i0 hi0
    set z := x i0 with hz
    obtain ⟨δ1, hδ1, s, hs⟩ := haff i0 hi0
    obtain ⟨δ2, hδ2, hmv⟩ := blocks_move hxK {z} (fun y hy => by
      rw [Finset.mem_singleton] at hy; rw [hy]; exact hint i0 hi0)
    have hbox : ∀ e : ℝ, |e| < δ2 → (fun i => x i + if x i = z then e else 0) ∈ MonoBox n c0 c1 := by
      intro e he
      refine hmv (fun y => if y = z then e else 0) (fun y hy => ?_) (fun y => ?_)
      · rw [Finset.mem_singleton] at hy
        simp [hy]
      · by_cases h : y = z
        · simp [h, he]
        · simp [h, hδ2]
    -- the common contradiction
    have key : ∀ δ3 > 0, (∀ e, 0 < e → e < δ3 → u (m + PB z * e) + u (m - PB z * e) ≤ 2 * u m) → False := by
      intro δ3 hδ3 hconc
      set e := min δ1 (min δ2 δ3) / 2 with he
      have hmin : 0 < min δ1 (min δ2 δ3) := lt_min hδ1 (lt_min hδ2 hδ3)
      have he0 : 0 < e := by positivity
      have h1 : e < δ1 := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
      have h2 : e < δ2 := lt_of_lt_of_le (half_lt_self hmin) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : e < δ3 := lt_of_lt_of_le (half_lt_self hmin) (le_trans (min_le_right _ _) (min_le_right _ _))
      set v : Fin n → ℝ := fun i => if x i = z then e else 0 with hv
      have ep : x + v = (fun i => x i + if x i = z then e else 0) := rfl
      have em : x - v = (fun i => x i + if x i = z then -e else 0) := by
        funext i
        simp only [Pi.sub_apply, hv]
        split <;> ring
      have b1 : x + v ∈ MonoBox n c0 c1 := by rw [ep]; exact hbox e (by rwa [abs_of_pos he0])
      have b2 : x - v ∈ MonoBox n c0 c1 := by
        rw [em]; exact hbox (-e) (by rwa [abs_neg, abs_of_pos he0])
      have f1 : f (x+v) = ∑ i, γ i * u (x i) + GB z * (s * e) - u (m + PB z * e) := by
        rw [ep]; simp only [hf]
        rw [hmoveV z s e (hs e (by rwa [abs_of_pos he0])), hmoveM]
      have f2 : f (x-v) = ∑ i, γ i * u (x i) + GB z * (s * -e) - u (m - PB z * e) := by
        rw [em]; simp only [hf]
        rw [hmoveV z s (-e) (hs (-e) (by rwa [abs_neg, abs_of_pos he0])), hmoveM]
        rw [mul_neg (PB z), ← sub_eq_add_neg]
      have fx : f x = ∑ i, γ i * u (x i) - u m := rfl
      have := hxext v b1 b2 (by rw [f1, f2, fx]; have := hconc e he0 h3; linarith)
      have h0 := congrFun this i0
      simp only [hv, Pi.zero_apply, ← hz, if_true] at h0
      exact he0.ne' h0
    have hPz : 0 < PB z := by
      rcases eq_or_lt_of_le (hPB0 z) with h | h
      · exact absurd (key 1 one_pos (fun e _ _ => by rw [← h]; simp [two_mul])) not_false
      · exact h
    refine ⟨hPz, ?_⟩
    by_contra hno
    -- the mean is interior
    have hmI := hmeanI x hxK
    have hπi : ∃ i ∈ B z, 0 < π i := by
      by_contra hc
      push Not at hc
      exact absurd (Finset.sum_nonpos hc) (not_le.2 hPz)
    obtain ⟨j, hj, hπj⟩ := hπi
    have hxj : x j = z := (Finset.mem_filter.1 hj).2
    have hzI := hint i0 hi0
    rw [← hz] at hzI
    have m1 : c0 < m := by
      have : ∑ i, π i * c0 < ∑ i, π i * x i :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hxK.2 i).1 (hπ0 i))
          ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hxj ▸ hzI.1) hπj⟩
      rwa [← Finset.sum_mul, hπ1, one_mul] at this
    have m2 : m < c1 := by
      have : ∑ i, π i * x i < ∑ i, π i * c1 :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hxK.2 i).2 (hπ0 i))
          ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hxj ▸ hzI.2) hπj⟩
      rwa [← Finset.sum_mul, hπ1, one_mul] at this
    obtain ⟨δ, hδ, sL, sR, k1, k2⟩ := PLon_local hDc t a0 hP m m1 m2
    have hle : sR ≤ sL := by
      rcases k2 with k | ⟨p, b, q, mem, mb, eL, eR, h1, h2, h3, h4, hcv⟩
      · exact le_of_eq k.symm
      · by_contra hlt
        push Not at hlt
        rw [eL, eR] at hlt
        exact hno ⟨b, hcv (slope_cross hDc hDu h1 h2 h3 h4 hlt), mb⟩
    refine key (δ / PB z) (div_pos hδ hPz) (fun e he0 he => ?_)
    have hs0 : 0 ≤ PB z * e := mul_nonneg hPz.le he0.le
    have hsδ : PB z * e < δ := by
      rw [lt_div_iff₀ hPz] at he; linarith
    obtain ⟨a1, a2⟩ := k1 _ hs0 hsδ
    rw [a1, a2]
    have := mul_le_mul_of_nonneg_right hle hs0
    linarith
  -- (2) only one non-knot value
  have huniq : ∀ i0 i1, ¬ IsKnot (x i0) → ¬ IsKnot (x i1) → x i0 = x i1 := by
    intro i0 i1 hi0 hi1
    by_contra hne
    set z := x i0 with hz
    set z' := x i1 with hz'
    obtain ⟨δ1, hδ1, s, hs⟩ := haff i0 hi0
    obtain ⟨δ1', hδ1', s', hs'⟩ := haff i1 hi1
    have hP1 := (hcl i0 hi0).1
    have hP2 := (hcl i1 hi1).1
    rw [← hz] at hP1
    rw [← hz'] at hP2
    obtain ⟨δ2, hδ2, hmv⟩ := blocks_move hxK {z, z'} (fun y hy => by
      rcases Finset.mem_insert.1 hy with h | h
      · rw [h]; exact hint i0 hi0
      · rw [Finset.mem_singleton] at h; rw [h]; exact hint i1 hi1)
    set M := PB z + PB z' with hM
    have hM0 : 0 < M := by positivity
    set e := min δ1 (min δ1' δ2) / (2 * M) with he
    have hmin : 0 < min δ1 (min δ1' δ2) := lt_min hδ1 (lt_min hδ1' hδ2)
    have he0 : 0 < e := by positivity
    have hbnd : ∀ P : ℝ, 0 ≤ P → P ≤ M → |e * P| < min δ1 (min δ1' δ2) := by
      intro P h0 h1
      rw [abs_of_nonneg (mul_nonneg he0.le h0)]
      have : e * M = min δ1 (min δ1' δ2) / 2 := by rw [he]; field_simp
      have := mul_le_mul_of_nonneg_left h1 he0.le
      linarith [half_lt_self hmin]
    have b1 := hbnd (PB z') hP2.le (by linarith)
    have b2 := hbnd (PB z) hP1.le (by linarith)
    set v : Fin n → ℝ := fun i => (if x i = z then e * PB z' else 0) + (if x i = z' then -(e * PB z) else 0)
      with hv
    have hbox : ∀ σ : ℝ, |σ| = 1 → x + σ • v ∈ MonoBox n c0 c1 := by
      intro σ hσ
      have := hmv (fun y => σ * ((if y = z then e * PB z' else 0) + (if y = z' then -(e * PB z) else 0)))
        (fun y hy => by
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          simp [hy.1, hy.2])
        (fun y => by
          rw [abs_mul, hσ, one_mul]
          have l1 : |e * PB z'| < δ2 := lt_of_lt_of_le b1 (le_trans (min_le_right _ _) (min_le_right _ _))
          have l2 : |e * PB z| < δ2 := lt_of_lt_of_le b2 (le_trans (min_le_right _ _) (min_le_right _ _))
          by_cases h1 : y = z
          · have h2 : y ≠ z' := h1 ▸ hne
            rwa [if_pos h1, if_neg h2, add_zero]
          · by_cases h2 : y = z'
            · rwa [if_neg h1, if_pos h2, zero_add, abs_neg]
            · simp [h1, h2, hδ2])
      exact this
    have hfv : ∀ σ : ℝ, |σ| = 1 →
        f (x + σ • v) = f x + σ * (GB z * s * (e * PB z') - GB z' * s' * (e * PB z)) := by
      intro σ hσ
      have c1' : |σ * (e * PB z')| < δ1 := by
        rw [abs_mul, hσ, one_mul]; exact lt_of_lt_of_le b1 (min_le_left _ _)
      have c2' : |σ * -(e * PB z)| < δ1' := by
        rw [abs_mul, hσ, one_mul, abs_neg]
        exact lt_of_lt_of_le b2 (le_trans (min_le_right _ _) (min_le_left _ _))
      have hV : ∑ i, γ i * u ((x + σ • v) i) = ∑ i, γ i * u (x i)
          + GB z * (s * (σ * (e * PB z'))) + GB z' * (s' * (σ * -(e * PB z))) := by
        have : ∀ i, γ i * u ((x + σ • v) i) = γ i * u (x i)
            + (if x i = z then γ i * (s * (σ * (e * PB z'))) else 0)
            + (if x i = z' then γ i * (s' * (σ * -(e * PB z))) else 0) := by
          intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
          by_cases h1 : x i = z
          · have h2 : x i ≠ z' := h1 ▸ hne
            rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, add_zero, add_zero, h1, hs _ c1']
            ring
          · by_cases h2 : x i = z'
            · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, zero_add, add_zero, h2, hs' _ c2']
              ring
            · simp [h1, h2]
        rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul]
      have hMn : ∑ i, π i * (x + σ • v) i = m := by
        have : ∀ i, π i * (x + σ • v) i = π i * x i
            + (if x i = z then π i * (σ * (e * PB z')) else 0)
            + (if x i = z' then π i * (σ * -(e * PB z)) else 0) := by
          intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
          split <;> split <;> ring
        rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul]
        show m + PB z * (σ * (e * PB z')) + PB z' * (σ * -(e * PB z)) = m
        ring
      simp only [hf]
      rw [hV, hMn]
      ring
    have e1 : x + v = x + (1:ℝ) • v := by rw [one_smul]
    have e2 : x - v = x + (-1:ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
    have := hxext v (e1 ▸ hbox 1 abs_one) (e2 ▸ hbox (-1) (by simp))
      (by rw [e1, e2, hfv 1 abs_one, hfv (-1) (by simp)]; linarith)
    have h0 := congrFun this i0
    have hne' : x i0 ≠ z' := hne
    simp only [hv, Pi.zero_apply, ← hz, if_true] at h0
    rw [if_neg hne, add_zero] at h0
    exact (mul_pos he0 hP2).ne' h0
  -- (3) the classification: choose knots
  set A : ℕ → Pt := fun j => if h : ∃ hj : j < n, IsKnot (x ⟨j, hj⟩) then
    Classical.choose h.2 else (0,0) with hA
  have hAspec : ∀ j (hj : j < n), IsKnot (x ⟨j, hj⟩) → A j ∈ K ∧ x ⟨j, hj⟩ = rc Dc (A j) := by
    intro j hj hk
    have h : ∃ hj : j < n, IsKnot (x ⟨j, hj⟩) := ⟨hj, hk⟩
    simp only [hA, dif_pos h]
    exact Classical.choose_spec h.2
  have hrcle : ∀ a b : Pt, rc Dc a ≤ rc Dc b → a.1 ≤ b.1 := by
    intro a b h
    unfold rc at h
    exact_mod_cast (div_le_div_iff_of_pos_right hDcr).1 h
  have hKsorted : SortedK K := PLon_sorted _ hP
  have hAsorted : ∀ i j (hi : i < n) (hj : j < n), i ≤ j → IsKnot (x ⟨i, hi⟩) →
      IsKnot (x ⟨j, hj⟩) → (A i).1 ≤ (A j).1 := by
    intro i j hi hj hij k1 k2
    apply hrcle
    rw [← (hAspec i hi k1).2, ← (hAspec j hj k2).2]
    exact hxK.1 (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  -- sums over Fin n and over ranges
  set xn : ℕ → ℝ := fun j => if hj : j < n then x ⟨j, hj⟩ else 0 with hxn
  have hxn' : ∀ i : Fin n, xn i = x i := fun i => by simp [hxn, i.2]
  have hfx : f x = ∑ j ∈ Finset.range n, ((r j).1 : ℝ) / Dg * u (xn j) - u m := by
    simp only [hf, hγ]
    rw [← hm, ← Fin.sum_univ_eq_sum_range (fun j => ((r j).1 : ℝ) / Dg * u (xn j))]
    simp only [hxn']
  have hmr : m = ∑ j ∈ Finset.range n, ((r j).2 : ℝ) / Dp * xn j := by
    rw [hm, ← Fin.sum_univ_eq_sum_range (fun j => ((r j).2 : ℝ) / Dp * xn j)]
    simp only [hxn', hπ]
  have hVsum : ∀ I : Finset ℕ, (∀ j ∈ I, j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j)) →
      ∑ j ∈ I, ((r j).1 : ℝ) / Dg * u (xn j)
        = ((∑ j ∈ I, (r j).1 * (A j).2 : ℕ) : ℝ) / Dg / Du := by
    intro I hI
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(hI j hj).2.2, rv]
    push_cast; ring
  have hMsum : ∀ I : Finset ℕ, (∀ j ∈ I, j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j)) →
      ∑ j ∈ I, ((r j).2 : ℝ) / Dp * xn j
        = ((∑ j ∈ I, (r j).2 * (A j).1 : ℕ) : ℝ) / Dp / Dc := by
    intro I hI
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(hI j hj).2.1, rc]
    push_cast; ring
  have hgood : ∀ j (hj : j < n), IsKnot (x ⟨j, hj⟩) →
      j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j) := by
    intro j hj hk
    have h1 := hAspec j hj hk
    have e : xn j = rc Dc (A j) := by rw [show xn j = x ⟨j, hj⟩ from hxn' ⟨j, hj⟩, h1.2]
    exact ⟨hj, e, by rw [e]; exact (PLon_mem _ hP _ h1.1).1⟩
  have hmI := hmeanI x hxK
  by_cases hall : ∀ i, IsKnot (x i)
  · -- all values are knots
    have hI : ∀ j ∈ Finset.range n, j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j) :=
      fun j hj => hgood j (Finset.mem_range.1 hj) (hall _)
    have hch : Chosen ((List.range' 0 n).map A) K := by
      constructor
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 0) (n := n))
        intro i j hi hj hij
        simp only [List.mem_range'_1, Nat.zero_le, zero_add, true_and] at hi hj
        exact hAsorted i j hi hj hij.le (hall _) (hall _)
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        simp only [List.mem_range'_1, Nat.zero_le, zero_add, true_and] at hj
        exact (hAspec j hj (hall _)).1
    have := dfsA_knots K (convs K) Dg Dp (lastC K) _ K 0 0 hchk hKsorted _ (by simp) hch
    rw [sV_range, sM_range, zero_add, zero_add, zero_add, ← Finset.range_eq_Ico] at this
    have hm' : m = ((∑ j ∈ Finset.range n, (r j).2 * (A j).1 : ℕ) : ℝ) / Dp / Dc := by
      rw [hmr, hMsum _ hI]
    have hMlo : a0.1 * Dp ≤ ∑ j ∈ Finset.range n, (r j).2 * (A j).1 := by
      have h : c0 ≤ m := hmI.1
      rw [hm', hc0, rc, div_le_div_iff_of_pos_right hDcr, le_div_iff₀ hDpr] at h
      exact_mod_cast h
    have := final1_sound Dg Dp hDc hDu hDg hDp a0 t hP _ _ hMlo this
    rw [hfx, hVsum _ hI, hm']
    linarith
  · -- one free block
    push Not at hall
    obtain ⟨iz, hiz⟩ := hall
    set z := x iz with hz
    have hBne : (B z).Nonempty := ⟨iz, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz.symm⟩⟩
    set i0 := (B z).min' hBne with hi0
    set i1 := (B z).max' hBne with hi1
    have hx0 : x i0 = z := (Finset.mem_filter.1 (Finset.min'_mem _ hBne)).2
    have hx1 : x i1 = z := (Finset.mem_filter.1 (Finset.max'_mem _ hBne)).2
    have h01 : i0.1 ≤ i1.1 := Finset.min'_le_max' _ hBne
    have hBlock : ∀ j (hj : j < n), (x ⟨j, hj⟩ = z ↔ i0.1 ≤ j ∧ j ≤ i1.1) := by
      intro j hj
      constructor
      · intro h
        have hmem : (⟨j, hj⟩ : Fin n) ∈ B z := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩
      · rintro ⟨a, b⟩
        have l1 := hxK.1 (show i0 ≤ ⟨j, hj⟩ from a)
        have l2 := hxK.1 (show (⟨j, hj⟩ : Fin n) ≤ i1 from b)
        rw [hx0] at l1; rw [hx1] at l2
        exact le_antisymm l2 l1
    have hknot_out : ∀ j (hj : j < n), ¬ (i0.1 ≤ j ∧ j ≤ i1.1) → IsKnot (x ⟨j, hj⟩) := by
      intro j hj hout
      by_contra hk
      have := huniq _ iz hk hiz
      exact hout ((hBlock j hj).1 this)
    have hi1n : i1.1 < n := i1.2
    set b0 := i0.1 with hb0
    set b1 := i1.1 with hb1
    have hsplit : List.range' 0 n = List.range' 0 b0 ++ b0 ::
        (List.range' (b0+1) (b1-b0) ++ List.range' (b1+1) (n-b1-1)) := by
      have e1 : List.range' (b0+1) (b1-b0) ++ List.range' (b1+1) (n-b1-1)
          = List.range' (b0+1) (n-b0-1) := by
        have := List.range'_append_1 (s := b0+1) (m := b1-b0) (n := n-b1-1)
        rwa [show b0+1+(b1-b0) = b1+1 by omega, show b1-b0 + (n-b1-1) = n-b0-1 by omega] at this
      have e2 : b0 :: List.range' (b0+1) (n-b0-1) = List.range' b0 (n-b0) := by
        rw [show n-b0 = (n-b0-1)+1 by omega, List.range'_succ]
        rfl
      rw [e1, e2]
      have := List.range'_append_1 (s := 0) (m := b0) (n := n-b0)
      rw [zero_add, show b0 + (n-b0) = n by omega] at this
      exact this.symm
    have hchk' : dfsA K (convs K) Dg Dp (lastC K)
        ((List.range' 0 b0).map r ++ r b0 :: ((List.range' (b0+1) (b1-b0)).map r ++
          (List.range' (b1+1) (n-b1-1)).map r)) K 0 0 = true := by
      have := hchk
      unfold check at this
      rw [hsplit] at this
      simpa using this
    have hI1 : ∀ j ∈ Finset.Ico 0 b0, j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact hgood j (by omega) (hknot_out j (by omega) (by omega))
    have hI3 : ∀ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)),
        j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact hgood j (by omega) (hknot_out j (by omega) (by omega))
    have hch : Chosen ((List.range' 0 b0).map A ++ (List.range' (b1+1) (n-b1-1)).map A) K := by
      rw [← List.map_append]
      have hmem : ∀ j ∈ List.range' 0 b0 ++ List.range' (b1+1) (n-b1-1),
          j < n ∧ ¬ (b0 ≤ j ∧ j ≤ b1) := by
        intro j hj
        rw [List.mem_append, List.mem_range'_1, List.mem_range'_1] at hj
        omega
      constructor
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (R := fun a b => a < b) ?_ ?_
        · intro i j hi hj hij
          exact hAsorted i j (hmem i hi).1 (hmem j hj).1 hij.le
            (hknot_out i _ (hmem i hi).2) (hknot_out j _ (hmem j hj).2)
        · rw [List.pairwise_append]
          refine ⟨List.pairwise_lt_range', List.pairwise_lt_range', fun i hi j hj => ?_⟩
          rw [List.mem_range'_1] at hi hj
          omega
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        exact (hAspec j (hmem j hj).1 (hknot_out j _ (hmem j hj).2)).1
    obtain ⟨lo, hi, hlo, hhi, hfin⟩ := dfsA_block K (convs K) Dg Dp (lastC K) _ _ _ _ K 0 0 hchk'
      hKsorted _ _ (by simp) (by simp) hch
    obtain ⟨hPz, q, hq, hmq⟩ := hcl iz hiz
    rw [← hz] at hPz
    have hfq := finish_mem _ _ _ _ _ _ _ _ _ _ hfin q hq
    obtain ⟨V, hV⟩ : ∃ V, V = ∑ j ∈ Finset.Ico 0 b0, (r j).1 * (A j).2
        + ∑ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)), (r j).1 * (A j).2 := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = ∑ j ∈ Finset.Ico 0 b0, (r j).2 * (A j).1
        + ∑ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)), (r j).2 * (A j).1 := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = (r b0).1 + ∑ j ∈ Finset.Ico (b0+1) (b0+1+(b1-b0)), (r j).1 := ⟨_, rfl⟩
    obtain ⟨P, hPdef⟩ : ∃ P, P = (r b0).2 + ∑ j ∈ Finset.Ico (b0+1) (b0+1+(b1-b0)), (r j).2 := ⟨_, rfl⟩
    have eV : 0 + sV ((List.range' 0 b0).map r) ((List.range' 0 b0).map A)
        + sV ((List.range' (b1+1) (n-b1-1)).map r) ((List.range' (b1+1) (n-b1-1)).map A) = V := by
      rw [hV, sV_range, sV_range, Nat.zero_add, Nat.zero_add]
    have eM : 0 + sM ((List.range' 0 b0).map r) ((List.range' 0 b0).map A)
        + sM ((List.range' (b1+1) (n-b1-1)).map r) ((List.range' (b1+1) (n-b1-1)).map A) = M := by
      rw [hM, sM_range, sM_range, Nat.zero_add, Nat.zero_add]
    have eG : (r b0).1 + sG ((List.range' (b0+1) (b1-b0)).map r) = G := by rw [hG, sG_range]
    have eP : (r b0).2 + sP ((List.range' (b0+1) (b1-b0)).map r) = P := by rw [hPdef, sP_range]
    rw [eV, eM, eG, eP] at hfq
    have hfq' : finQ K Dg Dp V M G P lo hi q = true := hfq
    have hblk : ∀ g : ℕ → ℕ, g b0 + ∑ j ∈ Finset.Ico (b0+1) (b0+1+(b1-b0)), g j
        = ∑ j ∈ Finset.Ico b0 (b1+1), g j := by
      intro g
      rw [show b0+1+(b1-b0) = b1+1 by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega : b0 < b1+1)]
    have hdecomp : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.range n, g j
        = (∑ j ∈ Finset.Ico 0 b0, g j) + (∑ j ∈ Finset.Ico b0 (b1+1), g j)
          + ∑ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)), g j := by
      intro g
      rw [show b1+1+(n-b1-1) = n by omega, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega : b0 ≤ b1+1),
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega : b1+1 ≤ n)]
    have hxblk : ∀ j ∈ Finset.Ico b0 (b1+1), xn j = z := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hjn : j < n := by omega
      rw [show xn j = x ⟨j, hjn⟩ from hxn' ⟨j, hjn⟩]
      exact (hBlock j hjn).2 (by omega)
    have hVblk : ∑ j ∈ Finset.Ico b0 (b1+1), ((r j).1 : ℝ) / Dg * u (xn j) = (G:ℝ) / Dg * u z := by
      rw [hG, hblk (fun j => (r j).1), Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj => by rw [hxblk j hj])
    have hMblk : ∑ j ∈ Finset.Ico b0 (b1+1), ((r j).2 : ℝ) / Dp * xn j = (P:ℝ) / Dp * z := by
      rw [hPdef, hblk (fun j => (r j).2), Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj => by rw [hxblk j hj])
    have hPBP : PB z = (P:ℝ) / Dp := by
      have h1 : PB z = ∑ j ∈ Finset.range n, if i0.1 ≤ j ∧ j ≤ i1.1 then ((r j).2 : ℝ) / Dp else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => if i0.1 ≤ j ∧ j ≤ i1.1 then ((r j).2 : ℝ) / Dp else 0)]
        simp only [hPB, hB, Finset.sum_filter, hπ]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have := hBlock i.1 i.2
        simp only [Fin.eta] at this
        simp only [this, hb0, hb1]
      rw [h1, ← Finset.sum_filter, hPdef, hblk (fun j => (r j).2), Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, ← hb0, ← hb1]
      omega
    have hPpos : 0 < P := by
      rw [hPBP] at hPz
      have h2 : (0:ℝ) < P := (div_pos_iff_of_pos_right hDpr).1 hPz
      exact_mod_cast h2
    have hmeq : m = (M:ℝ) / Dp / Dc + (P:ℝ) / Dp * z := by
      rw [hmr, hdecomp, hMsum _ hI1, hMsum _ hI3, hMblk, hM, Nat.cast_add]
      ring
    have hq1 : (q.1:ℝ) * Dp = M + P * z * Dc := by
      have : (q.1:ℝ) / Dc = (M:ℝ) / Dp / Dc + (P:ℝ) / Dp * z := by
        rw [← hmeq, hmq, rc]
      field_simp at this
      linear_combination this
    have hzI := hint iz hiz
    rw [← hz] at hzI
    have hz0 : 0 ≤ z := le_trans (by rw [hc0, rc]; positivity) hzI.1.le
    have hMq : M ≤ q.1 * Dp := by
      have h2 : (M:ℝ) ≤ (q.1:ℝ) * Dp := by
        rw [hq1]
        have : (0:ℝ) ≤ P * z * Dc := by positivity
        linarith
      exact_mod_cast h2
    have hN0 : ((q.1 * Dp - M : ℕ) : ℝ) = P * z * Dc := by
      rw [Nat.cast_sub hMq, Nat.cast_mul, hq1]; ring
    have hloz : (lo:ℝ) / Dc ≤ z ∧ a0.1 ≤ lo := by
      rcases hlo with h | ⟨a, ha, h⟩
      · have : lo = a0.1 := by rw [h]; rfl
        exact ⟨by rw [this]; exact hzI.1.le, this.ge⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        rw [List.mem_range'_1] at hj
        have hjn : j < n := by omega
        have hk := hknot_out j hjn (by omega)
        have s1 := hAspec j hjn hk
        refine ⟨?_, ?_⟩
        · rw [h]
          show rc Dc (A j) ≤ z
          rw [← s1.2, ← hx0]
          exact hxK.1 (show (⟨j, hjn⟩ : Fin n) ≤ i0 from by
            show j ≤ i0.1
            omega)
        · rw [h]
          apply hrcle
          rw [← s1.2]
          exact (hxK.2 _).1
    have hhiz : z ≤ (hi:ℝ) / Dc := by
      rcases hhi with h | ⟨a, ha, h⟩
      · rw [h]; exact hzI.2.le
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        rw [List.mem_range'_1] at hj
        have hjn : j < n := by omega
        have hk := hknot_out j hjn (by omega)
        have s1 := hAspec j hjn hk
        rw [h]
        show z ≤ rc Dc (A j)
        rw [← s1.2, ← hx1]
        exact hxK.1 (show i1 ≤ (⟨j, hjn⟩ : Fin n) from by
          show i1.1 ≤ j
          omega)
    have hlo' : lo * P ≤ q.1 * Dp - M := by
      have h2 : (lo:ℝ) * P ≤ ((q.1 * Dp - M : ℕ) : ℝ) := by
        rw [hN0]
        have := (div_le_iff₀ hDcr).1 hloz.1
        have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) P)
        linarith
      exact_mod_cast h2
    have hhi' : q.1 * Dp - M ≤ hi * P := by
      have h2 : ((q.1 * Dp - M : ℕ) : ℝ) ≤ (hi:ℝ) * P := by
        rw [hN0]
        have := (le_div_iff₀ hDcr).1 hhiz
        have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) P)
        linarith
      exact_mod_cast h2
    have := finQ_sound Dg Dp hDc hDu hDg hDp a0 t hP V M G P lo hi q hMq hlo' hhi' hPpos hloz.2 hfq'
    have hzval : ((q.1 * Dp - M : ℕ) : ℝ) / P / Dc = z := by
      rw [hN0]
      have : (P:ℝ) ≠ 0 := by exact_mod_cast hPpos.ne'
      field_simp
    rw [hzval] at this
    have hum : u m = (q.2:ℝ) / Du := by
      rw [hmq]
      have : q ∈ K := by
        have : ∀ (l : List Pt), ∀ b ∈ convs l, b ∈ l := by
          intro l
          induction l with
          | nil => intro b hb; simp [convs] at hb
          | cons a l ih =>
            intro b hb
            match l, ih, hb with
            | [], _, hb => simp [convs] at hb
            | [_], _, hb => simp [convs] at hb
            | c :: d :: l', ih, hb =>
              rw [convs, List.mem_append] at hb
              rcases hb with hb | hb
              · split at hb
                · rw [List.mem_singleton] at hb
                  rw [hb]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                · cases hb
              · exact List.mem_cons_of_mem _ (ih b hb)
        exact this K q hq
      exact (PLon_mem _ hP _ this).1
    have hsumV : ∑ j ∈ Finset.range n, ((r j).1 : ℝ) / Dg * u (xn j)
        = (V:ℝ) / Dg / Du + (G:ℝ) / Dg * u z := by
      rw [hdecomp, hVsum _ hI1, hVsum _ hI3, hVblk, hV, Nat.cast_add]
      ring
    rw [hfx, hsumV, hum]
    linarith

end Cert
end LPB1


namespace LPB1
namespace Cert

/-! ## Instances: piecewise-linear utility, step weighting, `k`-WRA from `k` certificates -/

/-- The piecewise-linear interpolation of the knots `(C/Dc, U/Du)`. -/
noncomputable def plOf (Dc Du : ℕ) : List Pt → ℝ → ℝ
  | a :: b :: t, x =>
      if t = [] ∨ x ≤ rc Dc b then rv Du a + slope Dc Du a b * (x - rc Dc a)
      else plOf Dc Du (b :: t) x
  | [a], _ => rv Du a
  | [], _ => 0

/-- Both coordinates strictly increase. -/
def incr : List Pt → Bool
  | a :: b :: t => decide (a.1 < b.1 ∧ a.2 < b.2) && incr (b :: t)
  | _ => true

variable {Dc Du : ℕ}

lemma PLon_congr (hDc : 0 < Dc) (u v : ℝ → ℝ) : ∀ (t : List Pt) (a : Pt),
    (∀ x, rc Dc a ≤ x → u x = v x) → PLon u Dc Du (a :: t) → PLon v Dc Du (a :: t) := by
  intro t
  induction t with
  | nil =>
    intro a h hp
    show v (rc Dc a) = rv Du a
    rw [← h _ le_rfl]; exact hp
  | cons b t ih =>
    intro a h hp
    refine ⟨hp.1, hp.2.1, fun x hx => ?_, ih b (fun x hx => h x ?_) hp.2.2.2⟩
    · rw [← h x hx.1]; exact hp.2.2.1 x hx
    · exact le_trans (rc_le hp.1.le) hx

lemma slope_end (hDc : 0 < Dc) {a b : Pt} (h : a.1 < b.1) :
    rv Du a + slope Dc Du a b * (rc Dc b - rc Dc a) = rv Du b := by
  have : rc Dc b - rc Dc a ≠ 0 := (sub_pos.2 (rc_lt hDc h)).ne'
  unfold slope
  field_simp
  ring

lemma PLon_plOf (hDc : 0 < Dc) : ∀ (t : List Pt) (a : Pt), incr (a :: t) = true →
    PLon (plOf Dc Du (a :: t)) Dc Du (a :: t) := by
  intro t
  induction t with
  | nil => intro a _; rfl
  | cons b t ih =>
    intro a h
    rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, h2.le, fun x hx => ?_, ?_⟩
    · rw [plOf, if_pos (Or.inr hx.2)]
    · cases t with
      | nil =>
        show plOf Dc Du [a, b] (rc Dc b) = rv Du b
        rw [plOf, if_pos (Or.inl rfl), slope_end hDc h1]
      | cons c t =>
        refine PLon_congr hDc (plOf Dc Du (b :: c :: t)) _ (c :: t) b (fun x hx => ?_) (ih b h3)
        conv_rhs => rw [plOf]
        split
        · next h' =>
          rcases h' with h' | h'
          · exact absurd h' (List.cons_ne_nil _ _)
          · have e : x = rc Dc b := le_antisymm h' hx
            have hbc : b.1 < c.1 := by
              rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h3
              exact h3.1.1
            rw [e, slope_end hDc h1, plOf, if_pos (Or.inr (rc_le hbc.le))]
            ring
        · rfl

lemma PLon_strictMono (hDc : 0 < Dc) (hDu : 0 < Du) (u : ℝ → ℝ) : ∀ (t : List Pt) (a : Pt),
    incr (a :: t) = true → PLon u Dc Du (a :: t) →
    StrictMonoOn u (Set.Icc (rc Dc a) ((lastC (a :: t) : ℝ) / Dc)) := by
  intro t
  induction t with
  | nil =>
    intro a _ _ x hx y hy hxy
    have e : ((lastC [a] : ℕ) : ℝ) / Dc = rc Dc a := rfl
    rw [e] at hx hy
    exact absurd hxy (not_lt.2 (le_trans hy.2 hx.1))
  | cons b t ih =>
    intro a h hp
    rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hab : rc Dc a ≤ rc Dc b := rc_le h1.le
    have hbl : rc Dc b ≤ ((lastC (b :: t) : ℕ) : ℝ) / Dc :=
      rc_le (a := b) (b := (lastC (b :: t), 0)) (lastC_ge b t hp.2.2.2)
    have m1 : StrictMonoOn u (Set.Icc (rc Dc a) (rc Dc b)) := by
      intro x hx y hy hxy
      rw [hp.2.2.1 x hx, hp.2.2.1 y hy]
      have hs : 0 < slope Dc Du a b := by
        unfold slope
        refine div_pos (sub_pos.2 ?_) (sub_pos.2 (rc_lt hDc h1))
        unfold rv
        exact div_lt_div_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hDu)
      have := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (rc Dc a)) hs
      linarith
    have m2 := ih b h3 hp.2.2.2
    have := m1.union m2 (c := rc Dc b) (isGreatest_Icc hab) (isLeast_Icc hbl)
    rwa [Set.Icc_union_Icc_eq_Icc hab hbl] at this

/-- Instance data: knots and the list `(γ-numerator, Δ-numerator)` in increasing order of the
lottery's values. -/
structure Inst where
  a0 : Pt
  kt : List Pt
  Dc : ℕ
  Du : ℕ
  Dg : ℕ
  Dp : ℕ
  rem : List Pt

namespace Inst
variable (I : Inst)

abbrev K : List Pt := I.a0 :: I.kt
abbrev J : ℕ := I.rem.length
def r (i : ℕ) : Pt := I.rem.getD i (0,0)

/-- the utility -/
noncomputable def u : ℝ → ℝ := plOf I.Dc I.Du I.K
/-- the `i`-th mass of the bad lottery -/
noncomputable def mass (i : ℕ) : ℝ := ((I.r i).2 : ℝ) / I.Dp
noncomputable def jump (i : ℕ) : ℝ := ((I.r i).1 : ℝ) / I.Dg
/-- the `i`-th jump point -/
noncomputable def level (i : ℕ) : ℝ := sig I.mass I.J i
/-- the right-continuous step weighting -/
noncomputable def h (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range I.J, if I.level i ≤ s then I.jump i else 0

/-- The data conditions (all decidable on naturals). -/
def ok : Bool :=
  incr I.K && decide (I.a0.1 = 0 ∧ lastC I.K = I.Dc ∧ 0 < I.Dc ∧ 0 < I.Du ∧ 0 < I.Dg ∧ 0 < I.Dp ∧
    (I.rem.map Prod.fst).sum = I.Dg ∧ (I.rem.map Prod.snd).sum = I.Dp) &&
  I.rem.all (fun a => decide (0 < a.2))

/-- Merge the entries `i` and `i+1`. -/
def merged (i : ℕ) : List Pt :=
  (List.range' 0 (I.J - 1)).map (fun j =>
    if j < i then I.r j else if j = i then ((I.r i).1 + (I.r (i+1)).1, (I.r i).2 + (I.r (i+1)).2)
    else I.r (j+1))

noncomputable def mergedOk (i : ℕ) : Bool := check I.K I.Dg I.Dp (I.merged i)

lemma sum_r (f : Pt → ℕ) : ∑ i ∈ Finset.range I.J, f (I.r i) = (I.rem.map f).sum := by
  unfold r J
  induction I.rem with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, add_comm]

structure Facts : Prop where
  incr : Cert.incr I.K = true
  a0 : I.a0.1 = 0
  last : lastC I.K = I.Dc
  Dc : 0 < I.Dc
  Du : 0 < I.Du
  Dg : 0 < I.Dg
  Dp : 0 < I.Dp
  sg : ∑ i ∈ Finset.range I.J, (I.r i).1 = I.Dg
  sp : ∑ i ∈ Finset.range I.J, (I.r i).2 = I.Dp
  pos : ∀ i < I.J, 0 < (I.r i).2

lemma facts (hok : I.ok = true) : I.Facts := by
  unfold ok at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10⟩ := hok
  refine ⟨h1, h2, h3, h4, h5, h6, h7, by rw [I.sum_r]; exact h8, by rw [I.sum_r]; exact h9, ?_⟩
  intro i hi
  have := List.all_eq_true.1 h10 (I.r i) (by
    unfold r
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi)
  simpa using this

variable {I}

lemma mass_pos (F : I.Facts) {i : ℕ} (hi : i < I.J) : 0 < I.mass i :=
  div_pos (by exact_mod_cast F.pos i hi) (by exact_mod_cast F.Dp)

lemma mass_total (F : I.Facts) : ∑ i ∈ Finset.range I.J, I.mass i = 1 := by
  unfold mass
  rw [← Finset.sum_div, ← Nat.cast_sum, F.sp, div_self]
  exact_mod_cast F.Dp.ne'

lemma jump_nonneg (i : ℕ) : 0 ≤ I.jump i := by unfold jump; positivity

lemma jump_total (F : I.Facts) : ∑ i ∈ Finset.range I.J, I.jump i = 1 := by
  unfold jump
  rw [← Finset.sum_div, ← Nat.cast_sum, F.sg, div_self]
  exact_mod_cast F.Dg.ne'

lemma J_pos (F : I.Facts) : 0 < I.J := by
  by_contra h
  have h0 : I.J = 0 := by omega
  have := mass_total F
  rw [h0] at this
  simp at this

lemma level_zero (F : I.Facts) : I.level 0 = 1 := by
  unfold level sig
  rw [← Finset.range_eq_Ico]; exact mass_total F

lemma level_J : I.level I.J = 0 := by simp [level, sig]

lemma level_succ {i : ℕ} (hi : i < I.J) : I.level i = I.mass i + I.level (i+1) := by
  unfold level sig
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]

lemma level_antitone (F : I.Facts) {i j : ℕ} (hij : i ≤ j) : I.level j ≤ I.level i := by
  unfold level sig
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hij le_rfl)
  intro m hm _
  exact (mass_pos F (Finset.mem_Ico.1 hm).2).le

lemma level_pos (F : I.Facts) {i : ℕ} (hi : i < I.J) : 0 < I.level i := by
  unfold level sig
  refine Finset.sum_pos (fun m hm => mass_pos F (Finset.mem_Ico.1 hm).2) ⟨i, ?_⟩
  rw [Finset.mem_Ico]; omega

lemma level_le_one (F : I.Facts) (i : ℕ) : I.level i ≤ 1 := by
  rw [← level_zero F]; exact level_antitone F (Nat.zero_le _)

lemma isWeighting (F : I.Facts) : IsWeighting I.h := by
  have hmono : ∀ s t, s ≤ t → I.h s ≤ I.h t := by
    intro s t hst
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h : I.level i ≤ s
    · rw [if_pos h, if_pos (le_trans h hst)]
    · rw [if_neg h]; split
      · exact jump_nonneg i
      · exact le_rfl
  have h0 : I.h 0 = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [if_neg (not_le.2 (level_pos F (Finset.mem_range.1 hi)))]
  have h1 : I.h 1 = 1 := by
    have : I.h 1 = ∑ i ∈ Finset.range I.J, I.jump i :=
      Finset.sum_congr rfl (fun i _ => if_pos (level_le_one F i))
    rw [this, jump_total F]
  refine ⟨fun s _ t _ hst => hmono s t hst, h0, h1, fun s hs => ?_⟩
  exact ⟨h0 ▸ hmono 0 s hs.1, h1 ▸ hmono s 1 hs.2⟩

lemma u_PLon (F : I.Facts) : PLon I.u I.Dc I.Du I.K := PLon_plOf F.Dc _ _ F.incr

lemma Icc01 (F : I.Facts) : Set.Icc (rc I.Dc I.a0) ((lastC I.K : ℝ) / I.Dc) = Set.Icc (0:ℝ) 1 := by
  have e1 : rc I.Dc I.a0 = 0 := by simp [rc, F.a0]
  have e2 : ((lastC I.K : ℕ) : ℝ) / I.Dc = 1 := by
    rw [F.last, div_self]; exact_mod_cast F.Dc.ne'
  rw [e1, e2]

lemma isUtility (F : I.Facts) : IsUtility 0 1 I.u := by
  refine ⟨?_, ?_⟩
  · have := PLon_cont F.Dc _ _ (u_PLon F)
    rwa [Icc01 F] at this
  · have := PLon_strictMono F.Dc F.Du I.u _ _ F.incr (u_PLon F)
    rwa [Icc01 F] at this

/-- **`k`-WRA** from the `k` certificates (`J = k+1` jumps). -/
theorem kWRA_of (hok : I.ok = true) (k : ℕ) (hk : I.J = k+1)
    (hm : ∀ i < k, I.mergedOk i = true) : kWRA k 0 1 I.u I.h := by
  have F := I.facts hok
  intro X hX hcard
  -- ascending quantiles
  set w : ℕ → ℝ := fun i => X.quant (I.level i) with hw
  have hlev : ∀ i, I.level i ≤ 1 := level_le_one F
  have hwsupp : ∀ i, w i ∈ X.supp := fun i => (X.quant_spec (hlev i)).1
  have hwmono : ∀ i j, i ≤ j → w i ≤ w j := fun i j hij =>
    X.quant_antitone (level_antitone F hij) (hlev i)
  have hV : V I.u I.h X = ∑ i ∈ Finset.range (k+1), I.jump i * I.u (w i) := by
    rw [← hk]
    exact V_step I.u I.h X I.J I.level I.jump
      (fun i hi => ⟨level_pos F hi, hlev i⟩) (fun s => rfl)
  have hmean : ∑ i ∈ Finset.range (k+1), I.mass i * w i ≤ X.mean := by
    set τ : ℕ → ℝ := fun j => I.level (k+1-j) with hτ
    have := mean_quant X (k+1) τ (by simp only [hτ, Nat.sub_zero]; rw [← hk, level_J])
      (by simp only [hτ, Nat.sub_self]; exact level_zero F)
      (fun j _ => level_antitone F (by omega)) (fun j _ => hlev _)
    refine le_trans (le_of_eq ?_) this
    rw [← Finset.sum_range_reflect (fun j => (τ (j+1) - τ j) * X.quant (τ (j+1))) (k+1)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have e1 : τ (k+1-1-i+1) = I.level i := by simp only [hτ]; congr 1; omega
    have e2 : τ (k+1-1-i) = I.level (i+1) := by simp only [hτ]; congr 1; omega
    have e3 : I.level i - I.level (i+1) = I.mass i := by
      rw [level_succ (by omega : i < I.J)]; ring
    rw [e1, e2, e3]
  -- two adjacent quantiles coincide
  have hpig : ∃ i < k, w i = w (i+1) := by
    by_contra hc
    push Not at hc
    have hstrict : StrictMonoOn w (Finset.range (k+1)) := by
      intro a _ b hb hab
      have hb' : b < k+1 := by simpa using hb
      have h1 : w a < w (a+1) := lt_of_le_of_ne (hwmono _ _ (Nat.le_succ _)) (hc a (by omega))
      exact lt_of_lt_of_le h1 (hwmono _ _ hab)
    have := Finset.card_le_card_of_injOn w (s := Finset.range (k+1)) (t := X.supp)
      (fun i _ => hwsupp i) hstrict.injOn
    rw [Finset.card_range] at this
    omega
  obtain ⟨i, hik, hwi⟩ := hpig
  -- the merged problem
  set σ : ℕ → ℕ := fun j => if j ≤ i then j else j+1 with hσ
  set rm : ℕ → Pt := fun j =>
    if j < i then I.r j else if j = i then ((I.r i).1 + (I.r (i+1)).1, (I.r i).2 + (I.r (i+1)).2)
    else I.r (j+1) with hrm
  have hmerge : ∀ (f : ℕ → ℝ) (g : ℕ → ℝ), g i = g (i+1) →
      ∑ j ∈ Finset.range (k+1), f j * g j = ∑ j ∈ Finset.range k,
        (if j < i then f j else if j = i then f i + f (i+1) else f (j+1)) * g (σ j) := by
    intro f g hg
    have hsplit : ∀ (a : ℕ → ℝ) (n : ℕ), i < n → ∑ j ∈ Finset.range n, a j
        = (∑ j ∈ Finset.range i, a j) + a i + ∑ j ∈ Finset.Ico (i+1) n, a j := by
      intro a n hn
      rw [← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico a (Nat.succ_le_of_lt hn)]
    rw [hsplit _ (k+1) (by omega), hsplit _ k hik]
    have e1 : ∑ j ∈ Finset.range i,
        (if j < i then f j else if j = i then f i + f (i+1) else f (j+1)) * g (σ j)
          = ∑ j ∈ Finset.range i, f j * g j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have := Finset.mem_range.1 hj
      simp only [hσ, if_pos this, if_pos this.le]
    have e2 : ∑ j ∈ Finset.Ico (i+1) (k+1), f j * g j
        = f (i+1) * g (i+1) + ∑ j ∈ Finset.Ico (i+1) k,
            (if j < i then f j else if j = i then f i + f (i+1) else f (j+1)) * g (σ j) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i+1 < k+1),
        ← Finset.sum_Ico_add' (fun j => f j * g j) (i+1) k 1]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have := (Finset.mem_Ico.1 hj).1
      simp only [hσ, if_neg (show ¬ j < i by omega), if_neg (show ¬ j = i by omega),
        if_neg (show ¬ j ≤ i by omega)]
    rw [e1, e2]
    simp only [hσ, lt_irrefl, if_false, le_refl, if_true]
    rw [← hg]; ring
  have hsumN : ∀ f : Pt → ℕ, (∀ a b : Pt, f (a.1 + b.1, a.2 + b.2) = f a + f b) →
      ∑ j ∈ Finset.range k, f (rm j) = ∑ j ∈ Finset.range (k+1), f (I.r j) := by
    intro f hf
    have := hmerge (fun j => (f (I.r j) : ℝ)) (fun _ => 1) rfl
    simp only [mul_one] at this
    have h2 : ∀ j, (if j < i then (f (I.r j) : ℝ) else if j = i then (f (I.r i) : ℝ) + f (I.r (i+1))
        else f (I.r (j+1))) = ((f (rm j) : ℕ) : ℝ) := by
      intro j
      simp only [hrm]
      split
      · rfl
      · split
        · rw [hf]; push_cast; ring
        · rfl
    simp only [h2] at this
    exact_mod_cast this.symm
  have hmo : check I.K I.Dg I.Dp ((List.range' 0 k).map rm) = true := by
    have := hm i hik
    unfold mergedOk merged at this
    rw [hk] at this
    exact this
  have hsg : ∑ j ∈ Finset.range k, (rm j).1 = I.Dg := by
    rw [hsumN Prod.fst (fun _ _ => rfl), ← hk, F.sg]
  have hsp : ∑ j ∈ Finset.range k, (rm j).2 = I.Dp := by
    rw [hsumN Prod.snd (fun _ _ => rfl), ← hk, F.sp]
  have hσmono : ∀ a b, a ≤ b → σ a ≤ σ b := by
    intro a b hab
    simp only [hσ]; split <;> split <;> omega
  have hwI : ∀ j, w j ∈ Set.Icc (0:ℝ) 1 := fun j => hX _ (hwsupp j)
  have key := check_sound (u := I.u) (Dg := I.Dg) (Dp := I.Dp) F.Dc F.Du F.Dg F.Dp I.a0 I.kt
    (u_PLon F) rm k hsg hsp hmo (fun j => w (σ j))
    (fun a b hab _ => hwmono _ _ (hσmono a b hab))
    (fun j _ => by rw [Icc01 F]; exact hwI _)
  have conv1 : ∑ j ∈ Finset.range k, ((rm j).1 : ℝ) / I.Dg * I.u (w (σ j))
      = ∑ j ∈ Finset.range (k+1), I.jump j * I.u (w j) := by
    rw [hmerge I.jump (fun j => I.u (w j)) (by simp only [hwi])]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    simp only [hrm, jump]
    split
    · rfl
    · split
      · push_cast; ring
      · rfl
  have conv2 : ∑ j ∈ Finset.range k, ((rm j).2 : ℝ) / I.Dp * w (σ j)
      = ∑ j ∈ Finset.range (k+1), I.mass j * w j := by
    rw [hmerge I.mass w hwi]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    simp only [hrm, mass]
    split
    · rfl
    · split
      · push_cast; ring
      · rfl
  rw [conv1, conv2] at key
  have hmI : ∑ j ∈ Finset.range (k+1), I.mass j * w j ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg (fun j hj => mul_nonneg
        (mass_pos F (hk ▸ Finset.mem_range.1 hj)).le (hwI j).1)
    · rw [← mass_total F, hk]
      exact Finset.sum_le_sum (fun j hj => mul_le_of_le_one_right
        (mass_pos F (hk ▸ Finset.mem_range.1 hj)).le (hwI j).2)
  have hXm : X.mean ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg (fun x hx => mul_nonneg (X.p_nonneg hx) (hX x hx).1)
    · calc X.mean ≤ ∑ x ∈ X.supp, X.p x :=
            Finset.sum_le_sum (fun x hx => mul_le_of_le_one_right (X.p_nonneg hx) (hX x hx).2)
        _ = 1 := X.total
  have hmono := (isUtility F).2.monotoneOn hmI hXm hmean
  unfold gap
  rw [hV]
  linarith

/-- The bad lottery with values `z i` (increasing) and the masses of the instance. -/
theorem bad (hok : I.ok = true) (k : ℕ) (hk : I.J = k+1) (z : ℕ → ℝ)
    (hz : ∀ i j, i < j → j < I.J → z i < z j) (hzI : ∀ i < I.J, z i ∈ Set.Icc (0:ℝ) 1) :
    ∃ X : Lottery, X.InI 0 1 ∧ X.supp.card = k+1 ∧
      X.mean = ∑ i ∈ Finset.range I.J, I.mass i * z i ∧
      gap I.u I.h X = (∑ i ∈ Finset.range I.J, I.jump i * I.u (z i))
        - I.u (∑ i ∈ Finset.range I.J, I.mass i * z i) := by
  have F := I.facts hok
  have hvec : IsVec I.J z I.mass := by
    refine ⟨fun i j hij hj => ?_, fun i hi => (mass_pos F hi).le, mass_total F⟩
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hz i j h hj).le
  refine ⟨ofVec I.J z I.mass hvec, ofVec_InI hvec hzI, ?_, ofVec_mean hvec, ?_⟩
  · have e : (ofVec I.J z I.mass hvec).supp = (Finset.range I.J).image z := by
      show ((Finset.range I.J).filter (fun i => 0 < I.mass i)).image z = _
      rw [Finset.filter_true_of_mem (fun i hi => mass_pos F (Finset.mem_range.1 hi))]
    rw [e, Finset.card_image_of_injOn, Finset.card_range, hk]
    intro a ha b hb hab
    have ha' : a < I.J := by simpa using ha
    have hb' : b < I.J := by simpa using hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hz a b h hb').ne
    · exact h
    · exact absurd hab (hz b a h ha').ne'
  · unfold gap
    rw [ofVec_mean hvec, ofVec_V hvec]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    congr 1
    show I.h (I.level i) - I.h (I.level (i+1)) = I.jump i
    unfold Inst.h
    rw [← Finset.sum_sub_distrib]
    have hlt : ∀ a b, a < b → b ≤ I.J → I.level b < I.level a := by
      intro a b hab hb
      calc I.level b ≤ I.level (a+1) := level_antitone F hab
        _ < I.level a := by
          rw [level_succ (show a < I.J by omega)]
          linarith [mass_pos F (show a < I.J by omega)]
    have hiff : ∀ m ∈ Finset.range I.J,
        ((if I.level m ≤ I.level i then I.jump m else 0)
          - if I.level m ≤ I.level (i+1) then I.jump m else 0) = if m = i then I.jump i else 0 := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      rcases lt_trichotomy m i with h | h | h
      · have a := hlt m i h hi'.le
        rw [if_neg (not_le.2 a), if_neg (not_le.2 (lt_of_le_of_lt (level_antitone F (Nat.le_succ i)) a)),
          if_neg h.ne, sub_zero]
      · subst h
        rw [if_pos le_rfl, if_neg (not_le.2 (hlt m (m+1) (Nat.lt_succ_self _) hi')), if_pos rfl,
          sub_zero]
      · rw [if_pos (level_antitone F h.le), if_pos (level_antitone F h), if_neg h.ne', sub_self]
    rw [Finset.sum_congr rfl hiff, Finset.sum_ite_eq' (Finset.range I.J), if_pos hi]

end Inst
end Cert
end LPB1


namespace LPB1
namespace Cert

/-! ## Convex and concave parts of a piecewise-linear utility -/

/-- slopes non-decreasing (`conv = true`) or non-increasing (`conv = false`), on naturals. -/
def slopeMono (conv : Bool) : List Pt → Bool
  | a :: b :: c :: t =>
      (if conv then decide ((b.2 - a.2) * (c.1 - b.1) ≤ (c.2 - b.2) * (b.1 - a.1))
       else decide ((c.2 - b.2) * (b.1 - a.1) ≤ (b.2 - a.2) * (c.1 - b.1))) &&
      slopeMono conv (b :: c :: t)
  | _ => true

variable {Dc Du : ℕ} {u : ℝ → ℝ}

lemma slope_le_of (hDc : 0 < Dc) {a b c : Pt} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : a.2 ≤ b.2)
    (h4 : b.2 ≤ c.2) :
    ((b.2 - a.2) * (c.1 - b.1) ≤ (c.2 - b.2) * (b.1 - a.1) → slope Dc Du a b ≤ slope Dc Du b c) ∧
    ((c.2 - b.2) * (b.1 - a.1) ≤ (b.2 - a.2) * (c.1 - b.1) → slope Dc Du b c ≤ slope Dc Du a b) := by
  have c1 : (0:ℝ) < rc Dc b - rc Dc a := sub_pos.2 (rc_lt hDc h1)
  have c2 : (0:ℝ) < rc Dc c - rc Dc b := sub_pos.2 (rc_lt hDc h2)
  have hDcr : (0:ℝ) < Dc := by exact_mod_cast hDc
  have e1 : (rv Du b - rv Du a) * (rc Dc c - rc Dc b)
      = (((b.2 - a.2) * (c.1 - b.1) : ℕ) : ℝ) / (Du * Dc) := by
    unfold rv rc
    push_cast [h3, h2.le]
    rw [div_sub_div_same, div_sub_div_same, div_mul_div_comm]
  have e2 : (rv Du c - rv Du b) * (rc Dc b - rc Dc a)
      = (((c.2 - b.2) * (b.1 - a.1) : ℕ) : ℝ) / (Du * Dc) := by
    unfold rv rc
    push_cast [h4, h1.le]
    rw [div_sub_div_same, div_sub_div_same, div_mul_div_comm]
  constructor <;> intro h <;> unfold slope
  · rw [div_le_div_iff₀ c1 c2, e1, e2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · rw [div_le_div_iff₀ c2 c1, e1, e2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Every point has a supporting line (below for `σ = 1`, above for `σ = -1`). -/
lemma support_lines (hDc : 0 < Dc) (conv : Bool) (σ : ℝ) (hσ : σ = if conv then 1 else -1) :
    ∀ (t : List Pt) (a b : Pt), PLon u Dc Du (a :: b :: t) → slopeMono conv (a :: b :: t) = true →
      ∀ y ∈ Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc),
        ∃ s : ℝ, σ * slope Dc Du a b ≤ σ * s ∧
          ∀ x ∈ Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc),
            σ * (u y + s * (x - y)) ≤ σ * u x := by
  intro t
  induction t with
  | nil =>
    intro a b hp _ y hy
    have e : ((lastC [a, b] : ℕ) : ℝ) / Dc = rc Dc b := rfl
    rw [e] at hy ⊢
    refine ⟨slope Dc Du a b, le_rfl, fun x hx => le_of_eq ?_⟩
    rw [hp.2.2.1 x hx, hp.2.2.1 y hy]; ring
  | cons c t ih =>
    intro a b hp hs y hy
    rw [slopeMono, Bool.and_eq_true] at hs
    have hp' := hp.2.2.2
    have hab := hp.1
    have hbc := hp'.1
    have hsl : σ * slope Dc Du a b ≤ σ * slope Dc Du b c := by
      have h := slope_le_of (Du := Du) hDc hab hbc hp.2.1 hp'.2.1
      cases conv
      · simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at hs hσ
        rw [hσ]; have := h.2 hs.1; linarith
      · simp only [if_true, decide_eq_true_eq] at hs hσ
        rw [hσ]; have := h.1 hs.1; linarith
    have elast : lastC (a :: b :: c :: t) = lastC (b :: c :: t) := rfl
    rw [elast] at hy ⊢
    set L := ((lastC (b :: c :: t) : ℕ) : ℝ) / Dc with hL
    have habr : rc Dc a ≤ rc Dc b := rc_le hab.le
    have hbL : rc Dc b ≤ L :=
      rc_le (a := b) (b := (lastC (b :: c :: t), 0)) (lastC_ge b _ hp')
    have hbmem : rc Dc b ∈ Set.Icc (rc Dc b) L := ⟨le_rfl, hbL⟩
    have haff := hp.2.2.1
    have ub : u (rc Dc b) = rv Du b := PLon_head _ _ hp'
    have line1 : ∀ x ∈ Set.Icc (rc Dc a) (rc Dc b),
        u x = u (rc Dc b) + slope Dc Du a b * (x - rc Dc b) := by
      intro x hx
      rw [haff x hx, haff _ ⟨habr, le_rfl⟩]; ring
    -- supporting line at a point of the first piece
    have first : ∀ x ∈ Set.Icc (rc Dc a) L,
        σ * (u (rc Dc b) + slope Dc Du a b * (x - rc Dc b)) ≤ σ * u x := by
      intro x hx
      rcases le_total x (rc Dc b) with h | h
      · rw [← line1 x ⟨hx.1, h⟩]
      · obtain ⟨s, hs1, hs2⟩ := ih b c hp' hs.2 (rc Dc b) hbmem
        have h2 := hs2 x ⟨h, hx.2⟩
        have h3 := mul_le_mul_of_nonneg_right (le_trans hsl hs1) (sub_nonneg.2 h)
        linarith
    rcases le_total y (rc Dc b) with h | h
    · refine ⟨slope Dc Du a b, le_rfl, fun x hx => ?_⟩
      have e : u y + slope Dc Du a b * (x - y) = u (rc Dc b) + slope Dc Du a b * (x - rc Dc b) := by
        rw [line1 y ⟨hy.1, h⟩]; ring
      rw [e]; exact first x hx
    · obtain ⟨s, hs1, hs2⟩ := ih b c hp' hs.2 y ⟨h, hy.2⟩
      refine ⟨s, le_trans hsl hs1, fun x hx => ?_⟩
      rcases le_total x (rc Dc b) with hxb | hxb
      · have h2 := hs2 (rc Dc b) hbmem
        have h3 := mul_le_mul_of_nonpos_right (le_trans hsl hs1) (sub_nonpos.2 hxb)
        have h4 := first x hx
        linarith
      · exact hs2 x ⟨hxb, hx.2⟩

lemma convexOn_of_lines {S : Set ℝ} (hS : Convex ℝ S) (f : ℝ → ℝ)
    (h : ∀ y ∈ S, ∃ s : ℝ, ∀ x ∈ S, f y + s * (x - y) ≤ f x) : ConvexOn ℝ S f := by
  refine ⟨hS, fun x hx z hz a b ha hb hab => ?_⟩
  have hy := hS hx hz ha hb hab
  obtain ⟨s, hs⟩ := h _ hy
  have h1 := mul_le_mul_of_nonneg_left (hs x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hs z hz) hb
  simp only [smul_eq_mul] at h1 h2 ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  linarith

lemma PL_convex (hDc : 0 < Dc) (t : List Pt) (a b : Pt) (hp : PLon u Dc Du (a :: b :: t))
    (hs : slopeMono true (a :: b :: t) = true) :
    ConvexOn ℝ (Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc)) u := by
  refine convexOn_of_lines (convex_Icc _ _) _ (fun y hy => ?_)
  obtain ⟨s, _, h⟩ := support_lines hDc true 1 rfl t a b hp hs y hy
  exact ⟨s, fun x hx => by simpa using h x hx⟩

lemma PL_concave (hDc : 0 < Dc) (t : List Pt) (a b : Pt) (hp : PLon u Dc Du (a :: b :: t))
    (hs : slopeMono false (a :: b :: t) = true) :
    ConcaveOn ℝ (Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc)) u := by
  refine neg_convexOn_iff.1 (convexOn_of_lines (convex_Icc _ _) _ (fun y hy => ?_))
  obtain ⟨s, _, h⟩ := support_lines hDc false (-1) rfl t a b hp hs y hy
  refine ⟨-s, fun x hx => ?_⟩
  have := h x hx
  simp only [Pi.neg_apply]
  linarith

lemma PLon_take : ∀ (l : List Pt) (m : ℕ), PLon u Dc Du l → PLon u Dc Du (l.take (m+1)) := by
  intro l
  induction l with
  | nil => intro m h; exact h.elim
  | cons a t ih =>
    intro m h
    cases m with
    | zero =>
      show u (rc Dc a) = rv Du a
      exact PLon_head a t h
    | succ m =>
      cases t with
      | nil => exact h
      | cons b t =>
        refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
        exact ih m h.2.2.2

lemma PLon_drop : ∀ (m : ℕ) (l : List Pt), PLon u Dc Du l → m < l.length →
    PLon u Dc Du (l.drop m) := by
  intro m
  induction m with
  | zero => intro l h _; exact h
  | succ m ih =>
    intro l h hm
    cases l with
    | nil => exact h.elim
    | cons a t =>
      cases t with
      | nil => simp at hm
      | cons b t => exact ih _ h.2.2.2 (by simpa using hm)

/-- `u` is convex on `[a,c]` and concave on `[c,b]` for some `c` (`sShape = true`), or the other
way round (`sShape = false`), certified at the knot with index `m`. -/
def shapeOk (sShape : Bool) (K : List Pt) (m : ℕ) : Bool :=
  decide (1 ≤ m ∧ m + 2 ≤ K.length) && slopeMono sShape (K.take (m+1)) && slopeMono (!sShape) (K.drop m)

/-- S-shaped on `[0,1]` (CREDIT: convex on `[0,c]`, concave on `[c,1]`). -/
def SShaped (u : ℝ → ℝ) : Prop :=
  ∃ c ∈ Set.Icc (0:ℝ) 1, ConvexOn ℝ (Set.Icc 0 c) u ∧ ConcaveOn ℝ (Set.Icc c 1) u

/-- Reverse-S on `[0,1]`. -/
def RSShaped (u : ℝ → ℝ) : Prop :=
  ∃ c ∈ Set.Icc (0:ℝ) 1, ConcaveOn ℝ (Set.Icc 0 c) u ∧ ConvexOn ℝ (Set.Icc c 1) u

lemma lastC_drop : ∀ (m : ℕ) (l : List Pt), m < l.length → lastC (l.drop m) = lastC l := by
  intro m
  induction m with
  | zero => intro l _; rfl
  | succ m ih =>
    intro l hm
    cases l with
    | nil => simp at hm
    | cons a t =>
      cases t with
      | nil => simp at hm
      | cons b t => exact ih (b :: t) (by simpa using hm)

lemma shape_parts (hDc : 0 < Dc) {sShape : Bool} {K : List Pt} {m : ℕ} (hp : PLon u Dc Du K)
    (h : shapeOk sShape K m = true) :
    ∃ a0 c : Pt, K.head? = some a0 ∧ rc Dc a0 ≤ rc Dc c ∧ rc Dc c ≤ (lastC K : ℝ) / Dc ∧
      (if sShape then ConvexOn ℝ (Set.Icc (rc Dc a0) (rc Dc c)) u ∧
        ConcaveOn ℝ (Set.Icc (rc Dc c) ((lastC K : ℝ) / Dc)) u
       else ConcaveOn ℝ (Set.Icc (rc Dc a0) (rc Dc c)) u ∧
        ConvexOn ℝ (Set.Icc (rc Dc c) ((lastC K : ℝ) / Dc)) u) := by
  unfold shapeOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm1, hm2⟩, h1⟩, h2⟩ := h
  have hmK : m < K.length := by omega
  have hP1 := PLon_take K m hp
  have hP2 := PLon_drop m K hp hmK
  have hlast := lastC_drop m K hmK
  obtain ⟨c, c', rest, hdrop⟩ : ∃ c c' rest, K.drop m = c :: c' :: rest := by
    have : 2 ≤ (K.drop m).length := by rw [List.length_drop]; omega
    match hd : K.drop m, this with
    | c :: c' :: rest, _ => exact ⟨c, c', rest, rfl⟩
  obtain ⟨a0, a1, rest1, htake⟩ : ∃ a0 a1 rest1, K.take (m+1) = a0 :: a1 :: rest1 := by
    have : 2 ≤ (K.take (m+1)).length := by rw [List.length_take]; omega
    match hd : K.take (m+1), this with
    | a0 :: a1 :: rest1, _ => exact ⟨a0, a1, rest1, rfl⟩
  have hlt : lastC (K.take (m+1)) = c.1 := by
    have : ∀ (j : ℕ) (l : List Pt) (d : Pt) (r : List Pt), l.drop j = d :: r →
        lastC (l.take (j+1)) = d.1 := by
      intro j
      induction j with
      | zero => intro l d r e; rw [List.drop_zero] at e; rw [e]; rfl
      | succ j ih =>
        intro l d r e
        cases l with
        | nil => simp at e
        | cons a t =>
          rw [List.drop_succ_cons] at e
          have := ih t d r e
          cases t with
          | nil => simp at e
          | cons b t => exact this
    exact this m K c _ hdrop
  have hhead : K.head? = some a0 := by
    have := congrArg List.head? htake
    rw [List.head?_take] at this
    simpa using this
  rw [htake] at h1 hP1 hlt
  rw [hdrop] at h2 hP2 hlast
  have hac : rc Dc a0 ≤ rc Dc c := by
    have := lastC_ge a0 _ hP1
    rw [hlt] at this
    exact rc_le this
  have hcl : rc Dc c ≤ (lastC K : ℝ) / Dc := by
    have := lastC_ge c _ hP2
    rw [hlast] at this
    exact rc_le (a := c) (b := (lastC K, 0)) this
  have e1 : ((lastC (a0 :: a1 :: rest1) : ℕ) : ℝ) / Dc = rc Dc c := by rw [hlt]; rfl
  refine ⟨a0, c, hhead, hac, hcl, ?_⟩
  cases sShape
  · simp only [Bool.false_eq_true, if_false, Bool.not_false] at h1 h2 ⊢
    have A := PL_concave hDc _ _ _ hP1 h1
    have B := PL_convex hDc _ _ _ hP2 h2
    rw [e1] at A; rw [hlast] at B
    exact ⟨A, B⟩
  · simp only [if_true, Bool.not_true] at h1 h2 ⊢
    have A := PL_convex hDc _ _ _ hP1 h1
    have B := PL_concave hDc _ _ _ hP2 h2
    rw [e1] at A; rw [hlast] at B
    exact ⟨A, B⟩

namespace Inst
variable {I : Inst}

lemma shape (F : I.Facts) {sShape : Bool} {m : ℕ} (h : shapeOk sShape I.K m = true) :
    if sShape then SShaped I.u else RSShaped I.u := by
  obtain ⟨a0, c, hh, h1, h2, h3⟩ := shape_parts F.Dc (u_PLon F) h
  have ha : a0 = I.a0 := by simpa using hh.symm
  have e0 : rc I.Dc a0 = 0 := by rw [ha]; simp [rc, F.a0]
  have eL : ((lastC I.K : ℕ) : ℝ) / I.Dc = 1 := by
    rw [F.last, div_self]; exact_mod_cast F.Dc.ne'
  rw [e0] at h1 h3
  rw [eL] at h2 h3
  cases sShape
  · exact ⟨rc I.Dc c, ⟨h1, h2⟩, by simpa using h3⟩
  · exact ⟨rc I.Dc c, ⟨h1, h2⟩, by simpa using h3⟩

end Inst
end Cert
end LPB1

namespace LPB1
namespace Cert

/-- The step weighting is right-continuous. -/
lemma Inst.rightCont (I : Inst) (s : ℝ) : ContinuousWithinAt I.h (Set.Ici s) s := by
  unfold Inst.h
  refine tendsto_finset_sum _ (fun i _ => ?_)
  by_cases h : I.level i ≤ s
  · refine Filter.Tendsto.congr' (f₁ := fun _ => I.jump i) ?_ (by rw [if_pos h]; exact tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [if_pos (le_trans h hx)]
  · refine Filter.Tendsto.congr' (f₁ := fun _ => (0:ℝ)) ?_ (by rw [if_neg h]; exact tendsto_const_nhds)
    have : ∀ᶠ x in nhdsWithin s (Set.Ici s), x < I.level i :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 h))
    filter_upwards [this] with x hx
    rw [if_neg (not_le.2 hx)]

/-- `u ∈ U_r` on `[0,1]`: `r+1` consecutive closed intervals, `u` convex or concave on each. -/
def InU (r : ℕ) (u : ℝ → ℝ) : Prop :=
  ∃ d : ℕ → ℝ, Monotone d ∧ d 0 = 0 ∧ d (r+1) = 1 ∧
    ∀ l ≤ r, ConvexOn ℝ (Set.Icc (d l) (d (l+1))) u ∨ ConcaveOn ℝ (Set.Icc (d l) (d (l+1))) u

lemma InU_of_two {u : ℝ → ℝ} {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (r : ℕ) (hr : 1 ≤ r)
    (h1 : ConvexOn ℝ (Set.Icc 0 c) u ∨ ConcaveOn ℝ (Set.Icc 0 c) u)
    (h2 : ConvexOn ℝ (Set.Icc c 1) u ∨ ConcaveOn ℝ (Set.Icc c 1) u) : InU r u := by
  refine ⟨fun l => if l = 0 then 0 else if l = 1 then c else 1, ?_, rfl, ?_, ?_⟩
  · refine monotone_nat_of_le_succ (fun l => ?_)
    rcases l with _ | _ | l
    · simpa using hc.1
    · simpa using hc.2
    · simp
  · simp [show r ≠ 0 by omega]
  · intro l _
    rcases l with _ | _ | l
    · simpa using h1
    · simpa using h2
    · left
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_eq_right]
      exact ⟨convex_Icc _ _, fun x hx y hy a b _ _ hab => by
        have hx1 : x = 1 := le_antisymm hx.2 hx.1
        have hy1 : y = 1 := le_antisymm hy.2 hy.1
        rw [hx1, hy1, ← add_smul, ← add_smul, hab, one_smul, one_smul]⟩

lemma InU_of_SShaped {u : ℝ → ℝ} (h : SShaped u) (r : ℕ) (hr : 1 ≤ r) : InU r u := by
  obtain ⟨c, hc, h1, h2⟩ := h
  exact InU_of_two hc r hr (Or.inl h1) (Or.inr h2)

lemma InU_of_RSShaped {u : ℝ → ℝ} (h : RSShaped u) (r : ℕ) (hr : 1 ≤ r) : InU r u := by
  obtain ⟨c, hc, h1, h2⟩ := h
  exact InU_of_two hc r hr (Or.inr h1) (Or.inl h2)

lemma kWRA_mono {k k' : ℕ} (h : k' ≤ k) {a b : ℝ} {u w : ℝ → ℝ} (hk : kWRA k a b u w) :
    kWRA k' a b u w := fun X hX hc => hk X hX (le_trans hc h)

end Cert
end LPB1

namespace LPB1
open Cert

namespace W7

/-- Data of the pair W7 (k = 7). -/
def I : Inst :=
  { a0 := (0, 0),
    kt := [(22, 220000000000000),
      (130, 1300000043560720),
      (466, 4660001187082960),
      (590, 5900001492135236),
      (700, 7000001973570146),
      (760, 7600002416171006),
      (820, 8200002747958046),
      (860, 8600002932159926),
      (900, 9000003116021686),
      (930, 9300003253496416),
      (955, 9550003367556791),
      (975, 9750003458805091),
      (1000, 10000003572115941)],
    Dc := 1000, Du := 10000000000000000, Dg := 10000000000000, Dp := 1000,
    rem := [(8000000480001, 800),
      (1169999822065, 117),
      (219999919280, 22),
      (169999937755, 17),
      (119999956185, 12),
      (79999970951, 8),
      (59999978325, 6),
      (179999935438, 18)] }

theorem ok : I.ok = true := by decide +kernel
theorem jumps_pos : I.rem.all (fun a => decide (0 < a.1)) = true := by decide +kernel
theorem m0_1 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by decide +kernel
theorem m0_2 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 48399982241600000000000000 484 = true := by decide +kernel
theorem m0_3 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 285999904647354883778681600 2860 = true := by decide +kernel
theorem m0_4 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1025199885002955378663468800 10252 = true := by decide +kernel
theorem m0_5 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1297999852021631474843750080 12980 = true := by decide +kernel
theorem m0_6 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1539999869145272813417814880 15400 = true := by decide +kernel
theorem m0_7 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1671999918085426286676395680 16720 = true := by decide +kernel
theorem m0_8 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1803999942646548304826526880 18040 = true := by decide +kernel
theorem m0_9 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1891999950882947036050773280 18920 = true := by decide +kernel
theorem m0_10 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1979999959044519394729506080 19800 = true := by decide +kernel
theorem m0_11 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2045999965072948897769300480 20460 = true := by decide +kernel
theorem m0_12 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2100999969986222190815830480 21010 = true := by decide +kernel
theorem m0_13 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 2144999973916840825253054480 21450 = true := by decide +kernel
theorem m0_14 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 2199999978665218678801242480 22000 = true := by decide +kernel
theorem m0_15 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 219999919280 22 = true := by decide +kernel
theorem m0_16 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m0_1, m0_2, m0_3, m0_4, m0_5, m0_6, m0_7, m0_8, m0_9, m0_10, m0_11, m0_12, m0_13, m0_14⟩, m0_15⟩
theorem m0_17 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2065800048696120000000000000 20658 = true := by decide +kernel
theorem m0_18 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2303399971101874883778681600 23034 = true := by decide +kernel
theorem m0_19 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3042599951457475378663468800 30426 = true := by decide +kernel
theorem m0_20 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3315399918476151474843750080 33154 = true := by decide +kernel
theorem m0_21 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3557399935599792813417814880 35574 = true := by decide +kernel
theorem m0_22 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3689399984539946286676395680 36894 = true := by decide +kernel
theorem m0_23 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3821400009101068304826526880 38214 = true := by decide +kernel
theorem m0_24 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3909400017337467036050773280 39094 = true := by decide +kernel
theorem m0_25 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3997400025499039394729506080 39974 = true := by decide +kernel
theorem m0_26 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 4063400031527468897769300480 40634 = true := by decide +kernel
theorem m0_27 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 4118400036440742190815830480 41184 = true := by decide +kernel
theorem m0_28 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 4162400040371360825253054480 41624 = true := by decide +kernel
theorem m0_29 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 4217400045119738678801242480 42174 = true := by decide +kernel
theorem m0_30 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 22 [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2017400066454520000000000000 20174 219999919280 22 = true := by decide +kernel
theorem m0_31 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2017400066454520000000000000 20174 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m0_17, m0_18, m0_19, m0_20, m0_21, m0_22, m0_23, m0_24, m0_25, m0_26, m0_27, m0_28, m0_29⟩, m0_30⟩
theorem m0_32 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12207000696784970441991129120 122070 = true := by decide +kernel
theorem m0_33 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12946200677140570936875916320 129462 = true := by decide +kernel
theorem m0_34 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13219000644159247033056197600 132190 = true := by decide +kernel
theorem m0_35 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13461000661282888371630262400 134610 = true := by decide +kernel
theorem m0_36 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13593000710223041844888843200 135930 = true := by decide +kernel
theorem m0_37 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13725000734784163863038974400 137250 = true := by decide +kernel
theorem m0_38 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13813000743020562594263220800 138130 = true := by decide +kernel
theorem m0_39 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13901000751182134952941953600 139010 = true := by decide +kernel
theorem m0_40 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13967000757210564455981748000 139670 = true := by decide +kernel
theorem m0_41 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 14022000762123837749028278000 140220 = true := by decide +kernel
theorem m0_42 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 14066000766054456383465502000 140660 = true := by decide +kernel
theorem m0_43 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 14121000770802834237013690000 141210 = true := by decide +kernel
theorem m0_44 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 130 [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11921000792137615558212447520 119210 219999919280 22 = true := by decide +kernel
theorem m0_45 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11921000792137615558212447520 119210 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m0_32, m0_33, m0_34, m0_35, m0_36, m0_37, m0_38, m0_39, m0_40, m0_41, m0_42, m0_43⟩, m0_44⟩
theorem m0_46 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 42732212293178661777401395360 427322 = true := by decide +kernel
theorem m0_47 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 54103015465069964843322197576 541030 = true := by decide +kernel
theorem m0_48 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 64190020212100834968439721636 641900 = true := by decide +kernel
theorem m0_49 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 69692024451990454863111098396 696920 = true := by decide +kernel
theorem m0_50 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 75194027675717311884695123036 751940 = true := by decide +kernel
theorem m0_51 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 78862029485675007125820207116 788620 = true := by decide +kernel
theorem m0_52 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 82530031292513801864206603276 825300 = true := by decide +kernel
theorem m0_53 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 85281032643776917490648395456 852810 = true := by decide +kernel
theorem m0_54 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 87573533765227090694409630206 875735 = true := by decide +kernel
theorem m0_55 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 89407534662387229257418618006 894075 = true := by decide +kernel
theorem m0_56 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 91700035776964257984773834106 917000 = true := by decide +kernel
theorem m0_57 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 9170000302066 917 = true := by decide +kernel
theorem m0_58 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(9170000302066, 917), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m0_16, m0_31, m0_45, m0_46, m0_47, m0_48, m0_49, m0_50, m0_51, m0_52, m0_53, m0_54, m0_55, m0_56⟩, m0_57⟩
theorem m0 : I.mergedOk 0 = true := by
  have e : I.merged 0 = [(9170000302066, 917), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] := by decide +kernel
  have eK : I.K = [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] := by decide +kernel
  unfold Inst.mergedOk check
  rw [e]
  conv_lhs => arg 7; rw [eK]
  exact m0_58
theorem m1_1 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by decide +kernel
theorem m1_2 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 305799943095900000000000000 3058 = true := by decide +kernel
theorem m1_3 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1806999724297889532801968400 18070 = true := by decide +kernel
theorem m1_4 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 6477400444712707355056981200 64774 = true := by decide +kernel
theorem m1_5 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8201000548003092091760532420 82010 = true := by decide +kernel
theorem m1_6 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9730000932676992466213886370 97300 = true := by decide +kernel
theorem m1_7 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10564001392699073385288443070 105640 = true := by decide +kernel
theorem m1_8 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11398001698689973166911611870 113980 = true := by decide +kernel
theorem m1_9 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11954001851268538722174340470 119540 = true := by decide +kernel
theorem m1_10 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12510002003374337565410807670 125100 = true := by decide +kernel
theorem m1_11 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12927002116867676706884519520 129270 = true := by decide +kernel
theorem m1_12 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13274502210747818454598223895 132745 = true := by decide +kernel
theorem m1_13 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 13552502285851931852769187395 135525 = true := by decide +kernel
theorem m1_14 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 13900002378690234044351280645 139000 = true := by decide +kernel
theorem m1_15 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 1389999741345 139 = true := by decide +kernel
theorem m1_16 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m1_1, m1_2, m1_3, m1_4, m1_5, m1_6, m1_7, m1_8, m1_9, m1_10, m1_11, m1_12, m1_13, m1_14⟩, m1_15⟩
theorem m1_17 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2065800048696120000000000000 20658 = true := by decide +kernel
theorem m1_18 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3566999829898109532801968400 35670 = true := by decide +kernel
theorem m1_19 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8237400550312927355056981200 82374 = true := by decide +kernel
theorem m1_20 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9961000653603312091760532420 99610 = true := by decide +kernel
theorem m1_21 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11490001038277212466213886370 114900 = true := by decide +kernel
theorem m1_22 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12324001498299293385288443070 123240 = true := by decide +kernel
theorem m1_23 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13158001804290193166911611870 131580 = true := by decide +kernel
theorem m1_24 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 13714001956868758722174340470 137140 = true := by decide +kernel
theorem m1_25 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 14270002108974557565410807670 142700 = true := by decide +kernel
theorem m1_26 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 14687002222467896706884519520 146870 = true := by decide +kernel
theorem m1_27 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 15034502316348038454598223895 150345 = true := by decide +kernel
theorem m1_28 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 15312502391452151852769187395 153125 = true := by decide +kernel
theorem m1_29 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 15660002484290454044351280645 156600 = true := by decide +kernel
theorem m1_30 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 22 [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 1389999741345 139 = true := by decide +kernel
theorem m1_31 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m1_17, m1_18, m1_19, m1_20, m1_21, m1_22, m1_23, m1_24, m1_25, m1_26, m1_27, m1_28, m1_29⟩, m1_30⟩
theorem m1_32 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12207000696784970441991129120 122070 = true := by decide +kernel
theorem m1_33 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 16877401417199788264246141920 168774 = true := by decide +kernel
theorem m1_34 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 18601001520490173000949693140 186010 = true := by decide +kernel
theorem m1_35 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20130001905164073375403047090 201300 = true := by decide +kernel
theorem m1_36 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20964002365186154294477603790 209640 = true := by decide +kernel
theorem m1_37 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21798002671177054076100772590 217980 = true := by decide +kernel
theorem m1_38 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 22354002823755619631363501190 223540 = true := by decide +kernel
theorem m1_39 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 22910002975861418474599968390 229100 = true := by decide +kernel
theorem m1_40 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 23327003089354757616073680240 233270 = true := by decide +kernel
theorem m1_41 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 23674503183234899363787384615 236745 = true := by decide +kernel
theorem m1_42 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 23952503258339012761958348115 239525 = true := by decide +kernel
theorem m1_43 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 24300003351177314953540441365 243000 = true := by decide +kernel
theorem m1_44 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 130 [(169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 1389999741345 139 = true := by decide +kernel
theorem m1_45 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m1_32, m1_33, m1_34, m1_35, m1_36, m1_37, m1_38, m1_39, m1_40, m1_41, m1_42, m1_43⟩, m1_44⟩
theorem m1_46 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 37280011733468909801007882960 372800 = true := by decide +kernel
theorem m1_47 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 47200014769088504226405415236 472000 = true := by decide +kernel
theorem m1_48 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 56000019148569115315643650146 560000 = true := by decide +kernel
theorem m1_49 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 60800022977376807764499051006 608000 = true := by decide +kernel
theorem m1_50 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 65600025919673887022610038046 656000 = true := by decide +kernel
theorem m1_51 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 68800027585289415439696639926 688000 = true := by decide +kernel
theorem m1_52 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 72000029248183983693525301686 720000 = true := by decide +kernel
theorem m1_53 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 74400030491982189681533176416 744000 = true := by decide +kernel
theorem m1_54 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 76400031524465494430627236791 764000 = true := by decide +kernel
theorem m1_55 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 78000032350452138229902485091 780000 = true := by decide +kernel
theorem m1_56 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 80000033376939242619223795941 800000 = true := by decide +kernel
theorem m1_57 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 8000000480001 800 = true := by decide +kernel
theorem m1_58 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(8000000480001, 800), (1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m1_16, m1_31, m1_45, m1_46, m1_47, m1_48, m1_49, m1_50, m1_51, m1_52, m1_53, m1_54, m1_55, m1_56⟩, m1_57⟩
theorem m1 : I.mergedOk 1 = true := by
  have e : I.merged 1 = [(8000000480001, 800), (1389999741345, 139), (169999937755, 17), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] := by decide +kernel
  have eK : I.K = [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] := by decide +kernel
  unfold Inst.mergedOk check
  rw [e]
  conv_lhs => arg 7; rw [eK]
  exact m1_58
theorem m2_1 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by decide +kernel
theorem m2_2 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 257399960854300000000000000 2574 = true := by decide +kernel
theorem m2_3 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1520999819650534649023286800 15210 = true := by decide +kernel
theorem m2_4 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 5452200559709751976393512400 54522 = true := by decide +kernel
theorem m2_5 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 6903000695981460616916782340 69030 = true := by decide +kernel
theorem m2_6 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8190001063531719652796071490 81900 = true := by decide +kernel
theorem m2_7 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8892001474613647098612047390 88920 = true := by decide +kernel
theorem m2_8 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9594001756043424862085084990 95940 = true := by decide +kernel
theorem m2_9 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10062001900385591686123567190 100620 = true := by decide +kernel
theorem m2_10 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10530002044329818170681301590 105300 = true := by decide +kernel
theorem m2_11 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10881002151794727809115219040 108810 = true := by decide +kernel
theorem m2_12 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11173502240761596263782393415 111735 = true := by decide +kernel
theorem m2_13 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 11407502311935091027516132915 114075 = true := by decide +kernel
theorem m2_14 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 11700002400025015365550038165 117000 = true := by decide +kernel
theorem m2_15 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 1169999822065 117 = true := by decide +kernel
theorem m2_16 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m2_1, m2_2, m2_3, m2_4, m2_5, m2_6, m2_7, m2_8, m2_9, m2_10, m2_11, m2_12, m2_13, m2_14⟩, m2_15⟩
theorem m2_17 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2017400066454520000000000000 20174 = true := by decide +kernel
theorem m2_18 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3280999925250754649023286800 32810 = true := by decide +kernel
theorem m2_19 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 7212200665309971976393512400 72122 = true := by decide +kernel
theorem m2_20 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8663000801581680616916782340 86630 = true := by decide +kernel
theorem m2_21 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9950001169131939652796071490 99500 = true := by decide +kernel
theorem m2_22 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10652001580213867098612047390 106520 = true := by decide +kernel
theorem m2_23 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11354001861643644862085084990 113540 = true := by decide +kernel
theorem m2_24 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11822002005985811686123567190 118220 = true := by decide +kernel
theorem m2_25 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12290002149930038170681301590 122900 = true := by decide +kernel
theorem m2_26 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12641002257394947809115219040 126410 = true := by decide +kernel
theorem m2_27 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12933502346361816263782393415 129335 = true := by decide +kernel
theorem m2_28 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 13167502417535311027516132915 131675 = true := by decide +kernel
theorem m2_29 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 13460002505625235365550038165 134600 = true := by decide +kernel
theorem m2_30 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 22 [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 1169999822065 117 = true := by decide +kernel
theorem m2_31 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m2_17, m2_18, m2_19, m2_20, m2_21, m2_22, m2_23, m2_24, m2_25, m2_26, m2_27, m2_28, m2_29⟩, m2_30⟩
theorem m2_32 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11921000792137615558212447520 119210 = true := by decide +kernel
theorem m2_33 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 15852201532196832885582673120 158522 = true := by decide +kernel
theorem m2_34 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 17303001668468541526105943060 173030 = true := by decide +kernel
theorem m2_35 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 18590002036018800561985232210 185900 = true := by decide +kernel
theorem m2_36 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19292002447100728007801208110 192920 = true := by decide +kernel
theorem m2_37 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19994002728530505771274245710 199940 = true := by decide +kernel
theorem m2_38 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20462002872872672595312727910 204620 = true := by decide +kernel
theorem m2_39 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20930003016816899079870462310 209300 = true := by decide +kernel
theorem m2_40 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21281003124281808718304379760 212810 = true := by decide +kernel
theorem m2_41 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21573503213248677172971554135 215735 = true := by decide +kernel
theorem m2_42 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 21807503284422171936705293635 218075 = true := by decide +kernel
theorem m2_43 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 22100003372512096274739198885 221000 = true := by decide +kernel
theorem m2_44 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 130 [(389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 1169999822065 117 = true := by decide +kernel
theorem m2_45 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m2_32, m2_33, m2_34, m2_35, m2_36, m2_37, m2_38, m2_39, m2_40, m2_41, m2_42, m2_43⟩, m2_44⟩
theorem m2_46 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 37280011733468909801007882960 372800 = true := by decide +kernel
theorem m2_47 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 47200014769088504226405415236 472000 = true := by decide +kernel
theorem m2_48 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 56000019148569115315643650146 560000 = true := by decide +kernel
theorem m2_49 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 60800022977376807764499051006 608000 = true := by decide +kernel
theorem m2_50 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 65600025919673887022610038046 656000 = true := by decide +kernel
theorem m2_51 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 68800027585289415439696639926 688000 = true := by decide +kernel
theorem m2_52 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 72000029248183983693525301686 720000 = true := by decide +kernel
theorem m2_53 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 74400030491982189681533176416 744000 = true := by decide +kernel
theorem m2_54 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 76400031524465494430627236791 764000 = true := by decide +kernel
theorem m2_55 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 78000032350452138229902485091 780000 = true := by decide +kernel
theorem m2_56 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 80000033376939242619223795941 800000 = true := by decide +kernel
theorem m2_57 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 8000000480001 800 = true := by decide +kernel
theorem m2_58 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(8000000480001, 800), (1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m2_16, m2_31, m2_45, m2_46, m2_47, m2_48, m2_49, m2_50, m2_51, m2_52, m2_53, m2_54, m2_55, m2_56⟩, m2_57⟩
theorem m2 : I.mergedOk 2 = true := by
  have e : I.merged 2 = [(8000000480001, 800), (1169999822065, 117), (389999857035, 39), (119999956185, 12), (79999970951, 8), (59999978325, 6), (179999935438, 18)] := by decide +kernel
  have eK : I.K = [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] := by decide +kernel
  unfold Inst.mergedOk check
  rw [e]
  conv_lhs => arg 7; rw [eK]
  exact m2_58
theorem m3_1 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by decide +kernel
theorem m3_2 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 257399960854300000000000000 2574 = true := by decide +kernel
theorem m3_3 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1520999819650534649023286800 15210 = true := by decide +kernel
theorem m3_4 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 5452200559709751976393512400 54522 = true := by decide +kernel
theorem m3_5 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 6903000695981460616916782340 69030 = true := by decide +kernel
theorem m3_6 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8190001063531719652796071490 81900 = true := by decide +kernel
theorem m3_7 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8892001474613647098612047390 88920 = true := by decide +kernel
theorem m3_8 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9594001756043424862085084990 95940 = true := by decide +kernel
theorem m3_9 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10062001900385591686123567190 100620 = true := by decide +kernel
theorem m3_10 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10530002044329818170681301590 105300 = true := by decide +kernel
theorem m3_11 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10881002151794727809115219040 108810 = true := by decide +kernel
theorem m3_12 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11173502240761596263782393415 111735 = true := by decide +kernel
theorem m3_13 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 11407502311935091027516132915 114075 = true := by decide +kernel
theorem m3_14 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 11700002400025015365550038165 117000 = true := by decide +kernel
theorem m3_15 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 1169999822065 117 = true := by decide +kernel
theorem m3_16 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m3_1, m3_2, m3_3, m3_4, m3_5, m3_6, m3_7, m3_8, m3_9, m3_10, m3_11, m3_12, m3_13, m3_14⟩, m3_15⟩
theorem m3_17 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2017400066454520000000000000 20174 = true := by decide +kernel
theorem m3_18 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3280999925250754649023286800 32810 = true := by decide +kernel
theorem m3_19 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 7212200665309971976393512400 72122 = true := by decide +kernel
theorem m3_20 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8663000801581680616916782340 86630 = true := by decide +kernel
theorem m3_21 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9950001169131939652796071490 99500 = true := by decide +kernel
theorem m3_22 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10652001580213867098612047390 106520 = true := by decide +kernel
theorem m3_23 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11354001861643644862085084990 113540 = true := by decide +kernel
theorem m3_24 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11822002005985811686123567190 118220 = true := by decide +kernel
theorem m3_25 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12290002149930038170681301590 122900 = true := by decide +kernel
theorem m3_26 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12641002257394947809115219040 126410 = true := by decide +kernel
theorem m3_27 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12933502346361816263782393415 129335 = true := by decide +kernel
theorem m3_28 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 13167502417535311027516132915 131675 = true := by decide +kernel
theorem m3_29 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 13460002505625235365550038165 134600 = true := by decide +kernel
theorem m3_30 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 22 [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 1169999822065 117 = true := by decide +kernel
theorem m3_31 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m3_17, m3_18, m3_19, m3_20, m3_21, m3_22, m3_23, m3_24, m3_25, m3_26, m3_27, m3_28, m3_29⟩, m3_30⟩
theorem m3_32 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11921000792137615558212447520 119210 = true := by decide +kernel
theorem m3_33 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 15852201532196832885582673120 158522 = true := by decide +kernel
theorem m3_34 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 17303001668468541526105943060 173030 = true := by decide +kernel
theorem m3_35 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 18590002036018800561985232210 185900 = true := by decide +kernel
theorem m3_36 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19292002447100728007801208110 192920 = true := by decide +kernel
theorem m3_37 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19994002728530505771274245710 199940 = true := by decide +kernel
theorem m3_38 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20462002872872672595312727910 204620 = true := by decide +kernel
theorem m3_39 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20930003016816899079870462310 209300 = true := by decide +kernel
theorem m3_40 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21281003124281808718304379760 212810 = true := by decide +kernel
theorem m3_41 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21573503213248677172971554135 215735 = true := by decide +kernel
theorem m3_42 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 21807503284422171936705293635 218075 = true := by decide +kernel
theorem m3_43 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 22100003372512096274739198885 221000 = true := by decide +kernel
theorem m3_44 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 130 [(219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 1169999822065 117 = true := by decide +kernel
theorem m3_45 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m3_32, m3_33, m3_34, m3_35, m3_36, m3_37, m3_38, m3_39, m3_40, m3_41, m3_42, m3_43⟩, m3_44⟩
theorem m3_46 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 37280011733468909801007882960 372800 = true := by decide +kernel
theorem m3_47 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 47200014769088504226405415236 472000 = true := by decide +kernel
theorem m3_48 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 56000019148569115315643650146 560000 = true := by decide +kernel
theorem m3_49 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 60800022977376807764499051006 608000 = true := by decide +kernel
theorem m3_50 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 65600025919673887022610038046 656000 = true := by decide +kernel
theorem m3_51 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 68800027585289415439696639926 688000 = true := by decide +kernel
theorem m3_52 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 72000029248183983693525301686 720000 = true := by decide +kernel
theorem m3_53 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 74400030491982189681533176416 744000 = true := by decide +kernel
theorem m3_54 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 76400031524465494430627236791 764000 = true := by decide +kernel
theorem m3_55 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 78000032350452138229902485091 780000 = true := by decide +kernel
theorem m3_56 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 80000033376939242619223795941 800000 = true := by decide +kernel
theorem m3_57 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 8000000480001 800 = true := by decide +kernel
theorem m3_58 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(8000000480001, 800), (1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m3_16, m3_31, m3_45, m3_46, m3_47, m3_48, m3_49, m3_50, m3_51, m3_52, m3_53, m3_54, m3_55, m3_56⟩, m3_57⟩
theorem m3 : I.mergedOk 3 = true := by
  have e : I.merged 3 = [(8000000480001, 800), (1169999822065, 117), (219999919280, 22), (289999893940, 29), (79999970951, 8), (59999978325, 6), (179999935438, 18)] := by decide +kernel
  have eK : I.K = [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] := by decide +kernel
  unfold Inst.mergedOk check
  rw [e]
  conv_lhs => arg 7; rw [eK]
  exact m3_58
theorem m4_1 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by decide +kernel
theorem m4_2 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 257399960854300000000000000 2574 = true := by decide +kernel
theorem m4_3 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1520999819650534649023286800 15210 = true := by decide +kernel
theorem m4_4 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 5452200559709751976393512400 54522 = true := by decide +kernel
theorem m4_5 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 6903000695981460616916782340 69030 = true := by decide +kernel
theorem m4_6 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8190001063531719652796071490 81900 = true := by decide +kernel
theorem m4_7 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8892001474613647098612047390 88920 = true := by decide +kernel
theorem m4_8 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9594001756043424862085084990 95940 = true := by decide +kernel
theorem m4_9 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10062001900385591686123567190 100620 = true := by decide +kernel
theorem m4_10 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10530002044329818170681301590 105300 = true := by decide +kernel
theorem m4_11 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10881002151794727809115219040 108810 = true := by decide +kernel
theorem m4_12 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11173502240761596263782393415 111735 = true := by decide +kernel
theorem m4_13 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 11407502311935091027516132915 114075 = true := by decide +kernel
theorem m4_14 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 11700002400025015365550038165 117000 = true := by decide +kernel
theorem m4_15 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 1169999822065 117 = true := by decide +kernel
theorem m4_16 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m4_1, m4_2, m4_3, m4_4, m4_5, m4_6, m4_7, m4_8, m4_9, m4_10, m4_11, m4_12, m4_13, m4_14⟩, m4_15⟩
theorem m4_17 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2017400066454520000000000000 20174 = true := by decide +kernel
theorem m4_18 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3280999925250754649023286800 32810 = true := by decide +kernel
theorem m4_19 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 7212200665309971976393512400 72122 = true := by decide +kernel
theorem m4_20 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8663000801581680616916782340 86630 = true := by decide +kernel
theorem m4_21 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9950001169131939652796071490 99500 = true := by decide +kernel
theorem m4_22 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10652001580213867098612047390 106520 = true := by decide +kernel
theorem m4_23 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11354001861643644862085084990 113540 = true := by decide +kernel
theorem m4_24 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11822002005985811686123567190 118220 = true := by decide +kernel
theorem m4_25 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12290002149930038170681301590 122900 = true := by decide +kernel
theorem m4_26 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12641002257394947809115219040 126410 = true := by decide +kernel
theorem m4_27 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12933502346361816263782393415 129335 = true := by decide +kernel
theorem m4_28 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 13167502417535311027516132915 131675 = true := by decide +kernel
theorem m4_29 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 13460002505625235365550038165 134600 = true := by decide +kernel
theorem m4_30 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 22 [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 1169999822065 117 = true := by decide +kernel
theorem m4_31 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m4_17, m4_18, m4_19, m4_20, m4_21, m4_22, m4_23, m4_24, m4_25, m4_26, m4_27, m4_28, m4_29⟩, m4_30⟩
theorem m4_32 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11921000792137615558212447520 119210 = true := by decide +kernel
theorem m4_33 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 15852201532196832885582673120 158522 = true := by decide +kernel
theorem m4_34 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 17303001668468541526105943060 173030 = true := by decide +kernel
theorem m4_35 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 18590002036018800561985232210 185900 = true := by decide +kernel
theorem m4_36 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19292002447100728007801208110 192920 = true := by decide +kernel
theorem m4_37 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19994002728530505771274245710 199940 = true := by decide +kernel
theorem m4_38 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20462002872872672595312727910 204620 = true := by decide +kernel
theorem m4_39 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20930003016816899079870462310 209300 = true := by decide +kernel
theorem m4_40 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21281003124281808718304379760 212810 = true := by decide +kernel
theorem m4_41 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21573503213248677172971554135 215735 = true := by decide +kernel
theorem m4_42 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 21807503284422171936705293635 218075 = true := by decide +kernel
theorem m4_43 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 22100003372512096274739198885 221000 = true := by decide +kernel
theorem m4_44 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 130 [(219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 1169999822065 117 = true := by decide +kernel
theorem m4_45 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m4_32, m4_33, m4_34, m4_35, m4_36, m4_37, m4_38, m4_39, m4_40, m4_41, m4_42, m4_43⟩, m4_44⟩
theorem m4_46 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 37280011733468909801007882960 372800 = true := by decide +kernel
theorem m4_47 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 47200014769088504226405415236 472000 = true := by decide +kernel
theorem m4_48 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 56000019148569115315643650146 560000 = true := by decide +kernel
theorem m4_49 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 60800022977376807764499051006 608000 = true := by decide +kernel
theorem m4_50 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 65600025919673887022610038046 656000 = true := by decide +kernel
theorem m4_51 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 68800027585289415439696639926 688000 = true := by decide +kernel
theorem m4_52 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 72000029248183983693525301686 720000 = true := by decide +kernel
theorem m4_53 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 74400030491982189681533176416 744000 = true := by decide +kernel
theorem m4_54 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 76400031524465494430627236791 764000 = true := by decide +kernel
theorem m4_55 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 78000032350452138229902485091 780000 = true := by decide +kernel
theorem m4_56 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(1000, 10000003572115941)] 80000033376939242619223795941 800000 = true := by decide +kernel
theorem m4_57 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 8000000480001 800 = true := by decide +kernel
theorem m4_58 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(8000000480001, 800), (1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m4_16, m4_31, m4_45, m4_46, m4_47, m4_48, m4_49, m4_50, m4_51, m4_52, m4_53, m4_54, m4_55, m4_56⟩, m4_57⟩
theorem m4 : I.mergedOk 4 = true := by
  have e : I.merged 4 = [(8000000480001, 800), (1169999822065, 117), (219999919280, 22), (169999937755, 17), (199999927136, 20), (59999978325, 6), (179999935438, 18)] := by decide +kernel
  have eK : I.K = [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] := by decide +kernel
  unfold Inst.mergedOk check
  rw [e]
  conv_lhs => arg 7; rw [eK]
  exact m4_58
theorem m5_1 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by decide +kernel
theorem m5_2 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 257399960854300000000000000 2574 = true := by decide +kernel
theorem m5_3 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1520999819650534649023286800 15210 = true := by decide +kernel
theorem m5_4 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 5452200559709751976393512400 54522 = true := by decide +kernel
theorem m5_5 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 6903000695981460616916782340 69030 = true := by decide +kernel
theorem m5_6 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8190001063531719652796071490 81900 = true := by decide +kernel
theorem m5_7 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8892001474613647098612047390 88920 = true := by decide +kernel
theorem m5_8 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9594001756043424862085084990 95940 = true := by decide +kernel
theorem m5_9 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10062001900385591686123567190 100620 = true := by decide +kernel
theorem m5_10 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10530002044329818170681301590 105300 = true := by decide +kernel
theorem m5_11 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10881002151794727809115219040 108810 = true := by decide +kernel
theorem m5_12 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11173502240761596263782393415 111735 = true := by decide +kernel
theorem m5_13 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 11407502311935091027516132915 114075 = true := by decide +kernel
theorem m5_14 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(1000, 10000003572115941)] 11700002400025015365550038165 117000 = true := by decide +kernel
theorem m5_15 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 1169999822065 117 = true := by decide +kernel
theorem m5_16 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m5_1, m5_2, m5_3, m5_4, m5_5, m5_6, m5_7, m5_8, m5_9, m5_10, m5_11, m5_12, m5_13, m5_14⟩, m5_15⟩
theorem m5_17 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2017400066454520000000000000 20174 = true := by decide +kernel
theorem m5_18 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3280999925250754649023286800 32810 = true := by decide +kernel
theorem m5_19 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 7212200665309971976393512400 72122 = true := by decide +kernel
theorem m5_20 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8663000801581680616916782340 86630 = true := by decide +kernel
theorem m5_21 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9950001169131939652796071490 99500 = true := by decide +kernel
theorem m5_22 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10652001580213867098612047390 106520 = true := by decide +kernel
theorem m5_23 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11354001861643644862085084990 113540 = true := by decide +kernel
theorem m5_24 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11822002005985811686123567190 118220 = true := by decide +kernel
theorem m5_25 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12290002149930038170681301590 122900 = true := by decide +kernel
theorem m5_26 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12641002257394947809115219040 126410 = true := by decide +kernel
theorem m5_27 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12933502346361816263782393415 129335 = true := by decide +kernel
theorem m5_28 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 13167502417535311027516132915 131675 = true := by decide +kernel
theorem m5_29 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(1000, 10000003572115941)] 13460002505625235365550038165 134600 = true := by decide +kernel
theorem m5_30 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 22 [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 1169999822065 117 = true := by decide +kernel
theorem m5_31 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m5_17, m5_18, m5_19, m5_20, m5_21, m5_22, m5_23, m5_24, m5_25, m5_26, m5_27, m5_28, m5_29⟩, m5_30⟩
theorem m5_32 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11921000792137615558212447520 119210 = true := by decide +kernel
theorem m5_33 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 15852201532196832885582673120 158522 = true := by decide +kernel
theorem m5_34 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 17303001668468541526105943060 173030 = true := by decide +kernel
theorem m5_35 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 18590002036018800561985232210 185900 = true := by decide +kernel
theorem m5_36 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19292002447100728007801208110 192920 = true := by decide +kernel
theorem m5_37 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19994002728530505771274245710 199940 = true := by decide +kernel
theorem m5_38 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20462002872872672595312727910 204620 = true := by decide +kernel
theorem m5_39 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20930003016816899079870462310 209300 = true := by decide +kernel
theorem m5_40 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21281003124281808718304379760 212810 = true := by decide +kernel
theorem m5_41 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21573503213248677172971554135 215735 = true := by decide +kernel
theorem m5_42 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 21807503284422171936705293635 218075 = true := by decide +kernel
theorem m5_43 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(1000, 10000003572115941)] 22100003372512096274739198885 221000 = true := by decide +kernel
theorem m5_44 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 130 [(219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 1169999822065 117 = true := by decide +kernel
theorem m5_45 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m5_32, m5_33, m5_34, m5_35, m5_36, m5_37, m5_38, m5_39, m5_40, m5_41, m5_42, m5_43⟩, m5_44⟩
theorem m5_46 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 37280011733468909801007882960 372800 = true := by decide +kernel
theorem m5_47 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 47200014769088504226405415236 472000 = true := by decide +kernel
theorem m5_48 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 56000019148569115315643650146 560000 = true := by decide +kernel
theorem m5_49 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 60800022977376807764499051006 608000 = true := by decide +kernel
theorem m5_50 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 65600025919673887022610038046 656000 = true := by decide +kernel
theorem m5_51 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 68800027585289415439696639926 688000 = true := by decide +kernel
theorem m5_52 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 72000029248183983693525301686 720000 = true := by decide +kernel
theorem m5_53 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 74400030491982189681533176416 744000 = true := by decide +kernel
theorem m5_54 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 76400031524465494430627236791 764000 = true := by decide +kernel
theorem m5_55 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(975, 9750003458805091), (1000, 10000003572115941)] 78000032350452138229902485091 780000 = true := by decide +kernel
theorem m5_56 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(1000, 10000003572115941)] 80000033376939242619223795941 800000 = true := by decide +kernel
theorem m5_57 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 8000000480001 800 = true := by decide +kernel
theorem m5_58 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(8000000480001, 800), (1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m5_16, m5_31, m5_45, m5_46, m5_47, m5_48, m5_49, m5_50, m5_51, m5_52, m5_53, m5_54, m5_55, m5_56⟩, m5_57⟩
theorem m5 : I.mergedOk 5 = true := by
  have e : I.merged 5 = [(8000000480001, 800), (1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (139999949276, 14), (179999935438, 18)] := by decide +kernel
  have eK : I.K = [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] := by decide +kernel
  unfold Inst.mergedOk check
  rw [e]
  conv_lhs => arg 7; rw [eK]
  exact m5_58
theorem m6_1 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by decide +kernel
theorem m6_2 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 257399960854300000000000000 2574 = true := by decide +kernel
theorem m6_3 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1520999819650534649023286800 15210 = true := by decide +kernel
theorem m6_4 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 5452200559709751976393512400 54522 = true := by decide +kernel
theorem m6_5 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 6903000695981460616916782340 69030 = true := by decide +kernel
theorem m6_6 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8190001063531719652796071490 81900 = true := by decide +kernel
theorem m6_7 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8892001474613647098612047390 88920 = true := by decide +kernel
theorem m6_8 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9594001756043424862085084990 95940 = true := by decide +kernel
theorem m6_9 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10062001900385591686123567190 100620 = true := by decide +kernel
theorem m6_10 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10530002044329818170681301590 105300 = true := by decide +kernel
theorem m6_11 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10881002151794727809115219040 108810 = true := by decide +kernel
theorem m6_12 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11173502240761596263782393415 111735 = true := by decide +kernel
theorem m6_13 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(975, 9750003458805091), (1000, 10000003572115941)] 11407502311935091027516132915 114075 = true := by decide +kernel
theorem m6_14 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(1000, 10000003572115941)] 11700002400025015365550038165 117000 = true := by decide +kernel
theorem m6_15 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 1169999822065 117 = true := by decide +kernel
theorem m6_16 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m6_1, m6_2, m6_3, m6_4, m6_5, m6_6, m6_7, m6_8, m6_9, m6_10, m6_11, m6_12, m6_13, m6_14⟩, m6_15⟩
theorem m6_17 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 2017400066454520000000000000 20174 = true := by decide +kernel
theorem m6_18 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 3280999925250754649023286800 32810 = true := by decide +kernel
theorem m6_19 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 7212200665309971976393512400 72122 = true := by decide +kernel
theorem m6_20 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 8663000801581680616916782340 86630 = true := by decide +kernel
theorem m6_21 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 9950001169131939652796071490 99500 = true := by decide +kernel
theorem m6_22 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10652001580213867098612047390 106520 = true := by decide +kernel
theorem m6_23 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11354001861643644862085084990 113540 = true := by decide +kernel
theorem m6_24 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11822002005985811686123567190 118220 = true := by decide +kernel
theorem m6_25 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12290002149930038170681301590 122900 = true := by decide +kernel
theorem m6_26 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12641002257394947809115219040 126410 = true := by decide +kernel
theorem m6_27 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 12933502346361816263782393415 129335 = true := by decide +kernel
theorem m6_28 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(975, 9750003458805091), (1000, 10000003572115941)] 13167502417535311027516132915 131675 = true := by decide +kernel
theorem m6_29 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(1000, 10000003572115941)] 13460002505625235365550038165 134600 = true := by decide +kernel
theorem m6_30 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 22 [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 1169999822065 117 = true := by decide +kernel
theorem m6_31 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 1760000105600220000000000000 17600 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m6_17, m6_18, m6_19, m6_20, m6_21, m6_22, m6_23, m6_24, m6_25, m6_26, m6_27, m6_28, m6_29⟩, m6_30⟩
theorem m6_32 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 11921000792137615558212447520 119210 = true := by decide +kernel
theorem m6_33 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 15852201532196832885582673120 158522 = true := by decide +kernel
theorem m6_34 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 17303001668468541526105943060 173030 = true := by decide +kernel
theorem m6_35 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 18590002036018800561985232210 185900 = true := by decide +kernel
theorem m6_36 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19292002447100728007801208110 192920 = true := by decide +kernel
theorem m6_37 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 19994002728530505771274245710 199940 = true := by decide +kernel
theorem m6_38 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20462002872872672595312727910 204620 = true := by decide +kernel
theorem m6_39 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 20930003016816899079870462310 209300 = true := by decide +kernel
theorem m6_40 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21281003124281808718304379760 212810 = true := by decide +kernel
theorem m6_41 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 21573503213248677172971554135 215735 = true := by decide +kernel
theorem m6_42 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(975, 9750003458805091), (1000, 10000003572115941)] 21807503284422171936705293635 218075 = true := by decide +kernel
theorem m6_43 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(1000, 10000003572115941)] 22100003372512096274739198885 221000 = true := by decide +kernel
theorem m6_44 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 130 [(219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 1169999822065 117 = true := by decide +kernel
theorem m6_45 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 10400000972487080909189160720 104000 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m6_32, m6_33, m6_34, m6_35, m6_36, m6_37, m6_38, m6_39, m6_40, m6_41, m6_42, m6_43⟩, m6_44⟩
theorem m6_46 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 37280011733468909801007882960 372800 = true := by decide +kernel
theorem m6_47 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 47200014769088504226405415236 472000 = true := by decide +kernel
theorem m6_48 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 56000019148569115315643650146 560000 = true := by decide +kernel
theorem m6_49 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 60800022977376807764499051006 608000 = true := by decide +kernel
theorem m6_50 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 65600025919673887022610038046 656000 = true := by decide +kernel
theorem m6_51 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 68800027585289415439696639926 688000 = true := by decide +kernel
theorem m6_52 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 72000029248183983693525301686 720000 = true := by decide +kernel
theorem m6_53 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 74400030491982189681533176416 744000 = true := by decide +kernel
theorem m6_54 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 76400031524465494430627236791 764000 = true := by decide +kernel
theorem m6_55 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(975, 9750003458805091), (1000, 10000003572115941)] 78000032350452138229902485091 780000 = true := by decide +kernel
theorem m6_56 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(1000, 10000003572115941)] 80000033376939242619223795941 800000 = true := by decide +kernel
theorem m6_57 : dfsB I.K (convs I.K) I.Dg I.Dp (lastC I.K) 0 [(1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 8000000480001 800 = true := by decide +kernel
theorem m6_58 : dfsA I.K (convs I.K) I.Dg I.Dp (lastC I.K) [(8000000480001, 800), (1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] 0 0 = true := by
  rw [dfsA_cons]
  simp only [forTails_cons, forTails_nil, Bool.and_true, Bool.and_eq_true, List.headD_cons]
  exact ⟨⟨m6_16, m6_31, m6_45, m6_46, m6_47, m6_48, m6_49, m6_50, m6_51, m6_52, m6_53, m6_54, m6_55, m6_56⟩, m6_57⟩
theorem m6 : I.mergedOk 6 = true := by
  have e : I.merged 6 = [(8000000480001, 800), (1169999822065, 117), (219999919280, 22), (169999937755, 17), (119999956185, 12), (79999970951, 8), (239999913763, 24)] := by decide +kernel
  have eK : I.K = [(0, 0), (22, 220000000000000), (130, 1300000043560720), (466, 4660001187082960), (590, 5900001492135236), (700, 7000001973570146), (760, 7600002416171006), (820, 8200002747958046), (860, 8600002932159926), (900, 9000003116021686), (930, 9300003253496416), (955, 9550003367556791), (975, 9750003458805091), (1000, 10000003572115941)] := by decide +kernel
  unfold Inst.mergedOk check
  rw [e]
  conv_lhs => arg 7; rw [eK]
  exact m6_58

theorem kwra : kWRA 7 0 1 I.u I.h := by
  refine Inst.kWRA_of ok 7 rfl (fun i hi => ?_)
  match i, hi with
  | 0, _ => exact m0
  | 1, _ => exact m1
  | 2, _ => exact m2
  | 3, _ => exact m3
  | 4, _ => exact m4
  | 5, _ => exact m5
  | 6, _ => exact m6
  | n+7, h => exact absurd h (by omega)

/-- values of the bad lottery -/
noncomputable def z (i : ℕ) : ℝ :=
  [(0 : ℝ), (17/36 : ℝ), (41/50 : ℝ), (43/50 : ℝ), (9/10 : ℝ), (93/100 : ℝ), (39/40 : ℝ), (1 : ℝ)].getD i 0

theorem violation : ∃ X : Lottery, X.InI 0 1 ∧ X.supp.card = 8 ∧ X.mean = (13/100 : ℝ) ∧
    gap I.u I.h X = (145042940301320381/900000000000000000000000000000 : ℝ) := by
  have hJ : I.J = 8 := rfl
  have hz : ∀ i j, i < j → j < I.J → z i < z j := by
    intro i j hij hj
    rw [hJ] at hj
    interval_cases j <;> interval_cases i <;> norm_num [z]
  have hzI : ∀ i < I.J, z i ∈ Set.Icc (0:ℝ) 1 := by
    intro i hi
    rw [hJ] at hi
    interval_cases i <;> norm_num [z]
  obtain ⟨X, h1, h2, h3, h4⟩ := Inst.bad ok 7 rfl z hz hzI
  have hm : ∑ i ∈ Finset.range I.J, I.mass i * z i = (13/100 : ℝ) := by
    rw [hJ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Inst.mass, Inst.r, I, z]
  have v0 : I.u (z 0) = (0 : ℝ) := by
    have e : z 0 = (0 : ℝ) := by norm_num [z]
    rw [e]; norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]
  have v1 : I.u (z 1) = (5312501352689023/11250000000000000 : ℝ) := by
    have e : z 1 = (17/36 : ℝ) := by norm_num [z]
    rw [e]; norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]
  have v2 : I.u (z 2) = (4100001373979023/5000000000000000 : ℝ) := by
    have e : z 2 = (41/50 : ℝ) := by norm_num [z]
    rw [e]; norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]
  have v3 : I.u (z 3) = (4300001466079963/5000000000000000 : ℝ) := by
    have e : z 3 = (43/50 : ℝ) := by norm_num [z]
    rw [e]; norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]
  have v4 : I.u (z 4) = (4500001558010843/5000000000000000 : ℝ) := by
    have e : z 4 = (9/10 : ℝ) := by norm_num [z]
    rw [e]; norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]
  have v5 : I.u (z 5) = (290625101671763/312500000000000 : ℝ) := by
    have e : z 5 = (93/100 : ℝ) := by norm_num [z]
    rw [e]; norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]
  have v6 : I.u (z 6) = (9750003458805091/10000000000000000 : ℝ) := by
    have e : z 6 = (39/40 : ℝ) := by norm_num [z]
    rw [e]; norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]
  have v7 : I.u (z 7) = (10000003572115941/10000000000000000 : ℝ) := by
    have e : z 7 = (1 : ℝ) := by norm_num [z]
    rw [e]; norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]
  have um : I.u (13/100 : ℝ) = (16250000544509/125000000000000 : ℝ) := by
    norm_num [Inst.u, I, plOf, rc, rv, Cert.slope]
  refine ⟨X, h1, h2, h3.trans hm, ?_⟩
  rw [h4, hm, um, hJ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]
  norm_num [Inst.jump, Inst.r, I]

/-- The full statement for this pair. -/
theorem pair : IsUtility 0 1 I.u ∧
    IsWeighting I.h ∧
    kWRA 7 0 1 I.u I.h ∧
    (∃ X : Lottery, X.InI 0 1 ∧ X.supp.card = 8 ∧ gap I.u I.h X = (145042940301320381/900000000000000000000000000000 : ℝ)) ∧
    (0:ℝ) < 145042940301320381/900000000000000000000000000000 ∧
    ¬ WRA 0 1 I.u I.h := by
  have F := I.facts ok
  obtain ⟨X, h1, h2, _, h4⟩ := violation
  have hpos : (0:ℝ) < 145042940301320381/900000000000000000000000000000 := by norm_num
  refine ⟨Inst.isUtility F, Inst.isWeighting F, kwra, ⟨X, h1, h2, h4⟩, hpos, fun hW => ?_⟩
  have := hW X h1
  rw [h4] at this
  linarith

end W7

end LPB1

namespace LPB1

/-- 2k-1 pieces (so 2k knots), k+1 jumps, the largest jump point equal to 1. -/
theorem W7.pieces : W7.I.K.length = 14 ∧ W7.I.J = 8 ∧ W7.I.level 0 = 1 ∧
    (∀ s, ContinuousWithinAt W7.I.h (Set.Ici s) s) ∧ (∀ i < W7.I.J, 0 < W7.I.jump i) := by
  have F := W7.I.facts W7.ok
  refine ⟨rfl, rfl, Cert.Inst.level_zero F, W7.I.rightCont, fun i hi => ?_⟩
  have hm : W7.I.r i ∈ W7.I.rem := by
    unfold Cert.Inst.r
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have h := List.all_eq_true.1 W7.jumps_pos _ hm
  rw [decide_eq_true_eq] at h
  unfold Cert.Inst.jump
  exact div_pos (by exact_mod_cast h) (by exact_mod_cast F.Dg)

end LPB1

namespace LPB1
open Cert

theorem no_universal_le_7 : ∀ k ≤ 7, ∃ u h : ℝ → ℝ, IsUtility 0 1 u ∧ True ∧
    IsWeighting h ∧ kWRA k 0 1 u h ∧ ¬ WRA 0 1 u h := by
  intro k hk
  · obtain ⟨a, b, c, _, _, d⟩ := W7.pair
    exact ⟨W7.I.u, W7.I.h, a, trivial, b, kWRA_mono (by omega) c, d⟩

end LPB1

#print axioms LPB1.W7.pair
#print axioms LPB1.W7.pieces
#print axioms LPB1.no_universal_le_7
