/-
CREDIT result: Part B, Theorem 2.11 (pB:smooth), partB.tex l.87-91.
Statement in words: let u be bi-Lipschitz on I and h right-continuous with finitely many discontinuities
  and constant on [τ,1) for some τ < 1.  If (u,h) is k-WRA and not WRA, there is a continuous strictly
  increasing weighting h' (piecewise linear if h is a step function) such that (u,h') is k-WRA and not WRA.
Lean statement: `LPB1.smoothing` (CREDIT hypotheses), `LPB1.smoothing_general` (same conclusion without
  right-continuity and without finiteness of the discontinuities; h any weighting constant on [τ,1),
  τ ∈ [0,1)).  Lemmas: `ramp_kWRA` (note Lemma S1), `hc_WRA` (note Lemma S3), `lift_bound`, `avg_*`.
  FULL for the existence of a continuous strictly increasing h'; the parenthetical "piecewise linear if h
  is a step function" is NOT covered (see below).
  Hypotheses: `BiLip a b m M u` (0 < m ≤ M, m(x-y) ≤ u x - u y ≤ M(x-y) for y < x in I; note assumption
  (B), l.472); `IsWeighting h`; right-continuity `∀ s ∈ [0,1), ContinuousWithinAt h (Ici s) s`; finiteness of
  {s ∈ [0,1] : h not continuous at s within [0,1]}; `∀ s s' ∈ [τ,1), h s = h s'` with τ < 1; `kWRA k`;
  `¬ WRA`.  Conclusion: `ContinuousOn h' [0,1] ∧ StrictMonoOn h' [0,1] ∧ IsWeighting h' ∧ kWRA k ∧ ¬WRA`.
Definitions and fidelity (shared definitions, verbatim copy of LPB1_Defs.lean; CREDIT = jury/CREDIT/partB.tex,
  note = PROOF/H8team/W1/H8-note.tex):
  * `Lottery` (supp : Finset ℝ, p : ℝ → ℝ, p > 0 on supp, Σ p = 1) and `Lottery.InI a b` (all values in [a,b]):
    CREDIT l.17 "values x_1<...<x_n in I with masses p_i>0".  The values are stored as a finite set, not as a
    sorted list; the bridge theorems `V_eq_credit`, `exists_enum`, `ofCredit`, `V_ofCredit` show that every
    Lottery has a strictly increasing enumeration x_1<...<x_n of its values and that, for it, `V`, `mean` and
    the number of values are exactly CREDIT's indexed formulas; conversely CREDIT data (x_i, p_i) define a
    Lottery.  So "for every lottery" quantifies over the same objects.
  * `Lottery.S t = P(X ≥ t)`, `Lottery.Sgt t = P(X > t)`: at x_i these are CREDIT's S_i and S_{i+1}
    (S_{n+1} = 0); `Sidx` is the literal indexed S_i used in the bridge.
  * `V u h X = Σ_{x ∈ supp} [h(P(X≥x)) - h(P(X>x))] u(x)`: CREDIT l.17 V_h(X) = Σ_i [h(S_i)-h(S_{i+1})] u(x_i)
    (bridge: `V_eq_credit`).  `gap u h X = V u h X - u(E X)`, `Lottery.mean = E X`: CREDIT l.17.
  * `IsUtility a b u`: continuous and strictly increasing on [a,b] (CREDIT l.16).  `IsWeighting h`:
    non-decreasing on [0,1], h 0 = 0, h 1 = 1, maps [0,1] into [0,1] (CREDIT l.16).  u, h are functions
    ℝ → ℝ; only their values on [a,b], [0,1] enter V (levels lie in [0,1]).
  * `WRA a b u h`, `kWRA k a b u h` (gap ≤ 0 for all lotteries in I, resp. those with ≤ k values):
    CREDIT l.19.
  * `Lottery.map f` = law of f(X) (so X ∧ c = `X.map (min · c)`, X ∨ c = `X.map (max · c)`).
  * Toolkit (proved, no assumptions): tail telescoping `tail_gt/tail_ge/sum_rank`; transport lemma `V_map`
    (V of f(X) for f monotone on the support; this is the note's Lemma lem:ties, l.107, in push-forward form);
    layer form `layer`, `V_layer`; `V_mono_h` and `gap_affine` (note Lemma lem:monlin, l.118).
Proof route: note H8-note.tex Theorem thm:S and its proof, l.476-535: Step 1 = Lemma S1 (ramp into 1,
  l.488-497) as in the note; Step 3 = Lemma S3 (h_c = max(λs, 1-(1-s)/λ) is WRA, l.508-518) as in the note;
  Step 4 (moving mass η from x_1 to x_n, parameters as (P3),(P4)) as in the note.  DIFFERENCE: Step 2
  (note Lemma S2, ramps after the jumps, l.499-506, which uses right-continuity and finitely many jumps) is
  replaced by a moving average h_η(s) = (1/η)∫_{s-η}^{s} h for s ≤ θ = 1-η1 and h_η = h̃ (the S1 ramp) on
  [θ,1]; it has the two properties the note uses (h_η ≤ h̃ and h_η(s+η) ≥ h(s)) and is continuous and
  non-decreasing for any weighting h.  Hence the right-continuity and finite-discontinuity hypotheses of
  CREDIT are not needed (they are kept in `smoothing` only for fidelity).
Not covered: the clause "(piecewise linear if h is a step function)": the h' built here is not shown to be
  piecewise linear (the moving average of a step function is piecewise linear, but this is not formalised),
  and the note's specific h' (min-ramps, l.502) is not the one constructed.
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

/-! ## CREDIT Part B, Theorem 2.11 (pB:smooth): smoothing a weighting -/

/-- `u` is bi-Lipschitz on `I` with constants `0 < m ≤ M` (H8-note assumption (B)). -/
def BiLip (a b m M : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, y < x →
    m * (x - y) ≤ u x - u y ∧ u x - u y ≤ M * (x - y)

lemma BiLip.le_of_le {a b m M : ℝ} {u : ℝ → ℝ} (hB : BiLip a b m M u) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hyx : y ≤ x) :
    m * (x - y) ≤ u x - u y ∧ u x - u y ≤ M * (x - y) := by
  rcases eq_or_lt_of_le hyx with h | h
  · subst h; simp
  · exact hB.2.2 x hx y hy h

lemma BiLip.mono {a b m M : ℝ} {u : ℝ → ℝ} (hB : BiLip a b m M u) :
    MonotoneOn u (Set.Icc a b) := by
  intro y hy x hx hyx
  have := (hB.le_of_le hx hy hyx).1
  nlinarith [hB.1]

/-- `V` only depends on the values of `h` at the levels of `X`. -/
lemma V_congr_levels (u h h' : ℝ → ℝ) (X : Lottery)
    (hl : ∀ y ∈ X.supp, h (X.S y) = h' (X.S y) ∧ h (X.Sgt y) = h' (X.Sgt y)) :
    V u h X = V u h' X := by
  unfold V
  apply Finset.sum_congr rfl
  intro y hy
  rw [(hl y hy).1, (hl y hy).2]

namespace Lottery
variable (X : Lottery)

lemma mean_ge_bot : X.bot ≤ X.mean := by
  unfold mean
  calc X.bot = ∑ x ∈ X.supp, X.p x * X.bot := by rw [← Finset.sum_mul, X.total, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (X.bot_le hx) (X.p_nonneg hx))

lemma mean_le_top : X.mean ≤ X.top := by
  unfold mean
  calc ∑ x ∈ X.supp, X.p x * x ≤ ∑ x ∈ X.supp, X.p x * X.top :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (X.le_top hx) (X.p_nonneg hx))
    _ = X.top := by rw [← Finset.sum_mul, X.total, one_mul]

lemma mean_mem {a b : ℝ} (hX : X.InI a b) : X.mean ∈ Set.Icc a b :=
  ⟨le_trans (hX _ X.bot_mem).1 X.mean_ge_bot, le_trans X.mean_le_top (hX _ X.top_mem).2⟩

/-- The largest value whose level `P(X ≥ x)` exceeds `θ`. -/
lemma exists_xl (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ xl ∈ X.supp, θ < X.S xl ∧ (∀ x ∈ X.supp, θ < X.S x → x ≤ xl) ∧ X.Sgt xl ≤ θ := by
  classical
  set F := X.supp.filter (fun x => θ < X.S x)
  have hbotF : X.bot ∈ F := Finset.mem_filter.2 ⟨X.bot_mem, by
    rw [X.S_eq_one_of_le (fun x hx => X.bot_le hx)]; exact hθ1⟩
  have hFne : F.Nonempty := ⟨_, hbotF⟩
  set xl := F.max' hFne
  have hxlF : xl ∈ F := Finset.max'_mem F hFne
  have hmax : ∀ x ∈ X.supp, θ < X.S x → x ≤ xl := fun x hx h =>
    Finset.le_max' F x (Finset.mem_filter.2 ⟨hx, h⟩)
  refine ⟨xl, (Finset.mem_filter.1 hxlF).1, (Finset.mem_filter.1 hxlF).2, hmax, ?_⟩
  by_cases hne : (X.supp.filter (fun x => xl < x)).Nonempty
  · set z := (X.supp.filter (fun x => xl < x)).min' hne
    have hzm := Finset.min'_mem _ hne
    have hz : z ∈ X.supp := (Finset.mem_filter.1 hzm).1
    have hxlz : xl < z := (Finset.mem_filter.1 hzm).2
    rw [X.Sgt_eq_S_of_gap hxlz (fun w hw h => Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, h⟩))]
    by_contra hc
    push Not at hc
    exact absurd (hmax z hz hc) (not_le.2 hxlz)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : X.Sgt xl = 0 := by unfold Sgt; rw [hne, Finset.sum_empty]
    rw [this]; exact hθ0

end Lottery

/-- **Lifting estimate** (proofs of H8-note Lemmas lem:S1, lem:S3).  If `H` is affine with
slope `K ≥ 0` on `(θ, 1]` and `x_l` is the largest value with level `> θ`, then lifting the mass
below `x_l` up to `x_l` (`Y = max(X, x_l)`) raises `V_H` by at least `K m (E Y - E X)`. -/
lemma lift_bound (a b m M θ K : ℝ) (u H : ℝ → ℝ) (hB : BiLip a b m M u) (hK : 0 ≤ K)
    (hH : ∀ s ∈ Set.Ioc θ 1, ∀ s' ∈ Set.Ioc θ 1, H s - H s' = K * (s - s'))
    (X : Lottery) (hX : X.InI a b) (xl : ℝ) (hxl : xl ∈ X.supp) (hSxl : θ < X.S xl) :
    V u H X + K * m * ((X.map (fun x => max x xl)).mean - X.mean) ≤
      V u H (X.map (fun x => max x xl)) := by
  have hmono : MonotoneOn (fun x => max x xl) X.supp := fun x _ y _ h => max_le_max_right xl h
  rw [X.V_map u H _ hmono, X.map_mean]
  unfold V Lottery.mean
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rcases le_or_gt xl x with h | h
  · rw [max_eq_left h]; ring_nf; exact le_rfl
  · rw [max_eq_right h.le]
    have hS1 : θ < X.Sgt x := lt_of_lt_of_le hSxl (X.S_le_Sgt_of_lt h)
    have hS2 : θ < X.S x := lt_of_lt_of_le hS1 (X.Sgt_le_S x)
    have hπ : H (X.S x) - H (X.Sgt x) = K * X.p x := by
      rw [hH _ ⟨hS2, X.S_le_one x⟩ _ ⟨hS1, X.Sgt_le_one x⟩, X.S_sub_Sgt hx]
    have hu := (hB.le_of_le (hX xl hxl) (hX x hx) h.le).1
    have hp := X.p_nonneg hx
    rw [hπ]
    have : K * m * (X.p x * (xl - x)) ≤ K * X.p x * (u xl - u x) := by
      have := mul_le_mul_of_nonneg_left hu (mul_nonneg hK hp)
      nlinarith
    nlinarith

/-- Levels of the lifted lottery `Y = max(X, x_l)`: `1` at `x_l`, and `≤ θ` above. -/
lemma lift_levels (θ : ℝ) (X : Lottery) (xl : ℝ) (hSgt : X.Sgt xl ≤ θ) (y : ℝ)
    (hy : y ∈ (X.map (fun x => max x xl)).supp) :
    ((X.map (fun x => max x xl)).S y = 1 ∨ (X.map (fun x => max x xl)).S y ≤ θ) ∧
      (X.map (fun x => max x xl)).Sgt y ≤ θ := by
  rw [Lottery.map_supp, Finset.mem_image] at hy
  obtain ⟨x, _, rfl⟩ := hy
  have hge : xl ≤ max x xl := le_max_right _ _
  have hup : ∀ x' : ℝ, xl < max x' xl → xl < x' := by
    intro x' h
    rcases lt_max_iff.1 h with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hge with h | h
    · left
      rw [← h, Lottery.map_S]
      rw [Finset.filter_true_of_mem (fun x' _ => le_max_right x' xl)]
      exact X.total
    · right
      rw [Lottery.map_S]
      refine le_trans ?_ hSgt
      exact X.sum_filter_mono (fun x' _ hx' => hup x' (lt_of_lt_of_le h hx'))
  · rw [Lottery.map_Sgt]
    refine le_trans ?_ hSgt
    exact X.sum_filter_mono (fun x' _ hx' => hup x' (lt_of_le_of_lt hge hx'))


lemma lift_mean_ge (X : Lottery) (xl : ℝ) : X.mean ≤ (X.map (fun x => max x xl)).mean := by
  rw [X.map_mean]
  unfold Lottery.mean
  exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (le_max_left _ _) (X.p_nonneg hx))

lemma lift_InI {a b : ℝ} (X : Lottery) (hX : X.InI a b) {xl : ℝ} (hxl : xl ∈ X.supp) :
    (X.map (fun x => max x xl)).InI a b :=
  X.map_InI _ (fun x hx => ⟨le_trans (hX x hx).1 (le_max_left _ _),
    max_le (hX x hx).2 (hX xl hxl).2⟩)

/-- **Lemma S1 (a ramp into 1)**, H8-note Lemma lem:S1: replacing `h` on `(θ, 1]` by the line
`1 - L(1-s)` with `L m ≥ M` keeps `k`-WRA. -/
lemma ramp_kWRA (a b m M : ℝ) (u h : ℝ → ℝ) (hB : BiLip a b m M u) (hw : IsWeighting h)
    (k : ℕ) (hk : kWRA k a b u h) (θ L : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hL0 : 0 ≤ L)
    (hL : M ≤ L * m) :
    kWRA k a b u (fun s => if s ≤ θ then h s else 1 - L * (1 - s)) := by
  intro X hX hcard
  set H : ℝ → ℝ := fun s => if s ≤ θ then h s else 1 - L * (1 - s) with hHdef
  obtain ⟨xl, hxl, hSxl, -, hSgt⟩ := X.exists_xl θ hθ0 hθ1
  set Y := X.map (fun x => max x xl) with hY
  have hHaff : ∀ s ∈ Set.Ioc θ 1, ∀ s' ∈ Set.Ioc θ 1, H s - H s' = L * (s - s') := by
    intro s hs s' hs'
    simp only [hHdef, if_neg (not_le.2 hs.1), if_neg (not_le.2 hs'.1)]
    ring
  have hlift := lift_bound a b m M θ L u H hB hL0 hHaff X hX xl hxl hSxl
  have hVY : V u H Y = V u h Y := by
    apply V_congr_levels
    intro y hy
    obtain ⟨h1, h2⟩ := lift_levels θ X xl hSgt y hy
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · rw [h1]; simp only [hHdef, if_neg (not_le.2 hθ1)]; rw [hw.2.2.1]; ring
      · simp only [hHdef]; rw [if_pos h1]
    · simp only [hHdef]; rw [if_pos h2]
  have hYI : Y.InI a b := lift_InI X hX hxl
  have hgY : gap u h Y ≤ 0 := hk Y hYI (le_trans (X.map_card_le _) hcard)
  have hD : X.mean ≤ Y.mean := lift_mean_ge X xl
  have hMD := (hB.le_of_le (Y.mean_mem hYI) (X.mean_mem hX) hD).2
  unfold gap at hgY ⊢
  have hm := hB.1
  have : 0 ≤ (L * m - M) * (Y.mean - X.mean) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Layer bound used for Lemma S3: if `H ≤ λ·id` at the levels above the bottom, then
`V_H(Z) ≤ u(x_1) + λ M (E Z - x_1)`. -/
lemma V_le_of_low_levels (a b m M lam : ℝ) (u H : ℝ → ℝ) (hB : BiLip a b m M u)
    (H0 : H 0 = 0) (H1 : H 1 = 1) (hlam : 0 ≤ lam)
    (Z : Lottery) (hZ : Z.InI a b) (hlow : ∀ y ∈ Z.supp, Z.bot < y → H (Z.S y) ≤ lam * Z.S y) :
    V u H Z ≤ u Z.bot + lam * M * (Z.mean - Z.bot) := by
  rw [V_layer u H Z H0 H1]
  have hmean : Z.mean = Z.bot + ∑ x ∈ Z.supp.filter (fun x => Z.bot < x), Z.S x * (x - Z.prev x) := by
    have := Z.layer id id
    simp only [id] at this
    have e : ∑ x ∈ Z.supp, (Z.S x - Z.Sgt x) * x = Z.mean := by
      unfold Lottery.mean
      apply Finset.sum_congr rfl
      intro x hx; rw [Z.S_sub_Sgt hx]
    rw [← e, this]; ring
  rw [hmean, add_sub_cancel_left, Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro x hx
  have hx' := Finset.mem_filter.1 hx
  have hpm := Z.prev_mem_of_bot_lt hx'.2
  have hle := Z.prev_le x
  have hinc := hB.le_of_le (hZ x hx'.1) (hZ _ hpm) hle
  have hS := Z.S_nonneg x
  have h1 : H (Z.S x) * (u x - u (Z.prev x)) ≤ lam * Z.S x * (u x - u (Z.prev x)) :=
    mul_le_mul_of_nonneg_right (hlow x hx'.1 hx'.2)
      (le_trans (mul_nonneg hB.1.le (sub_nonneg.2 hle)) hinc.1)
  have h2 : lam * Z.S x * (u x - u (Z.prev x)) ≤ lam * Z.S x * (M * (x - Z.prev x)) :=
    mul_le_mul_of_nonneg_left hinc.2 (mul_nonneg hlam hS)
  nlinarith

/-- The convex weighting `h_c(s) = max(λ s, 1 - (1-s)/λ)` of Lemma S3, `λ = m/M`. -/
noncomputable def hc (lam : ℝ) : ℝ → ℝ := fun s => max (lam * s) (1 - (1 - s) / lam)

lemma hc_eq_low {lam s : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hs : s ≤ 1 / (1 + lam)) :
    hc lam s = lam * s := by
  unfold hc
  apply max_eq_left
  have hs' : s * (1 + lam) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at hs
  have key : (1 - lam * s) * lam ≤ 1 - s := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hs')]
  have := (le_div_iff₀ hl0).2 key
  linarith

lemma hc_eq_high {lam s : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hs : 1 / (1 + lam) ≤ s) :
    hc lam s = 1 - (1 - s) / lam := by
  unfold hc
  apply max_eq_right
  have hs' : 1 ≤ s * (1 + lam) := by rwa [div_le_iff₀ (by linarith)] at hs
  have key : 1 - s ≤ (1 - lam * s) * lam := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hs')]
  have := (div_le_iff₀ hl0).2 key
  linarith

/-- **Lemma S3**, H8-note Lemma lem:S3: `(u, h_c)` is WRA for `λ = m/M`. -/
lemma hc_WRA (a b m M : ℝ) (u : ℝ → ℝ) (hB : BiLip a b m M u) : WRA a b u (hc (m / M)) := by
  intro X hX
  have hm := hB.1
  have hM : 0 < M := lt_of_lt_of_le hB.1 hB.2.1
  set lam := m / M with hlam
  have hl0 : 0 < lam := div_pos hm hM
  have hl1 : lam ≤ 1 := (div_le_one hM).2 hB.2.1
  set θ := 1 / (1 + lam) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  obtain ⟨xl, hxl, hSxl, -, hSgt⟩ := X.exists_xl θ hθ0 hθ1
  set Y := X.map (fun x => max x xl) with hY
  have hHaff : ∀ s ∈ Set.Ioc θ 1, ∀ s' ∈ Set.Ioc θ 1,
      hc lam s - hc lam s' = (1 / lam) * (s - s') := by
    intro s hs s' hs'
    rw [hc_eq_high hl0 hl1 hs.1.le, hc_eq_high hl0 hl1 hs'.1.le]
    field_simp; ring
  have hlift := lift_bound a b m M θ (1 / lam) u (hc lam) hB (by positivity) hHaff X hX xl hxl hSxl
  have hYI : Y.InI a b := lift_InI X hX hxl
  have hc0 : hc lam 0 = 0 := by rw [hc_eq_low hl0 hl1 hθ0]; ring
  have hc1 : hc lam 1 = 1 := by rw [hc_eq_high hl0 hl1 hθ1.le]; ring
  have hlow : ∀ y ∈ Y.supp, Y.bot < y → hc lam (Y.S y) ≤ lam * Y.S y := by
    intro y hy hby
    have h1 : Y.S y ≤ Y.Sgt Y.bot := Y.S_le_Sgt_of_lt hby
    have h2 := (lift_levels θ X xl hSgt Y.bot Y.bot_mem).2
    rw [hc_eq_low hl0 hl1 (le_trans h1 h2)]
  have hVY := V_le_of_low_levels a b m M lam u (hc lam) hB hc0 hc1 hl0.le Y hYI hlow
  have hlamM : lam * M = m := by rw [hlam]; field_simp
  have h1m : 1 / lam * m = M := by rw [hlam]; field_simp
  rw [hlamM] at hVY
  rw [h1m] at hlift
  have hD : X.mean ≤ Y.mean := lift_mean_ge X xl
  have hbotY : Y.bot ≤ Y.mean := Y.mean_ge_bot
  have hu1 := (hB.le_of_le (Y.mean_mem hYI) (hYI _ Y.bot_mem) hbotY).1
  have hu2 := (hB.le_of_le (Y.mean_mem hYI) (X.mean_mem hX) hD).2
  unfold gap
  linarith


/-! ### Averaging (replaces the ramps of H8-note Lemma lem:S2) -/

/-- Moving average `A(s) = (1/η) ∫_{s-η}^{s} f`. -/
noncomputable def avg (f : ℝ → ℝ) (η : ℝ) : ℝ → ℝ := fun s => (1 / η) * ∫ r in (s - η)..s, f r

lemma avg_continuous (f : ℝ → ℝ) (hf : Monotone f) (η : ℝ) : Continuous (avg f η) := by
  have hint : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf.intervalIntegrable
  have e : ∀ s, ∫ r in (s - η)..s, f r = (∫ r in (0:ℝ)..s, f r) - ∫ r in (0:ℝ)..(s - η), f r :=
    fun s => (intervalIntegral.integral_interval_sub_left (hint 0 s) (hint 0 (s - η))).symm
  unfold avg
  simp_rw [e]
  exact continuous_const.mul ((intervalIntegral.continuous_primitive hint 0).sub
    ((intervalIntegral.continuous_primitive hint 0).comp (continuous_id.sub continuous_const)))

lemma avg_le (f : ℝ → ℝ) (hf : Monotone f) {η : ℝ} (hη : 0 < η) (s : ℝ) : avg f η s ≤ f s := by
  unfold avg
  have h1 : ∫ r in (s - η)..s, f r ≤ ∫ r in (s - η)..s, f s :=
    intervalIntegral.integral_mono_on (by linarith) hf.intervalIntegrable
      intervalIntegrable_const (fun r hr => hf hr.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, show s - (s - η) = η by ring] at h1
  calc 1 / η * ∫ r in (s - η)..s, f r ≤ 1 / η * (η * f s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = f s := by field_simp

lemma le_avg (f : ℝ → ℝ) (hf : Monotone f) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    f (s - η) ≤ avg f η s := by
  unfold avg
  have h1 : ∫ r in (s - η)..s, f (s - η) ≤ ∫ r in (s - η)..s, f r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hf.intervalIntegrable (fun r hr => hf hr.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, show s - (s - η) = η by ring] at h1
  calc f (s - η) = 1 / η * (η * f (s - η)) := by field_simp
    _ ≤ 1 / η * ∫ r in (s - η)..s, f r := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma avg_mono (f : ℝ → ℝ) (hf : Monotone f) {η : ℝ} (hη : 0 < η) : Monotone (avg f η) := by
  intro s s' hss
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := intervalIntegral.integral_comp_add_right f (s' - s) (a := s - η) (b := s)
  rw [show s - η + (s' - s) = s' - η by ring, show s + (s' - s) = s' by ring] at e
  rw [← e]
  apply intervalIntegral.integral_mono_on (by linarith) hf.intervalIntegrable
  · exact (hf.comp (monotone_id.add_const (s' - s))).intervalIntegrable
  · intro r _; exact hf (by linarith)

/-- Extension of a weighting to `ℝ`: `0` below `0`, `1` above `1`. -/
noncomputable def ext01 (h : ℝ → ℝ) : ℝ → ℝ := fun r => if r < 0 then 0 else if r ≤ 1 then h r else 1

lemma ext01_mono {h : ℝ → ℝ} (hw : IsWeighting h) : Monotone (ext01 h) := by
  intro r r' hrr
  unfold ext01
  have hmaps := hw.2.2.2
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | exact le_rfl
    | linarith
    | exact (hmaps ⟨by linarith, by assumption⟩).1
    | exact (hmaps ⟨by linarith, by assumption⟩).2
    | exact hw.1 ⟨by linarith, by assumption⟩ ⟨by linarith, by assumption⟩ hrr
    | norm_num

lemma ext01_eq {h : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) : ext01 h r = h r := by
  unfold ext01; rw [if_neg (not_lt.2 hr.1), if_pos hr.2]

/-! ### Moving mass `η` from the bottom value to the top value -/

/-- `X` with mass `η` moved from `x_1` to `x_n` (levels `S_i ↦ S_i + η`, `i ≥ 2`). -/
noncomputable def shiftMass (X : Lottery) (η : ℝ) (hη : 0 ≤ η) (hη' : η < X.p X.bot) : Lottery where
  supp := X.supp
  p := fun x => X.p x - (if x = X.bot then η else 0) + (if x = X.top then η else 0)
  pos := by
    intro x hx
    have hp := X.pos x hx
    split_ifs with h1 h2 h2
    · rw [h1]; linarith
    · rw [h1]; linarith
    · linarith
    · linarith
  total := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos X.bot_mem, if_pos X.top_mem, X.total]
    ring

lemma shiftMass_S (X : Lottery) (η : ℝ) (hη : 0 ≤ η) (hη' : η < X.p X.bot) {x : ℝ}
    (hx : X.bot < x) (hxs : x ∈ X.supp) : (shiftMass X η hη hη').S x = X.S x + η := by
  unfold Lottery.S
  show ∑ y ∈ X.supp.filter (fun y => x ≤ y),
      (X.p y - (if y = X.bot then η else 0) + (if y = X.top then η else 0)) = _
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [if_neg (fun h => absurd (Finset.mem_filter.1 h).2 (not_le.2 hx)),
    if_pos (Finset.mem_filter.2 ⟨X.top_mem, X.le_top hxs⟩)]
  ring

lemma shiftMass_mean (X : Lottery) (η : ℝ) (hη : 0 ≤ η) (hη' : η < X.p X.bot) :
    (shiftMass X η hη hη').mean = X.mean + η * (X.top - X.bot) := by
  unfold Lottery.mean
  show ∑ y ∈ X.supp,
      (X.p y - (if y = X.bot then η else 0) + (if y = X.top then η else 0)) * y = _
  simp only [add_mul, sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos X.bot_mem, if_pos X.top_mem]
  ring

lemma V_affine (u h₁ h₂ : ℝ → ℝ) (X : Lottery) (δ : ℝ) :
    V u (fun s => (1 - δ) * h₁ s + δ * h₂ s) X = (1 - δ) * V u h₁ X + δ * V u h₂ X := by
  have := gap_affine u h₁ h₂ X δ
  unfold gap at this
  linarith

/-! ### The smoothing theorem -/

/-- **Theorem 2.11 (smoothing), general form.**  `u` bi-Lipschitz on `I`; `h` a weighting that is
constant on `[τ, 1)` for some `τ ∈ [0,1)`.  If `(u,h)` is `k`-WRA and not WRA, there is a
continuous, strictly increasing weighting `h'` such that `(u,h')` is `k`-WRA and not WRA.
(Right-continuity and finiteness of the discontinuities of `h` are not needed.) -/
theorem smoothing_general (a b m M : ℝ) (u : ℝ → ℝ) (hB : BiLip a b m M u)
    (h : ℝ → ℝ) (hw : IsWeighting h) (τ : ℝ) (hτ : τ ∈ Set.Ico (0:ℝ) 1)
    (hconst : ∀ s ∈ Set.Ico τ 1, h s = h τ) (k : ℕ) (hk : kWRA k a b u h)
    (hnot : ¬ WRA a b u h) :
    ∃ h' : ℝ → ℝ, ContinuousOn h' (Set.Icc 0 1) ∧ StrictMonoOn h' (Set.Icc 0 1) ∧
      IsWeighting h' ∧ kWRA k a b u h' ∧ ¬ WRA a b u h' := by
  classical
  -- the violating lottery
  unfold WRA at hnot
  push Not at hnot
  obtain ⟨X₀, hX₀, hgap₀⟩ := hnot
  set Δ := gap u h X₀ with hΔ
  set D := X₀.top - X₀.bot with hD
  have hD0 : 0 ≤ D := by have := X₀.bot_le X₀.top_mem; linarith
  set S₂ := X₀.Sgt X₀.bot with hS₂
  have hpb : X₀.p X₀.bot = 1 - S₂ := by
    have := X₀.S_sub_Sgt X₀.bot_mem
    rw [X₀.S_eq_one_of_le (fun x hx => X₀.bot_le hx)] at this
    linarith
  have hpb0 : 0 < X₀.p X₀.bot := X₀.pos _ X₀.bot_mem
  -- constants
  have hm := hB.1
  have hM : 0 < M := lt_of_lt_of_le hB.1 hB.2.1
  set lam := m / M with hlam
  have hl0 : 0 < lam := div_pos hm hM
  set c₀ := h τ with hc₀
  have hc₀mem : c₀ ∈ Set.Icc (0:ℝ) 1 := hw.2.2.2 ⟨hτ.1, hτ.2.le⟩
  set γ := 1 - c₀ with hγ
  have hγ0 : 0 ≤ γ := by linarith [hc₀mem.2]
  set η₁ := if γ = 0 then (1 - τ) / 2 else min (lam * γ) ((1 - τ) / 2) with hη₁
  have hτ1 : 0 < 1 - τ := by linarith [hτ.2]
  have hη₁pos : 0 < η₁ := by
    simp only [hη₁]; split_ifs with hg
    · linarith
    · exact lt_min (mul_pos hl0 (lt_of_le_of_ne hγ0 (Ne.symm hg))) (by linarith)
  have hη₁le : η₁ ≤ (1 - τ) / 2 := by
    simp only [hη₁]; split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  set θ := 1 - η₁ with hθ
  have hθτ : τ < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hθ0 : 0 ≤ θ := by linarith [hτ.1]
  set L := γ / η₁ with hL
  have hL0 : 0 ≤ L := div_nonneg hγ0 hη₁pos.le
  have hLη : L * η₁ = γ := by rw [hL]; field_simp
  have hhθ : h θ = c₀ := hconst θ ⟨hθτ.le, hθ1⟩
  -- parameters η, δ
  set ε := Δ / (4 * M * (D + 1)) with hε
  have hε0 : 0 < ε := div_pos hgap₀ (by positivity)
  set η := min (θ - τ) (min ((1 - S₂) / 2) ε) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) hε0)
  have hηθ : η ≤ θ - τ := min_le_left _ _
  have hηS : η ≤ (1 - S₂) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hηε : η ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _)
  set δ := min (1 / 2) ε with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) hε0
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδε : δ ≤ ε := min_le_right _ _
  -- the weightings
  set R : ℝ → ℝ := fun s => 1 - L * (1 - s) with hR
  set A : ℝ → ℝ := avg (ext01 h) η with hA
  set hη : ℝ → ℝ := fun s => A (min s θ) + (R (max s θ) - c₀) with hηfun
  set ht : ℝ → ℝ := fun s => if s ≤ θ then h s else 1 - L * (1 - s) with hht
  set h' : ℝ → ℝ := fun s => (1 - δ) * hη s + δ * hc lam s with hh'
  have hEmono := ext01_mono hw
  have hRθ : R θ = c₀ := by simp only [hR, hθ]; rw [show 1 - (1 - η₁) = η₁ by ring, hLη, hγ]; ring
  have hR1 : R 1 = 1 := by simp only [hR]; ring
  have hRmono : Monotone R := fun x y hxy => by simp only [hR]; nlinarith
  have hAθ : A θ = c₀ := by
    apply le_antisymm
    · calc A θ ≤ ext01 h θ := avg_le _ hEmono hη0 θ
        _ = c₀ := by rw [ext01_eq ⟨hθ0, hθ1.le⟩, hhθ]
    · calc c₀ = ext01 h (θ - η) := by
            rw [ext01_eq ⟨by linarith [hτ.1], by linarith⟩, hconst _ ⟨by linarith, by linarith⟩]
        _ ≤ A θ := le_avg _ hEmono hη0 θ
  have hηlow : ∀ s, s ≤ θ → hη s = A s := by
    intro s hs; simp only [hηfun]; rw [min_eq_left hs, max_eq_right hs, hRθ]; ring
  have hηhigh : ∀ s, θ ≤ s → hη s = R s := by
    intro s hs; simp only [hηfun]; rw [min_eq_right hs, max_eq_left hs, hAθ]; ring
  have hηcont : Continuous hη := by
    have hAc : Continuous A := avg_continuous _ hEmono η
    have hRc : Continuous R := by simp only [hR]; fun_prop
    exact (hAc.comp (continuous_id.min continuous_const)).add
      ((hRc.comp (continuous_id.max continuous_const)).sub continuous_const)
  have hηmono : Monotone hη := by
    intro x y hxy
    simp only [hηfun]
    have h1 := avg_mono _ hEmono hη0 (min_le_min_right θ hxy)
    have h2 := hRmono (max_le_max_right θ hxy)
    linarith
  have hη0' : hη 0 = 0 := by
    rw [hηlow 0 hθ0]
    apply le_antisymm
    · calc A 0 ≤ ext01 h 0 := avg_le _ hEmono hη0 0
        _ = 0 := by rw [ext01_eq ⟨le_rfl, zero_le_one⟩, hw.2.1]
    · calc (0:ℝ) = ext01 h (0 - η) := by simp only [ext01]; rw [if_pos (by linarith)]
        _ ≤ A 0 := le_avg _ hEmono hη0 0
  have hη1' : hη 1 = 1 := by rw [hηhigh 1 hθ1.le, hR1]
  -- h_η ≤ h̃ on [0,1]
  have hηle : ∀ s ∈ Set.Icc (0:ℝ) 1, hη s ≤ ht s := by
    intro s hs
    by_cases hsθ : s ≤ θ
    · rw [hηlow s hsθ]; simp only [hht]; rw [if_pos hsθ]
      calc A s ≤ ext01 h s := avg_le _ hEmono hη0 s
        _ = h s := ext01_eq hs
    · push Not at hsθ
      rw [hηhigh s hsθ.le]; simp only [hht]; rw [if_neg (not_le.2 hsθ)]
  -- shift property
  have hshift : ∀ s ∈ Set.Icc (0:ℝ) (1 - η), h s ≤ hη (s + η) := by
    intro s hs
    by_cases hsη : s + η ≤ θ
    · rw [hηlow _ hsη]
      calc h s = ext01 h (s + η - η) := by rw [add_sub_cancel_right, ext01_eq ⟨hs.1, by linarith [hs.2]⟩]
        _ ≤ A (s + η) := le_avg _ hEmono hη0 _
    · push Not at hsη
      rw [hηhigh _ hsη.le]
      have : h s ≤ c₀ := by
        by_cases hsθ : s ≤ θ
        · rw [← hhθ]; exact hw.1 ⟨hs.1, by linarith [hs.2]⟩ ⟨hθ0, hθ1.le⟩ hsθ
        · push Not at hsθ
          rw [hconst s ⟨by linarith, by linarith [hs.2]⟩]
      linarith [hRmono hsη.le, hRθ]
  -- k-WRA of h̃
  have hktilde : kWRA k a b u ht := by
    by_cases hg : γ = 0
    · have hL0' : L = 0 := by rw [hL, hg, zero_div]
      have hc1 : c₀ = 1 := by linarith
      intro X hX hcard
      have := hk X hX hcard
      have hV : V u ht X = V u h X := by
        apply V_congr_levels
        have key : ∀ s ∈ Set.Icc (0:ℝ) 1, ht s = h s := by
          intro s hs
          simp only [hht]
          split_ifs with h1
          · rfl
          · push Not at h1
            rw [hL0']
            rcases eq_or_lt_of_le hs.2 with h2 | h2
            · rw [h2, hw.2.2.1]; ring
            · rw [hconst s ⟨by linarith, h2⟩, hc1]; ring
        intro y _
        exact ⟨key _ (X.S_mem y), key _ (X.Sgt_mem y)⟩
      unfold gap at this ⊢
      rw [hV]; exact this
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hg)
      have hη₁' : η₁ ≤ lam * γ := by simp only [hη₁, if_neg hg]; exact min_le_left _ _
      apply ramp_kWRA a b m M u h hB hw k hk θ L hθ0 hθ1 hL0
      rw [hL, div_mul_eq_mul_div, le_div_iff₀ hη₁pos]
      calc M * η₁ ≤ M * (lam * γ) := mul_le_mul_of_nonneg_left hη₁' hM.le
        _ = γ * m := by rw [hlam]; field_simp
  -- basic facts on h_c
  have hl1 : lam ≤ 1 := (div_le_one hM).2 hB.2.1
  have hcmono : StrictMono (hc lam) := by
    intro x y hxy
    unfold hc
    apply max_lt
    · exact lt_max_of_lt_left (by nlinarith)
    · apply lt_max_of_lt_right
      have : (1 - y) / lam < (1 - x) / lam := div_lt_div_of_pos_right (by linarith) hl0
      linarith
  have hccont : Continuous (hc lam) := by unfold hc; fun_prop
  have hc0 : hc lam 0 = 0 := by
    rw [hc_eq_low hl0 hl1 (by positivity)]; ring
  have hc1 : hc lam 1 = 1 := by
    rw [hc_eq_high hl0 hl1 (by rw [div_le_one (by linarith)]; linarith)]; ring
  have hcnn : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ hc lam s := fun s hs =>
    le_trans (mul_nonneg hl0.le hs.1) (le_max_left _ _)
  -- h'
  have hh'0 : h' 0 = 0 := by simp only [hh']; rw [hη0', hc0]; ring
  have hh'1 : h' 1 = 1 := by simp only [hh']; rw [hη1', hc1]; ring
  have hh'strict : StrictMono h' := by
    intro x y hxy
    simp only [hh']
    have h1 := mul_le_mul_of_nonneg_left (hηmono hxy.le) (by linarith : (0:ℝ) ≤ 1 - δ)
    have h2 := mul_lt_mul_of_pos_left (hcmono hxy) hδ0
    linarith
  have hh'w : IsWeighting h' := by
    refine ⟨hh'strict.monotone.monotoneOn _, hh'0, hh'1, ?_⟩
    intro s hs
    exact ⟨hh'0 ▸ hh'strict.monotone hs.1, hh'1 ▸ hh'strict.monotone hs.2⟩
  refine ⟨h', ?_, hh'strict.strictMonoOn _, hh'w, ?_, ?_⟩
  · exact ((continuous_const.mul hηcont).add (continuous_const.mul hccont)).continuousOn
  · -- k-WRA of h'
    intro X hX hcard
    have hht0 : ht 0 = 0 := by simp only [hht]; rw [if_pos hθ0, hw.2.1]
    have hht1 : ht 1 = 1 := by simp only [hht]; rw [if_neg (not_le.2 hθ1)]; ring
    have h1 : gap u hη X ≤ 0 := by
      have hV := V_mono_h a b u hη ht X hX hB.mono hη0' hη1' hht0 hht1 hηle
      have := hktilde X hX hcard
      unfold gap at this ⊢; linarith
    have h2 : gap u (hc lam) X ≤ 0 := hc_WRA a b m M u hB X hX
    have := gap_affine u hη (hc lam) X δ
    rw [show (fun s => (1 - δ) * hη s + δ * hc lam s) = h' from rfl] at this
    rw [this]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) h1)
      (mul_nonpos_of_nonneg_of_nonpos hδ0.le h2)
  · -- not WRA
    intro hW
    have hηp : η < X₀.p X₀.bot := by rw [hpb]; linarith [X₀.Sgt_le_one X₀.bot]
    set Xη := shiftMass X₀ η hη0.le hηp with hXη
    have hXηI : Xη.InI a b := hX₀
    have hg := hW Xη hXηI
    -- V_{hη}(Xη) ≥ V_h(X₀)
    have hbot : Xη.bot = X₀.bot := rfl
    have hV1 : V u h X₀ ≤ V u hη Xη := by
      rw [V_layer u h X₀ hw.2.1 hw.2.2.1, V_layer u hη Xη hη0' hη1']
      show u X₀.bot + _ ≤ u X₀.bot + ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x),
        hη (Xη.S x) * (u x - u (X₀.prev x))
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      rw [shiftMass_S X₀ η hη0.le hηp hx'.2 hx'.1]
      have hpm := X₀.prev_mem_of_bot_lt hx'.2
      have hinc : 0 ≤ u x - u (X₀.prev x) :=
        sub_nonneg.2 (hB.mono (hX₀ _ hpm) (hX₀ _ hx'.1) (X₀.prev_le x))
      have hSx : X₀.S x ≤ S₂ := X₀.S_le_Sgt_of_lt hx'.2
      apply mul_le_mul_of_nonneg_right _ hinc
      exact hshift _ ⟨X₀.S_nonneg x, by linarith⟩
    have hV2 : u X₀.bot ≤ V u (hc lam) Xη := by
      rw [V_layer u (hc lam) Xη hc0 hc1]
      apply le_add_of_nonneg_right
      apply Finset.sum_nonneg
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hpm := Xη.prev_mem_of_bot_lt hx'.2
      exact mul_nonneg (hcnn _ (Xη.S_mem x))
        (sub_nonneg.2 (hB.mono (hXηI _ hpm) (hXηI _ hx'.1) (Xη.prev_le x)))
    have hV3 : V u h X₀ ≤ u X₀.top := by
      rw [V_layer u h X₀ hw.2.1 hw.2.2.1]
      have := X₀.sum_increments u
      have hle : ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x), h (X₀.S x) * (u x - u (X₀.prev x)) ≤
          ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x), (u x - u (X₀.prev x)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := Finset.mem_filter.1 hx
        have hpm := X₀.prev_mem_of_bot_lt hx'.2
        have hinc : 0 ≤ u x - u (X₀.prev x) :=
          sub_nonneg.2 (hB.mono (hX₀ _ hpm) (hX₀ _ hx'.1) (X₀.prev_le x))
        have := (hw.2.2.2 (X₀.S_mem x)).2
        exact mul_le_of_le_one_left hinc this
      linarith
    have hmeanη : Xη.mean = X₀.mean + η * D := shiftMass_mean X₀ η hη0.le hηp
    have hu1 := (hB.le_of_le (Xη.mean_mem hXηI) (X₀.mean_mem hX₀)
      (by rw [hmeanη]; linarith [mul_nonneg hη0.le hD0])).2
    have hu2 := (hB.le_of_le (hX₀ _ X₀.top_mem) (hX₀ _ X₀.bot_mem) (X₀.bot_le X₀.top_mem)).2
    have hVh' := V_affine u hη (hc lam) Xη δ
    rw [show (fun s => (1 - δ) * hη s + δ * hc lam s) = h' from rfl] at hVh'
    unfold gap at hg hΔ
    rw [hVh', hmeanη] at hg
    rw [hmeanη] at hu1
    -- final estimate
    have hMD : M * D * (δ + η) ≤ M * D * (2 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM.le hD0)
    have hεD : M * D * (2 * ε) < Δ := by
      rw [hε]
      have : M * D * (2 * (Δ / (4 * M * (D + 1)))) = Δ * (D / (2 * (D + 1))) := by
        field_simp; ring
      rw [this]
      have : D / (2 * (D + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      exact mul_lt_of_lt_one_right hgap₀ this
    have k1 : (1 - δ) * V u h X₀ ≤ (1 - δ) * V u hη Xη :=
      mul_le_mul_of_nonneg_left hV1 (by linarith)
    have k2 : δ * u X₀.bot ≤ δ * V u (hc lam) Xη := mul_le_mul_of_nonneg_left hV2 hδ0.le
    have k3 : δ * (V u h X₀ - u X₀.bot) ≤ δ * (M * D) :=
      mul_le_mul_of_nonneg_left (by rw [hD]; linarith) hδ0.le
    linarith

end LPB1

namespace LPB1

/-- **Theorem 2.11 (smoothing)** (CREDIT Part B, pB:smooth; H8-note Thm thm:S), with the CREDIT
hypotheses: `u` bi-Lipschitz on `I`; `h` a weighting, right-continuous, with finitely many
discontinuities, and constant on `[τ, 1)` for some `τ < 1`.  If `(u,h)` is `k`-WRA and not WRA,
there is a continuous strictly increasing weighting `h'` with `(u,h')` `k`-WRA and not WRA.
(Right-continuity and the finiteness of the discontinuity set are not used by the proof.) -/
theorem smoothing (a b : ℝ) (u : ℝ → ℝ) (hB : ∃ m M, BiLip a b m M u)
    (h : ℝ → ℝ) (hw : IsWeighting h)
    (_hrc : ∀ s ∈ Set.Ico (0:ℝ) 1, ContinuousWithinAt h (Set.Ici s) s)
    (_hfin : {s ∈ Set.Icc (0:ℝ) 1 | ¬ ContinuousWithinAt h (Set.Icc 0 1) s}.Finite)
    (τ : ℝ) (hτ : τ < 1) (hconst : ∀ s ∈ Set.Ico τ 1, ∀ s' ∈ Set.Ico τ 1, h s = h s')
    (k : ℕ) (hk : kWRA k a b u h) (hnot : ¬ WRA a b u h) :
    ∃ h' : ℝ → ℝ, ContinuousOn h' (Set.Icc 0 1) ∧ StrictMonoOn h' (Set.Icc 0 1) ∧
      IsWeighting h' ∧ kWRA k a b u h' ∧ ¬ WRA a b u h' := by
  obtain ⟨m, M, hB⟩ := hB
  have hτ' : max τ 0 ∈ Set.Ico (0:ℝ) 1 := ⟨le_max_right _ _, max_lt hτ zero_lt_one⟩
  refine smoothing_general a b m M u hB h hw (max τ 0) hτ' ?_ k hk hnot
  intro s hs
  exact hconst s ⟨le_trans (le_max_left _ _) hs.1, hs.2⟩ (max τ 0)
    ⟨le_max_left _ _, hτ'.2⟩

end LPB1

#print axioms LPB1.V_eq_credit
#print axioms LPB1.V_ofCredit
#print axioms LPB1.ramp_kWRA
#print axioms LPB1.hc_WRA
#print axioms LPB1.smoothing_general
#print axioms LPB1.smoothing
