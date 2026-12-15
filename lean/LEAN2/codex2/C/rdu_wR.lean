/-
# rdu:wR — convex utilities on the real line

For a strictly increasing convex utility, the binary envelope is the ratio of
the extreme one-sided slopes weighted by the two probabilities, with value
zero in the interior when the lower slope is zero or the upper slopes are
unbounded. The envelope is convex on the closed probability interval.

`Rr`, `Rset` and `phi` are the binary ratio, its range over pairs, and its
infimum with endpoint values 0 and 1, as in the document (extended by
constants off the probability interval). `rightSlopes` and `leftSlopes`
are ranges of Mathlib's one-sided derivatives. Upper infinity is encoded
by failure of boundedness. The window argument uses finite affine bounds
on both tails and a contradiction at a sufficiently large window.
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
noncomputable section

open Set
open scoped Classical
namespace RduWR
/-- `R(y,x,p) = (u(y+p(x-y)) - u y) / (u x - u y)`. -/
noncomputable def Rr (u : ℝ → ℝ) (y x p : ℝ) : ℝ := (u (y + p * (x - y)) - u y) / (u x - u y)

/-- The set whose infimum is `φ_u(p)`. -/
def Rset (I : Set ℝ) (u : ℝ → ℝ) (p : ℝ) : Set ℝ :=
  {r | ∃ y ∈ I, ∃ x ∈ I, y < x ∧ r = Rr u y x p}

/-- `φ_u`: `0` at `0`, `1` at `1`, the infimum of `R(·,·,p)` inside.  (Outside `[0,1]` it is
continued by `0` and `1`.) -/
noncomputable def phi (I : Set ℝ) (u : ℝ → ℝ) (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else if 1 ≤ p then 1 else sInf (Rset I u p)

/-- `I` is an interval with non-empty interior. -/
def IsInterval (I : Set ℝ) : Prop := I.OrdConnected ∧ ∃ y ∈ I, ∃ x ∈ I, y < x

lemma IsInterval.Icc {a b : ℝ} (h : a < b) : IsInterval (Set.Icc a b) :=
  ⟨Set.ordConnected_Icc, a, ⟨le_rfl, h.le⟩, b, ⟨h.le, le_rfl⟩, h⟩

lemma mid_mem {I : Set ℝ} (hI : I.OrdConnected) {y x p : ℝ} (hy : y ∈ I) (hx : x ∈ I) (hyx : y ≤ x)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : y + p * (x - y) ∈ I :=
  hI.out hy hx ⟨by nlinarith, by nlinarith⟩

lemma Rr_nonneg {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ Rr u y x p := by
  have hm := mid_mem hI hy hx hyx.le hp0 hp1
  refine div_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 (hu hy hx hyx).le)
  exact hu.monotoneOn hy hm (by nlinarith)

lemma Rr_le_one {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Rr u y x p ≤ 1 := by
  have hm := mid_mem hI hy hx hyx.le hp0 hp1
  unfold Rr
  rw [div_le_one (sub_pos.2 (hu hy hx hyx))]
  have := hu.monotoneOn hm hx (by nlinarith)
  linarith

lemma Rr_mono {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p q : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    Rr u y x p ≤ Rr u y x q := by
  have hm := mid_mem hI hy hx hyx.le hp0 (le_trans hpq hq1)
  have hm' := mid_mem hI hy hx hyx.le (le_trans hp0 hpq) hq1
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.2 (hu hy hx hyx).le)
  have := hu.monotoneOn hm hm' (by nlinarith)
  linarith

lemma Rset_nonempty {I : Set ℝ} (hI : IsInterval I) (u : ℝ → ℝ) (p : ℝ) : (Rset I u p).Nonempty := by
  obtain ⟨y, hy, x, hx, h⟩ := hI.2
  exact ⟨_, y, hy, x, hx, h, rfl⟩

lemma Rset_bdd {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : BddBelow (Rset I u p) := by
  refine ⟨0, ?_⟩
  rintro r ⟨y, hy, x, hx, h, rfl⟩
  exact Rr_nonneg hI hu hy hx h hp0 hp1

lemma phi_inner {I : Set ℝ} {u : ℝ → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    phi I u p = sInf (Rset I u p) := by
  unfold phi
  rw [ite_eq_right (not_le.2 hp0), ite_eq_right (not_le.2 hp1)]

@[simp] lemma phi_zero (I : Set ℝ) (u : ℝ → ℝ) : phi I u 0 = 0 := by simp [phi]

@[simp] lemma phi_one (I : Set ℝ) (u : ℝ → ℝ) : phi I u 1 = 1 := by simp [phi]

lemma phi_le_Rr {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1) :
    phi I u p ≤ Rr u y x p := by
  rw [phi_inner hp0 hp1]
  exact csInf_le (Rset_bdd hI hu hp0.le hp1.le) ⟨y, hy, x, hx, hyx, rfl⟩

lemma le_phi {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h : ∀ y ∈ I, ∀ x ∈ I, y < x → c ≤ Rr u y x p) : c ≤ phi I u p := by
  rw [phi_inner hp0 hp1]
  refine le_csInf (Rset_nonempty hI u p) ?_
  rintro r ⟨y, hy, x, hx, hyx, rfl⟩
  exact h y hy x hx hyx

noncomputable def sec (u : ℝ → ℝ) (a b : ℝ) := (u b - u a) / (b - a)

def chordSlopes (u : ℝ → ℝ) : Set ℝ := {s | ∃ a b, a < b ∧ s = sec u a b}

def rightSlopes (u : ℝ → ℝ) : Set ℝ := range (fun x => derivWithin u (Ioi x) x)

def leftSlopes (u : ℝ → ℝ) : Set ℝ := range (fun x => derivWithin u (Iio x) x)

lemma adjacent {u : ℝ → ℝ} (hc : ConvexOn ℝ univ u) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) : sec u a b ≤ sec u b c :=
  hc.slope_mono_adjacent (mem_univ _) (mem_univ _) hab hbc

lemma sec_pos {u : ℝ → ℝ} (hu : StrictMono u) {a b : ℝ} (h : a < b) :
    0 < sec u a b := div_pos (sub_pos.mpr (hu h)) (sub_pos.mpr h)

lemma chord_nonempty (u : ℝ → ℝ) : (chordSlopes u).Nonempty :=
  ⟨_, 0, 1, zero_lt_one, rfl⟩

lemma chord_below {u : ℝ → ℝ} (hu : StrictMono u) : BddBelow (chordSlopes u) :=
  ⟨0, by rintro _ ⟨a, b, hab, rfl⟩; exact (sec_pos hu hab).le⟩

lemma window_bound {u : ℝ → ℝ} (hc : ConvexOn ℝ univ u) (hu : StrictMono u)
    {p a b c d : ℝ} (hp : 0 < p) (hq : p < 1) (hab : a < b) (hcd : c < d) :
    phi univ u p * (1 - p) * sec u c d ≤ (1 - phi univ u p) * p * sec u a b := by
  let r := phi univ u p
  have hrs : ∀ {y x : ℝ}, y < x → r ≤ Rr u y x p := fun h =>
    phi_le_Rr ordConnected_univ (hu.strictMonoOn _) (mem_univ _) (mem_univ _) h hp hq
  have hr0 : 0 ≤ r := by
    refine le_phi ⟨ordConnected_univ, 0, trivial, 1, trivial, zero_lt_one⟩ hp hq ?_
    intro y hy x hx h
    exact Rr_nonneg ordConnected_univ (hu.strictMonoOn _) hy hx h hp.le hq.le
  have hr1 : r ≤ 1 := (hrs zero_lt_one).trans
    (Rr_le_one ordConnected_univ (hu.strictMonoOn _) trivial trivial zero_lt_one hp.le hq.le)
  let L := sec u a b
  let H := sec u c d
  let C := (1-r)*(u 0-u a+L*a) - r*(u d-u 0-H*d)
  change r * (1-p)*H ≤ (1-r)*p*L
  by_contra! h
  let K := r*(1-p)*H - (1-r)*p*L
  have hK : 0 < K := sub_pos.mpr h
  obtain ⟨T, hT⟩ := exists_gt (max (max 0 (-a/p)) (max (d/(1-p)) (C/K)))
  have ht0 := lt_of_le_of_lt (le_max_left 0 (-a/p)) ((le_max_left _ _).trans_lt hT)
  have hya : -p*T < a := by
    have := (div_lt_iff₀ hp).mp
      (lt_of_le_of_lt (le_max_right 0 (-a/p)) ((le_max_left _ _).trans_lt hT))
    linarith
  have hdx : d < (1-p)*T := by
    have := (div_lt_iff₀ (sub_pos.mpr hq)).mp
      (lt_of_le_of_lt (le_max_left (d/(1-p)) (C/K)) ((le_max_right _ _).trans_lt hT))
    linarith
  have hCT := (div_lt_iff₀ hK).mp
    (lt_of_le_of_lt (le_max_right (d/(1-p)) (C/K)) ((le_max_right _ _).trans_lt hT))
  have hl := adjacent hc hya hab
  have hh := adjacent hc hcd hdx
  change (u a-u (-p*T))/(a-(-p*T)) ≤ L at hl
  change H ≤ (u ((1-p)*T)-u d)/((1-p)*T-d) at hh
  rw [div_le_iff₀ (sub_pos.mpr hya)] at hl
  rw [le_div_iff₀ (sub_pos.mpr hdx)] at hh
  have hyx : -p*T < (1-p)*T := by nlinarith
  have hw := hrs hyx
  unfold Rr at hw
  rw [show -p*T + p*((1-p)*T - -p*T) = 0 by ring,
    le_div_iff₀ (sub_pos.mpr (hu hyx))] at hw
  have hl' := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr1)
  have hh' := mul_le_mul_of_nonneg_left hh hr0
  dsimp only [C, K] at hCT
  nlinarith only [hw, hl', hh', hCT]
noncomputable def chi (s p : ℝ) : ℝ := p / (p + s * (1 - p))
lemma chi_convex {s : ℝ} (hs : 1 ≤ s) : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (chi s) := by
  have hpos : ∀ p ∈ Set.Icc (0:ℝ) 1, 0 < s - (s - 1) * p := fun p hp => by nlinarith [hp.1, hp.2]
  have e : ∀ p ∈ Set.Icc (0:ℝ) 1, p + s * (1 - p) = s - (s - 1) * p := fun p _ => by ring
  refine ⟨convex_Icc 0 1, fun p hp q hq a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  set r := a * p + (1 - a) * q with hr
  have hrm : r ∈ Set.Icc (0:ℝ) 1 := (convex_Icc (0:ℝ) 1) hp hq ha hb (by ring)
  have dp := hpos p hp
  have dq := hpos q hq
  have dr := hpos r hrm
  have dr' : s - (s - 1) * r = a * (s - (s - 1) * p) + (1 - a) * (s - (s - 1) * q) := by rw [hr]; ring
  unfold chi
  rw [e p hp, e q hq, e r hrm, dr']
  have hDr : 0 < a * (s - (s - 1) * p) + (1 - a) * (s - (s - 1) * q) := by rw [← dr']; exact dr
  rw [mul_div_assoc', mul_div_assoc' (1 - a), div_add_div _ _ dp.ne' dq.ne',
    div_le_div_iff₀ hDr (mul_pos dp dq)]
  have h0 : 0 ≤ a * (1 - a) * s * ((s - 1) * (p - q) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) (by linarith)) (mul_nonneg (by linarith) (sq_nonneg _))
  rw [hr]
  nlinarith [h0]


lemma slope_between {u : ℝ → ℝ} (hc : ConvexOn ℝ univ u) {a b : ℝ} (h : a < b) :
    derivWithin u (Ioi a) a ≤ sec u a b ∧ sec u a b ≤ derivWithin u (Iio b) b := by
  constructor
  · simpa [sec, slope_def_field] using
      hc.rightDeriv_le_slope_of_mem_interior (x := a) (y := b) (by simp) trivial h
  · simpa [sec, slope_def_field] using
      hc.slope_le_leftDeriv_of_mem_interior (x := a) (y := b) trivial (by simp) h

lemma slope_extrema {u : ℝ → ℝ} (hc : ConvexOn ℝ univ u) :
    lowerBounds (rightSlopes u) = lowerBounds (chordSlopes u) ∧
    upperBounds (leftSlopes u) = upperBounds (chordSlopes u) := by
  have cmp (x : ℝ) : derivWithin u (Iio x) x ≤ derivWithin u (Ioi x) x :=
    hc.leftDeriv_le_rightDeriv_of_mem_interior (by simp)
  constructor
  · ext l
    constructor
    · intro hl s hs
      obtain ⟨a,b,hab,rfl⟩ := hs
      exact (hl ⟨a,rfl⟩).trans (slope_between hc hab).1
    · intro hl s hs
      obtain ⟨x,rfl⟩ := hs
      have h : x-1 < x := by linarith
      exact (hl ⟨x-1,x,h,rfl⟩).trans ((slope_between hc h).2.trans (cmp x))
  · ext H
    constructor
    · intro hH s hs
      obtain ⟨a,b,hab,rfl⟩ := hs
      exact (slope_between hc hab).2.trans (hH ⟨b,rfl⟩)
    · intro hH s hs
      obtain ⟨x,rfl⟩ := hs
      have h : x < x+1 := by linarith
      exact (cmp x).trans ((slope_between hc h).1.trans (hH ⟨x,x+1,h,rfl⟩))

theorem wR {u : ℝ → ℝ} (hc : ConvexOn ℝ univ u) (hu : StrictMono u) {p : ℝ}
    (hp : 0 < p) (hq : p < 1) :
    phi univ u p =
      if BddAbove (leftSlopes u) then
        sInf (rightSlopes u) * p /
          (sInf (rightSlopes u) * p + sSup (leftSlopes u) * (1-p))
      else 0 := by
  have hI : IsInterval (univ : Set ℝ) :=
    ⟨ordConnected_univ, 0, trivial, 1, trivial, zero_lt_one⟩
  let L := sInf (chordSlopes u)
  let H := sSup (chordSlopes u)
  let r := phi univ u p
  have hr0 : 0 ≤ r := le_phi hI hp hq fun _ hy _ hx hyx =>
    Rr_nonneg ordConnected_univ (hu.strictMonoOn _) hy hx hyx hp.le hq.le
  have hr1 : r ≤ 1 := (phi_le_Rr ordConnected_univ (hu.strictMonoOn _) trivial trivial
    zero_lt_one hp hq).trans (Rr_le_one ordConnected_univ (hu.strictMonoOn _) trivial trivial
    zero_lt_one hp.le hq.le)
  have hL : 0 ≤ L := le_csInf (chord_nonempty u) fun _ hs => by
    obtain ⟨a,b,hab,rfl⟩ := hs
    exact (sec_pos hu hab).le
  obtain ⟨hl, hh⟩ := slope_extrema hc
  have eL : sInf (rightSlopes u) = L := by
    have h : IsGLB (rightSlopes u) L := by
      unfold IsGLB
      rw [hl]
      exact isGLB_csInf (chord_nonempty u) (chord_below hu)
    exact h.csInf_eq ⟨_, ⟨0,rfl⟩⟩
  have upper {s t : ℝ} (hs : s ∈ chordSlopes u) (ht : t ∈ chordSlopes u) :
      r * (1-p) * t ≤ (1-r) * p * s := by
    obtain ⟨a,b,hab,rfl⟩ := hs
    obtain ⟨c,d,hcd,rfl⟩ := ht
    exact window_bound hc hu hp hq hab hcd
  by_cases hb : BddAbove (leftSlopes u)
  · have hb' : BddAbove (chordSlopes u) := by rwa [BddAbove, ← hh]
    have eH : sSup (leftSlopes u) = H := by
      have h : IsLUB (leftSlopes u) H := by
        unfold IsLUB
        rw [hh]
        exact isLUB_csSup (chord_nonempty u) hb'
      exact h.csSup_eq ⟨_, ⟨0,rfl⟩⟩
    have hH : 0 < H := (sec_pos hu zero_lt_one).trans_le
      (le_csSup hb' ⟨0,1,zero_lt_one,rfl⟩)
    have hD : 0 < L*p + H*(1-p) :=
      add_pos_of_nonneg_of_pos (mul_nonneg hL hp.le) (mul_pos hH (sub_pos.mpr hq))
    rw [ite_eq_left hb, eL, eH]
    apply le_antisymm
    · rw [le_div_iff₀ hD]
      change r * (L*p + H*(1-p)) ≤ L*p
      have bound (s : ℝ) (hs : s ∈ chordSlopes u) :
          r*(1-p)*H ≤ (1-r)*p*s := by
        by_cases hr : r = 0
        · rw [hr]; obtain ⟨a,b,hab,rfl⟩ := hs
          simp only [zero_mul, sub_zero, one_mul]
          exact mul_nonneg hp.le (sec_pos hu hab).le
        · have hpos : 0 < r*(1-p) := mul_pos (lt_of_le_of_ne hr0 (Ne.symm hr)) (sub_pos.mpr hq)
          have hh' : H ≤ (1-r)*p*s/(r*(1-p)) := csSup_le (chord_nonempty u)
            fun t ht => (le_div_iff₀ hpos).mpr (by have := upper hs ht; nlinarith only [this])
          have := (le_div_iff₀ hpos).mp hh'
          nlinarith only [this]
      by_cases hr : r = 1
      · have := bound _ (chord_nonempty u).some_mem
        rw [hr] at this
        nlinarith [mul_pos (sub_pos.mpr hq) hH]
      · have hpos : 0 < (1-r)*p := mul_pos (sub_pos.mpr (lt_of_le_of_ne hr1 hr)) hp
        have hmin : r*(1-p)*H/((1-r)*p) ≤ L := le_csInf (chord_nonempty u)
          fun s hs => (div_le_iff₀ hpos).mpr (by have := bound s hs; nlinarith only [this])
        have := (div_le_iff₀ hpos).mp hmin
        nlinarith only [this]
    · refine le_phi hI hp hq fun y _ x _ hyx => ?_
      let m := y+p*(x-y)
      have hym : y < m := by dsimp [m]; nlinarith [mul_pos hp (sub_pos.mpr hyx)]
      have hmx : m < x := by dsimp [m]; nlinarith [mul_pos (sub_pos.mpr hq) (sub_pos.mpr hyx)]
      have hA : L ≤ sec u y m := csInf_le (chord_below hu) ⟨y,m,hym,rfl⟩
      have hB : sec u m x ≤ H := le_csSup hb' ⟨m,x,hmx,rfl⟩
      have eA : m-y = p*(x-y) := by dsimp [m]; ring
      have eB : x-m = (1-p)*(x-y) := by dsimp [m]; ring
      change L ≤ (u m-u y)/(m-y) at hA
      change (u x-u m)/(x-m) ≤ H at hB
      rw [le_div_iff₀ (sub_pos.mpr hym), eA] at hA
      rw [div_le_iff₀ (sub_pos.mpr hmx), eB] at hB
      change L*p/(L*p+H*(1-p)) ≤ (u m-u y)/(u x-u y)
      rw [div_le_div_iff₀ hD (sub_pos.mpr (hu hyx))]
      nlinarith only [mul_le_mul_of_nonneg_left hA (mul_nonneg hH.le (sub_nonneg.mpr hq.le)),
        mul_le_mul_of_nonneg_left hB (mul_nonneg hL hp.le)]
  · rw [ite_eq_right hb]
    apply le_antisymm _ hr0
    by_contra! h
    have hpos : 0 < r*(1-p) := mul_pos h (sub_pos.mpr hq)
    apply hb
    rw [BddAbove, hh]
    refine ⟨(1-r)*p*sec u 0 1/(r*(1-p)), fun t ht => (le_div_iff₀ hpos).mpr ?_⟩
    have := upper ⟨0,1,zero_lt_one,rfl⟩ ht
    nlinarith only [this]

theorem wR_convex {u : ℝ → ℝ} (hc : ConvexOn ℝ univ u) (hu : StrictMono u) :
    ConvexOn ℝ (Icc 0 1) (phi univ u) := by
  let L := sInf (rightSlopes u)
  let H := sSup (leftSlopes u)
  have hl := (slope_extrema hc).1
  have hh := (slope_extrema hc).2
  have hL : 0 ≤ L := by
    apply le_csInf (s := rightSlopes u) ⟨_, ⟨0,rfl⟩⟩
    have hz : (0 : ℝ) ∈ lowerBounds (chordSlopes u) := by
      rintro s ⟨a,b,hab,rfl⟩
      exact (sec_pos hu hab).le
    rw [← hl] at hz
    exact hz
  have step (hz : ∀ p : ℝ, 0 < p → p < 1 → phi univ u p = 0) :
      ConvexOn ℝ (Icc 0 1) (phi univ u) := by
    have he (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
        phi univ u p = if p = 1 then 1 else 0 := by
      rcases eq_or_lt_of_le hp.1 with h | h
      · rw [← h]
        norm_num [phi]
      · rcases eq_or_lt_of_le hp.2 with he | hp1
        · simp [he]
        · simp [hz p h hp1, hp1.ne]
    apply ConvexOn.congr (f := fun p : ℝ => if p = 1 then (1:ℝ) else 0) _ (fun p hp => (he p hp).symm)
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    by_cases h : a*x+b*y=1
    · have hax : a*x ≤ a := mul_le_of_le_one_right ha hx.2
      have hby : b*y ≤ b := mul_le_of_le_one_right hb hy.2
      have hax' : a*x=a := by linarith
      have hby' : b*y=b := by linarith
      have hx' : a * (if x=1 then (1:ℝ) else 0) = a := by
        split_ifs with h
        · ring
        · have : a = 0 := by
            by_contra hn
            exact h ((mul_left_cancel₀ hn (hax'.trans (mul_one a).symm)))
          simp [this]
      have hy' : b * (if y=1 then (1:ℝ) else 0) = b := by
        split_ifs with h
        · ring
        · have : b = 0 := by
            by_contra hn
            exact h ((mul_left_cancel₀ hn (hby'.trans (mul_one b).symm)))
          simp [this]
      simp only [h, ite_true, hx', hy', hab, le_refl]
    · rw [ite_eq_right h]
      exact add_nonneg (mul_nonneg ha (by split_ifs <;> norm_num))
        (mul_nonneg hb (by split_ifs <;> norm_num))
  by_cases hb : BddAbove (leftSlopes u)
  · by_cases hz : L = 0
    · exact step fun p hp hq => by rw [wR hc hu hp hq, ite_eq_left hb]; simp [show sInf (rightSlopes u) = 0 from hz]
    · have hpL : 0 < L := lt_of_le_of_ne hL (Ne.symm hz)
      have hLH : L ≤ H := by
        have h1 : L ≤ derivWithin u (Ioi 0) 0 :=
          csInf_le (by rw [BddBelow, hl]; exact chord_below hu) ⟨0,rfl⟩
        have h2 : derivWithin u (Iio 1) 1 ≤ H := le_csSup hb ⟨1,rfl⟩
        obtain ⟨ha,hb⟩ := slope_between hc zero_lt_one
        exact h1.trans (ha.trans (hb.trans h2))
      apply (chi_convex ((le_div_iff₀ hpL).mpr (by simpa using hLH))).congr
      intro p hp
      rcases eq_or_lt_of_le hp.1 with h | h
      · rw [← h]; simp [chi]
      · rcases eq_or_lt_of_le hp.2 with e | hq
        · simp [e, chi]
        · rw [wR hc hu h hq, ite_eq_left hb]
          change chi (H/L) p = L*p/(L*p+H*(1-p))
          unfold chi
          have hd : 0 < p + H/L*(1-p) :=
            add_pos_of_pos_of_nonneg h (mul_nonneg (div_nonneg (hL.trans hLH) hL)
              (sub_nonneg.mpr hq.le))
          have hd' : 0 < L*p+H*(1-p) :=
            add_pos_of_pos_of_nonneg (mul_pos hpL h) (mul_nonneg (hL.trans hLH)
              (sub_nonneg.mpr hq.le))
          rw [div_eq_div_iff hd.ne' hd'.ne']
          field_simp
  · exact step fun p hp hq => by rw [wR hc hu hp hq, ite_eq_right hb]

end RduWR

#print axioms RduWR.wR

#print axioms RduWR.wR_convex
