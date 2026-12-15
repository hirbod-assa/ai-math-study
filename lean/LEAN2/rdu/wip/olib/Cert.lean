import Mathlib
import Base

open Finset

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
