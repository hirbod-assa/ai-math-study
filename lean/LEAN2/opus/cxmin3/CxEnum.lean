/-
CxEnum (opus/cxmin3): the law family, its enumeration, the certificate decoder and the
lock-step chunk checker.

* `unifS s` : the uniform law on a finite set s ⊆ ℕ (via its increasing enumeration).
* `incl lo hi r` : all strictly increasing lists of length r with entries in [lo, hi]
  (`incl_complete`: every such list occurs).
* certificate data: one flat list of naturals per law (tag 0 = success, 1 = failure),
  decoded by `decS` / `decF`; the decoder is untrusted (soundness only uses the checks).
* `allOK fails L D` : law i of L is certified by entry i of D; then for every l ∈ L,
  a cx-minimum exists iff l ∉ fails (`allOK_sound`).
-/
import CxSound

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace CxMin3
open CxRest CxMin

/-! ### The family -/

/-- the uniform law on the finite set s of naturals -/
noncomputable def unifS (s : Finset ℕ) : Measure ℝ := uL (s.sort (· ≤ ·))

/-- sanity check: `unifS s` puts mass 1/|s| on each element of s -/
lemma unifS_eq (s : Finset ℕ) :
    unifS s = ((s.card : ℝ≥0∞))⁻¹ • ∑ x ∈ s, Measure.dirac (x : ℝ) := by
  unfold unifS uL unifM avg
  have hlen := Finset.length_sort (s := s) (r := (· ≤ ·))
  have h1 : ∑ x ∈ s, Measure.dirac (x : ℝ) = ∑ j : Fin (s.sort (· ≤ ·)).length,
      Measure.dirac (((s.sort (· ≤ ·)).get j : ℕ) : ℝ) := by
    conv_lhs => rw [← Finset.sort_toFinset (s := s) (r := (· ≤ ·))]
    rw [List.sum_toFinset _ (Finset.sort_nodup (s := s) (r := (· ≤ ·))), ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp
  rw [h1, ← hlen]

/-- strictly increasing lists of length r with entries in [lo, hi] -/
def incl : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => [[]]
  | lo, hi, r + 1 =>
    (List.range' lo (hi + 1 - lo)).flatMap fun a => (incl (a + 1) hi r).map (a :: ·)

theorem incl_complete : ∀ (l : List ℕ) (lo hi : ℕ), l.Pairwise (· < ·) →
    (∀ x ∈ l, lo ≤ x ∧ x ≤ hi) → l ∈ incl lo hi l.length
  | [], _, _, _, _ => by simp [incl]
  | a :: l, lo, hi, hp, hb => by
    rw [List.pairwise_cons] at hp
    have ha := hb a List.mem_cons_self
    have ih := incl_complete l (a + 1) hi hp.2 fun x hx =>
      ⟨hp.1 x hx, (hb x (List.mem_cons_of_mem a hx)).2⟩
    simp only [List.length_cons, incl, List.mem_flatMap, List.mem_map]
    exact ⟨a, List.mem_range'_1.2 ⟨ha.1, by omega⟩, l, ih, rfl⟩

theorem incl_cons {lo hi r : ℕ} {l : List ℕ} (h : l ∈ incl lo hi (r + 1)) :
    ∃ a l', l = a :: l' ∧ lo ≤ a ∧ a ≤ hi ∧ l' ∈ incl (a + 1) hi r := by
  simp only [incl, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, ha, l', hl', rfl⟩ := h
  have := List.mem_range'_1.1 ha
  exact ⟨a, l', rfl, this.1, by omega, hl'⟩

/-- the increasing enumeration of a set containing 0 with entries ≤ hi -/
theorem sort_cover (s : Finset ℕ) (h0 : 0 ∈ s) (hi : ℕ) (hb : ∀ x ∈ s, x ≤ hi) :
    ∃ rest, s.sort (· ≤ ·) = 0 :: rest ∧ rest ∈ incl 1 hi (s.card - 1) := by
  have hsort : (s.sort (· ≤ ·)).SortedLT := Finset.sortedLT_sort s
  have hmem : ∀ x, x ∈ s.sort (· ≤ ·) ↔ x ∈ s := fun x => Finset.mem_sort (s := s) (r := (· ≤ ·))
  rcases hl : s.sort (· ≤ ·) with _ | ⟨a, rest⟩
  · have := (hmem 0).2 h0; rw [hl] at this; simp at this
  · rw [hl] at hsort
    have hp : (a :: rest).Pairwise (· < ·) := hsort.pairwise
    rw [List.pairwise_cons] at hp
    have ha0 : a = 0 := by
      have := (hmem 0).2 h0
      rw [hl] at this
      rcases List.mem_cons.1 this with h | h
      · exact h.symm
      · have := hp.1 0 h; omega
    subst ha0
    have hlen : rest.length = s.card - 1 := by
      have := Finset.length_sort (s := s) (r := (· ≤ ·))
      rw [hl] at this; simp at this; omega
    refine ⟨rest, rfl, ?_⟩
    rw [← hlen]
    refine incl_complete rest 1 hi hp.2 fun x hx => ⟨by have := hp.1 x hx; omega, hb x ?_⟩
    exact (hmem x).1 (by rw [hl]; exact List.mem_cons_of_mem 0 hx)

/-! ### Decoding (untrusted) -/

def zz (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ) - 1

def ents : ℕ → List ℕ → List Ent
  | 0, _ => []
  | f + 1, L => (L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0) :: ents f (L.drop 4)

def levs (k : ℕ) : ℕ → List ℕ → List (ℕ × ℕ × List ℤ)
  | 0, _ => []
  | f + 1, L => (L.getD 0 0, L.getD 1 0, ((L.drop 2).take k).map zz) :: levs k f (L.drop (2 + k))

/-- success stream: k, atoms, nc, 4·nc entries, lo, hi, nl, nl·(t, D, v_1..v_k) -/
def decS (L : List ℕ) : SCert :=
  let k := L.getD 0 0
  let R := L.drop (1 + k)
  let nc := R.getD 0 0
  let R2 := R.drop (1 + 4 * nc)
  ⟨(L.drop 1).take k, ents nc (R.drop 1), R2.getD 0 0, R2.getD 1 0,
    levs k (R2.getD 2 0) (R2.drop 3)⟩

def upsD : ℕ → List ℕ → List (ℕ × List Ent)
  | 0, _ => []
  | f + 1, L => (L.getD 0 0, ents (L.getD 1 0) (L.drop 2)) :: upsD f (L.drop (2 + 4 * L.getD 1 0))

def upsLen : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | f + 1, L => (2 + 4 * L.getD 1 0) + upsLen f (L.drop (2 + 4 * L.getD 1 0))

/-- failure stream: k, atoms, W, nu, nu·(t, n, 4·n entries), nu weights, v_1..v_k -/
def decF (L : List ℕ) : FCert :=
  let k := L.getD 0 0
  let R := L.drop (1 + k)
  let nu := R.getD 1 0
  let R2 := (R.drop 2).drop (upsLen nu (R.drop 2))
  ⟨(L.drop 1).take k, upsD nu (R.drop 2), R2.take nu, ((R2.drop nu).take k).map zz⟩

def decW (L : List ℕ) : ℕ := (L.drop (1 + L.getD 0 0)).getD 0 0

/-! ### The checker -/

def entryOK (l : List ℕ) (fails : List (List ℕ)) : List ℕ → Bool
  | 0 :: R => ((decS R).atoms == l) && scheck (decS R) && !(fails.contains l)
  | _ :: R => ((decF R).atoms == l) && fcheck (decF R) (decW R) && fails.contains l
  | [] => false

theorem entryOK_sound {l : List ℕ} {fails : List (List ℕ)} {d : List ℕ}
    (h : entryOK l fails d = true) : (∃ π, IsCxMinimum (F3 l) π) ↔ l ∉ fails := by
  rcases d with _ | ⟨t, R⟩
  · simp [entryOK] at h
  rcases t with _ | t
  · simp only [entryOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨ha, hs⟩, hf0⟩ := h
    have hf : l ∉ fails := by
      intro hm; rw [List.contains_iff_mem.2 hm] at hf0; exact Bool.noConfusion hf0
    have := scert_sound hs
    rw [ha] at this
    exact ⟨fun _ => hf, fun _ => this⟩
  · simp only [entryOK, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨ha, hs⟩, hf⟩ := h
    have := fcert_sound hs
    rw [ha] at this
    exact ⟨fun h' => absurd h' this, fun h' => absurd hf h'⟩

def allOK (fails : List (List ℕ)) : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | l :: L, d :: D => entryOK l fails d && allOK fails L D
  | _, _ => false

theorem allOK_sound {fails : List (List ℕ)} :
    ∀ {L D : List (List ℕ)}, allOK fails L D = true →
      ∀ l ∈ L, (∃ π, IsCxMinimum (F3 l) π) ↔ l ∉ fails
  | [], _, _, l, hl => by simp at hl
  | _ :: _, [], h, _, _ => by simp [allOK] at h
  | l :: L, d :: D, h, x, hx => by
    simp only [allOK, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact entryOK_sound h.1
    · exact allOK_sound h.2 x hx

/-! ### The reduced family of the search: gcd 1, one law per reflection pair -/

/-- gcd of the entries -/
def gcdL (l : List ℕ) : ℕ := l.foldr Nat.gcd 0

/-- the reflection x ↦ x_k - x of an increasing list, again increasing -/
def refl (l : List ℕ) : List ℕ := (l.map fun x => l.getLastD 0 - x).reverse

/-- lexicographic ≤ -/
def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => decide (a < b) || (a == b && lexLE l m)

/-- the representative of a reflection pair: lexicographically not larger than its reflection -/
def canon (l : List ℕ) : Bool := lexLE l (refl l)

/-- membership in the reduced family -/
def keepC (l : List ℕ) : Bool := (gcdL l == 1) && canon l

/-! ### Chunks -/

/-- a chunk: the laws P ++ x, x ∈ incl lo hi r, with keep (P ++ x) -/
def chunkOK (P : List ℕ) (lo hi r : ℕ) (keep : List ℕ → Bool) (fails : List (List ℕ))
    (D : List (List ℕ)) : Bool :=
  allOK fails (((incl lo hi r).map fun x => P ++ x).filter keep) D

theorem chunk_sound {P : List ℕ} {lo hi r : ℕ} {keep : List ℕ → Bool} {loc FAILS : List (List ℕ)}
    {D : List (List ℕ)} (h : chunkOK P lo hi r keep loc D = true)
    (hf : FAILS.filter (fun f => P.isPrefixOf f) = loc) :
    ∀ x ∈ incl lo hi r, keep (P ++ x) = true →
      ((∃ π, IsCxMinimum (F3 (P ++ x)) π) ↔ P ++ x ∉ FAILS) := by
  intro x hx hk
  have h1 := allOK_sound h (P ++ x) (List.mem_filter.2 ⟨List.mem_map.2 ⟨x, hx, rfl⟩, hk⟩)
  rw [h1]
  have h2 : P ++ x ∈ loc ↔ P ++ x ∈ FAILS := by
    rw [← hf, List.mem_filter]
    simp [List.isPrefixOf_iff_prefix]
  rw [h2]

end CxMin3
