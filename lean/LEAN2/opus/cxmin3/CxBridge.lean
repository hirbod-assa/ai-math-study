/-
CxBridge (opus/cxmin3): from statements about increasing lists 0 :: x, x ∈ incl 1 H (k-1),
to statements about finite sets s ⊆ {0,...,H} with 0 ∈ s.
-/
import CxEnum

open MeasureTheory
open scoped ENNReal

namespace CxMin3
open CxRest CxMin

/-- the elements of incl are strictly increasing, in range, of the right length -/
theorem incl_sound : ∀ (r lo hi : ℕ) (l : List ℕ), l ∈ incl lo hi r →
    l.Pairwise (· < ·) ∧ (∀ x ∈ l, lo ≤ x ∧ x ≤ hi) ∧ l.length = r
  | 0, lo, hi, l, h => by simp [incl] at h; subst h; simp
  | r + 1, lo, hi, l, h => by
    obtain ⟨a, l', rfl, h1, h2, h3⟩ := incl_cons h
    obtain ⟨p, b, len⟩ := incl_sound r (a + 1) hi l' h3
    refine ⟨List.pairwise_cons.2 ⟨fun x hx => by have := (b x hx).1; omega, p⟩, ?_, by simp [len]⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h1, h2⟩
    · have := b x hx; exact ⟨by omega, this.2⟩

/-- family theorem on lists ⇒ family theorem on sets -/
theorem fam_finset {H k : ℕ} {FAILS : List (List ℕ)}
    (hfam : ∀ x ∈ incl 1 H (k - 1), (∃ π, IsCxMinimum (F3 (0 :: x)) π) ↔ 0 :: x ∉ FAILS)
    (s : Finset ℕ) (h0 : 0 ∈ s) (hb : ∀ x ∈ s, x ≤ H) (hk : s.card = k) :
    (∃ π, IsCxMinimum (fun _ : Fin 3 => unifS s) π) ↔ s.sort (· ≤ ·) ∉ FAILS := by
  obtain ⟨rest, hs, hr⟩ := sort_cover s h0 H hb
  rw [hk] at hr
  have := hfam rest hr
  rw [← hs] at this
  exact this

/-- the same for the reduced family (gcd 1, reflection representatives) -/
theorem fam_finset_red {H k : ℕ} {FAILS : List (List ℕ)}
    (hfam : ∀ x ∈ incl 1 H (k - 1), keepC (0 :: x) = true →
      ((∃ π, IsCxMinimum (F3 (0 :: x)) π) ↔ 0 :: x ∉ FAILS))
    (s : Finset ℕ) (h0 : 0 ∈ s) (hb : ∀ x ∈ s, x ≤ H) (hk : s.card = k)
    (hkeep : keepC (s.sort (· ≤ ·)) = true) :
    (∃ π, IsCxMinimum (fun _ : Fin 3 => unifS s) π) ↔ s.sort (· ≤ ·) ∉ FAILS := by
  obtain ⟨rest, hs, hr⟩ := sort_cover s h0 H hb
  rw [hk] at hr
  rw [hs] at hkeep
  have := hfam rest hr hkeep
  rw [← hs] at this
  exact this

/-- membership of the increasing enumeration in a list of increasing lists -/
theorem sort_mem_iff (L : List (List ℕ)) (hL : ∀ f ∈ L, f.toFinset.sort (· ≤ ·) = f)
    (s : Finset ℕ) : s.sort (· ≤ ·) ∈ L ↔ s ∈ L.map List.toFinset := by
  constructor
  · intro h
    have := List.mem_map_of_mem (f := List.toFinset) h
    rwa [Finset.sort_toFinset] at this
  · intro h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
    rw [hL f hf]; exact hf

/-- number of sets: a nodup list of increasing lists gives that many distinct sets -/
theorem card_map_toFinset (L : List (List ℕ)) (hL : ∀ f ∈ L, f.toFinset.sort (· ≤ ·) = f)
    (hnd : L.Nodup) : (L.map List.toFinset).toFinset.card = L.length := by
  have hnd' : (L.map List.toFinset).Nodup :=
    hnd.map_on fun f hf g hg h => by rw [← hL f hf, ← hL g hg, h]
  rw [List.toFinset_card_of_nodup hnd', List.length_map]

end CxMin3
