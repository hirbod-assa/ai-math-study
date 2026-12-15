import amb_thm_band

/-!
Claim `amb:thm:cones` (i), the general covering-family statement.
Let `I` be invariant biseparable, `C = Cset I = ∂I(0)` not a singleton.  `Cr = {φ | max_C φ = min_C φ}`.
A covering family: finitely many closed sets `K j` covering `ℝ^S`, each contained in the closure of
its interior; adjacency `i ~ j` iff `K i ∩ K j ⊄ Cr`.  Hypothesis: on `(int K j) \ Cr` the attitude
index `a_C(φ) = (max_C φ - I φ)/(max_C φ - min_C φ)` equals a constant `a j`; in Lean this is stated
as the equivalent identity `I φ = Imm (a j) C φ = (1 - a j) max_C φ + a j min_C φ` (equivalent because
`max_C φ ≠ min_C φ` off `Cr`).  Connectedness of the adjacency graph is `Relation.ReflTransGen`.
Conclusion (`Amb.cones_i`): `I = max_C` or `I = min_C`.
Uses the proper-mixture lemma `Amb.clarke_three` (no extreme point of C lies in the revealed set of
`a min_C + (1-a) max_C` for 0<a<1) and `clarke_one`.
NOT done here: the second sentence of (i) (the n! state-ranking cones form such a family when
dim C ≥ 2: connectedness through adjacent transpositions and the dimension count for `Cr`), and (ii).
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix
namespace AmbCones
open Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {I : (S → ℝ) → ℝ}

noncomputable def dl (d : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ := ∑ i, d i • LinearMap.proj i

lemma dl_apply (d φ : S → ℝ) : dl d φ = d ⬝ᵥ φ := by
  simp [dl, dotProduct, LinearMap.sum_apply]

lemma null_dot (d : S → ℝ) (hd : d ≠ 0) : volume {φ : S → ℝ | d ⬝ᵥ φ = 0} = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, d x ≠ 0 := by
    by_contra c; push Not at c; exact hd (funext c)
  set V : Submodule ℝ (S → ℝ) := LinearMap.ker (dl d) with hV
  have ne : V ≠ ⊤ := by
    intro c
    have : (Pi.single x 1 : S → ℝ) ∈ V := c ▸ Submodule.mem_top
    simp [hV, LinearMap.mem_ker, dl_apply, dotProduct_single, hx] at this
  have := Measure.addHaar_submodule volume V ne
  refine measure_mono_null (fun φ hφ => ?_) this
  simp only [Set.mem_setOf_eq] at hφ
  simp [hV, LinearMap.mem_ker, dl_apply, hφ]

/-- the set where `max_C = min_C` -/
def Cr (C : Set (S → ℝ)) : Set (S → ℝ) := {φ | supp C φ = -supp C (-φ)}

lemma Cr_null (C : Set (S → ℝ)) (hC : IsCompact C) (p q : S → ℝ) (hp : p ∈ C) (hq : q ∈ C)
    (hne : p ≠ q) : volume (Cr C) = 0 := by
  refine measure_mono_null (fun φ hφ => ?_) (null_dot (p - q) (sub_ne_zero.2 hne))
  have a1 := le_supp hC hp φ
  have a2 := le_supp hC hq φ
  have b1 := le_supp hC hp (-φ)
  have b2 := le_supp hC hq (-φ)
  rw [dotProduct_neg] at b1 b2
  simp only [Cr, Set.mem_setOf_eq] at hφ
  simp only [Set.mem_setOf_eq, sub_dotProduct]
  linarith


lemma Cr_dot {C : Set (S → ℝ)} (hC : IsCompact C) {φ p q : S → ℝ} (hφ : φ ∈ Cr C) (hp : p ∈ C)
    (hq : q ∈ C) : p ⬝ᵥ φ = q ⬝ᵥ φ := by
  have a1 := le_supp hC hp φ
  have a2 := le_supp hC hq φ
  have b1 := le_supp hC hp (-φ)
  have b2 := le_supp hC hq (-φ)
  rw [dotProduct_neg] at b1 b2
  simp only [Cr, Set.mem_setOf_eq] at hφ
  linarith

theorem cones_i (h : IB I) (nt : (Cset I).Nontrivial)
    {ι : Type*} [Nonempty ι] (K : ι → Set (S → ℝ))
    (hint : ∀ j, K j ⊆ closure (interior (K j)))
    (hcov : ∀ φ, ∃ j, φ ∈ K j) (a : ι → ℝ)
    (ha : ∀ j, ∀ φ ∈ interior (K j), φ ∉ Cr (Cset I) → I φ = Imm (a j) (Cset I) φ)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun i j => ∃ x ∈ K i ∩ K j, x ∉ Cr (Cset I)) i j) :
    (∀ φ, I φ = supp (Cset I) φ) ∨ (∀ φ, I φ = -supp (Cset I) (-φ)) := by
  set C := Cset I with hCdef
  have hC : IsCompact C := h.C_compact
  have ne : C.Nonempty := h.C_ne
  have conv : Convex ℝ C := C_convex
  have sub : C ⊆ stdSimplex ℝ S := h.C_sub
  obtain ⟨p, hp, q, hq, hpq⟩ := nt
  have hnull := Cr_null C hC p q hp hq hpq
  have cI : Continuous I := h.lip.continuous
  have cS : Continuous (supp C) := (supp_IB hC ne sub).lip.continuous
  have cImm : ∀ b : ℝ, Continuous (Imm b C) := fun b =>
    (continuous_const.mul cS).sub (continuous_const.mul (cS.comp continuous_neg))
  have eqK : ∀ j, ∀ φ ∈ K j, I φ = Imm (a j) C φ := by
    intro j φ hφ
    have hcl : IsClosed {x | I x = Imm (a j) C x} := isClosed_eq cI (cImm _)
    refine closure_minimal (s := interior (K j) \ Cr C) (fun x hx => ha j x hx.1 hx.2) hcl ?_
    rw [mem_closure_iff]
    intro o ho hφo
    have hcl' := mem_closure_iff.1 (hint j hφ) o ho hφo
    obtain ⟨x0, hx0o, hx0i⟩ := hcl'
    have pos : 0 < volume (o ∩ interior (K j)) :=
      (ho.inter isOpen_interior).measure_pos volume ⟨x0, hx0o, hx0i⟩
    by_contra hne
    have : o ∩ interior (K j) ⊆ Cr C := fun x hx => by
      by_contra hx'
      exact hne ⟨x, hx.1, hx.2, hx'⟩
    exact pos.ne' (measure_mono_null this hnull)
  have adj : ∀ i j, (∃ x ∈ K i ∩ K j, x ∉ Cr C) → a i = a j := by
    rintro i j ⟨x, ⟨hxi, hxj⟩, hx⟩
    have e1 := eqK i x hxi
    have e2 := eqK j x hxj
    rw [e1] at e2
    simp only [Imm] at e2
    have lo : -supp C (-x) ≤ supp C x := by
      have := le_supp hC hp x
      have h2 := le_supp hC hp (-x)
      rw [dotProduct_neg] at h2
      linarith
    have ne' : supp C x + supp C (-x) ≠ 0 := fun e => hx (by simp only [Cr, Set.mem_setOf_eq]; linarith)
    have : (a j - a i) * (supp C x + supp C (-x)) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · linarith
    · exact absurd e ne'
  have allEq : ∀ i j, a i = a j := by
    intro i j
    induction hconn i j with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (adj _ _ hbc)
  obtain ⟨j0⟩ := ‹Nonempty ι›
  have hI : ∀ φ, I φ = Imm (a j0) C φ := by
    intro φ
    obtain ⟨j, hj⟩ := hcov φ
    rw [eqK j φ hj, allEq j j0]
  -- a0 in [0,1]
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ q x := by
    by_contra c; push Not at c; exact hpq (funext c)
  set φ0 : S → ℝ := Pi.single x 1 with hφ0
  have nCr : φ0 ∉ Cr C := fun hc => by
    have := Cr_dot hC hc hp hq
    simp [hφ0, dotProduct_single] at this
    exact hx this
  have lo : -supp C (-φ0) < supp C φ0 := by
    have : -supp C (-φ0) ≤ supp C φ0 := by
      have := le_supp hC hp φ0
      have h2 := le_supp hC hp (-φ0)
      rw [dotProduct_neg] at h2
      linarith
    refine lt_of_le_of_ne this (fun e => nCr ?_)
    simp only [Cr, Set.mem_setOf_eq]; linarith
  have mu := h.mv_upper φ0 0
  have ml := h.mv_lower φ0 0
  simp only [h.zero, sub_zero, zero_sub] at mu ml
  have e0 := hI φ0
  simp only [Imm] at e0
  have a0 : 0 ≤ a j0 := by nlinarith
  have a1 : a j0 ≤ 1 := by nlinarith
  by_cases z : a j0 = 0
  · left; intro φ; rw [hI φ, z]; simp [Imm]
  by_cases o : a j0 = 1
  · right; intro φ; rw [hI φ, o]; simp [Imm]
  exfalso
  have lt0 : 0 < a j0 := lt_of_le_of_ne a0 (Ne.symm z)
  have lt1 : a j0 < 1 := lt_of_le_of_ne a1 o
  obtain ⟨e, he⟩ := hC.extremePoints_nonempty ne
  have c1 := (clarke_one hC ne conv sub (a j0) a0 a1).1
  have eq : Imm (a j0) C = I := (funext hI).symm
  rw [eq] at c1
  have eC : e ∈ C := he.1
  have : e ∈ Da (a j0) C := by
    rw [← c1]; exact eC
  exact clarke_three hC conv ⟨p, hp, q, hq, hpq⟩ (a j0) lt0 lt1 e he this

end AmbCones

#print axioms AmbCones.cones_i
