import AmbCEU
import amb_thm_dim2

/-!
# `amb:thm:cones` (ii): attitudes constant on cones, Choquet case

(a) Claim (APPROACH/claims/amb.tex, label `amb:thm:cones`, part (ii); proof `ambP:cones`).
Let `I = CEU_v` be the Choquet integral of a capacity `v` on a finite state space `S`, `n ≥ 2`
(`C` may be a singleton).  Then
* `C = ∂I(0)` is the convex hull of the marginal vectors;
* `a_C` is constant on each open state-ranking cone iff `v` is convex or concave;
* if `v` is convex and not additive then `a_C ≡ 1`; if concave and not additive then `a_C ≡ 0`.

Main theorem: `AmbCEU.cones_ii` (pieces: `Cset_choquet`, `const_iff`, `convex_att`,
`concave_att`, `not_additive_iff`, `const_imp`).

(b) Lean definitions against the document.
* State space: any `Fintype S` with an ordering `e : Fin (m+1) ≃ S` (so `n = m+1`).
* `choquet v` (file `AmbCEU.lean`) is the document's Choquet integral by the integral formula
  `∫_0^∞ v(X>t)dt + ∫_{-∞}^0 (v(X>t) - v(S))dt` (copied from `amb/amb_prop_neo.lean`).
  `CEU_v = choquet v`.
* `Capacity v`: `v ∅ = 0`, `v S = 1`, monotone (the range `[0,1]` follows).
* `SupMod v` = "convex": `v A + v B ≤ v(A ∪ B) + v(A ∩ B)` for all `A, B`;
  `SubMod v` = "concave": the reverse inequality; `Additive v`: `v A = ∑_{x∈A} v{x}`.
* Orderings `σ : Fin (m+1) ≃ S`; `marg v σ` is the marginal vector
  (`σ k ↦ v{σ 0..σ k} - v{σ 0..σ (k-1)}`); `Marg v m` = the set of all marginal vectors.
* Revealed set: `Cset I` of `amb_thm_band` (closed convex hull of the gradients of `I`), shown
  there (`Amb.IB.clarke_eq`) to equal the printed Clarke differential `∂I(0)`.
* `supp C φ = max_C φ`; `min_C φ = -supp C (-φ)`; `Cr C = {φ | max_C φ = min_C φ}`
  (`amb_thm_cones`).  The attitude index `att C I φ = (max_C φ - I φ)/(max_C φ - min_C φ)`,
  meaningful (the document: defined) exactly for `φ ∉ Cr C`; every statement about it below is
  restricted to `φ ∉ Cr C`.
* Open state-ranking cone of `σ`: `rkS σ = {φ | k ↦ φ (σ k) strictly decreasing}`
  (`codex2/C/amb_cones_rank.lean`); it is the interior of the closed cone `rk σ`
  (`interior_rk` here, `rkS_sub_interior` there).
* "`a_C` constant on each open cone": `∃ a : orderings → ℝ, ∀ σ, ∀ φ ∈ rkS σ, φ ∉ Cr C → att = a σ`.
* "`a_C ≡ 1`": `∀ φ ∉ Cr C, att C I φ = 1`; we also prove that the domain is nonempty iff
  `v` is not additive (`not_additive_iff`), which is the role of "not additive" in the document.

(c) Differences.  None in content.  The theorem is proved for every `n ≥ 1` (the document assumes
`n ≥ 2`; for `n = 1` everything is trivial).  "`a_C ≡ 1`" is stated on the domain of `a_C`; the
document's hypothesis "not additive" is shown to be equivalent to that domain being nonempty
(for additive `v` the statement is vacuous).  We prove in addition the stronger identities
`CEU_v = min_C` (convex) and `CEU_v = max_C` (concave) for all acts.  The proof of the converse
follows the document: singleton `C` gives additivity; `dim C ≥ 2` uses part (i)
(`AmbCones.cones_rank`); `dim C = 1` uses `AmbDim.dim_segment` (Theorem `amb:thm:dim` (i)), after
proving that a hull of finitely many collinear points is a segment.
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix

namespace AmbCEU
open Amb AmbCones AmbDim

variable {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}

/-- the attitude index `(max_C φ - I φ) / (max_C φ - min_C φ)` -/
noncomputable def att (C : Set (S → ℝ)) (I : (S → ℝ) → ℝ) (φ : S → ℝ) : ℝ :=
  (supp C φ - I φ) / (supp C φ + supp C (-φ))

lemma den_ne {C : Set (S → ℝ)} {φ : S → ℝ} (hcr : φ ∉ Cr C) : supp C φ + supp C (-φ) ≠ 0 :=
  fun e => hcr (by simp only [Cr, Set.mem_setOf_eq]; linarith)

lemma Imm_of_att {C : Set (S → ℝ)} {I : (S → ℝ) → ℝ} {φ : S → ℝ} {a : ℝ}
    (h : att C I φ = a) (hcr : φ ∉ Cr C) : I φ = Imm a C φ := by
  unfold att at h
  rw [div_eq_iff (den_ne hcr)] at h
  unfold Imm
  linear_combination -h

/-! ### additivity and the singleton case -/

lemma dot_one (p : S → ℝ) (A : Finset S) : p ⬝ᵥ one A = ∑ s ∈ A, p s := by
  simp only [dotProduct, one, mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter]

lemma additive_supmod {v : Finset S → ℝ} (h : Additive v) : SupMod v := fun A B => by
  rw [h A, h B, h (A ∪ B), h (A ∩ B), sum_union_inter]

lemma additive_submod {v : Finset S → ℝ} (h : Additive v) : SubMod v := fun A B => by
  rw [h A, h B, h (A ∪ B), h (A ∩ B), sum_union_inter]

/-- a singleton revealed set forces additivity -/
theorem additive_of_singleton (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v)
    (p : S → ℝ) (hC : Cset (choquet v) = {p}) : Additive v := by
  have hm : ∀ τ : Fin (m+1) ≃ S, marg v τ = p := by
    intro τ
    have : marg v τ ∈ Cset (choquet v) := by
      rw [Cset_choquet e hv]; exact subset_convexHull ℝ _ ⟨τ, rfl⟩
    rw [hC] at this; exact this
  have hI : ∀ φ, choquet v φ = p ⬝ᵥ φ := by
    intro φ
    obtain ⟨σ, hσ⟩ := rk_cover e φ
    rw [choquet_rk_dot v hv.empty σ hσ, hm σ]
  have hval : ∀ A, v A = ∑ s ∈ A, p s := by
    intro A
    rw [← choquet_one v hv.empty A, hI, dot_one]
  intro A
  rw [hval A]
  refine sum_congr rfl (fun x _ => ?_)
  rw [hval {x}, sum_singleton]

/-- additive `v` gives a singleton revealed set -/
theorem singleton_of_additive (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v)
    (ha : Additive v) : Cset (choquet v) = {fun s => v {s}} := by
  have hm : ∀ τ : Fin (m+1) ≃ S, marg v τ = fun s => v {s} := by
    intro τ
    have : v = fun A => ∑ s ∈ A, v {s} := funext ha
    conv_lhs => rw [this]
    exact marg_additive _ τ
  rw [Cset_choquet e hv]
  have : Marg v m = {fun s => v {s}} := by
    ext q; constructor
    · rintro ⟨τ, rfl⟩; exact hm τ
    · intro hq; rw [Set.mem_singleton_iff] at hq; exact ⟨e, (hm e).trans hq.symm⟩
  rw [this, convexHull_singleton]

/-- **"not additive" iff `C` is not a singleton iff the attitude index is defined somewhere** -/
theorem not_additive_iff (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) :
    (¬ Additive v ↔ (Cset (choquet v)).Nontrivial) ∧
    (¬ Additive v ↔ ∃ φ, φ ∉ Cr (Cset (choquet v))) := by
  have h := choquet_IB e hv
  have A1 : ¬ Additive v ↔ (Cset (choquet v)).Nontrivial := by
    constructor
    · intro hna
      by_contra hnt
      obtain ⟨p, hp⟩ := h.C_ne
      have : Cset (choquet v) = {p} :=
        (Set.not_nontrivial_iff.1 hnt).eq_singleton_of_mem hp
      exact hna (additive_of_singleton e hv p this)
    · intro hnt ha
      rw [singleton_of_additive e hv ha] at hnt
      exact Set.not_nontrivial_singleton hnt
  refine ⟨A1, ?_⟩
  rw [A1]
  constructor
  · rintro ⟨p, hp, q, hq, hpq⟩
    obtain ⟨x, hx⟩ : ∃ x, p x ≠ q x := by
      by_contra c; push Not at c; exact hpq (funext c)
    refine ⟨Pi.single x 1, fun hc => hx ?_⟩
    have := Cr_dot h.C_compact hc hp hq
    simpa [dotProduct_single] using this
  · rintro ⟨φ, hφ⟩
    obtain ⟨p, hp⟩ := h.C_ne
    by_contra hnt
    have hC : Cset (choquet v) = {p} := (Set.not_nontrivial_iff.1 hnt).eq_singleton_of_mem hp
    apply hφ
    simp only [Cr, Set.mem_setOf_eq, hC]
    unfold supp
    simp [Set.image_singleton, dotProduct_neg]

/-! ### convex and concave capacities: the attitude is 1, resp. 0 -/

theorem convex_att (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) (hs : SupMod v)
    (φ : S → ℝ) (hcr : φ ∉ Cr (Cset (choquet v))) : att (Cset (choquet v)) (choquet v) φ = 1 := by
  unfold att
  rw [convex_min e hv hs φ, sub_neg_eq_add]
  exact div_self (den_ne hcr)

theorem concave_att (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) (hs : SubMod v)
    (φ : S → ℝ) : att (Cset (choquet v)) (choquet v) φ = 0 := by
  unfold att
  rw [concave_max e hv hs φ, sub_self, zero_div]

/-! ### the converse -/

lemma one_add_one (A B : Finset S) : one A + one B = one (A ∪ B) + one (A ∩ B) := by
  funext s
  by_cases a : s ∈ A <;> by_cases b : s ∈ B <;> simp [one, a, b]

/-- comonotonic additivity on the pair `1_{A∪B}`, `1_{A∩B}` -/
lemma comon_add (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) (A B : Finset S) :
    choquet v (one (A ∪ B) + one (A ∩ B)) = v (A ∪ B) + v (A ∩ B) := by
  obtain ⟨σ, hσ⟩ := rk_cover e (one (A ∪ B) + one (A ∩ B))
  have h1 : one (A ∪ B) ∈ rk σ := by
    intro i j hij
    have := hσ hij
    simp only [Pi.add_apply] at this
    by_cases a1 : σ i ∈ A <;> by_cases b1 : σ i ∈ B <;> by_cases a2 : σ j ∈ A <;>
      by_cases b2 : σ j ∈ B <;> simp [one, a1, b1, a2, b2] at this ⊢ <;> first | linarith | norm_num at this
  have h2 : one (A ∩ B) ∈ rk σ := by
    intro i j hij
    have := hσ hij
    simp only [Pi.add_apply] at this
    by_cases a1 : σ i ∈ A <;> by_cases b1 : σ i ∈ B <;> by_cases a2 : σ j ∈ A <;>
      by_cases b2 : σ j ∈ B <;> simp [one, a1, b1, a2, b2] at this ⊢ <;> first | linarith | norm_num at this
  rw [choquet_rk_dot v hv.empty σ hσ, dotProduct_add, ← choquet_rk_dot v hv.empty σ h1,
    ← choquet_rk_dot v hv.empty σ h2, choquet_one v hv.empty, choquet_one v hv.empty]

theorem supmod_of_super (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v)
    (h : ∀ φ ψ, choquet v φ + choquet v ψ ≤ choquet v (φ + ψ)) : SupMod v := by
  intro A B
  have := h (one A) (one B)
  rwa [choquet_one v hv.empty, choquet_one v hv.empty, one_add_one, comon_add e hv] at this

theorem submod_of_sub (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v)
    (h : ∀ φ ψ, choquet v (φ + ψ) ≤ choquet v φ + choquet v ψ) : SubMod v := by
  intro A B
  have := h (one A) (one B)
  rwa [choquet_one v hv.empty, choquet_one v hv.empty, one_add_one, comon_add e hv] at this

/-- the interior of a closed ranking cone lies in the open cone -/
lemma interior_rk (σ : Fin (m+1) ≃ S) : interior (rk σ) ⊆ rkS σ := by
  intro φ hφ i j hij
  have hrk : φ ∈ rk σ := interior_subset hφ
  refine lt_of_le_of_ne (hrk hij.le) (fun heq => ?_)
  obtain ⟨ε, εpos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hφ)
  set ψ : S → ℝ := φ + Pi.single (σ j) (ε/2) with hψdef
  have hψ : ψ ∈ Metric.ball φ ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : ψ - φ = Pi.single (σ j) (ε/2) := by simp [hψdef]
    rw [this]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 (fun s => ?_))
      (by linarith : ε/2 < ε)
    by_cases hs : s = σ j
    · subst hs; simp [abs_of_pos εpos]
    · simp [hs]; positivity
  have key := (hball hψ) hij.le
  have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
  simp [hψdef, Pi.single_apply, hne] at key
  linarith

lemma collinear_of_not_li {x y : S → ℝ} (hx : x ≠ 0) (h : ¬ LinearIndependent ℝ ![x, y]) :
    ∃ t : ℝ, y = t • x := by
  by_contra hno
  apply h
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero, smul_eq_zero] at hst
    rcases hst with hs | hx'
    · exact ⟨hs, rfl⟩
    · exact absurd hx' hx
  · exfalso
    apply hno
    refine ⟨-s / t, ?_⟩
    have h1 : t • y = -(s • x) := eq_neg_of_add_eq_zero_right hst
    calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = (-s / t) • x := by rw [h1, smul_neg, smul_smul, ← neg_smul]; congr 1; field_simp

/-- the hull of a finite set lying on a line through two distinct points of the hull is a segment -/
lemma hull_line {V : Set (S → ℝ)} (hV : V.Finite) {p q : S → ℝ} (hp : p ∈ convexHull ℝ V)
    (hq : q ∈ convexHull ℝ V) (hpq : p ≠ q) (hline : ∀ r ∈ V, ∃ t : ℝ, r - q = t • (p - q)) :
    ∃ p0 p1 : S → ℝ, p0 ≠ p1 ∧ convexHull ℝ V = segment ℝ p0 p1 := by
  set d := p - q with hd
  have dne : d ≠ 0 := sub_ne_zero.2 hpq
  have dd : 0 < d ⬝ᵥ d := lt_of_le_of_ne (sum_nonneg (fun i _ => mul_self_nonneg (d i)))
    (fun h => dne (dotProduct_self_eq_zero.1 h.symm))
  have hVne : V.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, convexHull_empty] at hp
    exact hp
  obtain ⟨r0, hr0, hmin⟩ := Set.exists_min_image V (fun r => d ⬝ᵥ r) hV hVne
  obtain ⟨r1, hr1, hmax⟩ := Set.exists_max_image V (fun r => d ⬝ᵥ r) hV hVne
  obtain ⟨t0, ht0⟩ := hline r0 hr0
  obtain ⟨t1, ht1⟩ := hline r1 hr1
  have par : ∀ r t, r - q = t • d → d ⬝ᵥ r = d ⬝ᵥ q + t * (d ⬝ᵥ d) := by
    intro r t h
    have : r = q + t • d := by rw [← h]; abel
    rw [this, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have sub : V ⊆ segment ℝ r0 r1 := by
    intro r hr
    obtain ⟨t, ht⟩ := hline r hr
    have e0 := par r0 t0 ht0
    have e1 := par r1 t1 ht1
    have et := par r t ht
    have l0 : t0 ≤ t := by
      have := hmin r hr
      rw [e0, et] at this; nlinarith
    have l1 : t ≤ t1 := by
      have := hmax r hr
      rw [e1, et] at this; nlinarith
    have q0 : r0 = q + t0 • d := by rw [← ht0]; abel
    have q1 : r1 = q + t1 • d := by rw [← ht1]; abel
    have qr : r = q + t • d := by rw [← ht]; abel
    rcases eq_or_lt_of_le (l0.trans l1) with heq | hlt
    · have : t = t0 := by linarith
      rw [qr, this, ← q0]; exact left_mem_segment ℝ _ _
    · refine ⟨(t1 - t) / (t1 - t0), (t - t0) / (t1 - t0), div_nonneg (by linarith) (by linarith),
        div_nonneg (by linarith) (by linarith), by field_simp; ring, ?_⟩
      rw [q0, q1, qr]
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  refine ⟨r0, r1, ?_, ?_⟩
  · intro h01
    rw [h01, segment_same] at sub
    have hsub := convexHull_min sub (convex_singleton (𝕜 := ℝ) r1)
    rw [Set.mem_singleton_iff.1 (hsub hp), Set.mem_singleton_iff.1 (hsub hq)] at hpq
    exact hpq rfl
  · exact Set.Subset.antisymm (convexHull_min sub (convex_segment r0 r1))
      ((convex_convexHull ℝ V).segment_subset (subset_convexHull ℝ V hr0) (subset_convexHull ℝ V hr1))

/-- **constancy on the open cones forces convexity or concavity** -/
theorem const_imp (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v)
    (a : (Fin (m+1) ≃ S) → ℝ)
    (ha : ∀ σ, ∀ φ ∈ rkS σ, φ ∉ Cr (Cset (choquet v)) →
      att (Cset (choquet v)) (choquet v) φ = a σ) :
    SupMod v ∨ SubMod v := by
  have h := choquet_IB e hv
  by_cases nt : (Cset (choquet v)).Nontrivial
  · by_cases hdim : ∃ p ∈ Cset (choquet v), ∃ q ∈ Cset (choquet v), ∃ r ∈ Cset (choquet v),
        LinearIndependent ℝ ![p - q, r - q]
    · have ha' : ∀ σ, ∀ φ ∈ interior (rk σ), φ ∉ Cr (Cset (choquet v)) →
          choquet v φ = Imm (a σ) (Cset (choquet v)) φ :=
        fun σ φ hφ hcr => Imm_of_att (ha σ φ (interior_rk σ hφ) hcr) hcr
      rcases cones_rank h e hdim a ha' with hmax | hmin
      · right
        refine submod_of_sub e hv (fun φ ψ => ?_)
        rw [hmax, hmax, hmax]
        exact supp_add_le h.C_compact h.C_ne φ ψ
      · left
        refine supmod_of_super e hv (fun φ ψ => ?_)
        rw [hmin, hmin, hmin, neg_add]
        linarith [supp_add_le h.C_compact h.C_ne (-φ) (-ψ)]
    · obtain ⟨p, hp, q, hq, hpq⟩ := nt
      have hline : ∀ r ∈ Marg v m, ∃ t : ℝ, r - q = t • (p - q) := by
        intro r hr
        have hrC : r ∈ Cset (choquet v) := by
          rw [Cset_choquet e hv]; exact subset_convexHull ℝ _ hr
        exact collinear_of_not_li (sub_ne_zero.2 hpq)
          (fun hli => hdim ⟨p, hp, q, hq, r, hrC, hli⟩)
      rw [Cset_choquet e hv] at hp hq
      obtain ⟨p0, p1, hne, hseg⟩ := hull_line (Marg_finite v m) hp hq hpq hline
      rcases dim_segment h p0 p1 hne (by rw [Cset_choquet e hv, hseg]) with hmin | hmax
      · left
        refine supmod_of_super e hv (fun φ ψ => ?_)
        rw [hmin, hmin, hmin, dotProduct_add, dotProduct_add]
        simp only [min_def]
        split_ifs <;> linarith
      · right
        refine submod_of_sub e hv (fun φ ψ => ?_)
        rw [hmax, hmax, hmax, dotProduct_add, dotProduct_add]
        simp only [max_def]
        split_ifs <;> linarith
  · left
    obtain ⟨p, hp⟩ := h.C_ne
    exact additive_supmod (additive_of_singleton e hv p
      ((Set.not_nontrivial_iff.1 nt).eq_singleton_of_mem hp))

/-- the iff of (ii) -/
theorem const_iff (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) :
    (∃ a : (Fin (m+1) ≃ S) → ℝ, ∀ σ, ∀ φ ∈ rkS σ, φ ∉ Cr (Cset (choquet v)) →
        att (Cset (choquet v)) (choquet v) φ = a σ) ↔ (SupMod v ∨ SubMod v) := by
  constructor
  · rintro ⟨a, ha⟩; exact const_imp e hv a ha
  · rintro (hs | hs)
    · exact ⟨fun _ => 1, fun σ φ _ hcr => convex_att e hv hs φ hcr⟩
    · exact ⟨fun _ => 0, fun σ φ _ _ => concave_att e hv hs φ⟩

/-- **`amb:thm:cones` (ii)** -/
theorem cones_ii (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) :
    -- the revealed set is the convex hull of the marginal vectors
    Cset (choquet v) = convexHull ℝ (Marg v m) ∧
    -- the attitude is constant on each open ranking cone iff `v` is convex or concave
    ((∃ a : (Fin (m+1) ≃ S) → ℝ, ∀ σ, ∀ φ ∈ rkS σ, φ ∉ Cr (Cset (choquet v)) →
        att (Cset (choquet v)) (choquet v) φ = a σ) ↔ (SupMod v ∨ SubMod v)) ∧
    -- convex and not additive: `a_C ≡ 1` on its (nonempty) domain
    (SupMod v → ¬ Additive v → (∃ φ, φ ∉ Cr (Cset (choquet v))) ∧
        ∀ φ, φ ∉ Cr (Cset (choquet v)) → att (Cset (choquet v)) (choquet v) φ = 1) ∧
    -- concave and not additive: `a_C ≡ 0` on its (nonempty) domain
    (SubMod v → ¬ Additive v → (∃ φ, φ ∉ Cr (Cset (choquet v))) ∧
        ∀ φ, φ ∉ Cr (Cset (choquet v)) → att (Cset (choquet v)) (choquet v) φ = 0) := by
  refine ⟨Cset_choquet e hv, const_iff e hv, fun hs hna => ⟨(not_additive_iff e hv).2.1 hna,
    fun φ hcr => convex_att e hv hs φ hcr⟩, fun hs hna => ⟨(not_additive_iff e hv).2.1 hna,
    fun φ _ => concave_att e hv hs φ⟩⟩

/-- the stronger identities behind the attitude values -/
theorem cones_ii_minmax (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) :
    (SupMod v → ∀ φ, choquet v φ = -supp (Cset (choquet v)) (-φ)) ∧
    (SubMod v → ∀ φ, choquet v φ = supp (Cset (choquet v)) φ) :=
  ⟨fun hs => convex_min e hv hs, fun hs => concave_max e hv hs⟩

end AmbCEU

#print axioms AmbCEU.cones_ii
#print axioms AmbCEU.cones_ii_minmax
#print axioms AmbCEU.Cset_choquet
#print axioms AmbCEU.const_iff
#print axioms AmbCEU.const_imp
#print axioms AmbCEU.not_additive_iff
#print axioms AmbCEU.choquet_rk
#print axioms AmbCEU.choquet_IB
