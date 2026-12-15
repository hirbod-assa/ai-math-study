import amb_thm_band

/-!
Claim `amb:thm:band`, second assertion (the pentagon counterexample), part A (infrastructure).
Imports the module `amb_thm_band` (compiled with `lean -o`, root = this folder; see `lib/`), which
holds the band theorem `Amb.band`, `Cset`, `Imm`, `clarke_one/two`, `Kle`, `Ub`.

Statement (document): n = 3, `I = 3/8 min_{C0} + 5/8 max_{C0}`, `C0` the convex hull of
(0,2/3,1/3),(1/6,1/6,2/3),(2/3,1/6,1/6),(5/12,7/12,0),(1/3,2/3,0).  Then the revealed set `C` is the
hexagon with the six vertices `H k` below, the bets are v(1)=v(3)=5/12, v(2)=23/48, v(12)=v(23)=3/4,
v(13)=31/48, and two vertices of `C` are not in `∂U(0)`, so `U ∉ J(C,v)`.

Lean definitions.  `V k` (k : Fin 5) = the five points; `C0 = convexHull V0`; `Ipent = Imm (3/8) C0`
(`Imm a C φ = (1-a) max_C φ - a max_C(-φ) = (1-a) max + a min`, so this is 3/8 min + 5/8 max, as in
the document).  `H k` (k : Fin 6) = the six vertices of the document's hexagon, in 48ths.
Proved here: `Ipent_IB`; `Cset_Ipent : Cset Ipent = conv H6` (via `clarke_one`, `clarke_two`, an exact
determination of which pairs of pentagon vertices are strictly antipodal: eight ordered pairs, six
give the hexagon vertices, two give interior points); the six bets; weak duality `supp_Kle_le`
for the cut polygons `K_A^-`.  Differences from the document: none (the document computed the
hexagon by the same mixture formula).
-/
set_option linter.all false
open Finset Matrix
namespace AmbPent
open Amb

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma dot3 (p φ : Fin 3 → ℝ) : p ⬝ᵥ φ = p 0 * φ 0 + p 1 * φ 1 + p 2 * φ 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma hull_dot_le {V : Finset (S → ℝ)} {φ : S → ℝ} {r : ℝ} (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) :
    ∀ x ∈ convexHull ℝ (V : Set (S → ℝ)), x ⬝ᵥ φ ≤ r := by
  have := convexHull_min (s := (V : Set (S → ℝ))) (t := {x | x ⬝ᵥ φ ≤ r})
    (fun w hw => h w hw) (halfspace_convex φ r)
  exact fun x hx => this hx

lemma hull_ne {V : Finset (S → ℝ)} (ne : V.Nonempty) : (convexHull ℝ (V : Set (S → ℝ))).Nonempty :=
  (convexHull_nonempty_iff).2 (by exact_mod_cast ne)

lemma supp_hull_le' {V : Finset (S → ℝ)} (ne : V.Nonempty) {φ : S → ℝ} {r : ℝ}
    (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) : supp (convexHull ℝ (V : Set (S → ℝ))) φ ≤ r :=
  supp_le (hull_ne ne) (hull_dot_le h)

lemma supp_hull_eq {V : Finset (S → ℝ)} {φ : S → ℝ} {r : ℝ} {w0 : S → ℝ} (hw0 : w0 ∈ V)
    (h0 : w0 ⬝ᵥ φ = r) (h : ∀ w ∈ V, w ⬝ᵥ φ ≤ r) : supp (convexHull ℝ (V : Set (S → ℝ))) φ = r := by
  refine le_antisymm (supp_hull_le' ⟨w0, hw0⟩ h) ?_
  rw [← h0]
  exact le_supp (V.finite_toSet.isCompact_convexHull ℝ) (subset_convexHull ℝ _ hw0) φ

lemma umax_of_strict (V : Finset (S → ℝ)) (φ p : S → ℝ) (hp : p ∈ V)
    (h : ∀ w ∈ V, w ≠ p → w ⬝ᵥ φ < p ⬝ᵥ φ) : UMax (convexHull ℝ (V : Set (S → ℝ))) φ p := by
  have le : ∀ w ∈ V, w ⬝ᵥ φ ≤ p ⬝ᵥ φ := fun w hw => by
    by_cases e : w = p
    · rw [e]
    · exact (h w hw e).le
  have sp : supp (convexHull ℝ (V : Set (S → ℝ))) φ = p ⬝ᵥ φ := supp_hull_eq hp rfl le
  refine ⟨subset_convexHull ℝ _ hp, sp.symm, fun q hq hqs => ?_⟩
  rw [sp] at hqs
  have cv : Convex ℝ {x : S → ℝ | x ⬝ᵥ φ < p ⬝ᵥ φ ∨ x = p} := by
    intro x hx y hy a b ha hb hab
    have key : ∀ (x y : S → ℝ), x ⬝ᵥ φ < p ⬝ᵥ φ ∨ x = p → y ⬝ᵥ φ < p ⬝ᵥ φ ∨ y = p →
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a • x + b • y) ⬝ᵥ φ < p ⬝ᵥ φ ∨ a • x + b • y = p := by
      intro x y hx hy a b ha hb hab
      have hc : a * (p ⬝ᵥ φ) + b * (p ⬝ᵥ φ) = p ⬝ᵥ φ := by rw [← add_mul, hab, one_mul]
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · left
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
        simp only [smul_eq_mul]
        rcases ha.eq_or_lt with h0 | h0
        · subst h0
          have : b = 1 := by linarith
          subst this; simpa using hy
        · nlinarith [mul_pos h0 (sub_pos.2 hx), mul_nonneg hb (sub_pos.2 hy).le]
      · rcases ha.eq_or_lt with h0 | h0
        · subst h0
          have : b = 1 := by linarith
          subst this; right; simp
        · left
          rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
          simp only [smul_eq_mul]
          nlinarith [mul_pos h0 (sub_pos.2 hx)]
      · rcases hb.eq_or_lt with h0 | h0
        · subst h0
          have : a = 1 := by linarith
          subst this; right; simp
        · left
          rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
          simp only [smul_eq_mul]
          nlinarith [mul_pos h0 (sub_pos.2 hy)]
      · right
        rw [← add_smul, hab, one_smul]
    exact key x y hx hy a b ha hb hab
  have sub := convexHull_min (s := (V : Set (S → ℝ))) (t := {x : S → ℝ | x ⬝ᵥ φ < p ⬝ᵥ φ ∨ x = p})
    (fun w hw => by
      by_cases e : w = p
      · exact Or.inr e
      · exact Or.inl (h w hw e)) cv hq
  rcases sub with s | s
  · exact absurd hqs (ne_of_lt s)
  · exact s

lemma strict_of_umax (V : Finset (S → ℝ)) (φ p : S → ℝ)
    (u : UMax (convexHull ℝ (V : Set (S → ℝ))) φ p) :
    ∀ w ∈ V, w ≠ p → w ⬝ᵥ φ < p ⬝ᵥ φ := by
  obtain ⟨pC, pv, uniq⟩ := u
  intro w hw hne
  have wC : w ∈ convexHull ℝ (V : Set (S → ℝ)) := subset_convexHull ℝ _ hw
  have le := le_supp (V.finite_toSet.isCompact_convexHull ℝ) wC φ
  refine lt_of_le_of_ne (pv ▸ le) (fun e => hne (uniq w wC (e.trans pv)))


/-! ### the pentagon -/
noncomputable section

def cx : Fin 5 → ℝ := ![0, 1/6, 2/3, 5/12, 1/3]
def cy : Fin 5 → ℝ := ![2/3, 1/6, 1/6, 7/12, 2/3]
def cz : Fin 5 → ℝ := ![1/3, 2/3, 1/6, 0, 0]
def V (k : Fin 5) : Fin 3 → ℝ := ![cx k, cy k, cz k]
def V0 : Finset (Fin 3 → ℝ) := Finset.univ.image V

def hx : Fin 6 → ℝ := ![11/48, 17/48, 23/48, 20/48, 13/48, 12/48]
def hy : Fin 6 → ℝ := ![17/48, 8/48, 8/48, 17/48, 23/48, 23/48]
def hz : Fin 6 → ℝ := ![20/48, 23/48, 17/48, 11/48, 12/48, 13/48]
def H (k : Fin 6) : Fin 3 → ℝ := ![hx k, hy k, hz k]
def H6 : Finset (Fin 3 → ℝ) := Finset.univ.image H

lemma V_inj {i j : Fin 5} (h : V i = V j) : i = j := by
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  simp only [V] at a b c
  fin_cases i <;> fin_cases j <;> simp [cx, cy, cz] at a b c ⊢ <;> first | done | (norm_num at a; done) | (norm_num at b; done) | (norm_num at c; done)

lemma mem_V0 {w : Fin 3 → ℝ} : w ∈ V0 ↔ ∃ k, V k = w := by simp [V0]

lemma V_mem (k : Fin 5) : V k ∈ V0 := mem_V0.2 ⟨k, rfl⟩

lemma anti_ineq {i j : Fin 5} (h : Antipodal V0 (V i) (V j)) :
    ∃ φ : Fin 3 → ℝ, ∀ k : Fin 5, (k = i ∨ (V i) ⬝ᵥ φ < V k ⬝ᵥ φ) ∧
      (k = j ∨ V k ⬝ᵥ φ < V j ⬝ᵥ φ) := by
  obtain ⟨_, _, φ, u1, u2⟩ := h
  refine ⟨φ, fun k => ⟨?_, ?_⟩⟩
  · by_cases e : k = i
    · exact Or.inl e
    · right
      have := strict_of_umax V0 (-φ) (V i) u1 (V k) (V_mem k) (fun h => e (V_inj h))
      rw [dotProduct_neg, dotProduct_neg] at this
      linarith
  · by_cases e : k = j
    · exact Or.inl e
    · right
      exact strict_of_umax V0 φ (V j) u2 (V k) (V_mem k) (fun h => e (V_inj h))

lemma anti_of_ineq {i j : Fin 5} (φ : Fin 3 → ℝ)
    (h : ∀ k : Fin 5, (k = i ∨ (V i) ⬝ᵥ φ < V k ⬝ᵥ φ) ∧ (k = j ∨ V k ⬝ᵥ φ < V j ⬝ᵥ φ)) :
    Antipodal V0 (V i) (V j) := by
  refine ⟨V_mem i, V_mem j, φ, ?_, ?_⟩
  · refine umax_of_strict V0 (-φ) (V i) (V_mem i) (fun w hw hne => ?_)
    obtain ⟨k, rfl⟩ := mem_V0.1 hw
    rcases (h k).1 with e | e
    · exact absurd (by rw [e]) hne
    · rw [dotProduct_neg, dotProduct_neg]; linarith
  · refine umax_of_strict V0 φ (V j) (V_mem j) (fun w hw hne => ?_)
    obtain ⟨k, rfl⟩ := mem_V0.1 hw
    rcases (h k).2 with e | e
    · exact absurd (by rw [e]) hne
    · exact e


lemma memH (k : Fin 6) : H k ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) :=
  subset_convexHull ℝ _ (by simp [H6])

lemma comb3 (w : Fin 6 → ℝ) (x : Fin 3 → ℝ) (h0 : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1)
    (hx : x = ∑ k, w k • H k) : x ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  rw [hx]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => h0 k) h1 (fun k _ => memH k)

lemma e02 : (3/8:ℝ) • V 0 + (5/8:ℝ) • V 2 = H 3 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e12 : (3/8:ℝ) • V 1 + (5/8:ℝ) • V 2 = H 2 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e14 : (3/8:ℝ) • V 1 + (5/8:ℝ) • V 4 = H 4 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e20 : (3/8:ℝ) • V 2 + (5/8:ℝ) • V 0 = H 5 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e21 : (3/8:ℝ) • V 2 + (5/8:ℝ) • V 1 = H 1 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num
lemma e41 : (3/8:ℝ) • V 4 + (5/8:ℝ) • V 1 = H 0 := by
  funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num

lemma m13 : (3/8:ℝ) • V 1 + (5/8:ℝ) • V 3 ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  refine comb3 ![5/108, 0, 0, 10/27, 7/12, 0] _ ?_ ?_ ?_
  · intro k; fin_cases k <;> simp <;> norm_num
  · simp [Fin.sum_univ_succ]; norm_num
  · funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz, Fin.sum_univ_succ] <;> norm_num

lemma m31 : (3/8:ℝ) • V 3 + (5/8:ℝ) • V 1 ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  refine comb3 ![5/6, 1/12, 1/12, 0, 0, 0] _ ?_ ?_ ?_
  · intro k; fin_cases k <;> simp <;> norm_num
  · simp [Fin.sum_univ_succ]; norm_num
  · funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz, Fin.sum_univ_succ] <;> norm_num

set_option maxHeartbeats 2000000 in
lemma mix_mem (i j : Fin 5) (h : Antipodal V0 (V i) (V j)) :
    (3/8:ℝ) • V i + (5/8:ℝ) • V j ∈ convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso
       obtain ⟨φ, hφ⟩ := anti_ineq h
       have h0 := hφ 0; have h1 := hφ 1; have h2 := hφ 2; have h3 := hφ 3; have h4 := hφ 4
       simp [V, cx, cy, cz, dot3] at h0 h1 h2 h3 h4
       casesm* _ ∧ _
       linarith)
    | (rw [e02]; exact memH _)
    | (rw [e12]; exact memH _)
    | (rw [e14]; exact memH _)
    | (rw [e20]; exact memH _)
    | (rw [e21]; exact memH _)
    | (rw [e41]; exact memH _)
    | exact m13
    | exact m31


lemma V_std (k : Fin 5) : V k ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun t => ?_, ?_⟩
  · fin_cases t <;> fin_cases k <;> simp [V, cx, cy, cz] <;> norm_num
  · fin_cases k <;> simp [V, cx, cy, cz, Fin.sum_univ_succ] <;> norm_num

def C0 : Set (Fin 3 → ℝ) := convexHull ℝ (V0 : Set (Fin 3 → ℝ))

lemma C0_sub : C0 ⊆ stdSimplex ℝ (Fin 3) :=
  convexHull_min (fun w hw => by
    obtain ⟨k, rfl⟩ := mem_V0.1 hw; exact V_std k) (convex_stdSimplex ℝ _)
lemma C0_cpt : IsCompact C0 := V0.finite_toSet.isCompact_convexHull ℝ
lemma C0_conv : Convex ℝ C0 := convex_convexHull ℝ _
lemma C0_ne : C0.Nonempty := hull_ne ⟨V 0, V_mem 0⟩

/-- the pentagon functional `I = 3/8 min_{C0} + 5/8 max_{C0}` -/
def Ipent : (Fin 3 → ℝ) → ℝ := Imm (3/8) C0

lemma Ipent_IB : IB Ipent := Imm_IB C0_cpt C0_ne C0_sub (3/8) (by norm_num) (by norm_num)

lemma Ipent_eq (φ : Fin 3 → ℝ) (i j : Fin 5) (hi : ∀ k, V k ⬝ᵥ φ ≤ V i ⬝ᵥ φ)
    (hj : ∀ k, V j ⬝ᵥ φ ≤ V k ⬝ᵥ φ) :
    Ipent φ = 5/8 * (V i ⬝ᵥ φ) + 3/8 * (V j ⬝ᵥ φ) := by
  have s1 : supp C0 φ = V i ⬝ᵥ φ :=
    supp_hull_eq (V_mem i) rfl (fun w hw => by obtain ⟨k, rfl⟩ := mem_V0.1 hw; exact hi k)
  have s2 : supp C0 (-φ) = -(V j ⬝ᵥ φ) :=
    supp_hull_eq (V_mem j) (by rw [dotProduct_neg]) (fun w hw => by
      obtain ⟨k, rfl⟩ := mem_V0.1 hw; rw [dotProduct_neg]; linarith [hj k])
  unfold Ipent Imm
  rw [s1, s2]; ring

lemma antiP (i j : Fin 5) (φ : Fin 3 → ℝ)
    (h : ∀ k : Fin 5, (k = i ∨ (V i) ⬝ᵥ φ < V k ⬝ᵥ φ) ∧ (k = j ∨ V k ⬝ᵥ φ < V j ⬝ᵥ φ)) :
    Antipodal V0 (V i) (V j) := anti_of_ineq φ h

lemma H_mem_set (k : Fin 6) : ∃ i j : Fin 5, Antipodal V0 (V i) (V j) ∧
    H k = (3/8:ℝ) • V i + (5/8:ℝ) • V j := by
  fin_cases k
  · exact ⟨4, 1, antiP 4 1 ![3/5, -1, 1] (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num), by
      funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num⟩
  · exact ⟨2, 1, antiP 2 1 ![-1, 1/11, 1] (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num), by
      funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num⟩
  · exact ⟨1, 2, antiP 1 2 ![1, -1/11, -1] (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num), by
      funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num⟩
  · exact ⟨0, 2, antiP 0 2 ![1, -1, -1/2] (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num), by
      funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num⟩
  · exact ⟨1, 4, antiP 1 4 ![-3/5, 1, -1] (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num), by
      funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num⟩
  · exact ⟨2, 0, antiP 2 0 ![-1, 1, 1/2] (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num), by
      funext t; fin_cases t <;> simp [V, H, cx, cy, cz, hx, hy, hz] <;> norm_num⟩

/-- the revealed set of the pentagon functional is the hexagon `conv H6` -/
theorem Cset_Ipent : Cset Ipent = convexHull ℝ (H6 : Set (Fin 3 → ℝ)) := by
  have e1 := (clarke_one C0_cpt C0_ne C0_conv C0_sub (3/8) (by norm_num) (by norm_num)).1
  have e2 := clarke_two V0 (3/8)
  change Cset (Imm (3/8) C0) = _
  rw [e1]
  change Da (3/8) (convexHull ℝ (V0 : Set (Fin 3 → ℝ))) = _
  rw [e2]
  apply subset_antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro g ⟨p, q, ⟨pm, qm, φ, u1, u2⟩, rfl⟩
    obtain ⟨i, rfl⟩ := mem_V0.1 pm
    obtain ⟨j, rfl⟩ := mem_V0.1 qm
    have := mix_mem i j ⟨pm, qm, φ, u1, u2⟩
    have e : (1 - 3/8 : ℝ) = 5/8 := by norm_num
    rw [e]; exact this
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro g hg
    obtain ⟨k, rfl⟩ : ∃ k, H k = g := by simpa [H6] using hg
    obtain ⟨i, j, ha, he⟩ := H_mem_set k
    refine subset_convexHull ℝ _ ⟨V i, V j, ha, ?_⟩
    rw [he]; norm_num


/-! ### bets -/
lemma bet0 : Ipent (Amb.one ({0} : Finset (Fin 3))) = 5/12 := by
  have e : Amb.one ({0} : Finset (Fin 3)) = ![1, 0, 0] := by
    funext t; fin_cases t <;> simp [Amb.one]
  rw [e, Ipent_eq _ 2 0 (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)
    (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)]
  simp [V, cx, cy, cz, dot3]; norm_num
lemma bet1 : Ipent (Amb.one ({1} : Finset (Fin 3))) = 23/48 := by
  have e : Amb.one ({1} : Finset (Fin 3)) = ![0, 1, 0] := by
    funext t; fin_cases t <;> simp [Amb.one]
  rw [e, Ipent_eq _ 0 1 (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)
    (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)]
  simp [V, cx, cy, cz, dot3]; norm_num
lemma bet2 : Ipent (Amb.one ({2} : Finset (Fin 3))) = 5/12 := by
  have e : Amb.one ({2} : Finset (Fin 3)) = ![0, 0, 1] := by
    funext t; fin_cases t <;> simp [Amb.one]
  rw [e, Ipent_eq _ 1 3 (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)
    (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)]
  simp [V, cx, cy, cz, dot3]; norm_num
lemma bet01 : Ipent (Amb.one ({0, 1} : Finset (Fin 3))) = 3/4 := by
  have e : Amb.one ({0, 1} : Finset (Fin 3)) = ![1, 1, 0] := by
    funext t; fin_cases t <;> simp [Amb.one]
  rw [e, Ipent_eq _ 3 1 (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)
    (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)]
  simp [V, cx, cy, cz, dot3]; norm_num
lemma bet02 : Ipent (Amb.one ({0, 2} : Finset (Fin 3))) = 31/48 := by
  have e : Amb.one ({0, 2} : Finset (Fin 3)) = ![1, 0, 1] := by
    funext t; fin_cases t <;> simp [Amb.one]
  rw [e, Ipent_eq _ 1 0 (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)
    (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)]
  simp [V, cx, cy, cz, dot3]; norm_num
lemma bet12 : Ipent (Amb.one ({1, 2} : Finset (Fin 3))) = 3/4 := by
  have e : Amb.one ({1, 2} : Finset (Fin 3)) = ![0, 1, 1] := by
    funext t; fin_cases t <;> simp [Amb.one]
  rw [e, Ipent_eq _ 0 2 (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)
    (by intro k; fin_cases k <;> simp [V, cx, cy, cz, dot3] <;> norm_num)]
  simp [V, cx, cy, cz, dot3]; norm_num

lemma hneP : (Amb.Inter (Fin 3)).Nonempty := Inter_ne (by simp)

/-- the upper functional of the band for the pentagon functional -/
def Ubp : (Fin 3 → ℝ) → ℝ := Ub Ipent hneP

lemma mem_Inter {A : Finset (Fin 3)} :
    A ∈ Amb.Inter (Fin 3) ↔ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨ A = {0, 2} ∨ A = {1, 2} := by
  simp only [Amb.Inter, mem_filter, mem_univ, true_and]
  revert A; decide

lemma Ubp_le (A : Finset (Fin 3)) (hA : A ∈ Amb.Inter (Fin 3)) (φ : Fin 3 → ℝ) :
    Ubp φ ≤ supp (Kle Ipent A) φ :=
  inf'_le (fun A => supp (Kle Ipent A) φ) hA

/-- weak duality for the cut polygon `K_A^-` -/
lemma supp_Kle_le (A : Finset (Fin 3)) (t : ℝ) (ht : 0 ≤ t) (φ : Fin 3 → ℝ) (r : ℝ)
    (h : ∀ k : Fin 6, H k ⬝ᵥ φ - t * (H k ⬝ᵥ Amb.one A) + t * Ipent (Amb.one A) ≤ r) :
    supp (Kle Ipent A) φ ≤ r := by
  refine supp_le (Kle_prop Ipent_IB A).2.2.1 (fun p hp => ?_)
  obtain ⟨hp1, hp2⟩ := hp
  rw [Cset_Ipent] at hp1
  have := hull_dot_le (V := H6) (φ := φ - t • Amb.one A) (r := r - t * Ipent (Amb.one A))
    (fun w hw => by
      obtain ⟨k, rfl⟩ : ∃ k, H k = w := by simpa [H6] using hw
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith [h k]) p hp1
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
  have h2 : p ⬝ᵥ Amb.one A ≤ Ipent (Amb.one A) := hp2
  nlinarith [mul_le_mul_of_nonneg_left h2 ht]

end

end AmbPent
