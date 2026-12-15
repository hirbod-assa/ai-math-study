
namespace AggHetero
open LPC.Choquet Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {m n : ℕ}

/-- `u` is affine on the convex set `L` of lotteries -/
def AffOn (L : Set E) (u : E → ℝ) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → u (t • p + (1 - t) • q) = t * u p + (1 - t) * u q

/-- the set `conv(f(S) ∪ g(S))` -/
def D (f g : Fin m → E) : Set E := convexHull ℝ (Set.range f ∪ Set.range g)

/-- all individuals induce the same weak order on the lotteries in `conv(f(S) ∪ g(S))` -/
def CommonTaste (u : Fin n → E → ℝ) (f g : Fin m → E) : Prop :=
  ∀ i j, ∀ p ∈ D f g, ∀ q ∈ D f g, (u i p ≤ u i q ↔ u j p ≤ u j q)

/-- Common-Taste Pareto Dominance -/
def CTPD (L : Set E) (u0 : E → ℝ) (u : Fin n → E → ℝ) (v0 : Finset (Fin m) → ℝ)
    (v : Fin n → Finset (Fin m) → ℝ) : Prop :=
  ∀ f g : Fin m → E, (∀ s, f s ∈ L) → (∀ s, g s ∈ L) → CommonTaste u f g →
    (∀ i, choquet (v i) (u i ∘ g) ≤ choquet (v i) (u i ∘ f)) →
      choquet v0 (u0 ∘ g) ≤ choquet v0 (u0 ∘ f)

/-- the criterion of Theorem E -/
def Crit (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) : Prop :=
  ∀ σ τ : Equiv.Perm (Fin m), ∃ lam ∈ Delta n,
    (∀ B ∈ chain σ, vmix lam v B ≤ v0 B) ∧ (∀ B ∈ chain τ, v0 B ≤ vmix lam v B)

lemma crit_iff_real (hm : 2 ≤ m) (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) :
    Crit v0 v ↔ ∀ x y : Fin m → ℝ, (∀ i, choquet (v i) y ≤ choquet (v i) x) →
      choquet v0 y ≤ choquet v0 x := by
  have hu : (interior (Set.range (id : ℝ → ℝ))).Nonempty := by
    rw [Set.range_id, interior_univ]; exact Set.univ_nonempty
  rw [← FP_iff_real hm id hu]
  exact (theoremE hm id hu v0 v).symm

lemma choquet_const (hm : 0 < m) (v : Finset (Fin m) → ℝ) (c : ℝ) :
    choquet v (fun _ => c) = c := by
  have := choquet_affine hm v (fun _ => 0) (a := 0) le_rfl c
  simpa using this

/-- a point of `conv(f(S) ∪ g(S))` lies in `L` -/
lemma D_sub {L : Set E} (hL : Convex ℝ L) {f g : Fin m → E} (hf : ∀ s, f s ∈ L)
    (hg : ∀ s, g s ∈ L) : D f g ⊆ L := by
  apply convexHull_min _ hL
  rintro x (⟨s, rfl⟩ | ⟨s, rfl⟩)
  exacts [hf s, hg s]

/-- affine functions with the same weak order on a convex set are increasing affine transforms
of one of them -/
lemma same_order {C : Set E} (hC : Convex ℝ C) {w z : E → ℝ} (hw : AffOn C w) (hz : AffOn C z)
    (hord : ∀ p ∈ C, ∀ q ∈ C, (w p ≤ w q ↔ z p ≤ z q))
    {p q : E} (hp : p ∈ C) (hq : q ∈ C) (hpq : w q < w p) :
    ∃ α β : ℝ, 0 < α ∧ ∀ r ∈ C, z r = α * w r + β := by
  have heq : ∀ a ∈ C, ∀ b ∈ C, w a = w b → z a = z b := by
    intro a ha b hb h
    exact le_antisymm ((hord a ha b hb).mp h.le) ((hord b hb a ha).mp h.ge)
  have hzpq : z q < z p := by
    have := mt (hord p hp q hq).mpr
    exact not_le.mp (this (not_le.mpr hpq))
  have hd : 0 < w p - w q := sub_pos.mpr hpq
  have comb : ∀ a ∈ C, ∀ b ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • a + (1 - t) • b ∈ C :=
    fun a ha b hb t t0 t1 => hC ha hb t0 (by linarith) (by ring)
  have key : ∀ r ∈ C, z r = z q + (w r - w q) / (w p - w q) * (z p - z q) := by
    intro r hr
    set t := (w r - w q) / (w p - w q) with ht
    have htw : t * (w p - w q) = w r - w q := by rw [ht]; field_simp
    rcases lt_or_ge t 0 with t0 | t0
    · have h1t : 0 < 1 - t := by linarith
      set l := 1 / (1 - t) with hl
      have l0 : 0 ≤ l := by rw [hl]; positivity
      have l1 : l ≤ 1 := by rw [hl, div_le_one h1t]; linarith
      have hlt : l * (1 - t) = 1 := by rw [hl]; field_simp
      have hm := comb r hr p hp l l0 l1
      have : w (l • r + (1 - l) • p) = w q := by
        rw [hw r hr p hp l l0 l1]
        linear_combination (w q - w p) * hlt - l * htw
      have := heq _ hm q hq this
      rw [hz r hr p hp l l0 l1] at this
      linear_combination (1 - t) * this - (z r - z p) * hlt
    rcases le_or_gt t 1 with t1 | t1
    · have hm := comb p hp q hq t t0 t1
      have : w (t • p + (1 - t) • q) = w r := by
        rw [hw p hp q hq t t0 t1]; linear_combination htw
      have := heq _ hm r hr this
      rw [hz p hp q hq t t0 t1] at this
      linear_combination -this
    · have tpos : 0 < t := by linarith
      set l := 1 / t with hl
      have l0 : 0 ≤ l := by rw [hl]; positivity
      have l1 : l ≤ 1 := by rw [hl, div_le_one tpos]; linarith
      have hlt : l * t = 1 := by rw [hl]; field_simp
      have hm := comb r hr q hq l l0 l1
      have : w (l • r + (1 - l) • q) = w p := by
        rw [hw r hr q hq l l0 l1]
        linear_combination (w p - w q) * hlt - l * htw
      have := heq _ hm p hp this
      rw [hz r hr q hq l l0 l1] at this
      linear_combination t * this - (z r - z q) * hlt
  refine ⟨(z p - z q) / (w p - w q), z q - (z p - z q) / (w p - w q) * w q,
    div_pos (sub_pos.mpr hzpq) hd, fun r hr => ?_⟩
  rw [key r hr]; field_simp; ring

/-- sufficiency of the criterion -/
theorem hetero_suff (hm : 2 ≤ m) {L : Set E} (hL : Convex ℝ L) (u0 : E → ℝ) (u : Fin n → E → ℝ)
    (hu : ∀ i, AffOn L (u i)) (θ : Fin n → ℝ) (γ : ℝ) (hθ : ∀ i, 0 ≤ θ i) (hθ0 : θ ≠ 0)
    (h5 : ∀ p ∈ L, u0 p = ∑ i, θ i * u i p + γ)
    (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) (hc : Crit v0 v) :
    CTPD L u0 u v0 v := by
  intro f g hf hg hct hdom
  have hm0 : 0 < m := by omega
  have hDL := D_sub hL hf hg
  have hfD : ∀ s, f s ∈ D f g := fun s => subset_convexHull ℝ _ (Or.inl ⟨s, rfl⟩)
  have hgD : ∀ s, g s ∈ D f g := fun s => subset_convexHull ℝ _ (Or.inr ⟨s, rfl⟩)
  have haff : ∀ i, AffOn (D f g) (u i) := fun i p hp q hq => hu i p (hDL hp) q (hDL hq)
  by_cases hex : ∃ i0, ∃ p ∈ D f g, ∃ q ∈ D f g, u i0 q < u i0 p
  · obtain ⟨i0, p, hp, q, hq, hpq⟩ := hex
    set w := u i0 with hwdef
    have H : ∀ i, ∃ α β : ℝ, 0 < α ∧ ∀ r ∈ D f g, u i r = α * w r + β := fun i =>
      same_order (convex_convexHull ℝ _) (haff i0) (haff i) (fun a ha b hb => hct i0 i a ha b hb)
        hp hq hpq
    choose α β hα hrep using H
    have rep : ∀ (h : Fin m → E), (∀ s, h s ∈ D f g) → ∀ i,
        choquet (v i) (u i ∘ h) = α i * choquet (v i) (w ∘ h) + β i := by
      intro h hh i
      rw [← choquet_affine hm0 (v i) (w ∘ h) (hα i).le (β i)]
      congr 1; funext s; exact hrep i _ (hh s)
    have R := (crit_iff_real hm v0 v).mp hc (w ∘ f) (w ∘ g) (fun i => by
      have := hdom i
      rw [rep g hgD i, rep f hfD i] at this
      exact le_of_mul_le_mul_left (by linarith) (hα i))
    set A := ∑ i, θ i * α i with hA
    set B := ∑ i, θ i * β i + γ with hB
    have hA0 : 0 ≤ A := sum_nonneg (fun i _ => mul_nonneg (hθ i) (hα i).le)
    have rep0 : ∀ (h : Fin m → E), (∀ s, h s ∈ D f g) →
        choquet v0 (u0 ∘ h) = A * choquet v0 (w ∘ h) + B := by
      intro h hh
      rw [← choquet_affine hm0 v0 (w ∘ h) hA0 B]
      congr 1; funext s
      show u0 (h s) = A * w (h s) + B
      rw [h5 _ (hDL (hh s)), hA, hB, sum_mul, ← add_assoc, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl (fun i _ => by rw [hrep i _ (hh s)]; ring)
    rw [rep0 g hgD, rep0 f hfD]
    have := mul_le_mul_of_nonneg_left R hA0
    linarith
  · push Not at hex
    have p0 : f ⟨0, hm0⟩ ∈ D f g := hfD _
    have hconst : ∀ p ∈ D f g, u0 p = u0 (f ⟨0, hm0⟩) := by
      intro p hp
      rw [h5 p (hDL hp), h5 _ (hDL p0)]
      congr 1
      exact sum_congr rfl (fun i _ => by
        rw [le_antisymm (hex i _ p0 p hp) (hex i p hp _ p0)])
    have e : ∀ (h : Fin m → E), (∀ s, h s ∈ D f g) → u0 ∘ h = fun _ => u0 (f ⟨0, hm0⟩) :=
      fun h hh => funext (fun s => hconst _ (hh s))
    rw [e g hgD, e f hfD]

/-- necessity of the criterion under (RMA) and (5) -/
theorem hetero_nec (hm : 2 ≤ m) {L : Set E} (hL : Convex ℝ L) (u0 : E → ℝ) (u : Fin n → E → ℝ)
    (hu : ∀ i, AffOn L (u i)) (hu0 : AffOn L u0)
    (hRMA : ∃ p ∈ L, ∃ q ∈ L, ∀ i, u i q < u i p)
    (θ : Fin n → ℝ) (γ : ℝ) (hθ : ∀ i, 0 ≤ θ i) (hθ0 : θ ≠ 0)
    (h5 : ∀ p ∈ L, u0 p = ∑ i, θ i * u i p + γ)
    (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) (hC : CTPD L u0 u v0 v) :
    Crit v0 v := by
  have hm0 : 0 < m := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := hRMA
  have hpq0 : u0 q < u0 p := by
    rw [h5 p hp, h5 q hq]
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hθ0
    have : ∑ i, θ i * u i q < ∑ i, θ i * u i p :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hpq i).le (hθ i))
        ⟨i0, mem_univ _, mul_lt_mul_of_pos_left (hpq i0) (lt_of_le_of_ne (hθ i0) (Ne.symm hi0))⟩
    linarith
  set act : (Fin m → ℝ) → Fin m → E := fun x s => x s • p + (1 - x s) • q with hact
  have inL : ∀ x : Fin m → ℝ, (∀ s, 0 ≤ x s ∧ x s ≤ 1) → ∀ s, act x s ∈ L :=
    fun x hx s => hL hp hq (hx s).1 (by linarith [(hx s).2]) (by ring)
  have val : ∀ (z : E → ℝ), AffOn L z → ∀ x : Fin m → ℝ, (∀ s, 0 ≤ x s ∧ x s ≤ 1) →
      z q ≤ z p → ∀ w : Finset (Fin m) → ℝ,
      choquet w (z ∘ act x) = (z p - z q) * choquet w x + z q := by
    intro z hz x hx hle w
    rw [← choquet_affine hm0 w x (sub_nonneg.mpr hle) (z q)]
    congr 1; funext s
    show z (x s • p + (1 - x s) • q) = _
    rw [hz p hp q hq _ (hx s).1 (hx s).2]; ring
  have unit : ∀ x y : Fin m → ℝ, (∀ s, 0 ≤ x s ∧ x s ≤ 1) → (∀ s, 0 ≤ y s ∧ y s ≤ 1) →
      (∀ i, choquet (v i) y ≤ choquet (v i) x) → choquet v0 y ≤ choquet v0 x := by
    intro x y hx hy hxy
    set seg : Set E := {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = t • p + (1 - t) • q} with hseg
    have segc : Convex ℝ seg := by
      rintro a ⟨s, s0, s1, rfl⟩ b ⟨t, t0, t1, rfl⟩ c d c0 d0 cd
      have d1 : d = 1 - c := by linarith
      refine ⟨c * s + d * t, by positivity, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left s1 c0
        have := mul_le_mul_of_nonneg_left t1 d0
        linarith
      · subst d1; module
    have DS : D (act x) (act y) ⊆ seg := by
      apply convexHull_min _ segc
      rintro r (⟨s, rfl⟩ | ⟨s, rfl⟩)
      exacts [⟨x s, (hx s).1, (hx s).2, rfl⟩, ⟨y s, (hy s).1, (hy s).2, rfl⟩]
    have ct : CommonTaste u (act x) (act y) := by
      intro i j a ha b hb
      obtain ⟨s, s0, s1, rfl⟩ := DS ha
      obtain ⟨t, t0, t1, rfl⟩ := DS hb
      have key : ∀ k, (u k (s • p + (1 - s) • q) ≤ u k (t • p + (1 - t) • q) ↔ s ≤ t) := by
        intro k
        rw [hu k p hp q hq s s0 s1, hu k p hp q hq t t0 t1]
        have e : t * u k p + (1 - t) * u k q - (s * u k p + (1 - s) * u k q)
            = (t - s) * (u k p - u k q) := by ring
        rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_right (sub_pos.mpr (hpq k)), sub_nonneg]
      rw [key i, key j]
    have := hC (act x) (act y) (inL x hx) (inL y hy) ct (fun i => by
      rw [val (u i) (hu i) y hy (hpq i).le, val (u i) (hu i) x hx (hpq i).le]
      have := mul_le_mul_of_nonneg_left (hxy i) (sub_nonneg.mpr (hpq i).le)
      linarith)
    rw [val u0 hu0 y hy hpq0.le, val u0 hu0 x hx hpq0.le] at this
    exact le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hpq0)
  rw [crit_iff_real hm]
  intro x y hxy
  set M : ℝ := ∑ s, |x s| + ∑ s, |y s| + 1 with hM
  have Mpos : 0 < M := by
    have : 0 ≤ ∑ s, |x s| := sum_nonneg (fun _ _ => abs_nonneg _)
    have : 0 ≤ ∑ s, |y s| := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  set ε : ℝ := 1 / (2 * M) with hε
  have εpos : 0 < ε := by positivity
  have rng : ∀ z : Fin m → ℝ, (∑ s, |z s| ≤ M) → ∀ s, 0 ≤ ε * z s + 1/2 ∧ ε * z s + 1/2 ≤ 1 := by
    intro z hz s
    have h1 : |z s| ≤ M := le_trans
      (single_le_sum (f := fun s => |z s|) (fun _ _ => abs_nonneg _) (mem_univ s)) hz
    have h2 : |ε * z s| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos εpos]
      calc ε * |z s| ≤ ε * M := mul_le_mul_of_nonneg_left h1 εpos.le
        _ = 1 / 2 := by rw [hε]; field_simp
    have := abs_le.mp h2
    constructor <;> linarith [this.1, this.2]
  have hxM : ∑ s, |x s| ≤ M := by
    have : 0 ≤ ∑ s, |y s| := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hyM : ∑ s, |y s| ≤ M := by
    have : 0 ≤ ∑ s, |x s| := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have := unit _ _ (rng x hxM) (rng y hyM) (fun i => by
    rw [choquet_affine hm0 _ y εpos.le, choquet_affine hm0 _ x εpos.le]
    have := mul_le_mul_of_nonneg_left (hxy i) εpos.le
    linarith)
  rw [choquet_affine hm0 _ y εpos.le, choquet_affine hm0 _ x εpos.le] at this
  exact le_of_mul_le_mul_left (by linarith) εpos

/-- agg:prop:hetero -/
theorem hetero (hm : 2 ≤ m) {L : Set E} (hL : Convex ℝ L) (u0 : E → ℝ) (u : Fin n → E → ℝ)
    (hu : ∀ i, AffOn L (u i)) (hu0 : AffOn L u0)
    (hRMA : ∃ p ∈ L, ∃ q ∈ L, ∀ i, u i q < u i p)
    (h5 : ∃ (θ : Fin n → ℝ) (γ : ℝ), (∀ i, 0 ≤ θ i) ∧ θ ≠ 0 ∧ ∀ p ∈ L, u0 p = ∑ i, θ i * u i p + γ)
    (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ) :
    CTPD L u0 u v0 v ↔ Crit v0 v := by
  obtain ⟨θ, γ, hθ, hθ0, h⟩ := h5
  exact ⟨hetero_nec hm hL u0 u hu hu0 hRMA θ γ hθ hθ0 h v0 v,
    hetero_suff hm hL u0 u hu θ γ hθ hθ0 h v0 v⟩

/-- the sharper statement, with the published implication `CTPD → (5)` as an explicit hypothesis -/
theorem hetero_sharp_conditional (hm : 2 ≤ m) {L : Set E} (hL : Convex ℝ L) (u0 : E → ℝ)
    (u : Fin n → E → ℝ) (hu : ∀ i, AffOn L (u i)) (hu0 : AffOn L u0)
    (hRMA : ∃ p ∈ L, ∃ q ∈ L, ∀ i, u i q < u i p)
    (v0 : Finset (Fin m) → ℝ) (v : Fin n → Finset (Fin m) → ℝ)
    (published : CTPD L u0 u v0 v →
      ∃ (θ : Fin n → ℝ) (γ : ℝ), (∀ i, 0 ≤ θ i) ∧ θ ≠ 0 ∧ ∀ p ∈ L, u0 p = ∑ i, θ i * u i p + γ) :
    CTPD L u0 u v0 v ↔
      (∃ (θ : Fin n → ℝ) (γ : ℝ), (∀ i, 0 ≤ θ i) ∧ θ ≠ 0 ∧ ∀ p ∈ L, u0 p = ∑ i, θ i * u i p + γ) ∧
      Crit v0 v :=
  ⟨fun h => ⟨published h, (hetero hm hL u0 u hu hu0 hRMA (published h) v0 v).mp h⟩,
    fun h => (hetero hm hL u0 u hu hu0 hRMA h.1 v0 v).mpr h.2⟩

end AggHetero

#print axioms AggHetero.hetero
#print axioms AggHetero.hetero_sharp_conditional
