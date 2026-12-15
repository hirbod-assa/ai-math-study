import FanDecomp
import AmbSuff

/-!
# The theorem from the rays: "(i)-(iii) ⇒ AC superadditive" for a fixed `n`, given the Claim

`suff_of_zsign n hz` : if every generator of an extreme ray of a cell of the fan (for this `n`) has
a sum `Z = X + Y` of one sign (the Claim of the proof of `amb:thm:suff`), then for all capacities
`v+, v-` on `Fin n` and `λ > 0`, conditions (i), (ii), (iii) (`LPF.CondA`) imply that
`V = LPF.PT v+ v- λ` is AC superadditive.

Route (the written proof): Lemma GH (`one_sign`, the case of a one-signed sum, through
`LPF.pseudoConvex_AC_superadditive` = Lemma `amb:lem:acv`), additivity of
`F = V(Z) - V(X) - V(Y)` on each cell, the cell decomposition `nonneg_of_rays`, and sorting of an
AC pair into `K`.  The analytic theorem `LPF.suff` and its reduction `LPF.reduce_one_sign` are NOT
used.  `AmbSuff.lean` is a verbatim copy of `LEAN2/amb/amb_thm_suff.lean` (definitions `PT`,
`CondA`, `PseudoConvex`, `conj`, `IsCapacity`, `AntiComonotonic`, `ACSuperadditive`, and lemmas).
-/

set_option linter.all false

open Finset

namespace FanO

variable {n : ℕ}

lemma inK_mono {p : Pt n} (hK : inK p) : ∀ i j : Fin n, i ≤ j → p.1 i ≤ p.1 j ∧ p.2 j ≤ p.2 i := by
  suffices H : ∀ k, ∀ i j : Fin n, j.val = i.val + k → p.1 i ≤ p.1 j ∧ p.2 j ≤ p.2 i by
    intro i j hij; exact H (j.val - i.val) i j (by have : i.val ≤ j.val := hij; omega)
  intro k
  induction k with
  | zero => intro i j h; have : i = j := Fin.ext (by omega); subst this; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro i j h
    have hj : i.val + k + 1 < n := by have := j.isLt; omega
    obtain ⟨a, b⟩ := ih i ⟨i.val + k, by omega⟩ rfl
    obtain ⟨c, d⟩ := hK (i.val + k) hj
    have e : j = ⟨i.val + k + 1, hj⟩ := Fin.ext (by simp; omega)
    subst e
    exact ⟨le_trans a c, le_trans d b⟩

lemma inK_AC {p : Pt n} (hK : inK p) : LPF.AntiComonotonic p.1 p.2 := by
  intro s t
  rcases le_total s t with h | h
  · obtain ⟨a, b⟩ := inK_mono hK s t h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · obtain ⟨a, b⟩ := inK_mono hK t s h
    exact mul_nonneg (by linarith) (by linarith)

lemma sgn_prod {b : Bool} {u v : ℝ} (hu : 0 ≤ sgn b * u) (hv : 0 ≤ sgn b * v) : 0 ≤ u * v := by
  have := mul_nonneg hu hv
  have e : sgn b * u * (sgn b * v) = (sgn b * sgn b) * (u * v) := by ring
  rwa [e, sgn_sq, one_mul] at this

/-- `F = V(Z) - V(X) - V(Y)` as a function of the point `(X, Y)` -/
noncomputable def Fgap (vp vm : Finset (Fin n) → ℝ) (lam : ℝ) (p : Pt n) : ℝ :=
  LPF.PT vp vm lam (fun i => p.1 i + p.2 i) - LPF.PT vp vm lam p.1 - LPF.PT vp vm lam p.2

lemma Fgap_add {vp vm : Finset (Fin n) → ℝ} {lam : ℝ} (hvp : vp ∅ = 0) (hvm : vm ∅ = 0)
    (σ : Form n → Bool) (a b : Pt n) (ha : a ∈ cell σ) (hb : b ∈ cell σ) :
    Fgap vp vm lam (a + b) = Fgap vp vm lam a + Fgap vp vm lam b := by
  have cX : LPF.Comonotonic a.1 b.1 := by
    intro s t
    rcases le_total s t with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(inK_mono ha.1 s t h).1])
        (by linarith [(inK_mono hb.1 s t h).1])
    · exact mul_nonneg (by linarith [(inK_mono ha.1 t s h).1]) (by linarith [(inK_mono hb.1 t s h).1])
  have cY : LPF.Comonotonic a.2 b.2 := by
    intro s t
    rcases le_total s t with h | h
    · exact mul_nonneg (by linarith [(inK_mono ha.1 s t h).2]) (by linarith [(inK_mono hb.1 s t h).2])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(inK_mono ha.1 t s h).2])
        (by linarith [(inK_mono hb.1 t s h).2])
  have cZ : LPF.Comonotonic (fun i => a.1 i + a.2 i) (fun i => b.1 i + b.2 i) := by
    intro s t
    rcases lt_trichotomy s t with h | h | h
    · have := sgn_prod (ha.2 (.dz s t h)) (hb.2 (.dz s t h)); simpa [Form.val] using this
    · subst h; simp
    · have := sgn_prod (ha.2 (.dz t s h)) (hb.2 (.dz t s h))
      simp only [Form.val] at this; nlinarith
  have sX : ∀ s, 0 ≤ a.1 s * b.1 s := fun s => sgn_prod (ha.2 (.x s)) (hb.2 (.x s))
  have sY : ∀ s, 0 ≤ a.2 s * b.2 s := fun s => sgn_prod (ha.2 (.y s)) (hb.2 (.y s))
  have sZ : ∀ s, 0 ≤ (a.1 s + a.2 s) * (b.1 s + b.2 s) := fun s => sgn_prod (ha.2 (.z s)) (hb.2 (.z s))
  unfold Fgap
  have eZ : (fun i => (a + b).1 i + (a + b).2 i) = (fun i => a.1 i + a.2 i) + (fun i => b.1 i + b.2 i) := by
    funext i; simp; ring
  rw [eZ, Prod.fst_add, Prod.snd_add, LPF.PT_add hvp hvm _ _ cZ sZ, LPF.PT_add hvp hvm _ _ cX sX,
    LPF.PT_add hvp hvm _ _ cY sY]
  ring

lemma Fgap_hom {vp vm : Finset (Fin n) → ℝ} {lam : ℝ} (hvp : vp ∅ = 0) (hvm : vm ∅ = 0)
    (t : ℝ) (a : Pt n) (ht : 0 ≤ t) : Fgap vp vm lam (t • a) = t * Fgap vp vm lam a := by
  unfold Fgap
  have eZ : (fun i => (t • a).1 i + (t • a).2 i) = t • (fun i => a.1 i + a.2 i) := by
    funext i; simp; ring
  rw [eZ, Prod.smul_fst, Prod.smul_snd, LPF.PT_hom hvp hvm t ht, LPF.PT_hom hvp hvm t ht,
    LPF.PT_hom hvp hvm t ht]
  ring

/-- **Lemma GH** (`ambP:lemGH`), the one-signed case: under (i)-(iii), `V(X+Y) ≥ V(X) + V(Y)` for every
AC pair whose sum has one sign.  (The argument of the written lemma; it uses Lemma `amb:lem:acv`
in the form `LPF.pseudoConvex_AC_superadditive`.) -/
theorem one_sign {S : Type*} [Fintype S] [DecidableEq S] {vp vm : Finset S → ℝ} {lam : ℝ}
    (hvp : LPF.IsCapacity vp) (hvm : LPF.IsCapacity vm) (hlam : 0 < lam)
    (hA : LPF.CondA vp vm lam) (X Y : S → ℝ) (hAC : LPF.AntiComonotonic X Y)
    (hZ : (∀ s, 0 ≤ X s + Y s) ∨ (∀ s, X s + Y s ≤ 0)) :
    LPF.PT vp vm lam X + LPF.PT vp vm lam Y ≤ LPF.PT vp vm lam (X + Y) := by
  obtain ⟨pc1, pc2, ha, hb⟩ := hA
  set γ : Finset S → ℝ := fun A => lam * LPF.conj vm A with hγ
  have cj := LPF.conj_isCapacity hvm
  have γ0 : γ ∅ = 0 := by simp only [hγ, cj.empty, mul_zero]
  have γpc : LPF.PseudoConvex γ := by
    intro A B hAB
    obtain ⟨h1, h2⟩ := pc2 A B hAB
    simp only [hγ, ← mul_sub]
    exact ⟨mul_le_mul_of_nonneg_left h1 hlam.le, mul_le_mul_of_nonneg_left h2 hlam.le⟩
  have neg : ∀ Y : S → ℝ, (∀ s, Y s ≤ 0) → LPF.PT vp vm lam Y = LPF.choquet γ Y := by
    intro Y hY
    have h1 := LPF.PT_eq_choquet cj Y
    rw [LPF.conj_conj', LPF.PT_nonpos cj.empty Y (fun s => -Y s) (fun s => by linarith [hY s])
      (fun s => by ring)] at h1
    rw [LPF.PT_nonpos hvp.empty Y (fun s => -Y s) (fun s => by linarith [hY s]) (fun s => by ring),
      hγ, LPF.choquet_smul_game, ← h1]
    ring
  have pos : ∀ Y : S → ℝ, (∀ s, 0 ≤ Y s) → LPF.PT vp vm lam Y = LPF.choquet vp Y :=
    fun Y hY => LPF.PT_nonneg hvm.empty Y hY
  have parts : ∀ X : S → ℝ, ∃ P N : S → ℝ, (∀ s, 0 ≤ P s) ∧ (∀ s, N s ≤ 0) ∧ X = P + N ∧
      LPF.Comonotonic P N ∧ (∀ s, 0 ≤ P s * N s) := by
    intro X
    refine ⟨fun s => max (X s) 0, fun s => min (X s) 0, fun s => le_max_right _ _,
      fun s => min_le_right _ _, funext fun s => ?_, fun s t => ?_, fun s => ?_⟩
    · simp [max_add_min]
    · rcases le_total (X s) (X t) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (max_le_max h le_rfl))
          (sub_nonpos.mpr (min_le_min h le_rfl))
      · exact mul_nonneg (sub_nonneg.mpr (max_le_max h le_rfl))
          (sub_nonneg.mpr (min_le_min h le_rfl))
    · rcases le_total (X s) 0 with h | h
      · simp [max_eq_right h]
      · simp [min_eq_right h]
  have le_vp : ∀ X, LPF.PT vp vm lam X ≤ LPF.choquet vp X := by
    intro X
    obtain ⟨P, N, hP, hN, rfl, hc, hs⟩ := parts X
    rw [LPF.PT_add hvp.empty hvm.empty P N hc hs, LPF.choquet_comono_add vp hvp.empty P N hc,
      pos P hP, neg N hN]
    refine add_le_add le_rfl (LPF.choquet_le_nonpos γ vp γ0 hvp.empty N hN (fun A => ?_))
    have h := ha (univ \ A)
    rw [LPF.compl_compl'] at h
    have e : γ univ = lam := by
      simp only [hγ, cj.univ, mul_one]
    rw [e, hvp.univ]
    simp only [hγ, LPF.conj]; nlinarith
  have le_γ : ∀ X, LPF.PT vp vm lam X ≤ LPF.choquet γ X := by
    intro X
    obtain ⟨P, N, hP, hN, rfl, hc, hs⟩ := parts X
    rw [LPF.PT_add hvp.empty hvm.empty P N hc hs, LPF.choquet_comono_add γ γ0 P N hc, pos P hP, neg N hN]
    exact add_le_add (LPF.choquet_le_nonneg vp γ hvp.empty γ0 P hP (fun A => hb A)) le_rfl
  rcases hZ with h | h
  · rw [pos (X + Y) h]
    exact (add_le_add (le_vp X) (le_vp Y)).trans
      (LPF.pseudoConvex_AC_superadditive vp hvp.empty pc1 X Y hAC)
  · rw [neg (X + Y) h]
    exact (add_le_add (le_γ X) (le_γ Y)).trans
      (LPF.pseudoConvex_AC_superadditive γ γ0 γpc X Y hAC)

/-- the inequality on `K`, from the inequality at the ray generators -/
theorem K_case' {vp vm : Finset (Fin n) → ℝ} {lam : ℝ} (hvp : vp ∅ = 0) (hvm : vm ∅ = 0)
    (H : ∀ p : Pt n, FanRay p → 0 ≤ Fgap vp vm lam p) :
    ∀ p : Pt n, inK p → 0 ≤ Fgap vp vm lam p := by
  apply nonneg_of_rays
  · intro σ a b ha hb; exact Fgap_add hvp hvm σ a b ha hb
  · intro t a ht; exact Fgap_hom hvp hvm t a ht
  · intro p hp; exact H p (kerLine_fanRay hp)

/-- the inequality at the ray generators from the Claim (one-signed sums) and Lemma GH -/
theorem rayineq_of_zsign (hz : ∀ p : Pt n, FanRay p → (∀ i, 0 ≤ p.1 i + p.2 i) ∨ (∀ i, p.1 i + p.2 i ≤ 0))
    {vp vm : Finset (Fin n) → ℝ} {lam : ℝ} (hvp : LPF.IsCapacity vp) (hvm : LPF.IsCapacity vm)
    (hlam : 0 < lam) (hA : LPF.CondA vp vm lam) :
    ∀ p : Pt n, FanRay p → 0 ≤ Fgap vp vm lam p := by
  intro p hp
  have hK := (fanRay_kerLine hp).1
  have h := one_sign hvp hvm hlam hA p.1 p.2 (inK_AC hK) (hz p hp)
  unfold Fgap
  have e : p.1 + p.2 = fun i => p.1 i + p.2 i := rfl
  rw [← e]; linarith

/-! ### relabelling an AC pair into `K` -/

lemma relabel_PT (e : Fin n ≃ Fin n) (vp vm : Finset (Fin n) → ℝ) (lam : ℝ) (X : Fin n → ℝ) :
    LPF.PT (fun A => vp (A.map e.toEmbedding)) (fun A => vm (A.map e.toEmbedding)) lam (X ∘ e) =
      LPF.PT vp vm lam X := by
  unfold LPF.PT
  have h1 := LPF.choquet_relabel e vp (fun s => max (X s) 0)
  have h2 := LPF.choquet_relabel e vm (fun s => max (-X s) 0)
  simp only [Function.comp_def] at h1 h2 ⊢
  rw [h1, h2]

lemma relabel_cap (e : Fin n ≃ Fin n) {v : Finset (Fin n) → ℝ} (hv : LPF.IsCapacity v) :
    LPF.IsCapacity (fun A => v (A.map e.toEmbedding)) where
  empty := by simp [hv.empty]
  univ := by simp [Finset.map_univ_equiv, hv.univ]
  mono := fun A B h => hv.mono _ _ (Finset.map_subset_map.2 h)

lemma relabel_conj (e : Fin n ≃ Fin n) (v : Finset (Fin n) → ℝ) :
    LPF.conj (fun A => v (A.map e.toEmbedding)) = fun A => LPF.conj v (A.map e.toEmbedding) := by
  funext A
  simp only [LPF.conj, Finset.map_sdiff, Finset.map_univ_equiv]

lemma relabel_condA (e : Fin n ≃ Fin n) {vp vm : Finset (Fin n) → ℝ} {lam : ℝ}
    (hA : LPF.CondA vp vm lam) :
    LPF.CondA (fun A => vp (A.map e.toEmbedding)) (fun A => vm (A.map e.toEmbedding)) lam := by
  obtain ⟨p1, p2, ha, hb⟩ := hA
  refine ⟨LPF.pseudoConvex_relabel e vp p1, ?_, fun B => ?_, fun A => ?_⟩
  · rw [relabel_conj]; exact LPF.pseudoConvex_relabel e _ p2
  · have := ha (B.map e.toEmbedding)
    simpa [Finset.map_sdiff, Finset.map_univ_equiv] using this
  · have := hb (A.map e.toEmbedding)
    simpa [Finset.map_sdiff, Finset.map_univ_equiv] using this

/-- **the theorem for one `n`, from the inequality `F ≥ 0` at the generators of the extreme rays**
(for every pair of capacities and every `λ > 0` satisfying (i)-(iii)) -/
theorem suff_of_rayineq
    (H : ∀ (vp vm : Finset (Fin n) → ℝ) (lam : ℝ), LPF.IsCapacity vp → LPF.IsCapacity vm → 0 < lam →
      LPF.CondA vp vm lam → ∀ p : Pt n, FanRay p → 0 ≤ Fgap vp vm lam p)
    {vp vm : Finset (Fin n) → ℝ} {lam : ℝ} (hvp : LPF.IsCapacity vp) (hvm : LPF.IsCapacity vm)
    (hlam : 0 < lam) (hA : LPF.CondA vp vm lam) : LPF.ACSuperadditive (LPF.PT vp vm lam) := by
  intro X Y hAC
  let f : Fin n → Lex (ℝ × ℝ) := fun i => toLex (X i, -Y i)
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hXm : Monotone (X ∘ σ) := by
    intro i j hij
    have := Prod.Lex.monotone_fst _ _ (hmono hij)
    simpa [f] using this
  have hYa : Antitone (Y ∘ σ) := by
    intro i j hij
    have h := Prod.Lex.le_iff.mp (hmono hij)
    simp only [Function.comp_apply, f, ofLex_toLex] at h
    simp only [Function.comp_apply]
    rcases h with h | ⟨_, h⟩
    · have hac := hAC (σ i) (σ j)
      nlinarith
    · linarith
  let p : Pt n := (X ∘ σ, Y ∘ σ)
  have hK : inK p := by
    intro i h
    exact ⟨hXm (show (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, h⟩ from Fin.mk_le_mk.2 (by omega)),
      hYa (show (⟨i, by omega⟩ : Fin n) ≤ ⟨i + 1, h⟩ from Fin.mk_le_mk.2 (by omega))⟩
  have key := K_case' (vp := fun A => vp (A.map σ.toEmbedding)) (vm := fun A => vm (A.map σ.toEmbedding))
    (relabel_cap σ hvp).empty (relabel_cap σ hvm).empty
    (H (fun A => vp (A.map σ.toEmbedding)) (fun A => vm (A.map σ.toEmbedding)) lam
      (relabel_cap σ hvp) (relabel_cap σ hvm) hlam (relabel_condA σ hA)) p hK
  unfold Fgap at key
  have eZ : (fun i => p.1 i + p.2 i) = (X + Y) ∘ σ := by funext i; simp [p]
  rw [eZ, relabel_PT, show p.1 = X ∘ σ from rfl, show p.2 = Y ∘ σ from rfl, relabel_PT,
    relabel_PT] at key
  linarith

/-- **the theorem for one `n`, from the Claim for this `n`** (Claim + Lemma GH + cells) -/
theorem suff_of_zsign (hz : ∀ p : Pt n, FanRay p → (∀ i, 0 ≤ p.1 i + p.2 i) ∨ (∀ i, p.1 i + p.2 i ≤ 0))
    {vp vm : Finset (Fin n) → ℝ} {lam : ℝ} (hvp : LPF.IsCapacity vp) (hvm : LPF.IsCapacity vm)
    (hlam : 0 < lam) (hA : LPF.CondA vp vm lam) : LPF.ACSuperadditive (LPF.PT vp vm lam) :=
  suff_of_rayineq (fun _ _ _ a b c d => rayineq_of_zsign hz a b c d) hvp hvm hlam hA

end FanO
