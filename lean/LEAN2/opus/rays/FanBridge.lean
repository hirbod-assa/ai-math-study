import FanDefs

/-!
# Bridge: extreme rays of the cells = kernel lines

`fanRay_iff_kerLine : FanRay p ↔ KerLine p` for every `n` and every point `p`:
`p` generates an extreme ray of some cell iff `p ∈ K`, `p ≠ 0` and every direction on which all
forms vanishing at `p` vanish is a multiple of `p` (i.e. the vanishing forms have rank `2n-1`).
-/

set_option linter.all false

namespace FanO

variable {n : ℕ}

lemma val_add (f : Form n) (a b : Pt n) : f.val (a + b) = f.val a + f.val b := by
  cases f <;> simp [Form.val] <;> ring

lemma val_smul (f : Form n) (t : ℝ) (a : Pt n) : f.val (t • a) = t * f.val a := by
  cases f <;> simp [Form.val] <;> ring

lemma val_neg (f : Form n) (a : Pt n) : f.val (-a) = - f.val a := by
  cases f <;> simp [Form.val] <;> ring

lemma val_zero (f : Form n) : f.val 0 = 0 := by
  cases f <;> simp [Form.val]

lemma inK_iff (p : Pt n) : inK p ↔ ∀ i (h : i + 1 < n),
    0 ≤ (Form.dx i h).val p ∧ 0 ≤ (Form.dy i h).val p := by
  unfold inK
  constructor
  · intro hK i h; obtain ⟨a, b⟩ := hK i h; simp only [Form.val]; constructor <;> linarith
  · intro hK i h; obtain ⟨a, b⟩ := hK i h; simp only [Form.val] at a b; constructor <;> linarith

/-- an encoding showing that there are finitely many forms -/
def Form.code : Form n → Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ (Fin n × Fin n)
  | .x i => .inl i
  | .y i => .inr (.inl i)
  | .z i => .inr (.inr (.inl i))
  | .dx i h => .inr (.inr (.inr (.inl ⟨i, by omega⟩)))
  | .dy i h => .inr (.inr (.inr (.inr (.inl ⟨i, by omega⟩))))
  | .dz i j _ => .inr (.inr (.inr (.inr (.inr (i, j)))))

lemma Form.code_inj : Function.Injective (Form.code (n := n)) := by
  intro f g h
  cases f <;> cases g <;> simp_all [Form.code] <;> (try (subst_vars; rfl)) <;> omega

instance : Finite (Form n) := Finite.of_injective _ Form.code_inj

lemma cell_smul {σ : Form n → Bool} {a : Pt n} (ha : a ∈ cell σ) {t : ℝ} (ht : 0 ≤ t) :
    t • a ∈ cell σ := by
  obtain ⟨hK, hs⟩ := ha
  refine ⟨?_, fun f => ?_⟩
  · rw [inK_iff] at hK ⊢
    intro i h
    obtain ⟨a1, a2⟩ := hK i h
    rw [val_smul, val_smul]
    exact ⟨mul_nonneg ht a1, mul_nonneg ht a2⟩
  · rw [val_smul]
    have := hs f
    nlinarith

lemma cell_add {σ : Form n → Bool} {a b : Pt n} (ha : a ∈ cell σ) (hb : b ∈ cell σ) :
    a + b ∈ cell σ := by
  obtain ⟨hK, hs⟩ := ha
  obtain ⟨hK', hs'⟩ := hb
  refine ⟨?_, fun f => ?_⟩
  · rw [inK_iff] at hK hK' ⊢
    intro i h
    obtain ⟨a1, a2⟩ := hK i h
    obtain ⟨b1, b2⟩ := hK' i h
    rw [val_add, val_add]
    exact ⟨by linarith, by linarith⟩
  · rw [val_add, mul_add]
    linarith [hs f, hs' f]

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma sgn_ne (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

/-- the sign choice read off a point -/
noncomputable def sigmaOf (p : Pt n) : Form n → Bool := fun f => decide (0 ≤ f.val p)

lemma mem_cell_sigmaOf {p : Pt n} (hK : inK p) : p ∈ cell (sigmaOf p) := by
  refine ⟨hK, fun f => ?_⟩
  unfold sigmaOf sgn
  by_cases h : 0 ≤ f.val p
  · simp [h]
  · simp [h]; linarith

lemma exists_coord_ne {p : Pt n} (hp : p ≠ 0) : ∃ f : Form n, f.val p ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hp
  ext i
  · exact hc (.x i)
  · exact hc (.y i)

/-- KerLine ⇒ extreme ray of the cell read off the point -/
theorem kerLine_fanRay {p : Pt n} (h : KerLine p) : FanRay p := by
  obtain ⟨hK, hp, hker⟩ := h
  refine ⟨sigmaOf p, mem_cell_sigmaOf hK, hp, ?_⟩
  intro a ha b hb hab
  have van : ∀ f : Form n, f.val p = 0 → f.val a = 0 := by
    intro f hf
    have e : f.val a + f.val b = 0 := by rw [← val_add, hab, hf]
    have s : sigmaOf p f = true := by simp [sigmaOf, hf]
    have h1 := ha.2 f
    have h2 := hb.2 f
    rw [s] at h1 h2
    simp [sgn] at h1 h2
    linarith
  obtain ⟨t, rfl⟩ := hker a van
  refine ⟨t, ?_, rfl⟩
  obtain ⟨f, hf⟩ := exists_coord_ne hp
  have h1 := ha.2 f
  have h2 := (mem_cell_sigmaOf hK).2 f
  rw [val_smul] at h1
  have hpos : 0 < sgn (sigmaOf p f) * f.val p := by
    rcases h2.lt_or_eq with h2 | h2
    · exact h2
    · exfalso
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact sgn_ne _ h3
      · exact hf h3
  by_contra ht
  push Not at ht
  have : sgn (sigmaOf p f) * (t * f.val p) = t * (sgn (sigmaOf p f) * f.val p) := by ring
  rw [this] at h1
  nlinarith

/-- sign stability of one form along `p + ε d` near `ε = 0` -/
lemma eventually_sign (f : Form n) (p d : Pt n) (hd : f.val p = 0 → f.val d = 0) :
    ∀ᶠ ε in nhds (0:ℝ), (f.val p = 0 → f.val (p + ε • d) = 0) ∧
      (0 < f.val p → 0 < f.val (p + ε • d)) ∧ (f.val p < 0 → f.val (p + ε • d) < 0) := by
  have e : ∀ ε : ℝ, f.val (p + ε • d) = f.val p + ε * f.val d := by
    intro ε; rw [val_add, val_smul]
  have ht : Filter.Tendsto (fun ε : ℝ => f.val p + ε * f.val d) (nhds 0) (nhds (f.val p)) := by
    have : Filter.Tendsto (fun ε : ℝ => f.val p + ε * f.val d) (nhds 0)
        (nhds (f.val p + 0 * f.val d)) :=
      tendsto_const_nhds.add (Filter.Tendsto.mul_const _ Filter.tendsto_id)
    simpa using this
  rcases lt_trichotomy (f.val p) 0 with h | h | h
  · filter_upwards [ht.eventually (gt_mem_nhds h)] with ε hε
    refine ⟨fun h' => absurd h' h.ne, fun h' => absurd h' (by linarith), fun _ => ?_⟩
    rw [e]; exact hε
  · filter_upwards with ε
    refine ⟨fun _ => ?_, fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩
    rw [e, h, hd h]; ring
  · filter_upwards [ht.eventually (lt_mem_nhds h)] with ε hε
    refine ⟨fun h' => absurd h' h.ne', fun _ => ?_, fun h' => absurd h' (by linarith)⟩
    rw [e]; exact hε

/-- small moves inside the common kernel stay in the cell -/
lemma move_in_cell {σ : Form n → Bool} {p d : Pt n} (hp : p ∈ cell σ)
    (hd : ∀ f : Form n, f.val p = 0 → f.val d = 0) :
    ∃ ε : ℝ, 0 < ε ∧ p + ε • d ∈ cell σ ∧ p + (-ε) • d ∈ cell σ := by
  have hall : ∀ᶠ ε in nhds (0:ℝ), ∀ f : Form n, (f.val p = 0 → f.val (p + ε • d) = 0) ∧
      (0 < f.val p → 0 < f.val (p + ε • d)) ∧ (f.val p < 0 → f.val (p + ε • d) < 0) :=
    Filter.eventually_all.2 (fun f => eventually_sign f p d (hd f))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall
  have good : ∀ ε : ℝ, |ε| < δ → p + ε • d ∈ cell σ := by
    intro ε hε
    have H := hball (show dist ε 0 < δ by simpa [Real.dist_eq] using hε)
    obtain ⟨hK, hs⟩ := hp
    refine ⟨?_, fun f => ?_⟩
    · rw [inK_iff] at hK ⊢
      intro i h
      obtain ⟨a1, a2⟩ := hK i h
      constructor
      · rcases a1.lt_or_eq with a | a
        · exact ((H _).2.1 a).le
        · rw [(H _).1 a.symm]
      · rcases a2.lt_or_eq with a | a
        · exact ((H _).2.1 a).le
        · rw [(H _).1 a.symm]
    · have := hs f
      rcases lt_trichotomy (f.val p) 0 with h | h | h
      · have h' := (H f).2.2 h
        have : sgn (σ f) = -1 := by
          cases hσ : σ f
          · rfl
          · rw [hσ] at this; simp [sgn] at this; linarith
        rw [this]; linarith
      · rw [(H f).1 h]; simp
      · have h' := (H f).2.1 h
        have : sgn (σ f) = 1 := by
          cases hσ : σ f
          · rw [hσ] at this; simp [sgn] at this; linarith
          · rfl
        rw [this]; linarith
  refine ⟨δ / 2, by linarith, good _ ?_, good _ ?_⟩
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_neg, abs_of_pos (by linarith)]; linarith

/-- extreme ray of a cell ⇒ KerLine -/
theorem fanRay_kerLine {p : Pt n} (h : FanRay p) : KerLine p := by
  obtain ⟨σ, hp, hp0, hext⟩ := h
  refine ⟨hp.1, hp0, fun d hd => ?_⟩
  obtain ⟨ε, hε, h1, h2⟩ := move_in_cell hp hd
  have ha := cell_smul h1 (show (0:ℝ) ≤ 1/2 by norm_num)
  have hb := cell_smul h2 (show (0:ℝ) ≤ 1/2 by norm_num)
  have hsum : (1/2 : ℝ) • (p + ε • d) + (1/2 : ℝ) • (p + (-ε) • d) = p := by
    ext i <;> simp <;> ring
  obtain ⟨t, -, ht⟩ := hext _ ha _ hb hsum
  refine ⟨(2 * t - 1) / ε, ?_⟩
  have hε0 : ε ≠ 0 := hε.ne'
  ext i
  · have := congrArg (fun q : Pt n => q.1 i) ht
    simp at this
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith
  · have := congrArg (fun q : Pt n => q.2 i) ht
    simp at this
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith

/-- **Bridge.** `p` generates an extreme ray of a cell iff the forms vanishing at `p`
cut out exactly the line through `p` (and `p ∈ K`, `p ≠ 0`). -/
theorem fanRay_iff_kerLine (p : Pt n) : FanRay p ↔ KerLine p :=
  ⟨fanRay_kerLine, kerLine_fanRay⟩

end FanO
