/-
ins:cor:W, unconditional (opus/glue/ins, 12 Dec 2026).

Document (APPROACH/claims/ins.tex, Corollary ins:cor:W):
  "Under the hypotheses of Theorem ins:thm:S, if for a.e. z in (0,a)
     A_T(z) >= m(z) sup{A_u(w) : W_Delta - F^{-1}(z) <= w <= W_Delta}          (W)
   then the optimum is a deductible or a threefold contract.  Under DARA the condition
   A_T(z) >= A_u(W - F^{-1}(z)) m(z) for a.e. z in (0,a) implies (W) for every premium."

Glue.  `InsS.cor_W` (haiku/insT0/ins_thm_S.lean = wave5/C/ins_thm_S.lean, byte-identical, copied
unchanged) proved the first sentence for a `KKT S` structure (optimum + multiplier + sign rule, the
document's "known facts") taken as a hypothesis.  `InsSF.exists_KKT` (opus/insS/ins_S_kkt.lean,
copied unchanged, built on the same ins_thm_S) produces such a structure for every budget
0 < Delta < E X, together with optimality.  The DARA sentence uses `InsCorW.dara_implies_W`
(codex2/C/ins_cor_W.lean, copied unchanged).  Proved here:
* `cor_W_shape`: cor_W with the extra position facts 0 <= s0 <= a <= z1 < 1, G* = 0 on [0,s0],
  G* constant on [z1,1] (same proof as InsS.cor_W, keeping more conjuncts of InsS.thm_S);
* `ins_cor_W_full`: first sentence with NO KKT hypothesis: for every budget 0 < Delta < E X the
  optimum exists, is unique, and under (W) is a deductible or threefold contract;
* `dara_implies_W_all`: second sentence, for every W_Delta >= W ("every premium");
* `ins_cor_W_dara_full`: the two combined.

Encoding (unchanged from ins_thm_S.lean / ins_S_kkt.lean):
* `Setup S`: T, T' (continuous, > 0, strictly decreasing on (0,b), strictly increasing on (b,1)),
  T(1) = 1; u with u' > 0, strictly decreasing, continuous on (0,inf); m >= 0 integrable on [0,1],
  M = int_0^1 m; S.w = W_Delta with M < W_Delta.  F^{-1}(z) = Q S z = int_0^z m.
* `Std S`: T'' (`Tpp`) is the derivative of T' on (0,1) (T twice differentiable, T'' NOT assumed
  continuous); T'(1-) = +inf; u'' (`u2`) is the derivative of u' on (0,inf) with u'' < 0; the
  tangent point a in (0,b) with T'(a)(1-a) = 1 - T(a).
* A_T = -Tpp/Tp, A_u = -u2/u'.
* Budget Delta with 0 < Delta < E X = int_0^1 F^{-1} (equivalently 0 < pi < (1+rho) E X); the
  optimum is over `Adm S` (AC, G(0) = 0, 0 <= G' <= m a.e.) with int G >= Delta, objective `Uf S`.
* "deductible or threefold contract" is the G-form G*' = m 1_{(s0,z1)} a.e. on (0,1]
  (full cover on [0,s0], no cover on (s0,z1), full cover above z1; deductible iff s0 = 0).
  The translation contract <-> G (problem (eqP)) is not formalised (as in ins_thm_S.lean).
REGULARITY assumed beyond Setup/Std: `hu2c : ContinuousOn R.u2 (Ioi 0)`, i.e. u'' continuous on
(0,inf) (u in C^2 there).  This is part of Theorem S's hypothesis "u in C^2 with u'' < 0" and does
not exceed it (no continuity of u'' at 0 is required, no continuity of T'').
DARA is assumed in the weakest form used: A_u nonincreasing on [W - M, inf) (a subset of the
domain [0,inf) of u, since (eq4) gives W >= M); (eq4) is the hypothesis M <= W.
-/
import ins_S_kkt
import ins_cor_W

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsCorWFull
open InsB InsS InsSF

variable {S : Setup}

/-- `InsS.cor_W` keeping the position facts of Theorem S. -/
theorem cor_W_shape (K : KKT S) (R : Std S) (hu2c : ContinuousOn R.u2 (Ioi 0))
    (hW : ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a →
      S.m z * sSup ((fun y => -R.u2 y / S.u' y) '' Icc (S.w - ∫ t in (0:ℝ)..z, S.m t) S.w)
        ≤ -R.Tpp z / S.Tp z) :
    ∃ s0 z1 : ℝ, 0 ≤ s0 ∧ s0 ≤ R.a ∧ R.a ≤ z1 ∧ z1 < 1 ∧
      (∀ z ∈ Icc 0 s0, K.G z = 0) ∧ (∀ z ∈ Icc z1 1, K.G z = K.G z1) ∧
      ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv K.G z = if s0 < z ∧ z < z1 then S.m z else 0 := by
  obtain ⟨-, -, -, s0, z2, z1, hs0, h02, h2a, ha1, hz1, hG0, hflat, hmid, -, hoff, hslope, -, hneg⟩ :=
    thm_S K R
  refine ⟨s0, z1, hs0, h02.trans h2a, ha1, hz1, hG0, hflat,
    threefold_of_no_coins K hneg hmid hoff ?_⟩
  filter_upwards [hslope, hW, K.adm.2.2] with z hs hw hb hz hN
  have hzI : z ∈ Icc (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2, h2a, R.hab, S.hb1]⟩
  have hz01 : z ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hz.1], hzI.2⟩
  have hgm := (hb hz01).2
  have hsl := hs hz hN
  have hwz := hw ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨hGQ, hQM⟩ := G_le_Q K hzI
  have hG0' := G_nonneg K hzI
  set Q := ∫ t in (0:ℝ)..z, S.m t
  have hQpos : 0 < S.w - Q := by linarith [S.wM]
  have hsub : Icc (S.w - Q) S.w ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le hQpos hy.1
  have hcont : ContinuousOn (fun y => -R.u2 y / S.u' y) (Icc (S.w - Q) S.w) :=
    ((hu2c.mono hsub).neg).div (S.u'_cont.mono hsub) (fun y hy => (S.u'_pos y (hsub hy)).ne')
  have hbdd := isCompact_Icc.bddAbove_image hcont
  have hmem : S.w - K.G z ∈ Icc (S.w - Q) S.w := ⟨by linarith, by linarith⟩
  have hle := le_csSup hbdd (mem_image_of_mem _ hmem)
  have hwG := wealth_pos K hzI
  have hAu : 0 < -R.u2 (S.w - K.G z) / S.u' (S.w - K.G z) :=
    div_pos (by linarith [R.u2_neg _ hwG]) (S.u'_pos _ hwG)
  have hm0 : 0 ≤ S.m z :=
    S.m_nonneg z ⟨hz01.1, lt_of_le_of_lt (by linarith [hz.2, h2a]) (R.hab.trans S.hb1)⟩
  have h1 := mul_le_mul_of_nonneg_left hle hm0
  have h2 : S.m z * (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z))
      ≤ deriv K.G z * (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) := by linarith
  have h3 := le_of_mul_le_mul_right h2 hAu
  linarith

/-- **ins:cor:W, first sentence, unconditional.**  Standing assumptions (`Setup`, `Std`), u'' continuous
on (0,inf), budget 0 < Δ < E X, and (W) for a.e. z in (0,a): the optimum G* of (eqP) exists, is
unique, and is a deductible or a threefold contract (G*' = m·1_{(s0,z1)} a.e.). -/
theorem ins_cor_W_full (R : Std S) (hu2c : ContinuousOn R.u2 (Ioi 0))
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < ∫ z in (0:ℝ)..1, Q S z)
    (hW : ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a →
      S.m z * sSup ((fun y => -R.u2 y / S.u' y) '' Icc (S.w - Q S z) S.w) ≤ -R.Tpp z / S.Tp z) :
    ∃ G : ℝ → ℝ, Adm S G ∧ ∫ z in (0:ℝ)..1, G z = Δ ∧
      (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S G) ∧
      (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S G ≤ Uf S H →
        ∀ z ∈ Icc (0:ℝ) 1, H z = G z) ∧
      ∃ s0 z1 : ℝ, 0 ≤ s0 ∧ s0 ≤ R.a ∧ R.a ≤ z1 ∧ z1 < 1 ∧
        (∀ z ∈ Icc 0 s0, G z = 0) ∧ (∀ z ∈ Icc z1 1, G z = G z1) ∧
        ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv G z = if s0 < z ∧ z < z1 then S.m z else 0 := by
  obtain ⟨K, hK, hopt⟩ := exists_KKT hΔ0 hΔ1
  subst hK
  exact ⟨K.G, K.adm, K.budget, hopt, fun H hH hI hU => K_unique K hH hI hU,
    cor_W_shape K R hu2c hW⟩

/-- **ins:cor:W, second sentence.**  (eq4) `M ≤ W`, DARA (A_u nonincreasing on `[W - M, ∞)`), and
`A_T(z) ≥ A_u(W - F⁻¹(z)) m(z)` for a.e. z in (0,a) imply (W) at every wealth level `W_Δ ≥ W`
(every premium). -/
theorem dara_implies_W_all (R : Std S) {W : ℝ} (hM : S.M ≤ W)
    (hDARA : AntitoneOn (fun y => -R.u2 y / S.u' y) (Ici (W - S.M)))
    (hR : ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a →
      (-R.u2 (W - Q S z) / S.u' (W - Q S z)) * S.m z ≤ -R.Tpp z / S.Tp z) :
    ∀ wΔ, W ≤ wΔ → ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a →
      S.m z * sSup ((fun y => -R.u2 y / S.u' y) '' Icc (wΔ - Q S z) wΔ) ≤ -R.Tpp z / S.Tp z := by
  intro wΔ hwΔ
  set Au : ℝ → ℝ := fun y => -R.u2 y / S.u' y with hAu
  -- extension of A_u that is antitone on all of ℝ and equals A_u on [W - M, ∞)
  set A : ℝ → ℝ := fun y => Au (max y (W - S.M)) with hA
  have hAanti : Antitone A := fun y y' hyy' =>
    hDARA (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right _ hyy')
  have hQI : ∀ z ∈ Ioo (0:ℝ) R.a, 0 ≤ Q S z ∧ Q S z ≤ S.M := by
    intro z hz
    have hz1 : z ≤ 1 := by linarith [hz.2, R.hab, S.hb1]
    have h0 := Q_mono (S := S) le_rfl hz.1.le hz1
    have h1 := Q_mono (S := S) hz.1.le hz1 le_rfl
    rw [Q_zero] at h0; rw [Q_one] at h1
    exact ⟨h0, h1⟩
  have hres : ∀ {p : ℝ → Prop}, (∀ᵐ z, z ∈ Ioo (0:ℝ) R.a → p z) ↔
      ∀ᵐ z ∂(volume.restrict (Ioo (0:ℝ) R.a)), p z := fun {p} =>
    (ae_restrict_iff' measurableSet_Ioo).symm
  have hQ : ∀ᵐ z ∂(volume.restrict (Ioo (0:ℝ) R.a)), 0 ≤ Q S z :=
    hres.1 (Eventually.of_forall fun z hz => (hQI z hz).1)
  have hm : ∀ᵐ z ∂(volume.restrict (Ioo (0:ℝ) R.a)), 0 ≤ S.m z :=
    hres.1 (Eventually.of_forall fun z hz =>
      S.m_nonneg z ⟨hz.1, by linarith [hz.2, R.hab, S.hb1]⟩)
  have hR' : ∀ᵐ z ∂(volume.restrict (Ioo (0:ℝ) R.a)), A (W - Q S z) * S.m z ≤ -R.Tpp z / S.Tp z := by
    refine hres.1 ?_
    filter_upwards [hR] with z h hz
    have : max (W - Q S z) (W - S.M) = W - Q S z := max_eq_left (by linarith [(hQI z hz).2])
    simp only [hA, this]
    exact h hz
  have key := InsCorW.dara_implies_W (volume : Measure ℝ) (A := A) (Q := Q S) (m := S.m)
    (AT := fun z => -R.Tpp z / S.Tp z) hAanti hwΔ hQ hm hR'
  filter_upwards [hres.2 key] with z h hz
  have himg : A '' Icc (wΔ - Q S z) wΔ = Au '' Icc (wΔ - Q S z) wΔ := by
    refine image_congr fun y hy => ?_
    have : max y (W - S.M) = y := max_eq_left (by linarith [hy.1, (hQI z hz).2])
    simp only [hA, this]
  have := h hz
  rw [himg] at this
  exact this

/-- **ins:cor:W, both sentences together**: under DARA, (eq4) and (R)(ii) with `≥` a.e. on (0,a),
for every budget 0 < Δ < E X (every premium) the optimum exists, is unique, and is a deductible
or a threefold contract.  `S.w = W_Δ ≥ W`. -/
theorem ins_cor_W_dara_full (R : Std S) (hu2c : ContinuousOn R.u2 (Ioi 0)) {W : ℝ}
    (hM : S.M ≤ W) (hWw : W ≤ S.w)
    (hDARA : AntitoneOn (fun y => -R.u2 y / S.u' y) (Ici (W - S.M)))
    (hR : ∀ᵐ z, z ∈ Ioo (0:ℝ) R.a →
      (-R.u2 (W - Q S z) / S.u' (W - Q S z)) * S.m z ≤ -R.Tpp z / S.Tp z)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < ∫ z in (0:ℝ)..1, Q S z) :
    ∃ G : ℝ → ℝ, Adm S G ∧ ∫ z in (0:ℝ)..1, G z = Δ ∧
      (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S G) ∧
      (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S G ≤ Uf S H →
        ∀ z ∈ Icc (0:ℝ) 1, H z = G z) ∧
      ∃ s0 z1 : ℝ, 0 ≤ s0 ∧ s0 ≤ R.a ∧ R.a ≤ z1 ∧ z1 < 1 ∧
        (∀ z ∈ Icc 0 s0, G z = 0) ∧ (∀ z ∈ Icc z1 1, G z = G z1) ∧
        ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv G z = if s0 < z ∧ z < z1 then S.m z else 0 :=
  ins_cor_W_full R hu2c hΔ0 hΔ1 (dara_implies_W_all R hM hDARA hR S.w hWw)

end InsCorWFull

#print axioms InsCorWFull.cor_W_shape
#print axioms InsCorWFull.ins_cor_W_full
#print axioms InsCorWFull.dara_implies_W_all
#print axioms InsCorWFull.ins_cor_W_dara_full
