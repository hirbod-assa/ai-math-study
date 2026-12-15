/-
ins:thm:S — final bundle (opus/insS7).  `ins_thm_S_final` collects:
 (I)   for EVERY instance of the standing assumptions (u ∈ C², (eq4) as `M < w`, 0 < Δ < E X):
       the optimum K of `InsS6.ins_thm_S_complete` (existence, uniqueness, λ* > 0, structure,
       Z-band count and separation) together with
       (P3, first half)  deductible / threefold ⇒ no coinsurance band (both readings);
       (C) if D = A_u(W_Δ - G*) m - A_T is continuous on (0,1):
           (P3, second half) not deductible/threefold ⇒ a Z-band exists (and a band in the
           proof's sense if T'' < 0 a.e. on (0,a));
           (P2) two Z-bands with no Z-band between them: G*' = m a.e. on the whole gap.
 (II)  P1 counterexample (explicit T1 with T'' = 0 on a fat nowhere dense set): all hypotheses,
       one maximal {D > 0} interval, but the band count fails for the proof's band definition
       (the Z-band count still holds).
 (III) P2 counterexample (explicit T0, T'' < 0 on (0,a)): two consecutive bands whose gap is NOT
       a no-cover band (coinsurance on a positive-measure subset of the gap); D is not continuous.
 (IV)  P3 counterexample (explicit T0): the optimum is neither deductible nor threefold, yet it
       has no coinsurance band in either reading; D is not continuous.
`S6Concl` is verbatim the conclusion of `InsS6.ins_thm_S_complete` (with K bound).
-/
import ins_S7_C
import ins_S7_T1

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsS7Final
open InsB InsS InsS6 InsS7 InsS7T0 InsS7T1

/-- verbatim the conclusion of `InsS6.ins_thm_S_complete` for a given optimum `K` -/
def S6Concl (S : Setup) (R : Std S) (Δ : ℝ) (K : KKT S) : Prop :=
    K.Δ = Δ ∧
    0 < K.lam ∧
    (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S K.G) ∧
    (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S K.G ≤ Uf S H →
      ∀ z ∈ Icc (0:ℝ) 1, H z = K.G z) ∧
    (∃ s0 z2 z1 : ℝ, 0 ≤ s0 ∧ s0 ≤ z2 ∧ z2 ≤ R.a ∧ R.a ≤ z1 ∧ z1 < 1 ∧
      (∀ z ∈ Icc 0 s0, K.G z = 0) ∧
      (∀ z ∈ Icc z1 1, K.G z = K.G z1) ∧
      (∀ᵐ z, z ∈ Ioo z2 z1 → deriv K.G z = S.m z) ∧
      (∀ z ∈ Icc s0 z2, 0 ≤ Nf S K.G K.lam z) ∧
      (∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z ≠ 0 → deriv K.G z = S.m z) ∧
      (∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z = 0 →
        deriv K.G z * (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) = -R.Tpp z / S.Tp z) ∧
      (∀ᵐ z, z ∈ Ioo s0 z2 → Nf S K.G K.lam z = 0 → deriv K.G z < S.m z →
        -R.Tpp z / S.Tp z < (-R.u2 (S.w - K.G z) / S.u' (S.w - K.G z)) * S.m z) ∧
      (∀ z ∈ Ioo (0:ℝ) 1, Nf S K.G K.lam z < 0 ↔ (z < s0 ∨ z1 < z))) ∧
    -- band count and separation, coinsurance band = maximal interval of `Z` with `G*' < m`
    (∀ c : ℝ, R.a ≤ c → c ≤ 1 → {k : ℝ × ℝ | MaxK K R c k.1 k.2}.Finite →
      {b : ℝ × ℝ | ZBand K b.1 b.2}.Finite ∧
      {b : ℝ × ℝ | ZBand K b.1 b.2}.ncard ≤ {k : ℝ × ℝ | MaxK K R c k.1 k.2}.ncard) ∧
    (∀ x1 y1 x2 y2 : ℝ, ZBand K x1 y1 → ZBand K x2 y2 → y1 ≤ x2 →
      y1 < x2 ∧
      0 < volume {z | z ∈ Ioo y1 x2 ∧ Dfun K R z ≤ 0 ∧ deriv K.G z = S.m z} ∧
      (∀ t ∈ Ioo y1 x2, Nf S K.G K.lam t ≠ 0 → ∃ p q : ℝ, y1 ≤ p ∧ p < t ∧ t < q ∧ q ≤ x2 ∧
        Nf S K.G K.lam p = 0 ∧ Nf S K.G K.lam q = 0 ∧ (∀ s ∈ Ioo p q, 0 < Nf S K.G K.lam s) ∧
        (∀ᵐ z, z ∈ Ioo p q → deriv K.G z = S.m z) ∧
        0 < volume {z | z ∈ Ioo p q ∧ Dfun K R z < 0})) ∧
    -- the proof's definition (`0 < I*' < 1` a.e.), under `T'' < 0` a.e. on `(0,a)`
    ((∀ᵐ z, z ∈ Ioo (0:ℝ) R.a → R.Tpp z < 0) →
      (∀ x y : ℝ, Band K x y ↔ ZBand K x y) ∧
      (∀ c : ℝ, R.a ≤ c → c ≤ 1 → {k : ℝ × ℝ | MaxK K R c k.1 k.2}.Finite →
        {b : ℝ × ℝ | Band K b.1 b.2}.Finite ∧
        {b : ℝ × ℝ | Band K b.1 b.2}.ncard ≤ {k : ℝ × ℝ | MaxK K R c k.1 k.2}.ncard) ∧
      (∀ x1 y1 x2 y2 : ℝ, Band K x1 y1 → Band K x2 y2 → y1 ≤ x2 →
        y1 < x2 ∧
        0 < volume {z | z ∈ Ioo y1 x2 ∧ Dfun K R z ≤ 0 ∧ deriv K.G z = S.m z} ∧
        (∀ t ∈ Ioo y1 x2, Nf S K.G K.lam t ≠ 0 → ∃ p q : ℝ, y1 ≤ p ∧ p < t ∧ t < q ∧ q ≤ x2 ∧
          Nf S K.G K.lam p = 0 ∧ Nf S K.G K.lam q = 0 ∧ (∀ s ∈ Ioo p q, 0 < Nf S K.G K.lam s) ∧
          (∀ᵐ z, z ∈ Ioo p q → deriv K.G z = S.m z) ∧
          0 < volume {z | z ∈ Ioo p q ∧ Dfun K R z < 0})))

lemma S6_holds {S : Setup} (R : Std S) (hu2c : ContinuousOn R.u2 (Ioi 0)) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ1 : Δ < ∫ z in (0:ℝ)..1, InsSF.Q S z) : ∃ K : KKT S, S6Concl S R Δ K :=
  ins_thm_S_complete R hu2c hΔ0 hΔ1

/-- the G-form of a deductible / threefold contract (`I*' = 1` on `(0,s)`, `0` on `(s,z1)`,
`1` above): `G*' = m·1_{(s,z1)}` a.e. -/
def Threefold (S : Setup) (K : KKT S) : Prop :=
  ∃ s z1 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv K.G z = if s < z ∧ z < z1 then S.m z else 0

/-- standing assumptions of the claim that are not fields of `Setup`/`Std`: `T(0) = 0`, `T`
strictly increasing on `[0,1]`, `T'(0+) > 1`, `T''` continuous (more than the claim asks),
`u ∈ C²`, `u ≥ 0` on `ℝ₊`, quantile `F⁻¹ = Q` strictly increasing (so `F` is continuous) -/
def Standing (S : Setup) (R : Std S) : Prop :=
  S.T 0 = 0 ∧ StrictMonoOn S.T (Icc 0 1) ∧ (∃ τ : ℝ, 1 < τ ∧ Tendsto S.Tp (𝓝[>] 0) (𝓝 τ)) ∧
  ContinuousOn R.Tpp (Ioo 0 1) ∧ ContinuousOn R.u2 (Ioi 0) ∧ (∀ y : ℝ, 0 ≤ y → 0 ≤ S.u y) ∧
  StrictMonoOn (InsSF.Q S) (Icc 0 1)

/-- an explicit instance with all hypotheses of the claim and its (unique) optimum `K`:
budget `0 < Δ < E X`, (eq4) `M + (1+ρ)Δ ≤ W_Δ` for every loading `ρ ≤ 1`, optimality and
uniqueness of `K.G` -/
def Instance (S : Setup) (R : Std S) (K : KKT S) : Prop :=
  Standing S R ∧ 0 < K.Δ ∧ K.Δ < ∫ z in (0:ℝ)..1, InsSF.Q S z ∧ S.M + 2 * K.Δ < S.w ∧
  (∀ H, Adm S H → K.Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S K.G) ∧
  (∀ H, Adm S H → K.Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S K.G ≤ Uf S H →
    ∀ z ∈ Icc (0:ℝ) 1, H z = K.G z)

lemma T0_strictMono : StrictMonoOn T0 (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) T0_cont.continuousOn ?_
  intro z hz
  rw [interior_Icc] at hz
  rw [(hasDerivAt_T0 hz.2).deriv]
  exact Tp0_pos hz.2

lemma u_nonneg (y : ℝ) (hy : 0 ≤ y) : 0 ≤ 1 - Real.exp (-y) := by
  have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma u2_cont : ContinuousOn (fun y : ℝ => -Real.exp (-y)) (Ioi 0) :=
  Continuous.continuousOn (by fun_prop)

lemma par_instance (P : Par) : Instance P.S P.R P.B.K0 :=
  ⟨⟨T0_zero, T0_strictMono, ⟨27/14, by norm_num, Tp0_zero_lim⟩, Tpp0_cont, u2_cont, u_nonneg,
    P.Q_strictMono⟩, P.B.Δ_pos, P.Δ_lt, P.eq4, fun _ hH hI => K_optimal P.B.K0 hH hI,
    fun _ hH hI hU => K_unique P.B.K0 hH hI hU⟩

lemma par_Tpp_neg (P : Par) : ∀ z ∈ Ioo (0:ℝ) P.R.a, P.R.Tpp z < 0 :=
  fun z hz => Tpp0_neg (by linarith [(show z < a0 from hz.2), a0_mem.2])

lemma inst1 : Instance S1 R1 B1.K0 :=
  ⟨⟨T1_zero, T1_strictMono, ⟨27/14/κ, by rw [← Tp1_zero]; exact Tp1_zero_gt, Tp1_zero_lim⟩,
    Tpp1_cont, u2_cont, u_nonneg, Q1_strictMono⟩, B1.Δ_pos, Δ_lt, eq4,
    fun _ hH hI => K_optimal B1.K0 hH hI, fun _ hH hI hU => K_unique B1.K0 hH hI hU⟩

/-- **ins:thm:S, final verdict** (see the file header) -/
theorem ins_thm_S_final :
    -- (I) the proved statement, for every instance of the standing assumptions
    (∀ (S : Setup) (R : Std S), ContinuousOn R.u2 (Ioi 0) → ∀ Δ : ℝ, 0 < Δ →
      Δ < ∫ z in (0:ℝ)..1, InsSF.Q S z →
      ∃ K : KKT S, S6Concl S R Δ K ∧
        (Threefold S K → (∀ x y, ¬ Band K x y) ∧ (∀ x y, ¬ ZBand K x y)) ∧
        (ContinuousOn (Dfun K R) (Ioo 0 1) →
          (¬ Threefold S K → (∃ x y, ZBand K x y) ∧
            ((∀ᵐ z, z ∈ Ioo (0:ℝ) R.a → R.Tpp z < 0) → ∃ x y, Band K x y)) ∧
          (∀ x1 y1 x2 y2 : ℝ, ZBand K x1 y1 → ZBand K x2 y2 → y1 ≤ x2 →
            (∀ x y, ZBand K x y → ¬ (y1 ≤ x ∧ y ≤ x2)) →
            ∀ᵐ z, z ∈ Ioo y1 x2 → deriv K.G z = S.m z))) ∧
    -- (II) P1: the band count fails for the proof's definition of a band
    (∃ (S : Setup) (R : Std S) (K : KKT S), Instance S R K ∧
      0 < volume {z | z ∈ Ioo (0:ℝ) R.a ∧ R.Tpp z = 0 ∧ Nf S K.G K.lam z = 0 ∧ deriv K.G z = 0} ∧
      ∀ c : ℝ, R.a ≤ c → c ≤ 1 →
        {k : ℝ × ℝ | MaxK K R c k.1 k.2} = {(0, c)} ∧
        ¬ ({b : ℝ × ℝ | Band K b.1 b.2}.Finite ∧
          {b : ℝ × ℝ | Band K b.1 b.2}.ncard ≤ {k : ℝ × ℝ | MaxK K R c k.1 k.2}.ncard) ∧
        ({b : ℝ × ℝ | ZBand K b.1 b.2}.Finite ∧
          {b : ℝ × ℝ | ZBand K b.1 b.2}.ncard ≤ {k : ℝ × ℝ | MaxK K R c k.1 k.2}.ncard)) ∧
    -- (III) P2: two consecutive bands whose gap is not a no-cover band
    (∃ (S : Setup) (R : Std S) (K : KKT S), Instance S R K ∧
      (∀ z ∈ Ioo (0:ℝ) R.a, R.Tpp z < 0) ∧
      (∀ c : ℝ, R.a ≤ c → c ≤ 1 → {k : ℝ × ℝ | MaxK K R c k.1 k.2}.Finite) ∧
      (∀ x y, Band K x y ↔ ZBand K x y) ∧
      ∃ s0 y1 x2 : ℝ, 0 < s0 ∧ s0 < y1 ∧ y1 < x2 ∧ x2 < R.a ∧
        Band K s0 y1 ∧ Band K x2 R.a ∧
        (∀ x y, Band K x y → (x = s0 ∧ y = y1) ∨ (x = x2 ∧ y = R.a)) ∧
        0 < volume {z | z ∈ Ioo y1 x2 ∧ 0 < deriv K.G z ∧ deriv K.G z < S.m z} ∧
        ¬ (∀ᵐ z, z ∈ Ioo y1 x2 → deriv K.G z = S.m z) ∧
        ¬ ContinuousOn (Dfun K R) (Ioo 0 1)) ∧
    -- (IV) P3: neither deductible nor threefold, and no coinsurance band
    (∃ (S : Setup) (R : Std S) (K : KKT S), Instance S R K ∧
      (∀ z ∈ Ioo (0:ℝ) R.a, R.Tpp z < 0) ∧
      (∀ c : ℝ, R.a ≤ c → c ≤ 1 → {k : ℝ × ℝ | MaxK K R c k.1 k.2}.Finite) ∧
      ¬ Threefold S K ∧ (∀ x y, ¬ Band K x y) ∧ (∀ x y, ¬ ZBand K x y) ∧
      ¬ ContinuousOn (Dfun K R) (Ioo 0 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (I)
    intro S R hu2c Δ hΔ0 hΔ1
    obtain ⟨K, hK⟩ := S6_holds R hu2c hΔ0 hΔ1
    refine ⟨K, hK, fun ⟨s, z1, h⟩ => threefold_no_band K R h, fun hDc => ⟨fun hnot =>
      band_of_not_threefold K R hu2c hDc hnot, fun x1 y1 x2 y2 h1 h2 hle hcons =>
      separation_nocover K R hu2c hDc h1 h2 hle hcons⟩⟩
  · -- (II) P1
    refine ⟨S1, R1, B1.K0, inst1, ?_, fun c hc hc1 => ?_⟩
    · refine vol_pos_of_ae E1_pos ?_
      filter_upwards [B1.deriv_eq B1.K0 rfl] with z hd hz
      have h := E1_sub hz
      have hRa : R1.a = a1 := rfl
      have hs : B1.s0 = 1/25 := rfl
      have hza : z < a1 := by linarith [h.2, a1_mem.1]
      have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.1], by linarith [a1_mem.2]⟩
      refine ⟨⟨by linarith [h.1], by rw [hRa]; exact hza⟩, Tpp1_zero hz, ?_, ?_⟩
      · show Nf S1 B1.F.Gs B1.F.lam z = 0
        exact B1.F.Nf_mid ⟨by rw [B1.F_s0, hs]; linarith [h.1], by rw [B1.F_a, hRa]; exact hza.le⟩
      · rw [hd hzI, if_pos ⟨by rw [hs]; linarith [h.1], by rw [hRa]; exact hza⟩]
        show -Tpp1 z / Tp1 z / 1 = 0
        rw [Tpp1_zero hz]; simp
    have hmax := Fl1.maxK_eq B1.K0 rfl hc hc1
    refine ⟨hmax, Fl1.count_fails B1.K0 rfl hc hc1, ?_⟩
    exact ZBand_count B1.K0 R1 u2_cont hc (by rw [hmax]; exact finite_singleton _)
  · -- (III) P2
    set P := P2
    set Gp := P.G
    have hK : P.B.K0.Δ = P.B.Δ := rfl
    have hs0 : P.B.s0 = a0/4 := rfl
    have hy1 : Gp.y1 = a0/2 := rfl
    have hx2 : Gp.x2 = 3*a0/4 := rfl
    have hRa : P.R.a = a0 := rfl
    have ha := a0_mem.1
    have hsy : P.B.s0 < Gp.y1 := by rw [hs0, hy1]; linarith
    have hxa : Gp.x2 < P.R.a := by rw [hx2, hRa]; linarith
    have hiff := fun x y => Gp.band_iff_zband P.B.K0 hK (x := x) (y := y)
    have hb1 := Gp.band_left P.B.K0 hK hsy
    have hb2 := Gp.band_right P.B.K0 hK hxa
    refine ⟨P.S, P.R, P.B.K0, par_instance P, par_Tpp_neg P,
      fun c hc hc1 => Gp.maxK_finite P.B.K0 hK hc hc1, hiff,
      P.B.s0, Gp.y1, Gp.x2, by rw [hs0]; linarith, hsy, Gp.hy1x2, hxa, hb1, hb2,
      fun x y h => Gp.band_cases P.B.K0 hK h, Gp.gap_coins P.B.K0 hK,
      Gp.gap_not_nocover P.B.K0 hK, fun hDc => ?_⟩
    refine Gp.gap_not_nocover P.B.K0 hK (separation_nocover P.B.K0 P.R u2_cont hDc
      ((hiff _ _).1 hb1) ((hiff _ _).1 hb2) Gp.hy1x2.le (fun x y hz hxy => ?_))
    rcases Gp.band_cases P.B.K0 hK ((hiff _ _).2 hz) with ⟨e1, -⟩ | ⟨-, e2⟩
    · rw [e1] at hxy; linarith [hxy.1]
    · rw [e2] at hxy; linarith [hxy.2]
  · -- (IV) P3
    set P := P3
    set Gp := P.G
    have hK : P.B.K0.Δ = P.B.Δ := rfl
    have hsy : Gp.y1 = P.B.s0 := rfl
    have hxa : Gp.x2 = P.R.a := rfl
    have hiff := fun x y => Gp.band_iff_zband P.B.K0 hK (x := x) (y := y)
    have hnob : ∀ x y, ¬ Band P.B.K0 x y := by
      intro x y h
      have hlt := h.1.2.1
      rcases Gp.band_cases P.B.K0 hK h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2, hsy] at hlt; exact lt_irrefl _ hlt
      · rw [e1, e2, hxa] at hlt; exact lt_irrefl _ hlt
    have hnoz : ∀ x y, ¬ ZBand P.B.K0 x y := fun x y h => hnob x y ((hiff x y).2 h)
    have hnot := Gp.not_threefold P.B.K0 hK
    refine ⟨P.S, P.R, P.B.K0, par_instance P, par_Tpp_neg P,
      fun c hc hc1 => Gp.maxK_finite P.B.K0 hK hc hc1, hnot, hnob, hnoz, fun hDc => ?_⟩
    obtain ⟨x, y, h⟩ := (band_of_not_threefold P.B.K0 P.R u2_cont hDc hnot).1
    exact hnoz x y h

end InsS7Final

#print axioms InsS7.threefold_no_band
#print axioms InsS7.Gap.band_cases
#print axioms InsS7.Gap.gap_not_nocover
#print axioms InsS7.Gap.not_threefold
#print axioms InsS7.Gap.maxK_finite
#print axioms InsS7.Gap.gap_no_nocover_interval
#print axioms InsS7.Flat.count_fails
#print axioms InsS7.Flat.maxK_eq
#print axioms InsS7.Z_piece
#print axioms InsS7.band_of_not_threefold
#print axioms InsS7.separation_nocover
#print axioms InsS7T0.exists_fat
#print axioms InsS7T0.Par.Δ_lt
#print axioms InsS7T1.Tp1_anti
#print axioms InsS7T1.exists_tangent1
#print axioms InsS7Final.ins_thm_S_final
