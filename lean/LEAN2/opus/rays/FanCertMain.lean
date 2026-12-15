import FanCertAll3
import FanCertAll4
import FanCertAll5
import FanRays3
import FanRays4
import FanRays5

/-!
# `amb:prop:cert` for n = 3, 4, 5

For every extreme ray of the fan (every `FanRay p`, not only the listed ones: the lists are proved
complete), the exact certificates prove `V(X+Y) ≥ V(X) + V(Y)` from (i)-(iii) and the normalisations
`v±(∅) = 0`, `v±(S) = 1` (no monotonicity, no `λ > 0` assumed).  As a consequence the certificates
alone, with the cell decomposition, give the theorem (A) ⇒ (B) for n = 3, 4, 5 without Lemma GH and
without `amb:lem:acv` (`suff_by_certs`).
-/

set_option linter.all false

namespace FanO

theorem cert_rays3 {vp vm : Finset (Fin 3) → ℝ} {lam : ℝ} (h0 : vp ∅ = 0) (h1 : vp Finset.univ = 1)
    (h2 : vm ∅ = 0) (h3 : vm Finset.univ = 1) (hA : LPF.CondA vp vm lam) :
    ∀ p : Pt 3, FanRay p → 0 ≤ Fgap vp vm lam p :=
  rayineq_of_certs listed3 (certL3_eq ▸ certs3_all) rays3_complete h0 h1 h2 h3 hA

theorem cert_rays4 {vp vm : Finset (Fin 4) → ℝ} {lam : ℝ} (h0 : vp ∅ = 0) (h1 : vp Finset.univ = 1)
    (h2 : vm ∅ = 0) (h3 : vm Finset.univ = 1) (hA : LPF.CondA vp vm lam) :
    ∀ p : Pt 4, FanRay p → 0 ≤ Fgap vp vm lam p :=
  rayineq_of_certs listed4 (certL4_eq ▸ certs4_all) rays4_complete h0 h1 h2 h3 hA

theorem cert_rays5 {vp vm : Finset (Fin 5) → ℝ} {lam : ℝ} (h0 : vp ∅ = 0) (h1 : vp Finset.univ = 1)
    (h2 : vm ∅ = 0) (h3 : vm Finset.univ = 1) (hA : LPF.CondA vp vm lam) :
    ∀ p : Pt 5, FanRay p → 0 ≤ Fgap vp vm lam p :=
  rayineq_of_certs listed5 (certL5_eq ▸ certs5_all) rays5_complete h0 h1 h2 h3 hA

/-- the theorem (A) ⇒ (B) for n = 3, 4, 5 from the certificates alone -/
theorem suff_by_certs (n : ℕ) (hn : 3 ≤ n ∧ n ≤ 5) {vp vm : Finset (Fin n) → ℝ} {lam : ℝ}
    (hvp : LPF.IsCapacity vp) (hvm : LPF.IsCapacity vm) (hlam : 0 < lam) (hA : LPF.CondA vp vm lam) :
    LPF.ACSuperadditive (LPF.PT vp vm lam) := by
  obtain ⟨h3, h5⟩ := hn
  interval_cases n
  · exact suff_of_rayineq (fun a b c ha hb _ hc => cert_rays3 ha.empty ha.univ hb.empty hb.univ hc) hvp hvm hlam hA
  · exact suff_of_rayineq (fun a b c ha hb _ hc => cert_rays4 ha.empty ha.univ hb.empty hb.univ hc) hvp hvm hlam hA
  · exact suff_of_rayineq (fun a b c ha hb _ hc => cert_rays5 ha.empty ha.univ hb.empty hb.univ hc) hvp hvm hlam hA

end FanO

#print axioms FanO.cert_rays3
#print axioms FanO.cert_rays4
#print axioms FanO.cert_rays5
#print axioms FanO.suff_by_certs
