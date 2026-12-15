import FanCert

/-!
# Shapes of the per-ray certificate theorems

`CertP n g` : for all set functions `v⁺, v⁻` on `Fin n` with `v±(∅) = 0`, `v±(S) = 1` and all `λ`,
conditions (i), (ii), (iii) (`LPF.CondA`) imply `V(X+Y) - V(X) - V(Y) ≥ 0` at `(X, Y) = ofZ n g`.
(Monotonicity of `v±` and `λ > 0` are not assumed; `λ ≥ 1` follows from (iii) at `S`.)
-/

set_option linter.all false

namespace FanO

def CertP (n : ℕ) (g : List ℤ) : Prop :=
  ∀ (vp vm : Finset (Fin n) → ℝ) (lam : ℝ), vp ∅ = 0 → vp Finset.univ = 1 → vm ∅ = 0 →
    vm Finset.univ = 1 → LPF.CondA vp vm lam → 0 ≤ Fgap vp vm lam (ofZ n g)

def AllP (P : List ℤ → Prop) : List (List ℤ) → Prop
  | [] => True
  | g :: gs => P g ∧ AllP P gs

theorem AllP_append {P : List ℤ → Prop} : ∀ {l1 l2 : List (List ℤ)}, AllP P l1 → AllP P l2 → AllP P (l1 ++ l2)
  | [], _, _, h2 => h2
  | _ :: _, _, h1, h2 => ⟨h1.1, AllP_append h1.2 h2⟩

theorem AllP_mem {P : List ℤ → Prop} : ∀ {l : List (List ℤ)}, AllP P l → ∀ g ∈ l, P g
  | [], _, g, hg => by simp at hg
  | _ :: _, h, g, hg => by
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h.1
    · exact AllP_mem h.2 g hg

theorem Fgap_masks {n : ℕ} {vp vm : Finset (Fin n) → ℝ} (lam : ℝ) (hvp : vp ∅ = 0) (hvm : vm ∅ = 0)
    (g : List ℤ) (M : ℕ) (hM' : g.all (fun x => decide (x.natAbs ≤ M)) = true)
    (hMz : ∀ i : Fin n, (g.getD i 0 + g.getD (n + i) 0).natAbs ≤ M)
    (pz nz px nx py ny : List ℕ)
    (h1 : posMasks n (fun i => g.getD i 0 + g.getD (n + i) 0) M = pz)
    (h2 : negMasks n (fun i => g.getD i 0 + g.getD (n + i) 0) M = nz)
    (h3 : posMasks n (fun i => g.getD i 0) M = px) (h4 : negMasks n (fun i => g.getD i 0) M = nx)
    (h5 : posMasks n (fun i => g.getD (n + i) 0) M = py) (h6 : negMasks n (fun i => g.getD (n + i) 0) M = ny) :
    Fgap vp vm lam (ofZ n g) =
      ((pz.map (fun m => vp (sb n m))).sum - lam * (nz.map (fun m => vm (sb n m))).sum) -
      ((px.map (fun m => vp (sb n m))).sum - lam * (nx.map (fun m => vm (sb n m))).sum) -
      ((py.map (fun m => vp (sb n m))).sum - lam * (ny.map (fun m => vm (sb n m))).sum) := by
  rw [Fgap_ofZ lam hvp hvm g M hM' hMz, h1, h2, h3, h4, h5, h6]

/-- from certificates for a complete list to every extreme ray -/
theorem rayineq_of_certs {n : ℕ} (L : List (List ℤ)) (hc : ∀ g ∈ L, CertP n g)
    (hcomp : ∀ p : Pt n, FanRay p → ∃ g ∈ L, ∃ c : ℝ, 0 < c ∧ p = c • ofZ n g)
    {vp vm : Finset (Fin n) → ℝ} {lam : ℝ} (hvp0 : vp ∅ = 0) (hvp1 : vp Finset.univ = 1)
    (hvm0 : vm ∅ = 0) (hvm1 : vm Finset.univ = 1) (hA : LPF.CondA vp vm lam) :
    ∀ p : Pt n, FanRay p → 0 ≤ Fgap vp vm lam p := by
  intro p hp
  obtain ⟨g, hg, c, hc0, rfl⟩ := hcomp p hp
  rw [Fgap_hom hvp0 hvm0 c _ hc0.le]
  exact mul_nonneg hc0.le (hc g hg vp vm lam hvp0 hvp1 hvm0 hvm1 hA)

end FanO
