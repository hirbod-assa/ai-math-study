import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert5_300 : CertP 5 [1, 1, 2, 2, 2, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [29, 0] [0, 0] [31, 28] [0, 0] [0, 0] [30, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 30 1 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_301 : CertP 5 [1, 1, 2, 2, 3, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 3, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [21, 0, 0] [0, 0, 0] [31, 28, 16] [0, 0, 0] [0, 0, 0] [30, 24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 1 28 29 30 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 2 5 7 26 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 5 16 21 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 26 5 (by decide) (by decide)
  have r5 := rowIIIb h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

end FanO
