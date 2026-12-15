import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert6_300 : CertP 6 [-1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [31] [32] [7] [0] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_301 : CertP 6 [-1, -1, -1, 0, 0, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [23] [32] [7] [0] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 8 32 40 55 31 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_302 : CertP 6 [-1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [62, 20] [32, 0] [7, 0] [1, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 11 32 43 52 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_303 : CertP 6 [-1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [30, 4] [32, 0] [7, 0] [1, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_304 : CertP 6 [-1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [30] [32] [7] [1] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_305 : CertP 6 [-1, -1, -1, 0, 0, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [22] [32] [7] [1] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 8 33 41 55 30 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_306 : CertP 6 [-1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [28] [32] [7] [3] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 35 28 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_307 : CertP 6 [-1, -1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [20] [32] [7] [3] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 8 35 43 55 28 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 35 28 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_308 : CertP 6 [-1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [40] [0] [32] [7] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 63 (by decide) 7 40 47 56 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_309 : CertP 6 [-1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [56] [0] [32] [7] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 31 32 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_310 : CertP 6 [-1, -1, -1, 0, 0, 1, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [41, 0] [0, 0] [32, 0] [7, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 8 15 56 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 33 41 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_311 : CertP 6 [-1, -1, -1, 0, 0, 1, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [57, 0] [0, 0] [32, 0] [7, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 56 57 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 32 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_312 : CertP 6 [-1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [43, 0] [0, 0] [32, 0] [7, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 4 43 47 59 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_313 : CertP 6 [-1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [59, 0] [0, 0] [32, 0] [7, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 32 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_314 : CertP 6 [-1, -1, -1, 0, 0, 2, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 2, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [31, 22] [32, 32] [7, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 8 9 62 55 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 9 32 41 54 31 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_315 : CertP 6 [-1, -1, -1, 0, 0, 2, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 2, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [31, 20] [32, 32] [7, 0] [0, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 11 32 43 52 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_316 : CertP 6 [-1, -1, -1, 0, 0, 2, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 2, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [30, 20] [32, 32] [7, 0] [1, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 11 32 43 52 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-1 : ℝ) * q0 + (-2 : ℝ) * q2

theorem cert6_317 : CertP 6 [-1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [47, 38, 0] [48, 0, 0] [7, 0, 0] [0, 0, 0] [62, 32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 24 25 62 39 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert6_318 : CertP 6 [-1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [47, 6] [48, 0] [7, 0] [0, 0] [62, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 56 57 62 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_319 : CertP 6 [-1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [15, 6] [48, 0] [7, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 56 57 62 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_320 : CertP 6 [-1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [47, 36, 0] [48, 0, 0] [7, 0, 0] [0, 0, 0] [60, 32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 24 27 60 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert6_321 : CertP 6 [-1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [47, 4] [48, 0] [7, 0] [0, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_322 : CertP 6 [-1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [15, 4] [48, 0] [7, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_323 : CertP 6 [-1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [47, 0] [48, 0] [7, 0] [0, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_324 : CertP 6 [-1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [15] [48] [7] [0] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_325 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [46, 36, 0] [48, 0, 0] [7, 0, 0] [1, 0, 0] [60, 32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 3 24 27 60 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 63 (by decide) 14 17 31 46 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 49 14 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert6_326 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [46, 4] [48, 0] [7, 0] [1, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 14 17 31 46 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 49 14 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_327 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [14, 4] [48, 0] [7, 0] [1, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 49 14 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_328 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [46, 0] [48, 0] [7, 0] [1, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 14 17 31 46 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 49 14 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_329 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [14] [48] [7] [1] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 49 14 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_330 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [44, 0] [48, 0] [7, 0] [3, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 12 19 31 44 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 51 12 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_331 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [12] [48] [7] [3] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 51 12 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_332 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 0, -1] 1 (by decide) (by decide) [24] [0] [48] [7] [15] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 15 48 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 39 24 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_333 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [56] [0] [48] [7] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 48 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_334 : CertP 6 [-1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [56, 16] [0, 0] [48, 0] [7, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_335 : CertP 6 [-1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [25, 0] [0, 0] [48, 0] [7, 0] [15, 1] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 24 25 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 48 63 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 39 24 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_336 : CertP 6 [-1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [57, 0] [0, 0] [48, 0] [7, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 56 57 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 48 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_337 : CertP 6 [-1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [57, 16] [0, 0] [48, 0] [7, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 56 57 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_338 : CertP 6 [-1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 0, -1] 2 (by decide) (by decide) [27, 0] [0, 0] [48, 0] [7, 0] [15, 3] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 24 27 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 48 63 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 39 24 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_339 : CertP 6 [-1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [59, 0] [0, 0] [48, 0] [7, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 48 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_340 : CertP 6 [-1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [59, 16] [0, 0] [48, 0] [7, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_341 : CertP 6 [-1, -1, -1, 0, 1, 1, 3, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 3, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [57, 17, 0] [0, 0, 0] [48, 0, 0] [7, 0, 0] [31, 1, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 56 57 (by decide) (by decide)
  have r2 := rowI1 hpc1 1 16 17 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_342 : CertP 6 [-1, -1, -1, 0, 1, 1, 3, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 3, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [59, 17, 0] [0, 0, 0] [48, 0, 0] [7, 0, 0] [31, 3, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 16 17 (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_343 : CertP 6 [-1, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0] 3 (by decide) (by decide) [59, 19, 0] [0, 0, 0] [48, 0, 0] [7, 0, 0] [31, 3, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 12 19 31 51 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_344 : CertP 6 [-1, -1, 0, 0, 0, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 58] [0, 0] [3, 0] [0, 0] [62, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_345 : CertP 6 [-1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 50] [0, 0] [3, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 2 13 15 50 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_346 : CertP 6 [-1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [63, 34] [0, 0] [3, 0] [0, 0] [62, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 28 29 62 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 28 31 35 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_347 : CertP 6 [-1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 2] [0, 0] [3, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_348 : CertP 6 [-1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [63] [0] [3] [0] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_349 : CertP 6 [-1, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [59] [0] [3] [0] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_350 : CertP 6 [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [51] [0] [3] [0] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 12 15 51 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_351 : CertP 6 [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [35] [0] [3] [0] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 28 31 35 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_352 : CertP 6 [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [3] [0] [3] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_353 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [62] [0] [3] [1] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_354 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [58] [0] [3] [1] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_355 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [50] [0] [3] [1] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 2 13 15 50 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_356 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [34] [0] [3] [1] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 28 29 62 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 28 31 35 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_357 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [2] [0] [3] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_358 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [0] [0] [3] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_359 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [4] [0] [0] [3] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_360 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [12] [0] [0] [3] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_361 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [28] [0] [0] [3] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 28 31 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_362 : CertP 6 [-1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [60] [0] [0] [3] [63] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_363 : CertP 6 [-1, -1, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [5, 0] [0, 0] [0, 0] [3, 0] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_364 : CertP 6 [-1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [13, 0] [0, 0] [0, 0] [3, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 12 13 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_365 : CertP 6 [-1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [29, 0] [0, 0] [0, 0] [3, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 28 31 60 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_366 : CertP 6 [-1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1] 2 (by decide) (by decide) [61, 0] [0, 0] [0, 0] [3, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 60 61 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_367 : CertP 6 [-1, -1, 0, 0, 0, 1, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 26] [32, 0] [3, 0] [0, 0] [62, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 5 32 37 58 31 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_368 : CertP 6 [-1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 18] [32, 0] [3, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 2 45 47 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 15 32 47 48 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_369 : CertP 6 [-1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 2] [32, 0] [3, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_370 : CertP 6 [-1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [31] [32] [3] [0] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_371 : CertP 6 [-1, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [27] [32] [3] [0] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 4 32 36 59 31 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_372 : CertP 6 [-1, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [19] [32] [3] [0] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 63 (by decide) 3 44 47 19 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 15 32 47 48 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_373 : CertP 6 [-1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [30] [32] [3] [1] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_374 : CertP 6 [-1, -1, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [26] [32] [3] [1] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 4 33 37 59 30 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_375 : CertP 6 [-1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [18] [32] [3] [1] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 12 15 51 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 12 33 45 51 30 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_376 : CertP 6 [-1, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [36] [0] [32] [3] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_377 : CertP 6 [-1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [44] [0] [32] [3] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 12 32 44 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_378 : CertP 6 [-1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [60] [0] [32] [3] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 31 32 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_379 : CertP 6 [-1, -1, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [37, 0] [0, 0] [32, 0] [3, 0] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 33 37 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_380 : CertP 6 [-1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [45, 0] [0, 0] [32, 0] [3, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 44 45 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 12 32 44 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_381 : CertP 6 [-1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [61, 0] [0, 0] [32, 0] [3, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 60 61 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 32 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_382 : CertP 6 [-1, -1, 0, 0, 0, 2, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 2, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [31, 26] [32, 32] [3, 0] [0, 0] [62, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 5 32 37 58 31 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_383 : CertP 6 [-1, -1, 0, 0, 0, 2, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 0, 2, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [31, 18] [32, 32] [3, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 2 45 47 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 15 32 47 48 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_384 : CertP 6 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [63, 42, 0] [48, 0, 0] [3, 0, 0] [0, 0, 0] [62, 56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 5 48 53 58 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 63 (by decide) 10 21 31 42 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert6_385 : CertP 6 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 10] [48, 0] [3, 0] [0, 0] [62, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 5 48 53 58 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_386 : CertP 6 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [47, 34, 0] [48, 0, 0] [3, 0, 0] [0, 0, 0] [62, 32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 28 29 62 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 28 31 35 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert6_387 : CertP 6 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [47, 2] [48, 0] [3, 0] [0, 0] [62, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_388 : CertP 6 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [15, 2] [48, 0] [3, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_389 : CertP 6 [-1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [47, 0] [48, 0] [3, 0] [0, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_390 : CertP 6 [-1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [15] [48] [3] [0] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_391 : CertP 6 [-1, -1, 0, 0, 1, 1, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [43, 0] [48, 0] [3, 0] [0, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 4 16 20 59 47 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_392 : CertP 6 [-1, -1, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [11] [48] [3] [0] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 4 48 52 59 15 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_393 : CertP 6 [-1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [46, 0] [48, 0] [3, 0] [1, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 14 17 31 46 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 49 14 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_394 : CertP 6 [-1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [14] [48] [3] [1] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 49 14 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_395 : CertP 6 [-1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [42, 0] [48, 0] [3, 0] [1, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 4 17 21 59 46 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 14 17 31 46 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 49 14 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_396 : CertP 6 [-1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [10] [48] [3] [1] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 4 49 53 59 14 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 49 14 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_397 : CertP 6 [-1, -1, 0, 0, 1, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 1, 1, 1, 0, 0, -1] 1 (by decide) (by decide) [20] [0] [48] [3] [7] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 63 (by decide) 3 28 31 35 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 8 20 28 55 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 35 28 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1

theorem cert6_398 : CertP 6 [-1, -1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [52] [0] [48] [3] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 4 48 52 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 3 60 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_399 : CertP 6 [-1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, -1] 1 (by decide) (by decide) [28] [0] [48] [3] [15] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 63 (by decide) 3 28 31 35 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 15 48 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 35 28 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

end FanO
