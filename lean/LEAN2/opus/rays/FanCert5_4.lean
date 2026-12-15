import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert5_240 : CertP 5 [0, 0, 1, 1, 2, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [10, 0] [28, 16] [0, 0] [0, 0] [30, 24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 1 20 21 30 11 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 3 20 23 11 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 16 15 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 28 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert5_241 : CertP 5 [0, 0, 1, 1, 2, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [20, 0] [0, 0] [28, 16] [0, 0] [0, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 3 20 23 28 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_242 : CertP 5 [0, 0, 1, 1, 2, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [21, 0] [0, 0] [28, 16] [0, 0] [1, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 20 21 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 3 20 23 28 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_243 : CertP 5 [0, 0, 1, 1, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [23, 0] [0, 0] [28, 16] [0, 0] [3, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 28 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_244 : CertP 5 [0, 0, 1, 1, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [31, 20] [0, 0] [28, 16] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 3 20 23 28 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_245 : CertP 5 [0, 0, 1, 1, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [31, 21] [0, 0] [28, 16] [0, 0] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 20 21 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 3 20 23 28 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_246 : CertP 5 [0, 1, 1, 1, 1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [29, 0] [30, 0] [0, 0] [0, 0] [31, 28] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 1 2 3 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 30 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_247 : CertP 5 [0, 1, 1, 1, 1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [25, 0] [30, 0] [0, 0] [0, 0] [31, 24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 1 6 7 25 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 30 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_248 : CertP 5 [0, 1, 1, 1, 1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [17, 0] [30, 0] [0, 0] [0, 0] [31, 16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 1 14 15 17 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 30 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_249 : CertP 5 [0, 1, 1, 1, 1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [1] [30] [0] [0] [31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 30 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert5_250 : CertP 5 [0, 1, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [0] [30] [0] [0] [30] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 30 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 30 1 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_251 : CertP 5 [0, 1, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [2] [0] [30] [0] [0] [28] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert5_252 : CertP 5 [0, 1, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [6] [0] [30] [0] [0] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 6 7 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert5_253 : CertP 5 [0, 1, 1, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [14] [0] [30] [0] [0] [16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 14 15 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert5_254 : CertP 5 [0, 1, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [30] [0] [30] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert5_255 : CertP 5 [0, 1, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, -1, -1, -1] 1 (by decide) (by decide) [3] [0] [30] [0] [1] [28] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 30 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_256 : CertP 5 [0, 1, 1, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [7] [0] [30] [0] [1] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 30 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_257 : CertP 5 [0, 1, 1, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [15] [0] [30] [0] [1] [16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 30 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_258 : CertP 5 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [31] [0] [30] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 30 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert5_259 : CertP 5 [0, 1, 1, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [7, 2] [0, 0] [30, 0] [0, 0] [3, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_260 : CertP 5 [0, 1, 1, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [15, 2] [0, 0] [30, 0] [0, 0] [3, 0] [16, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_261 : CertP 5 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [31, 2] [0, 0] [30, 0] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert5_262 : CertP 5 [0, 1, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [15, 6] [0, 0] [30, 0] [0, 0] [7, 0] [16, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 6 7 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_263 : CertP 5 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [31, 6] [0, 0] [30, 0] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 6 7 30 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert5_264 : CertP 5 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [31, 14] [0, 0] [30, 0] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 14 15 30 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert5_265 : CertP 5 [0, 1, 1, 1, 2, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [13, 0] [30, 16] [0, 0] [0, 0] [31, 28] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 16 18 (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 18 13 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_266 : CertP 5 [0, 1, 1, 1, 2, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [9, 0] [30, 16] [0, 0] [0, 0] [31, 24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 22 23 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 22 9 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_267 : CertP 5 [0, 1, 1, 1, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [18, 0] [0, 0] [30, 16] [0, 0] [0, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 16 18 (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_268 : CertP 5 [0, 1, 1, 1, 2, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [22, 0] [0, 0] [30, 16] [0, 0] [0, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 22 23 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_269 : CertP 5 [0, 1, 1, 1, 2, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [19, 0] [0, 0] [30, 16] [0, 0] [1, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 30 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 16 19 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_270 : CertP 5 [0, 1, 1, 1, 2, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [23, 0] [0, 0] [30, 16] [0, 0] [1, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 30 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_271 : CertP 5 [0, 1, 1, 1, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [23, 2] [0, 0] [30, 16] [0, 0] [3, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_272 : CertP 5 [0, 1, 1, 1, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [31, 18] [0, 0] [30, 16] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 16 18 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_273 : CertP 5 [0, 1, 1, 1, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [31, 22] [0, 0] [30, 16] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 22 23 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_274 : CertP 5 [0, 1, 1, 1, 3, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [23, 18, 0] [0, 0, 0] [30, 16, 16] [0, 0, 0] [3, 0, 0] [24, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 16 18 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert5_275 : CertP 5 [0, 1, 1, 2, 2, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [21, 0, 0] [30, 24, 0] [0, 0, 0] [0, 0, 0] [31, 28, 16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 1 10 11 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 31 (by decide) 4 11 15 20 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 31 (by decide) 24 7 (by decide) (by decide)
  have r6 := rowIIIb h3 31 (by decide) 30 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert5_276 : CertP 5 [0, 1, 1, 2, 2, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [5, 0] [30, 24] [0, 0] [0, 0] [31, 28] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 26 5 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_277 : CertP 5 [0, 1, 1, 2, 2, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [10, 0] [0, 0] [30, 24] [0, 0] [0, 0] [28, 16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 31 (by decide) 5 10 15 26 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have r5 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert5_278 : CertP 5 [0, 1, 1, 2, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [26, 0] [0, 0] [30, 24] [0, 0] [0, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_279 : CertP 5 [0, 1, 1, 2, 2, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 1, 0, -1, -1, -2] 2 (by decide) (by decide) [11, 0] [0, 0] [30, 24] [0, 0] [1, 0] [28, 16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 30 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 8 11 (by decide) (by decide)
  have r2 := rowI2 hpc1 31 (by decide) 7 8 15 24 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert5_280 : CertP 5 [0, 1, 1, 2, 2, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [27, 0] [0, 0] [30, 24] [0, 0] [1, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 30 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 24 27 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_281 : CertP 5 [0, 1, 1, 2, 2, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 1, 1, 0, 0, -2] 2 (by decide) (by decide) [15, 10] [0, 0] [30, 24] [0, 0] [3, 0] [16, 16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 31 (by decide) 5 10 15 26 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert5_282 : CertP 5 [0, 1, 1, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [31, 10] [0, 0] [30, 24] [0, 0] [3, 0] [16, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 31 (by decide) 5 10 15 26 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_283 : CertP 5 [0, 1, 1, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [31, 26] [0, 0] [30, 24] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_284 : CertP 5 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [31, 31, 10] [0, 0, 0] [30, 24, 0] [0, 0, 0] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 31 (by decide) 5 10 15 26 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert5_285 : CertP 5 [1, 1, 1, 1, 1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [0] [31] [0] [0] [31] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 31 0 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_286 : CertP 5 [1, 1, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [1] [0] [31] [0] [0] [30] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 30 1 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_287 : CertP 5 [1, 1, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [3] [0] [31] [0] [0] [28] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_288 : CertP 5 [1, 1, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [7] [0] [31] [0] [0] [24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_289 : CertP 5 [1, 1, 1, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [15] [0] [31] [0] [0] [16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_290 : CertP 5 [1, 1, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [31] [0] [31] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert5_291 : CertP 5 [1, 1, 1, 1, 2, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [17, 0] [0, 0] [31, 16] [0, 0] [0, 0] [30, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 16 17 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 30 1 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_292 : CertP 5 [1, 1, 1, 1, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [19, 0] [0, 0] [31, 16] [0, 0] [0, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 16 19 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_293 : CertP 5 [1, 1, 1, 1, 2, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [23, 0] [0, 0] [31, 16] [0, 0] [0, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_294 : CertP 5 [1, 1, 1, 2, 2, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [9, 0] [0, 0] [31, 24] [0, 0] [0, 0] [30, 16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 1 24 25 30 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 6 9 15 22 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 22 9 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 24 7 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_295 : CertP 5 [1, 1, 1, 2, 2, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [25, 0] [0, 0] [31, 24] [0, 0] [0, 0] [30, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 24 25 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 30 1 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_296 : CertP 5 [1, 1, 1, 2, 2, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [11, 0] [0, 0] [31, 24] [0, 0] [0, 0] [28, 16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 8 11 (by decide) (by decide)
  have r2 := rowI2 hpc1 31 (by decide) 7 8 15 24 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 16 15 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert5_297 : CertP 5 [1, 1, 1, 2, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [27, 0] [0, 0] [31, 24] [0, 0] [0, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 24 27 (by decide) (by decide)
  have r2 := rowIIIa h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_298 : CertP 5 [1, 1, 2, 2, 2, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [5, 0] [0, 0] [31, 28] [0, 0] [0, 0] [30, 24] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 1 28 29 30 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 2 5 7 26 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 26 5 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_299 : CertP 5 [1, 1, 2, 2, 2, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [13, 0] [0, 0] [31, 28] [0, 0] [0, 0] [30, 16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 1 28 29 30 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 2 13 15 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 18 13 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 28 3 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

end FanO
