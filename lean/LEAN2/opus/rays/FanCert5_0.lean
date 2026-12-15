import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert5_0 : CertP 5 [-3, -2, -2, -1, -1, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [21, 0, 0] [0, 0, 0] [31, 7, 1] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 1 10 11 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 31 (by decide) 4 11 15 20 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have r6 := rowIIIb h3 31 (by decide) 15 16 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert5_1 : CertP 5 [-3, -1, -1, -1, 0, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, 0, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [29, 9, 0] [0, 0, 0] [15, 1, 1] [3, 0, 0] [24, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 22 23 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 1 2 3 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert5_2 : CertP 5 [-2, -2, -2, -1, -1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -2, -1, -1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [0, 0] [23, 0] [0, 0] [31, 7] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 7 8 15 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 15 16 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_3 : CertP 5 [-2, -2, -2, -1, -1, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -2, -1, -1, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [0, 0] [22, 0] [0, 0] [31, 7] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 1 24 25 30 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 6 9 15 22 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 1 30 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 15 16 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert5_4 : CertP 5 [-2, -2, -2, -1, -1, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -2, -1, -1, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [0, 0] [20, 0] [0, 0] [31, 7] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 4 11 15 20 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 15 16 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert5_5 : CertP 5 [-2, -2, -1, -1, -1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, -1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [0, 0] [27, 0] [0, 0] [31, 3] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 3 4 7 27 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 7 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_6 : CertP 5 [-2, -2, -1, -1, -1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, -1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [0, 0] [19, 0] [0, 0] [31, 3] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 3 12 15 19 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 15 16 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_7 : CertP 5 [-2, -2, -1, -1, -1, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, -1, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [0, 0] [26, 0] [0, 0] [31, 3] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r2 := rowI2 hpc1 31 (by decide) 2 5 7 29 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 3 28 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 5 26 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_8 : CertP 5 [-2, -2, -1, -1, -1, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, -1, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [0, 0] [18, 0] [0, 0] [31, 3] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 1 28 29 30 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 2 13 15 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 1 30 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 15 16 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert5_9 : CertP 5 [-2, -2, -1, -1, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [31, 31, 10] [0, 0, 0] [15, 3, 0] [0, 0, 0] [30, 24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 1 20 21 30 11 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 3 20 23 11 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert5_10 : CertP 5 [-2, -2, -1, -1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 11] [0, 0] [15, 3] [0, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 3 20 23 11 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_11 : CertP 5 [-2, -2, -1, -1, 0, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 10] [0, 0] [15, 3] [1, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 1 20 21 30 11 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 3 20 23 11 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 1 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert5_12 : CertP 5 [-2, -2, -1, -1, 0, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [0, 0] [27, 0] [0, 0] [15, 3] [7, 0] [16, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 3 4 7 27 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 15 16 31 16 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 7 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_13 : CertP 5 [-2, -2, -1, -1, 0, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [0, 0] [11, 0] [0, 0] [15, 3] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 3 20 23 11 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 7 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_14 : CertP 5 [-2, -2, -1, -1, 0, 2, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 2, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [30, 10] [0, 0] [15, 3] [1, 1] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 1 20 21 30 11 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 3 20 23 11 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 1 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_15 : CertP 5 [-2, -2, -1, -1, 0, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 2, 1, 1, 0, -1] 2 (by decide) (by decide) [0, 0] [26, 0] [0, 0] [15, 3] [7, 1] [16, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 2 5 7 29 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 15 16 31 16 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 3 28 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 5 26 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_16 : CertP 5 [-2, -2, -1, -1, 0, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [0, 0] [10, 0] [0, 0] [15, 3] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 2 5 7 29 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 5 16 21 26 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 3 28 (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 5 26 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_17 : CertP 5 [-2, -2, -1, -1, 0, 2, 2, 2, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 2, 2, 2, 1, 1] 2 (by decide) (by decide) [20, 0] [0, 0] [0, 0] [15, 3] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 3 20 23 28 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r3 := rowIIIa h3 31 (by decide) 3 28 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 15 16 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert5_18 : CertP 5 [-2, -2, -1, -1, 0, 3, 2, 2, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -2, -1, -1, 0, 3, 2, 2, 1, 1] 3 (by decide) (by decide) [21, 0, 0] [0, 0, 0] [0, 0, 0] [15, 3, 0] [31, 7, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 20 21 (by decide) (by decide)
  have r2 := rowI2 hpc1 31 (by decide) 3 20 23 28 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 16 23 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 3 28 (by decide) (by decide)
  have r5 := rowIIIa h3 31 (by decide) 15 16 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_19 : CertP 5 [-2, -1, -1, -1, -1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, -1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [0, 0] [29, 0] [0, 0] [31, 1] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 1 2 3 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_20 : CertP 5 [-2, -1, -1, -1, -1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, -1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [0, 0] [25, 0] [0, 0] [31, 1] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 1 6 7 25 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 7 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_21 : CertP 5 [-2, -1, -1, -1, -1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, -1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [0, 0] [17, 0] [0, 0] [31, 1] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 31 (by decide) 1 14 15 17 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 15 16 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_22 : CertP 5 [-2, -1, -1, -1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 13] [0, 0] [15, 1] [0, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 2 3 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 2 16 18 29 15 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_23 : CertP 5 [-2, -1, -1, -1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 9] [0, 0] [15, 1] [0, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 22 23 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_24 : CertP 5 [-2, -1, -1, -1, 0, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [29, 8] [0, 0] [15, 1] [3, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 2 3 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_25 : CertP 5 [-2, -1, -1, -1, 0, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [0, 0] [29, 0] [0, 0] [15, 1] [3, 0] [16, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 2 3 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 15 16 31 16 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_26 : CertP 5 [-2, -1, -1, -1, 0, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [0, 0] [13, 0] [0, 0] [15, 1] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 2 3 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 2 16 18 29 15 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_27 : CertP 5 [-2, -1, -1, -1, 0, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [0, 0] [25, 0] [0, 0] [15, 1] [7, 0] [16, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 6 7 25 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 15 16 31 16 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 7 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_28 : CertP 5 [-2, -1, -1, -1, 0, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [0, 0] [9, 0] [0, 0] [15, 1] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 22 23 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 7 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_29 : CertP 5 [-2, -1, -1, -1, 0, 2, 2, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 2, 2, 1, 1, 1] 2 (by decide) (by decide) [18, 0] [0, 0] [0, 0] [15, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 2 3 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 2 16 18 29 15 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 13 18 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_30 : CertP 5 [-2, -1, -1, -1, 0, 2, 2, 2, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 2, 2, 2, 1, 1] 2 (by decide) (by decide) [22, 0] [0, 0] [0, 0] [15, 1] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 22 23 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 7 24 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 9 22 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_31 : CertP 5 [-2, -1, -1, 0, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [31, 21] [0, 0] [7, 1] [0, 0] [28, 16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 10 11 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 31 (by decide) 4 11 15 20 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert5_32 : CertP 5 [-2, -1, -1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 5] [0, 0] [7, 1] [0, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 26 27 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_33 : CertP 5 [-2, -1, -1, 0, 0, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [29, 0] [0, 0] [7, 1] [3, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 2 3 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 24 31 24 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_34 : CertP 5 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [0, 0] [21, 0] [0, 0] [7, 1] [3, 0] [16, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 10 11 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 31 (by decide) 4 11 15 20 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert5_35 : CertP 5 [-2, -1, -1, 0, 0, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [0, 0] [5, 0] [0, 0] [7, 1] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 26 27 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_36 : CertP 5 [-2, -1, -1, 0, 0, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [10, 0] [0, 0] [0, 0] [7, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 26 27 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 31 (by decide) 5 10 15 26 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have r5 := rowIIIa h3 31 (by decide) 5 26 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_37 : CertP 5 [-2, -1, -1, 0, 0, 2, 2, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 2, 2, 1, 1, 1] 2 (by decide) (by decide) [26, 0] [0, 0] [0, 0] [7, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 26 27 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 5 26 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_38 : CertP 5 [-2, -1, -1, 0, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [15, 5] [16, 0] [7, 1] [0, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 31 (by decide) 1 26 27 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 16 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_39 : CertP 5 [-2, -1, -1, 0, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [13, 0] [16, 0] [7, 1] [3, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 31 (by decide) 1 18 19 13 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 16 19 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 31 (by decide) 7 24 31 24 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 19 12 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert5_40 : CertP 5 [-2, -1, -1, 0, 1, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [26, 0] [0, 0] [16, 0] [7, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 31 (by decide) 1 26 27 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 3 24 27 28 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 16 31 (by decide) (by decide)
  have r3 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 5 26 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert5_41 : CertP 5 [-2, 0, 0, 1, 1, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [30, 10] [0, 0] [24, 0] [1, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowI2 hpc1 31 (by decide) 1 2 3 30 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 31 (by decide) 5 10 15 26 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 31 (by decide) 1 30 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert5_42 : CertP 5 [-1, -1, -1, -1, -1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [31] [0] [31] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert5_43 : CertP 5 [-1, -1, -1, -1, -1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [30] [0] [31] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 1 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert5_44 : CertP 5 [-1, -1, -1, -1, -1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [28] [0] [31] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert5_45 : CertP 5 [-1, -1, -1, -1, -1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [0] [24] [0] [31] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 7 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert5_46 : CertP 5 [-1, -1, -1, -1, -1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [0] [16] [0] [31] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 0 31 31 31 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 15 16 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert5_47 : CertP 5 [-1, -1, -1, -1, -1, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [0] [0] [0] [31] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowIIIa h3 31 (by decide) 31 0 (by decide) (by decide)
  have q1 := norm_vp1 31 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert5_48 : CertP 5 [-1, -1, -1, -1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 14] [0, 0] [15, 0] [0, 0] [30, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 1 16 17 30 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_49 : CertP 5 [-1, -1, -1, -1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 12] [0, 0] [15, 0] [0, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 3 16 19 28 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_50 : CertP 5 [-1, -1, -1, -1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 8] [0, 0] [15, 0] [0, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_51 : CertP 5 [-1, -1, -1, -1, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [31] [0] [15] [0] [16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 15 16 31 16 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 0 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert5_52 : CertP 5 [-1, -1, -1, -1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [15] [0] [15] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert5_53 : CertP 5 [-1, -1, -1, -1, 0, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [30, 12] [0, 0] [15, 0] [1, 0] [28, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 3 16 19 28 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 31 (by decide) 1 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_54 : CertP 5 [-1, -1, -1, -1, 0, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [30, 8] [0, 0] [15, 0] [1, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 31 (by decide) 1 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_55 : CertP 5 [-1, -1, -1, -1, 0, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [30] [0] [15] [1] [16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 15 16 31 16 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 1 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert5_56 : CertP 5 [-1, -1, -1, -1, 0, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 1 16 17 30 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 1 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert5_57 : CertP 5 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [28, 8] [0, 0] [15, 0] [3, 0] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 31 31 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 31 (by decide) 7 16 23 24 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert5_58 : CertP 5 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1] 1 (by decide) (by decide) [0] [28] [0] [15] [3] [16] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 15 16 31 16 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert5_59 : CertP 5 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [12] [0] [15] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 31 (by decide) 3 16 19 28 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 31 (by decide) 3 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

end FanO
