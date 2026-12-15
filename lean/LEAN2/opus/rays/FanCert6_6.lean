import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert6_600 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [25] [0] [56] [0] [1] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 24 25 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 24 31 56 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_601 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [57] [0] [56] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 56 57 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_602 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [11] [0] [56] [0] [3] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 4 11 15 59 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_603 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [27] [0] [56] [0] [3] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 4 27 31 59 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_604 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [59] [0] [56] [0] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_605 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, -1, -1] 1 (by decide) (by decide) [15] [0] [56] [0] [7] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 56 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_606 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1] 1 (by decide) (by decide) [31] [0] [56] [0] [7] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 56 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_607 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [63] [0] [56] [0] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 56 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_608 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [31, 8] [0, 0] [56, 0] [0, 0] [15, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 8 15 56 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_609 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 8] [0, 0] [56, 0] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 8 15 56 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert6_610 : CertP 6 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [63, 24] [0, 0] [56, 0] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 24 31 56 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert6_611 : CertP 6 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [31, 9] [0, 0] [56, 0] [0, 0] [15, 1] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 8 9 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 7 8 15 56 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_612 : CertP 6 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 9] [0, 0] [56, 0] [0, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 8 9 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 7 8 15 56 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_613 : CertP 6 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [63, 25] [0, 0] [56, 0] [0, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 24 25 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 7 24 31 56 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_614 : CertP 6 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 0, -1] 2 (by decide) (by decide) [31, 11] [0, 0] [56, 0] [0, 0] [15, 3] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 4 11 15 59 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_615 : CertP 6 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 11] [0, 0] [56, 0] [0, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 4 11 15 59 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_616 : CertP 6 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [63, 27] [0, 0] [56, 0] [0, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 4 27 31 59 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_617 : CertP 6 [0, 0, 0, 1, 1, 2, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [23, 0] [56, 32] [0, 0] [0, 0] [63, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 8 32 40 55 31 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_618 : CertP 6 [0, 0, 0, 1, 1, 2, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [22, 0] [56, 32] [0, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 8 9 62 55 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 9 32 41 54 31 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_619 : CertP 6 [0, 0, 0, 1, 1, 2, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [20, 0] [56, 32] [0, 0] [0, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 11 32 43 52 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_620 : CertP 6 [0, 0, 0, 1, 1, 2, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [40, 0] [0, 0] [56, 32] [0, 0] [0, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 40 47 56 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_621 : CertP 6 [0, 0, 0, 1, 1, 2, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [41, 0] [0, 0] [56, 32] [0, 0] [1, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 8 15 56 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 33 41 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_622 : CertP 6 [0, 0, 0, 1, 1, 2, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [43, 0] [0, 0] [56, 32] [0, 0] [3, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 4 43 47 59 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_623 : CertP 6 [0, 0, 0, 1, 1, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [47, 0] [0, 0] [56, 32] [0, 0] [7, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 56 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_624 : CertP 6 [0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 40] [0, 0] [56, 32] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 40 47 56 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_625 : CertP 6 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 41] [0, 0] [56, 32] [0, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 8 15 56 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 33 41 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_626 : CertP 6 [0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 43] [0, 0] [56, 32] [0, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 4 43 47 59 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_627 : CertP 6 [0, 0, 1, 1, 1, 1, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [59, 0] [60, 0] [0, 0] [0, 0] [63, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_628 : CertP 6 [0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [51, 0] [60, 0] [0, 0] [0, 0] [63, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 12 15 51 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_629 : CertP 6 [0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [35, 0] [60, 0] [0, 0] [0, 0] [63, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 28 31 35 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_630 : CertP 6 [0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [3] [60] [0] [0] [63] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_631 : CertP 6 [0, 0, 1, 1, 1, 1, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [58, 0] [60, 0] [0, 0] [0, 0] [62, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_632 : CertP 6 [0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [50, 0] [60, 0] [0, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 2 13 15 50 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_633 : CertP 6 [0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [34, 0] [60, 0] [0, 0] [0, 0] [62, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 28 29 62 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 28 31 35 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_634 : CertP 6 [0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [2] [60] [0] [0] [62] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_635 : CertP 6 [0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [0] [60] [0] [0] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 60 63 60 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_636 : CertP 6 [0, 0, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [4] [0] [60] [0] [0] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_637 : CertP 6 [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [12] [0] [60] [0] [0] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_638 : CertP 6 [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [28] [0] [60] [0] [0] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 28 31 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_639 : CertP 6 [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [60] [0] [60] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_640 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [5] [0] [60] [0] [1] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_641 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [13] [0] [60] [0] [1] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 12 13 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_642 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [29] [0] [60] [0] [1] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 28 31 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_643 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [61] [0] [60] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 60 61 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_644 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1] 1 (by decide) (by decide) [7] [0] [60] [0] [3] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 60 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_645 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [15] [0] [60] [0] [3] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 60 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_646 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [31] [0] [60] [0] [3] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 60 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_647 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [63] [0] [60] [0] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 60 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_648 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [15, 4] [0, 0] [60, 0] [0, 0] [7, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_649 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [31, 4] [0, 0] [60, 0] [0, 0] [7, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_650 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [63, 4] [0, 0] [60, 0] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert6_651 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [31, 12] [0, 0] [60, 0] [0, 0] [15, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_652 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 12] [0, 0] [60, 0] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert6_653 : CertP 6 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [63, 28] [0, 0] [60, 0] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 28 31 60 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert6_654 : CertP 6 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [15, 5] [0, 0] [60, 0] [0, 0] [7, 1] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_655 : CertP 6 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [31, 5] [0, 0] [60, 0] [0, 0] [7, 1] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_656 : CertP 6 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [63, 5] [0, 0] [60, 0] [0, 0] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_657 : CertP 6 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [31, 13] [0, 0] [60, 0] [0, 0] [15, 1] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 12 13 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_658 : CertP 6 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 13] [0, 0] [60, 0] [0, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 12 13 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_659 : CertP 6 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [63, 29] [0, 0] [60, 0] [0, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 28 31 60 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_660 : CertP 6 [0, 0, 1, 1, 1, 2, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [27, 0] [60, 32] [0, 0] [0, 0] [63, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 4 32 36 59 31 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_661 : CertP 6 [0, 0, 1, 1, 1, 2, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [19, 0] [60, 32] [0, 0] [0, 0] [63, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 12 32 44 (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 44 19 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_662 : CertP 6 [0, 0, 1, 1, 1, 2, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [26, 0] [60, 32] [0, 0] [0, 0] [62, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 5 32 37 58 31 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_663 : CertP 6 [0, 0, 1, 1, 1, 2, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [18, 0] [60, 32] [0, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 2 45 47 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 15 32 47 48 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_664 : CertP 6 [0, 0, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [36, 0] [0, 0] [60, 32] [0, 0] [0, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_665 : CertP 6 [0, 0, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [44, 0] [0, 0] [60, 32] [0, 0] [0, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 12 32 44 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_666 : CertP 6 [0, 0, 1, 1, 1, 2, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [37, 0] [0, 0] [60, 32] [0, 0] [1, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 33 37 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_667 : CertP 6 [0, 0, 1, 1, 1, 2, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [45, 0] [0, 0] [60, 32] [0, 0] [1, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 44 45 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 12 32 44 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_668 : CertP 6 [0, 0, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [39, 0] [0, 0] [60, 32] [0, 0] [3, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 60 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_669 : CertP 6 [0, 0, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [47, 0] [0, 0] [60, 32] [0, 0] [3, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 60 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_670 : CertP 6 [0, 0, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [47, 4] [0, 0] [60, 32] [0, 0] [7, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_671 : CertP 6 [0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [63, 36] [0, 0] [60, 32] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_672 : CertP 6 [0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 44] [0, 0] [60, 32] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 12 32 44 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_673 : CertP 6 [0, 0, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [47, 5] [0, 0] [60, 32] [0, 0] [7, 1] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_674 : CertP 6 [0, 0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [63, 37] [0, 0] [60, 32] [0, 0] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 33 37 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_675 : CertP 6 [0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 45] [0, 0] [60, 32] [0, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 44 45 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 12 32 44 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_676 : CertP 6 [0, 0, 1, 1, 1, 3, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 3, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [47, 36, 0] [0, 0, 0] [60, 32, 32] [0, 0, 0] [7, 0, 0] [48, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_677 : CertP 6 [0, 0, 1, 1, 1, 3, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 3, 2, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [47, 37, 0] [0, 0, 0] [60, 32, 32] [0, 0, 0] [7, 1, 0] [48, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 33 37 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_678 : CertP 6 [0, 0, 1, 1, 2, 2, -1, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, -1, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [43, 0, 0] [60, 48, 0] [0, 0, 0] [0, 0, 0] [63, 56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 4 16 20 59 47 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert6_679 : CertP 6 [0, 0, 1, 1, 2, 2, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [11, 0] [60, 48] [0, 0] [0, 0] [63, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 4 48 52 59 15 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_680 : CertP 6 [0, 0, 1, 1, 2, 2, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [42, 0, 0] [60, 48, 0] [0, 0, 0] [0, 0, 0] [62, 56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 5 48 53 58 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 63 (by decide) 10 21 31 42 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert6_681 : CertP 6 [0, 0, 1, 1, 2, 2, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [10, 0] [60, 48] [0, 0] [0, 0] [62, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 5 48 53 58 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_682 : CertP 6 [0, 0, 1, 1, 2, 2, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [20, 0] [0, 0] [60, 48] [0, 0] [0, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 20 23 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 40 23 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_683 : CertP 6 [0, 0, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [52, 0] [0, 0] [60, 48] [0, 0] [0, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 52 55 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_684 : CertP 6 [0, 0, 1, 1, 2, 2, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [21, 0] [0, 0] [60, 48] [0, 0] [1, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 20 21 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 20 23 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 40 23 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_685 : CertP 6 [0, 0, 1, 1, 2, 2, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [53, 0] [0, 0] [60, 48] [0, 0] [1, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 5 48 53 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_686 : CertP 6 [0, 0, 1, 1, 2, 2, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 1, 1, 0, -1, -1, -2] 2 (by decide) (by decide) [23, 0] [0, 0] [60, 48] [0, 0] [3, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 60 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 40 23 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_687 : CertP 6 [0, 0, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [55, 0] [0, 0] [60, 48] [0, 0] [3, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 60 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_688 : CertP 6 [0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, -2] 2 (by decide) (by decide) [31, 20] [0, 0] [60, 48] [0, 0] [7, 0] [32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 28 31 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 8 20 28 55 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert6_689 : CertP 6 [0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [63, 20] [0, 0] [60, 48] [0, 0] [7, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 28 31 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 8 20 28 55 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_690 : CertP 6 [0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [63, 52] [0, 0] [60, 48] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 52 55 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_691 : CertP 6 [0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -2] 2 (by decide) (by decide) [31, 21] [0, 0] [60, 48] [0, 0] [7, 1] [32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 5 48 53 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 10 21 31 53 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert6_692 : CertP 6 [0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [63, 21] [0, 0] [60, 48] [0, 0] [7, 1] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 5 48 53 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 10 21 31 53 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_693 : CertP 6 [0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [63, 53] [0, 0] [60, 48] [0, 0] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 5 48 53 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_694 : CertP 6 [0, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [63, 63, 20] [0, 0, 0] [60, 48, 0] [0, 0, 0] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 3 28 31 60 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 8 20 28 55 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert6_695 : CertP 6 [0, 0, 1, 1, 2, 2, 3, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 2, 2, 3, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [63, 63, 21] [0, 0, 0] [60, 48, 0] [0, 0, 0] [31, 7, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 4 5 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 4 7 60 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 5 48 53 (by decide) (by decide)
  have r4 := rowI2 hpc1 63 (by decide) 10 21 31 53 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert6_696 : CertP 6 [0, 1, 1, 1, 1, 1, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [61, 0] [62, 0] [0, 0] [0, 0] [63, 60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 1 2 3 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_697 : CertP 6 [0, 1, 1, 1, 1, 1, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [57, 0] [62, 0] [0, 0] [0, 0] [63, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 1 6 7 57 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_698 : CertP 6 [0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [49, 0] [62, 0] [0, 0] [0, 0] [63, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 1 14 15 49 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_699 : CertP 6 [0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [33, 0] [62, 0] [0, 0] [0, 0] [63, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 1 30 31 33 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

end FanO
