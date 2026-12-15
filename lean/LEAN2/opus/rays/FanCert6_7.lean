import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert6_700 : CertP 6 [0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [1] [62] [0] [0] [63] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_701 : CertP 6 [0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [0] [62] [0] [0] [62] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 62 63 62 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_702 : CertP 6 [0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [2] [0] [62] [0] [0] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_703 : CertP 6 [0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [6] [0] [62] [0] [0] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_704 : CertP 6 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [14] [0] [62] [0] [0] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 14 15 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_705 : CertP 6 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [30] [0] [62] [0] [0] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 30 31 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_706 : CertP 6 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [62] [0] [62] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_707 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [3] [0] [62] [0] [1] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_708 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [7] [0] [62] [0] [1] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_709 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [15] [0] [62] [0] [1] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_710 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [31] [0] [62] [0] [1] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_711 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [63] [0] [62] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_712 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [7, 2] [0, 0] [62, 0] [0, 0] [3, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_713 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [15, 2] [0, 0] [62, 0] [0, 0] [3, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_714 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] 2 (by decide) (by decide) [31, 2] [0, 0] [62, 0] [0, 0] [3, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_715 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [63, 2] [0, 0] [62, 0] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert6_716 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [15, 6] [0, 0] [62, 0] [0, 0] [7, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_717 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [31, 6] [0, 0] [62, 0] [0, 0] [7, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_718 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [63, 6] [0, 0] [62, 0] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert6_719 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [31, 14] [0, 0] [62, 0] [0, 0] [15, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 14 15 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_720 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 14] [0, 0] [62, 0] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 14 15 62 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert6_721 : CertP 6 [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [63, 30] [0, 0] [62, 0] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 30 31 62 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert6_722 : CertP 6 [0, 1, 1, 1, 1, 2, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [29, 0] [62, 32] [0, 0] [0, 0] [63, 60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 1 2 3 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 2 32 34 61 31 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_723 : CertP 6 [0, 1, 1, 1, 1, 2, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [25, 0] [62, 32] [0, 0] [0, 0] [63, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 1 6 7 57 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 6 32 38 57 31 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_724 : CertP 6 [0, 1, 1, 1, 1, 2, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [17, 0] [62, 32] [0, 0] [0, 0] [63, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 1 14 15 49 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 14 32 46 49 31 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_725 : CertP 6 [0, 1, 1, 1, 1, 2, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [34, 0] [0, 0] [62, 32] [0, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 34 35 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_726 : CertP 6 [0, 1, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [38, 0] [0, 0] [62, 32] [0, 0] [0, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 32 38 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_727 : CertP 6 [0, 1, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [46, 0] [0, 0] [62, 32] [0, 0] [0, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 46 47 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_728 : CertP 6 [0, 1, 1, 1, 1, 2, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [35, 0] [0, 0] [62, 32] [0, 0] [1, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_729 : CertP 6 [0, 1, 1, 1, 1, 2, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [39, 0] [0, 0] [62, 32] [0, 0] [1, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_730 : CertP 6 [0, 1, 1, 1, 1, 2, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [47, 0] [0, 0] [62, 32] [0, 0] [1, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_731 : CertP 6 [0, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [39, 2] [0, 0] [62, 32] [0, 0] [3, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_732 : CertP 6 [0, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [47, 2] [0, 0] [62, 32] [0, 0] [3, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_733 : CertP 6 [0, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [63, 34] [0, 0] [62, 32] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 34 35 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_734 : CertP 6 [0, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [47, 6] [0, 0] [62, 32] [0, 0] [7, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_735 : CertP 6 [0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [63, 38] [0, 0] [62, 32] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 32 38 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_736 : CertP 6 [0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [63, 46] [0, 0] [62, 32] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 46 47 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_737 : CertP 6 [0, 1, 1, 1, 1, 3, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [39, 34, 0] [0, 0, 0] [62, 32, 32] [0, 0, 0] [3, 0, 0] [56, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 34 35 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_738 : CertP 6 [0, 1, 1, 1, 1, 3, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [47, 34, 0] [0, 0, 0] [62, 32, 32] [0, 0, 0] [3, 0, 0] [48, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 34 35 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_739 : CertP 6 [0, 1, 1, 1, 1, 3, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [47, 38, 0] [0, 0, 0] [62, 32, 32] [0, 0, 0] [7, 0, 0] [48, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 32 38 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_740 : CertP 6 [0, 1, 1, 1, 2, 2, -1, -1, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, -1, -1, -2, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [45, 0, 0] [62, 48, 0] [0, 0, 0] [0, 0, 0] [63, 60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 1 2 3 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 2 16 18 61 47 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert6_741 : CertP 6 [0, 1, 1, 1, 2, 2, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [13, 0] [62, 48] [0, 0] [0, 0] [63, 60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 1 2 3 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 2 48 50 61 15 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_742 : CertP 6 [0, 1, 1, 1, 2, 2, -1, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, -1, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [41, 0, 0] [62, 48, 0] [0, 0, 0] [0, 0, 0] [63, 56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 1 22 23 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert6_743 : CertP 6 [0, 1, 1, 1, 2, 2, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [9, 0] [62, 48] [0, 0] [0, 0] [63, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 1 6 7 57 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 6 48 54 57 15 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_744 : CertP 6 [0, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [18, 0] [0, 0] [62, 48] [0, 0] [0, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 18 19 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 3 16 19 60 47 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 44 19 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_745 : CertP 6 [0, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [50, 0] [0, 0] [62, 48] [0, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 50 51 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_746 : CertP 6 [0, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [22, 0] [0, 0] [62, 48] [0, 0] [0, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 22 23 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 40 23 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_747 : CertP 6 [0, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [54, 0] [0, 0] [62, 48] [0, 0] [0, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 48 54 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_748 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [19, 0] [0, 0] [62, 48] [0, 0] [1, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 16 19 60 47 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 44 19 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_749 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [51, 0] [0, 0] [62, 48] [0, 0] [1, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_750 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [23, 0] [0, 0] [62, 48] [0, 0] [1, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 40 23 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_751 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [55, 0] [0, 0] [62, 48] [0, 0] [1, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_752 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -2] 2 (by decide) (by decide) [23, 2] [0, 0] [62, 48] [0, 0] [3, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 40 23 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_753 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [55, 2] [0, 0] [62, 48] [0, 0] [3, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_754 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, -2] 2 (by decide) (by decide) [31, 18] [0, 0] [62, 48] [0, 0] [3, 0] [32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 16 18 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert6_755 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, -1] 2 (by decide) (by decide) [63, 18] [0, 0] [62, 48] [0, 0] [3, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 16 18 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_756 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [63, 50] [0, 0] [62, 48] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 50 51 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_757 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, -2] 2 (by decide) (by decide) [31, 22] [0, 0] [62, 48] [0, 0] [7, 0] [32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 48 54 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 9 22 31 54 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert6_758 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [63, 22] [0, 0] [62, 48] [0, 0] [7, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 48 54 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 9 22 31 54 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_759 : CertP 6 [0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [63, 54] [0, 0] [62, 48] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 48 54 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_760 : CertP 6 [0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [63, 63, 18] [0, 0, 0] [62, 48, 0] [0, 0, 0] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 18 19 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 12 19 31 51 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert6_761 : CertP 6 [0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [63, 63, 22] [0, 0, 0] [62, 48, 0] [0, 0, 0] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 6 7 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 48 54 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 9 22 31 54 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert6_762 : CertP 6 [0, 1, 1, 1, 2, 3, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 3, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [55, 34, 0] [0, 0, 0] [62, 48, 32] [0, 0, 0] [3, 0, 0] [56, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 34 35 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_763 : CertP 6 [0, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -3] 3 (by decide) (by decide) [23, 18, 0] [0, 0, 0] [62, 48, 48] [0, 0, 0] [3, 0, 0] [56, 32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 16 18 (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have r7 := rowIIIa h3 63 (by decide) 40 23 (by decide) (by decide)
  have r8 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_764 : CertP 6 [0, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -2] 3 (by decide) (by decide) [55, 18, 0] [0, 0, 0] [62, 48, 48] [0, 0, 0] [3, 0, 0] [56, 32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 2 3 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 16 18 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r4 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have r6 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_765 : CertP 6 [0, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [55, 50, 0] [0, 0, 0] [62, 48, 48] [0, 0, 0] [3, 0, 0] [56, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 50 51 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_766 : CertP 6 [0, 1, 1, 2, 2, 2, -1, -1, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, -1, -1, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [53, 0, 0] [62, 56, 0] [0, 0, 0] [0, 0, 0] [63, 60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 1 2 3 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 2 8 10 61 55 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert6_767 : CertP 6 [0, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [37, 0, 0] [62, 56, 0] [0, 0, 0] [0, 0, 0] [63, 60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 1 2 3 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 2 56 58 61 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 63 (by decide) 5 26 31 37 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert6_768 : CertP 6 [0, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [5, 0] [62, 56] [0, 0] [0, 0] [63, 60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 1 2 3 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 2 56 58 61 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_769 : CertP 6 [0, 1, 1, 2, 2, 2, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [10, 0] [0, 0] [62, 56] [0, 0] [0, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 10 11 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 52 11 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_770 : CertP 6 [0, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [26, 0] [0, 0] [62, 56] [0, 0] [0, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 26 27 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 3 24 27 60 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 36 27 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_771 : CertP 6 [0, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [58, 0] [0, 0] [62, 56] [0, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 58 59 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_772 : CertP 6 [0, 1, 1, 2, 2, 2, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [11, 0] [0, 0] [62, 56] [0, 0] [1, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 52 11 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_773 : CertP 6 [0, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [27, 0] [0, 0] [62, 56] [0, 0] [1, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 24 27 60 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 36 27 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_774 : CertP 6 [0, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [59, 0] [0, 0] [62, 56] [0, 0] [1, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_775 : CertP 6 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -2, -2] 2 (by decide) (by decide) [15, 10] [0, 0] [62, 56] [0, 0] [3, 0] [48, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 14 15 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 10 14 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert6_776 : CertP 6 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -1, -2] 2 (by decide) (by decide) [31, 10] [0, 0] [62, 56] [0, 0] [3, 0] [48, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 14 15 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 10 14 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have r5 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert6_777 : CertP 6 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [63, 10] [0, 0] [62, 56] [0, 0] [3, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 14 15 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 10 14 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_778 : CertP 6 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -2] 2 (by decide) (by decide) [31, 26] [0, 0] [62, 56] [0, 0] [3, 0] [32, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 26 27 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 27 31 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert6_779 : CertP 6 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -1] 2 (by decide) (by decide) [63, 26] [0, 0] [62, 56] [0, 0] [3, 0] [32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 26 27 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 27 31 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_780 : CertP 6 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [63, 58] [0, 0] [62, 56] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 58 59 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_781 : CertP 6 [0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, -2] 3 (by decide) (by decide) [31, 31, 10] [0, 0, 0] [62, 56, 0] [0, 0, 0] [15, 3, 0] [32, 32, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 14 15 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 10 14 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_782 : CertP 6 [0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [63, 63, 10] [0, 0, 0] [62, 56, 0] [0, 0, 0] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 14 15 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 10 14 59 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert6_783 : CertP 6 [0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [63, 63, 26] [0, 0, 0] [62, 56, 0] [0, 0, 0] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 26 27 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 27 31 59 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert6_784 : CertP 6 [0, 1, 1, 2, 2, 3, -1, -1, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, -1, -1, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [21, 0, 0] [62, 56, 32] [0, 0, 0] [0, 0, 0] [63, 60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 1 2 3 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 2 32 34 61 31 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 63 (by decide) 8 34 42 55 29 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have r7 := rowIIIb h3 63 (by decide) 62 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert6_785 : CertP 6 [0, 1, 1, 2, 2, 3, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [42, 0, 0] [0, 0, 0] [62, 56, 32] [0, 0, 0] [0, 0, 0] [60, 48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 42 43 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 11 32 43 (by decide) (by decide)
  have r5 := rowIIIa h3 63 (by decide) 52 11 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_786 : CertP 6 [0, 1, 1, 2, 2, 3, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 1, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [43, 0, 0] [0, 0, 0] [62, 56, 32] [0, 0, 0] [1, 0, 0] [60, 48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 62 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 32 43 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 52 11 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_787 : CertP 6 [0, 1, 1, 2, 2, 3, 1, 1, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 1, 1, 0, 0, -2, -2] 3 (by decide) (by decide) [47, 10, 0] [0, 0, 0] [62, 56, 32] [0, 0, 0] [3, 0, 0] [48, 48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 14 15 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 10 14 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r5 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_788 : CertP 6 [0, 1, 1, 2, 2, 3, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [63, 42, 0] [0, 0, 0] [62, 56, 32] [0, 0, 0] [3, 0, 0] [48, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 42 43 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 43 47 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r5 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_789 : CertP 6 [0, 1, 1, 2, 2, 3, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [63, 63, 42] [0, 0, 0] [62, 56, 32] [0, 0, 0] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 42 43 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 43 47 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert6_790 : CertP 6 [0, 1, 1, 2, 2, 4, 1, 1, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 4, 1, 1, 0, 0, -2, -2] 4 (by decide) (by decide) [47, 42, 0, 0] [0, 0, 0, 0] [62, 56, 32, 32] [0, 0, 0, 0] [3, 0, 0, 0] [48, 48, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 1 42 43 62 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r3 := rowI2 hpc1 63 (by decide) 4 43 47 59 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r5 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_791 : CertP 6 [1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [0] [63] [0] [0] [63] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 0 63 63 63 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 63 0 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_792 : CertP 6 [1, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [1] [0] [63] [0] [0] [62] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 62 1 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_793 : CertP 6 [1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [3] [0] [63] [0] [0] [60] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_794 : CertP 6 [1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [7] [0] [63] [0] [0] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_795 : CertP 6 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [15] [0] [63] [0] [0] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_796 : CertP 6 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [31] [0] [63] [0] [0] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 32 31 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_797 : CertP 6 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [63] [0] [63] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_798 : CertP 6 [1, 1, 1, 1, 1, 2, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [33, 0] [0, 0] [63, 32] [0, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 62 1 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_799 : CertP 6 [1, 1, 1, 1, 1, 2, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [35, 0] [0, 0] [63, 32] [0, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

end FanO
