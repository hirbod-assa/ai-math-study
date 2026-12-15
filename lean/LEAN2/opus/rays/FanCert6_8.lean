import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert6_800 : CertP 6 [1, 1, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [39, 0] [0, 0] [63, 32] [0, 0] [0, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_801 : CertP 6 [1, 1, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [47, 0] [0, 0] [63, 32] [0, 0] [0, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_802 : CertP 6 [1, 1, 1, 1, 2, 2, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [17, 0] [0, 0] [63, 48] [0, 0] [0, 0] [62, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 16 17 62 47 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 46 17 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_803 : CertP 6 [1, 1, 1, 1, 2, 2, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [49, 0] [0, 0] [63, 48] [0, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 62 1 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_804 : CertP 6 [1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [19, 0] [0, 0] [63, 48] [0, 0] [0, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 16 19 60 47 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 44 19 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_805 : CertP 6 [1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [51, 0] [0, 0] [63, 48] [0, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_806 : CertP 6 [1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [23, 0] [0, 0] [63, 48] [0, 0] [0, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 40 23 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_807 : CertP 6 [1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [55, 0] [0, 0] [63, 48] [0, 0] [0, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_808 : CertP 6 [1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [9, 0] [0, 0] [63, 56] [0, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 8 9 62 55 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 54 9 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_809 : CertP 6 [1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [25, 0] [0, 0] [63, 56] [0, 0] [0, 0] [62, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 24 25 62 39 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 38 25 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_810 : CertP 6 [1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [57, 0] [0, 0] [63, 56] [0, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 56 57 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 62 1 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_811 : CertP 6 [1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [11, 0] [0, 0] [63, 56] [0, 0] [0, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 52 11 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_812 : CertP 6 [1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [27, 0] [0, 0] [63, 56] [0, 0] [0, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 24 27 60 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 36 27 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_813 : CertP 6 [1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [59, 0] [0, 0] [63, 56] [0, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_814 : CertP 6 [1, 1, 1, 2, 2, 3, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 3, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [41, 0, 0] [0, 0, 0] [63, 56, 32] [0, 0, 0] [0, 0, 0] [62, 48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 8 9 62 55 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 9 32 41 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 54 9 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_815 : CertP 6 [1, 1, 1, 2, 2, 3, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 3, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [43, 0, 0] [0, 0, 0] [63, 56, 32] [0, 0, 0] [0, 0, 0] [60, 48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 32 43 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 52 11 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 56 7 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_816 : CertP 6 [1, 1, 2, 2, 2, 2, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [5, 0] [0, 0] [63, 60] [0, 0] [0, 0] [62, 56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 58 5 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_817 : CertP 6 [1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [13, 0] [0, 0] [63, 60] [0, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 60 61 62 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 2 13 15 50 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 50 13 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_818 : CertP 6 [1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [29, 0] [0, 0] [63, 60] [0, 0] [0, 0] [62, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 28 29 62 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 28 31 35 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 34 29 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_819 : CertP 6 [1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [61, 0] [0, 0] [63, 60] [0, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 60 61 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 62 1 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_820 : CertP 6 [1, 1, 2, 2, 2, 3, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 3, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [37, 0, 0] [0, 0, 0] [63, 60, 32] [0, 0, 0] [0, 0, 0] [62, 56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 5 32 37 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 58 5 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_821 : CertP 6 [1, 1, 2, 2, 2, 3, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 3, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [45, 0, 0] [0, 0, 0] [63, 60, 32] [0, 0, 0] [0, 0, 0] [62, 48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 44 45 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 3 12 15 60 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 12 32 44 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 48 15 (by decide) (by decide)
  have r5 := rowIIIa h3 63 (by decide) 62 1 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_822 : CertP 6 [1, 1, 2, 2, 3, 3, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 3, 3, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [21, 0, 0] [0, 0, 0] [63, 60, 48] [0, 0, 0] [0, 0, 0] [62, 56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 63 (by decide) 5 48 53 58 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 63 (by decide) 10 21 31 42 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 63 (by decide) 42 21 (by decide) (by decide)
  have r6 := rowIIIb h3 63 (by decide) 48 15 (by decide) (by decide)
  have r7 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert6_823 : CertP 6 [1, 1, 2, 2, 3, 3, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 3, 3, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [53, 0, 0] [0, 0, 0] [63, 60, 48] [0, 0, 0] [0, 0, 0] [62, 56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 4 5 62 59 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 3 4 7 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 5 48 53 (by decide) (by decide)
  have r4 := rowIIIa h3 63 (by decide) 58 5 (by decide) (by decide)
  have r5 := rowIIIb h3 63 (by decide) 60 3 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

end FanO
