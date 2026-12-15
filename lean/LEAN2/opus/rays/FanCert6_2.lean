import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert6_200 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [62, 16] [0, 0] [31, 0] [1, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 15 32 47 48 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_201 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [62] [0] [31] [1] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 31 32 63 32 31 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_202 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [30] [0] [31] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 32 33 62 31 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_203 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [60, 24] [0, 0] [31, 0] [3, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 32 39 56 31 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_204 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [60, 16] [0, 0] [31, 0] [3, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 15 32 47 48 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_205 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [60] [0] [31] [3] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 31 32 63 32 31 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_206 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [28] [0] [31] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 32 35 60 31 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_207 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [56, 16] [0, 0] [31, 0] [7, 0] [48, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 15 32 47 48 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 7 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_208 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1] 1 (by decide) (by decide) [0] [56] [0] [31] [7] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 31 32 63 32 31 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 7 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_209 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [24] [0] [31] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 7 32 39 56 31 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 7 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_210 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1] 1 (by decide) (by decide) [0] [48] [0] [31] [15] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 31 32 63 32 31 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 15 48 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_211 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [0] [16] [0] [31] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 15 32 47 48 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 15 48 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_212 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [0] [0] [0] [31] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 31 32 63 32 31 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 31 32 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_213 : CertP 6 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [32] [0] [0] [31] [63] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 31 32 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_214 : CertP 6 [-1, -1, -1, -1, -1, 0, 2, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 2, 1, 1, 1, 1, 1] 2 (by decide) (by decide) [33, 0] [0, 0] [0, 0] [31, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 31 32 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_215 : CertP 6 [-1, -1, -1, -1, -1, 0, 2, 2, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 2, 2, 1, 1, 1, 1] 2 (by decide) (by decide) [35, 0] [0, 0] [0, 0] [31, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 31 32 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_216 : CertP 6 [-1, -1, -1, -1, -1, 0, 2, 2, 2, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 2, 2, 2, 1, 1, 1] 2 (by decide) (by decide) [39, 0] [0, 0] [0, 0] [31, 0] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 31 32 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_217 : CertP 6 [-1, -1, -1, -1, -1, 0, 2, 2, 2, 2, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, 0, 2, 2, 2, 2, 1, 1] 2 (by decide) (by decide) [47, 0] [0, 0] [0, 0] [31, 0] [63, 15] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 31 32 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_218 : CertP 6 [-1, -1, -1, -1, 0, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [63, 46] [0, 0] [15, 0] [0, 0] [62, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 16 17 62 47 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_219 : CertP 6 [-1, -1, -1, -1, 0, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 14] [0, 0] [15, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 48 49 62 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_220 : CertP 6 [-1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [63, 44] [0, 0] [15, 0] [0, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 16 19 60 47 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_221 : CertP 6 [-1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 12] [0, 0] [15, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 48 51 60 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_222 : CertP 6 [-1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [63, 40] [0, 0] [15, 0] [0, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_223 : CertP 6 [-1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 8] [0, 0] [15, 0] [0, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 48 55 56 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_224 : CertP 6 [-1, -1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [63] [0] [15] [0] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 15 0 15 63 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_225 : CertP 6 [-1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [47] [0] [15] [0] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_226 : CertP 6 [-1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [15] [0] [15] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_227 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [62, 44] [0, 0] [15, 0] [1, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 16 19 60 47 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_228 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [62, 12] [0, 0] [15, 0] [1, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 48 51 60 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_229 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [62, 40] [0, 0] [15, 0] [1, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_230 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [62, 8] [0, 0] [15, 0] [1, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 48 55 56 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_231 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [62] [0] [15] [1] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 15 48 63 48 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_232 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [46] [0] [15] [1] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 16 17 62 47 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_233 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [14] [0] [15] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 48 49 62 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_234 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [60, 40] [0, 0] [15, 0] [3, 0] [56, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_235 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [60, 8] [0, 0] [15, 0] [3, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 48 55 56 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_236 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [60] [0] [15] [3] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 15 48 63 48 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_237 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [44] [0] [15] [3] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 16 19 60 47 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_238 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [12] [0] [15] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 48 51 60 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_239 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1] 1 (by decide) (by decide) [0] [56] [0] [15] [7] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 15 48 63 48 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 7 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_240 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, -1] 1 (by decide) (by decide) [0] [40] [0] [15] [7] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 7 16 23 56 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 15 16 31 47 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 7 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_241 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [8] [0] [15] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 7 48 55 56 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 7 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_242 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [0] [0] [0] [15] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 48 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_243 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [16] [0] [0] [15] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_244 : CertP 6 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [48] [0] [0] [15] [63] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_245 : CertP 6 [-1, -1, -1, -1, 0, 0, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [17, 0] [0, 0] [0, 0] [15, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 16 17 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 15 16 31 48 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_246 : CertP 6 [-1, -1, -1, -1, 0, 0, 2, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 1, 1, 1, 1, 1] 2 (by decide) (by decide) [49, 0] [0, 0] [0, 0] [15, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_247 : CertP 6 [-1, -1, -1, -1, 0, 0, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [19, 0] [0, 0] [0, 0] [15, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 12 19 31 51 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_248 : CertP 6 [-1, -1, -1, -1, 0, 0, 2, 2, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 2, 1, 1, 1, 1] 2 (by decide) (by decide) [51, 0] [0, 0] [0, 0] [15, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_249 : CertP 6 [-1, -1, -1, -1, 0, 0, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [23, 0] [0, 0] [0, 0] [15, 0] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 8 23 31 55 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_250 : CertP 6 [-1, -1, -1, -1, 0, 0, 2, 2, 2, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 2, 2, 1, 1, 1] 2 (by decide) (by decide) [55, 0] [0, 0] [0, 0] [15, 0] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_251 : CertP 6 [-1, -1, -1, -1, 0, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 14] [32, 0] [15, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 48 49 62 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_252 : CertP 6 [-1, -1, -1, -1, 0, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 12] [32, 0] [15, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 48 51 60 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_253 : CertP 6 [-1, -1, -1, -1, 0, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 8] [32, 0] [15, 0] [0, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 48 55 56 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_254 : CertP 6 [-1, -1, -1, -1, 0, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [31] [32] [15] [0] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 15 48 63 48 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_255 : CertP 6 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [30, 12] [32, 0] [15, 0] [1, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 48 51 60 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_256 : CertP 6 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [30, 8] [32, 0] [15, 0] [1, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 48 55 56 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_257 : CertP 6 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [30] [32] [15] [1] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 15 48 63 48 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 33 30 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_258 : CertP 6 [-1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [28, 8] [32, 0] [15, 0] [3, 0] [56, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 7 48 55 56 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 35 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_259 : CertP 6 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [28] [32] [15] [3] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 15 48 63 48 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 35 28 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_260 : CertP 6 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] 1 (by decide) (by decide) [0] [24] [32] [15] [7] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 15 48 63 48 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 39 24 (by decide) (by decide)
  have q0 := norm_vp0 (n := 6) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert6_261 : CertP 6 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [48] [0] [32] [15] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 31 32 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_262 : CertP 6 [-1, -1, -1, -1, 0, 1, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [49, 0] [0, 0] [32, 0] [15, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 32 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_263 : CertP 6 [-1, -1, -1, -1, 0, 1, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [51, 0] [0, 0] [32, 0] [15, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 32 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_264 : CertP 6 [-1, -1, -1, -1, 0, 1, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 2, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [55, 0] [0, 0] [32, 0] [15, 0] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 32 63 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 15 48 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_265 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 54] [0, 0] [7, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 8 9 62 55 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_266 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [63, 38] [0, 0] [7, 0] [0, 0] [62, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 24 25 62 39 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_267 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 6] [0, 0] [7, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 56 57 62 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_268 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 52] [0, 0] [7, 0] [0, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_269 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [63, 36] [0, 0] [7, 0] [0, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 24 27 60 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_270 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 4] [0, 0] [7, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_271 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [63] [0] [7] [0] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 0 7 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_272 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [55] [0] [7] [0] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_273 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [39] [0] [7] [0] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_274 : CertP 6 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [7] [0] [7] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert6_275 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [62, 52] [0, 0] [7, 0] [1, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_276 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [62, 36] [0, 0] [7, 0] [1, 0] [60, 32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 24 27 60 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert6_277 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [62, 4] [0, 0] [7, 0] [1, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_278 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [62] [0] [7] [1] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_279 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [54] [0] [7] [1] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 8 9 62 55 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_280 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [38] [0] [7] [1] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 24 25 62 39 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 24 31 39 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_281 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 56 57 62 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 1 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_282 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [60] [0] [7] [3] [56] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_283 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [52] [0] [7] [3] [48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_284 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [36] [0] [7] [3] [32] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 4 27 31 36 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert6_285 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [4] [0] [7] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 3 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_286 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [0] [0] [0] [7] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 7 56 63 56 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 63 (by decide) 7 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert6_287 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [8] [0] [0] [7] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 8 15 56 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_288 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [24] [0] [0] [7] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI2 hpc1 63 (by decide) 7 24 31 56 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert6_289 : CertP 6 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [56] [0] [0] [7] [63] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert6_290 : CertP 6 [-1, -1, -1, 0, 0, 0, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [9, 0] [0, 0] [0, 0] [7, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 8 9 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 7 8 15 56 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_291 : CertP 6 [-1, -1, -1, 0, 0, 0, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [25, 0] [0, 0] [0, 0] [7, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 24 25 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 7 24 31 56 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_292 : CertP 6 [-1, -1, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 2, 1, 1, 1, 1, 1] 2 (by decide) (by decide) [57, 0] [0, 0] [0, 0] [7, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 56 57 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_293 : CertP 6 [-1, -1, -1, 0, 0, 0, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [11, 0] [0, 0] [0, 0] [7, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 4 11 15 59 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_294 : CertP 6 [-1, -1, -1, 0, 0, 0, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [27, 0] [0, 0] [0, 0] [7, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowI2 hpc1 63 (by decide) 4 27 31 59 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_295 : CertP 6 [-1, -1, -1, 0, 0, 0, 2, 2, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 2, 2, 1, 1, 1, 1] 2 (by decide) (by decide) [59, 0] [0, 0] [0, 0] [7, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r2 := rowIIIa h3 63 (by decide) 7 56 (by decide) (by decide)
  have q1 := norm_vp1 63 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert6_296 : CertP 6 [-1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 22] [32, 0] [7, 0] [0, 0] [62, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 1 8 9 62 55 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 9 32 41 54 31 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_297 : CertP 6 [-1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 6] [32, 0] [7, 0] [0, 0] [62, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 1 56 57 62 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert6_298 : CertP 6 [-1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 20] [32, 0] [7, 0] [0, 0] [60, 48] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 63 (by decide) 3 8 11 60 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 63 (by decide) 7 8 15 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 63 (by decide) 11 32 43 52 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 63 (by decide) 0 63 (by decide) (by decide)
  have r4 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert6_299 : CertP 6 [-1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 4] [32, 0] [7, 0] [0, 0] [60, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 63 63 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 63 (by decide) 3 56 59 60 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 63 (by decide) 32 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

end FanO
