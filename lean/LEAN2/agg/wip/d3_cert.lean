lemma cert_123_123 : Cert 0 1 0 1 := by
  refine ⟨![(4/9), (1/12), (17/36)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_132 : Cert 0 1 0 2 := by
  refine ⟨![(4/9), (1/3), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_213 : Cert 0 1 1 0 := by
  refine ⟨![(4/9), (1/12), (17/36)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_231 : Cert 0 1 1 2 := by
  refine ⟨![(0/1), (0/1), (1/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_312 : Cert 0 1 2 0 := by
  refine ⟨![(0/1), (1/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_123_321 : Cert 0 1 2 1 := by
  refine ⟨![(0/1), (1/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_123 : Cert 0 2 0 1 := by
  refine ⟨![(4/9), (0/1), (5/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_132 : Cert 0 2 0 2 := by
  refine ⟨![(4/9), (1/3), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_213 : Cert 0 2 1 0 := by
  refine ⟨![(4/9), (0/1), (5/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_231 : Cert 0 2 1 2 := by
  refine ⟨![(0/1), (0/1), (1/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_312 : Cert 0 2 2 0 := by
  refine ⟨![(0/1), (7/18), (11/18)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_132_321 : Cert 0 2 2 1 := by
  refine ⟨![(0/1), (7/18), (11/18)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_123 : Cert 1 0 0 1 := by
  refine ⟨![(139/252), (19/84), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_132 : Cert 1 0 0 2 := by
  refine ⟨![(4/9), (1/3), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_213 : Cert 1 0 1 0 := by
  refine ⟨![(139/252), (19/84), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_231 : Cert 1 0 1 2 := by
  refine ⟨![(0/1), (7/9), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_312 : Cert 1 0 2 0 := by
  refine ⟨![(0/1), (1/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_213_321 : Cert 1 0 2 1 := by
  refine ⟨![(0/1), (1/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_123 : Cert 1 2 0 1 := by
  refine ⟨![(1/1), (0/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_132 : Cert 1 2 0 2 := by
  refine ⟨![(4/9), (5/9), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_213 : Cert 1 2 1 0 := by
  refine ⟨![(7/9), (0/1), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_231 : Cert 1 2 1 2 := by
  refine ⟨![(37/63), (4/21), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_312 : Cert 1 2 2 0 := by
  refine ⟨![(23/54), (31/54), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_231_321 : Cert 1 2 2 1 := by
  refine ⟨![(25/63), (38/63), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_123 : Cert 2 0 0 1 := by
  refine ⟨![(1/1), (0/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_132 : Cert 2 0 0 2 := by
  refine ⟨![(4/9), (1/3), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_213 : Cert 2 0 1 0 := by
  refine ⟨![(7/9), (0/1), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_231 : Cert 2 0 1 2 := by
  refine ⟨![(0/1), (0/1), (1/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_312 : Cert 2 0 2 0 := by
  refine ⟨![(2/45), (23/60), (103/180)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_312_321 : Cert 2 0 2 1 := by
  refine ⟨![(0/1), (13/36), (23/36)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_123 : Cert 2 1 0 1 := by
  refine ⟨![(1/1), (0/1), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_132 : Cert 2 1 0 2 := by
  refine ⟨![(4/9), (5/9), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_213 : Cert 2 1 1 0 := by
  refine ⟨![(7/9), (0/1), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_231 : Cert 2 1 1 2 := by
  refine ⟨![(37/63), (4/21), (2/9)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_312 : Cert 2 1 2 0 := by
  refine ⟨![(23/54), (31/54), (0/1)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]

lemma cert_321_321 : Cert 2 1 2 1 := by
  refine ⟨![(119/288), (109/192), (11/576)], ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [vmix, vv, v1, v2, v3, v0, cap3, Fin.sum_univ_three, Fin.ext_iff]
