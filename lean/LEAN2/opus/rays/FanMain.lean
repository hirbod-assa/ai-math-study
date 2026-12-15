import FanEnum
import FanCertMain
import FanDrop3
import FanDrop4
import FanDrop5
import FanDrop6
import FanCertAll6
import FanCertAll7
import FanRandAll3
import FanRandAll4
import FanRandAll5

/-!
# opus/rays: summary of `amb:prop:rays` and `amb:prop:cert` (see progress.txt)

* `fanRay_iff_kerLine` : extreme rays of the cells = kernel lines (bridge, every n).
* `raysN_exact` (N = 2..5) : the extreme rays of the fan are exactly the referee's 18, 46, 116, 302
  rays (complete, each an extreme ray, pairwise distinct, count); `raysN_zsign` : no mixed-sign sum.
* `nonneg_of_rays` : cell decomposition (nonnegativity at ray generators ⇒ on K).
* `suff_enum` : (i)-(iii) ⇒ AC superadditive for n ≤ 5 by enumeration (Claim from the lists + Lemma GH).
* `cert_raysN` (N = 3,4,5) : the exact LP certificates prove V(X+Y) ≥ V(X)+V(Y) at every extreme ray;
  `suff_by_certs` : the theorem for n = 3,4,5 from the certificates alone.
* `dropN_F` : dropping any one of the six families: capacities, λ = 2, the other five families, an
  extreme ray with F < 0.
* `certs6_rays`, `certs7_rays` : every vector of X1's lists (824, 2362) is an extreme ray of a cell
  and has a certificate (completeness of these lists NOT proved).
* `randN_k` : the replayed R2 random triples (n = 3,4,5; 60+100+20 = 180).
-/

#print axioms FanO.fanRay_iff_kerLine
#print axioms FanO.rays2_exact
#print axioms FanO.rays3_exact
#print axioms FanO.rays4_exact
#print axioms FanO.rays5_exact
#print axioms FanO.rays2_zsign
#print axioms FanO.rays3_zsign
#print axioms FanO.rays4_zsign
#print axioms FanO.rays5_zsign
#print axioms FanO.nonneg_of_rays
#print axioms FanO.suff_enum
#print axioms FanO.cert_rays3
#print axioms FanO.cert_rays4
#print axioms FanO.cert_rays5
#print axioms FanO.suff_by_certs
#print axioms FanO.condA_iff
#print axioms FanO.drop3_I1
#print axioms FanO.drop3_I2
#print axioms FanO.drop3_II1
#print axioms FanO.drop3_II2
#print axioms FanO.drop3_IIIa
#print axioms FanO.drop3_IIIb
#print axioms FanO.drop4_I1
#print axioms FanO.drop4_I2
#print axioms FanO.drop4_II1
#print axioms FanO.drop4_II2
#print axioms FanO.drop4_IIIa
#print axioms FanO.drop4_IIIb
#print axioms FanO.drop5_I1
#print axioms FanO.drop5_I2
#print axioms FanO.drop5_II1
#print axioms FanO.drop5_II2
#print axioms FanO.drop5_IIIa
#print axioms FanO.drop5_IIIb
#print axioms FanO.certs6_rays
#print axioms FanO.certs7_rays
#print axioms FanO.drop6_I1
#print axioms FanO.drop6_I2
#print axioms FanO.drop6_II1
#print axioms FanO.drop6_II2
#print axioms FanO.drop6_IIIa
#print axioms FanO.drop6_IIIb
