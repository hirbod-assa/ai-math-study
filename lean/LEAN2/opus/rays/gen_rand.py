#!/usr/bin/env python3
"""Lean files for the random tests of amb:prop:rays (instances replayed from R2's seeds by
randtests/replay_r2_t5d.py; the replayed Lambda* lists agree exactly with the recorded run).

usage: python3 gen_rand.py n [per_file]
Writes FanRand{n}_{k}.lean (theorems rand{n}_{i} : RandOK ...) and FanRandAll{n}.lean.
"""
import sys, json, os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))


def q(v):
    v = Fr(v)
    return '(%d : ℚ)' % v.numerator if v.denominator == 1 else '(%d / %d : ℚ)' % (v.numerator, v.denominator)


def L(v):
    return '[' + ', '.join(str(x) for x in v) + ']'


def main():
    n = int(sys.argv[1])
    PER = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    inst = json.load(open(os.path.join(HERE, 'randtests', 'instances_n%d.json' % n)))
    F = (1 << n) - 1
    nf = (len(inst) + PER - 1) // PER
    for f in range(nf):
        o = ['import FanRandBase', '', 'set_option linter.all false', 'set_option maxHeartbeats 4000000',
             'set_option maxRecDepth 100000', '', 'namespace FanO', '']
        for k in range(f * PER, min(len(inst), (f + 1) * PER)):
            I = inst[k]
            vp = [Fr(x) for x in I['vp']]
            vm = [Fr(x) for x in I['vm']]
            ls = Fr(I['lamstar'])
            # tight row
            tight = None
            for b in range(1, F + 1):
                if vm[b] > 0 and 1 - vp[F ^ b] == ls * vm[b]:
                    tight = ('A', b); break
            if tight is None:
                for a in range(0, F):
                    if 1 - vm[F ^ a] > 0 and vp[a] == ls * (1 - vm[F ^ a]):
                        tight = ('B', a); break
            assert tight is not None, k
            ri, perm, X, Y = I['ctrl']
            g = X + Y
            Z = [a + b for a, b in zip(X, Y)]
            M = max(abs(v) for v in g + Z)

            def masks(w):
                P = [sum(1 << i for i in range(n) if t < w[i]) for t in range(M)]
                Nn = [sum(1 << i for i in range(n) if t < -w[i]) for t in range(M)]
                return P, Nn
            pz, nz = masks(Z); px, nx = masks(X); py, ny = masks(Y)
            nm = 'R%d_%d' % (n, k)
            o.append('/-- R2 random test n = %d, triple %d (seed %d): Lambda* = %s -/' % (n, k, {3: 11, 4: 12, 5: 13}[n], ls))
            o.append('def %sp : List ℚ := [%s]' % (nm, ', '.join(q(v) for v in vp)))
            o.append('def %sm : List ℚ := [%s]' % (nm, ', '.join(q(v) for v in vm)))
            T = 'tabQ %d %sp' % (n, nm); Tm = 'tabQ %d %sm' % (n, nm)
            o.append('theorem %s_F : Fgap (castQ (%s)) (castQ (%s)) ((%s : ℚ) - 1/100) (ofZ %d %s) < 0 := by'
                     % (nm, T, Tm, q(ls), n, L(g)))
            o.append('  rw [Fgap_masks _ (castQ_empty _ (by decide +kernel)) (castQ_empty _ (by decide +kernel)) %s %d (by decide) (by decide) %s %s %s %s %s %s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]'
                     % (L(g), M, L(pz), L(nz), L(px), L(nx), L(py), L(ny)))
            o.append('  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]')
            for m in sorted(set(pz + px + py)):
                o.append('  rw [castQ_sb (%s) %d %s (by decide +kernel)]' % (T, m, q(vp[m])))
            for m in sorted(set(nz + nx + ny)):
                o.append('  rw [castQ_sb (%s) %d %s (by decide +kernel)]' % (Tm, m, q(vm[m])))
            o.append('  norm_num')
            if tight[0] == 'A':
                tt = 'Or.inl ⟨sb %d %d, by decide +kernel⟩' % (n, tight[1])
            else:
                tt = 'Or.inr ⟨sb %d %d, by decide +kernel⟩' % (n, tight[1])
            o.append('theorem rand%d_%d : RandOK %d (castQ (%s)) (castQ (%s)) ((%s : ℚ) : ℝ) :=' % (n, k, n, T, Tm, q(ls)))
            o.append('  randOK_of %d (by norm_num) _ _ %s (by norm_num) (by decide +kernel) (by decide +kernel)'
                     ' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)'
                     ' (by decide +kernel) (%s) (ctrl_of %d _ _ _ %s (by decide) %s_F)' % (n, q(ls), tt, n, L(g), nm))
            o.append('')
        o.append('end FanO')
        open(os.path.join(HERE, 'FanRand%d_%d.lean' % (n, f)), 'w').write('\n'.join(o) + '\n')
    o = ['import FanRand%d_%d' % (n, f) for f in range(nf)]
    o += ['', '/-! All %d replayed R2 triples for n = %d: theorems FanO.rand%d_0 .. rand%d_%d. -/' % (len(inst), n, n, n, len(inst) - 1), '']
    o += ['#print axioms FanO.rand%d_%d' % (n, k) for k in range(len(inst))]
    open(os.path.join(HERE, 'FanRandAll%d.lean' % n), 'w').write('\n'.join(o) + '\n')
    print('n=%d instances %d files %d' % (n, len(inst), nf))


if __name__ == '__main__':
    main()
