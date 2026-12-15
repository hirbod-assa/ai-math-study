#!/usr/bin/env python3
"""Replay of H11team/R2/r2_t5d.py (seeds 11, 12, 13): regenerates the random instances of the
recorded run with the same random-number stream (every RNG-consuming call of the original is
repeated in the same order; evaluations, which consume no randomness, are skipped except the
control search).  The recorded Lambda* lists of r2_t5d.out.txt are compared exactly.
Output: instances_n{n}.json with vp, hv (vm = conj hv), Lambda*, the lambda used by R2, and the
first control violation (ray index, permutation) at Lambda* - 1/100.
usage: python3 replay_r2_t5d.py   (run from this directory)"""
import sys, json, random, itertools, ast, os
R2 = '<PROOF>/H11team/R2'
sys.path.insert(0, R2)
os.chdir(R2)
from fractions import Fraction as Fr
from r2lib import *
import r2_t5d as T

OUT = os.path.dirname(os.path.abspath(__file__))
rec = {}
for line in open(os.path.join(R2, 'r2_t5d.out.txt')):
    if 'seed=' in line:
        n = int(line.split()[0][2:])
        d = ast.literal_eval(line[line.index('{'):])
        rec[n] = d

for n, ntrip, npairs, seed in [(3, 60, 400, 11), (4, 100, 300, 12), (5, 20, 200, 13)]:
    rng = random.Random(seed)
    rays = [tuple(Fr(x) for x in r) for r in json.load(open(f'rays_n{n}.json'))]
    perms = list(itertools.permutations(range(n)))
    inst = []
    for t in range(ntrip):
        while True:
            vp = T.rand_pc_capacity(n, rng, want_nonsup=((t % 2 == 0) if n >= 4 else None))
            hv = T.rand_pc_capacity(n, rng, want_nonsup=((t % 3 == 0) if n >= 4 else None))
            vm = conj(hv, n)
            ls = lam_star(vp, vm, n)
            if ls is not None:
                break
        mode = t % 3
        lam = ls if mode == 0 else (ls + Fr(1, 1000) if mode == 1 else ls + Fr(rng.randint(1, 100), 50))
        lam_c = ls - Fr(1, 100)
        ctrl = None
        if lam_c > 0:
            for ri, r in enumerate(rays):
                X0, Y0 = r[:n], r[n:]
                for p in perms:
                    X = [X0[p[i]] for i in range(n)]; Y = [Y0[p[i]] for i in range(n)]
                    if T.F(vp, vm, lam_c, X, Y, n) < 0:
                        ctrl = (ri, list(p), [int(x) for x in X], [int(y) for y in Y]); break
                if ctrl: break
        for _ in range(npairs):
            X, Y = T.rand_AC(n, rng)
        inst.append(dict(vp=[str(x) for x in vp], hv=[str(x) for x in hv], vm=[str(x) for x in vm],
                         lamstar=str(ls), lam=str(lam), ctrl=ctrl))
    same = [i['lamstar'] for i in inst] == rec[n]['lamstar']
    print('n=%d replayed %d triples; Lambda* list identical to the recorded run: %s; controls found %d'
          % (n, len(inst), same, sum(1 for i in inst if i['ctrl'])))
    json.dump(inst, open(os.path.join(OUT, 'instances_n%d.json' % n), 'w'))
