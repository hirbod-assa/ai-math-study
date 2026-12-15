#!/usr/bin/env python3
"""LP-B1: assemble the standalone Lean result files from src/ fragments and src/hdr/ headers."""
import os
D = os.path.dirname(os.path.abspath(__file__))
S = os.path.join(D, 'src'); H = os.path.join(S, 'hdr')
common = open(os.path.join(H, 'common_defs.txt')).read().rstrip('\n')
def hdr(name):
    return open(os.path.join(H, name)).read().replace('@COMMON@', common)
def frag(*names):
    return ''.join(open(os.path.join(S, n)).read() for n in names)
def axioms(*thms):
    return '\n' + ''.join(f'#print axioms LPB1.{t}\n' for t in thms)
BR = ('V_eq_credit', 'V_ofCredit')
FILES = {
 'LPB1_Defs.lean': ('defs.txt', ('00_Defs.lean', '05_Bridge.lean'),
    BR + ('Lottery.V_map', 'V_layer', 'V_mono_h', 'gap_affine')),
 'LPB1_Lem2_10_Cut.lean': ('cut.txt', ('00_Defs.lean', '05_Bridge.lean', '10_Cut.lean'),
    BR + ('cut_lemma', 'cut_lemma_gap')),
 'LPB1_Lem2_08_MergeSplit.lean': ('merge.txt',
    ('00_Defs.lean', '05_Bridge.lean', '20_Merge.lean', '25_Split.lean'),
    BR + ('merge_lemma', 'split_lemma')),
 'LPB1_Thm2_07_ConvexRegions.lean': ('thmA.txt', ('00_Defs.lean', '05_Bridge.lean', '30_ThmA.lean'),
    BR + ('coreA', 'coreB', 'thmA_a', 'thmA_b', 'thmA_WRA_iff')),
 'LPB1_Thm2_09_ThreeOutcomes.lean': ('thmB.txt',
    ('00_Defs.lean', '05_Bridge.lean', '20_Merge.lean', '30_ThmA.lean', '40_ThmB.lean'),
    BR + ('thmB', 'thmB_3WRA', 'thmB_S', 'thmB_RS')),
 'LPB1_Thm2_11_Smoothing.lean': ('smooth.txt', ('00_Defs.lean', '05_Bridge.lean', '50_Smooth.lean'),
    BR + ('ramp_kWRA', 'hc_WRA', 'smoothing_general', 'smoothing')),
 'LPB1_All.lean': ('all.txt', ('00_Defs.lean', '05_Bridge.lean', '10_Cut.lean', '20_Merge.lean',
    '25_Split.lean', '30_ThmA.lean', '40_ThmB.lean', '50_Smooth.lean'),
    BR + ('cut_lemma', 'cut_lemma_gap', 'merge_lemma', 'split_lemma', 'thmA_a', 'thmA_b',
          'thmA_WRA_iff', 'thmB', 'thmB_3WRA', 'thmB_S', 'thmB_RS', 'smoothing_general', 'smoothing')),
}
for out, (h, frs, ths) in FILES.items():
    with open(os.path.join(D, out), 'w') as f:
        f.write(hdr(h) + frag(*frs) + axioms(*ths))
    print('wrote', out)
