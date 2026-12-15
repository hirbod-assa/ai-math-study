pre=open('wip/rdu.lean').read()
s=open('wip/t2_head.txt').read()+pre+'\n/-! copy of PROOF/LEAN/LP-C/LemmaA_3_28.lean -/\n'+open('wip/lemmaA.lean').read()+open('wip/t2_body.lean').read()
open('agg-thm-T2.lean','w').write(s)
