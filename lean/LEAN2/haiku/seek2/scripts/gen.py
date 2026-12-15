import itertools
A1="4/5 + 13/20*{0} + 9/5*{1} + 13/20*{2}"
B1="3/4 + 21/20*{0} + 11/20*{1} + 21/20*{2}"
C2="9/20 + 2/5*{0} + 23/20*{1} + 11/10*{2}"
D2="7/10 + 3/4*{0} + 5/4*{1} + 1/2*{2}"
a=("a0","a1","a2"); b=("(1-a0)","(1-a1)","(1-a2)")
L=[]
def w(s,ind): L.append("  "*ind+s)
def prem1k(pat,k):
    return {'0':'zero_lt_one','f':f"h{k}'"}[pat[k]]
def prem1l(pat,l):
    return {'f':f"h{l}",'1':'zero_lt_one'}[pat[l]]
def prem2k(pat,k):
    return {'f':f"(sub_lt_self 1 h{k})",'1':'(by norm_num)'}[pat[k]]
def prem2l(pat,l):
    return {'f':f"(sub_pos.2 h{l}')",'0':'(by norm_num)'}[pat[l]]
def hints(pat,ia,ib):
    hle1='hA' if ia==0 else 'hB'; hle2='hC' if ib==0 else 'hD'
    H=['hp0','hp1','hp2','hbud','ir1','ir2','hact1','hact2']
    lt1=lambda k: pat[k]!='1'; gt0=lambda k: pat[k]!='0'
    for k in range(3):
        for l in range(3):
            if k==l: continue
            if lt1(k) and gt0(l):
                H.append(f"ex{k}{l} hO1 {hle1} he1 hp{k} hp{l} {prem1k(pat,k)} {prem1l(pat,l)}")
            if gt0(k) and lt1(l):
                H.append(f"ex{k}{l} hO2 {hle2} he2 hp{k} hp{l} {prem2k(pat,k)} {prem2l(pat,l)}")
    fr=[k for k in range(3) if pat[k]=='f']
    for k in fr: H += [f"h{k}", f"h{k}'"]
    if len(fr)==1:
        j=fr[0]
        H+= [f"mul_pos hp{j} h{j}", f"mul_pos hp{j} (sub_pos.2 h{j}')",
             f"mul_nonneg hp{j}.le (sub_nonneg.2 ir1)", f"mul_nonneg hp{j}.le (sub_nonneg.2 ir2)",
             f"mul_nonneg hp{j}.le (sub_nonneg.2 hact1)", f"mul_nonneg hp{j}.le (sub_nonneg.2 hact2)"]
    return H
def HL(H,ind=0): return "[" + ", ".join(H) + "]"
def leaf(pat,ia,ib,ind):
    H=hints(pat,ia,ib); key=(''.join(pat),ia,ib)
    hs=HL(H)
    if key==('1f0',0,0):
        w("-- case a = (1,t,0), pieces A and C: agent 1's piece B prefers (1,0,s)",ind)
        w("obtain ⟨s, hs⟩ := mk_s (-π0/2 + π1/4 + 3/4*π2) hp2",ind)
        w(f"have hsl : (4/5:ℝ) ≤ s := lb_of_mul hp2 hs (by linarith only {hs})",ind)
        w(f"have hsu : s ≤ 1 := ub_of_mul hp2 hs (by linarith only {hs})",ind)
        w("have htu : a1 ≤ 1/2 := ub_of_mul hp1 (show π1 * a1 = -π0/2 + π1/4 + 3/4*π2 by linarith)",ind)
        w(f"  (by linarith only {hs})",ind)
        w("have key := hO1.2.2 1 0 s (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) hsu (by linarith)",ind)
        w("have := hB 1 0 s",ind); w("rw [he1] at key",ind); w("linarith",ind)
    elif key==('0f0',0,1):
        w("-- case a = (0,t,0), pieces A and D: agent 1's piece B prefers (s,0,1)",ind)
        w("obtain ⟨s, hs⟩ := mk_s (π0/2 + π1/4 - π2/4) hp0",ind)
        w(f"have hsl : (7/10:ℝ) ≤ s := lb_of_mul hp0 hs (by linarith only {hs})",ind)
        w(f"have hsu : s ≤ 1 := ub_of_mul hp0 hs (by linarith only {hs})",ind)
        w("have htu : a1 ≤ 9/10 := ub_of_mul hp1 (show π1 * a1 = π0/2 + π1/4 + 3/4*π2 by linarith)",ind)
        w(f"  (by linarith only {hs})",ind)
        w("have key := hO1.2.2 s 0 1 (by linarith) hsu (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)",ind)
        w("have := hB s 0 1",ind); w("rw [he1] at key",ind); w("linarith",ind)
    elif key==('10f',1,0):
        w("-- case a = (1,0,t), pieces B and C: agent 1's piece A prefers (0,1,0)",ind)
        w("have htu : a2 ≤ 1/2 := ub_of_mul hp2 (show π2 * a2 = -π0/2 + π1/4 + 3/4*π2 by linarith)",ind)
        w(f"  (by linarith only {hs})",ind)
        w(f"have key := hO1.2.2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only {hs})",ind)
        w("have := hA 0 1 0",ind); w("rw [he1] at key",ind); w("linarith",ind)
    elif key==('f01',1,1):
        hs=HL(['hc']+H)
        w("-- case a = (t,0,1), pieces B and D: split on the price of good 1",ind)
        w("rcases le_or_gt π1 (π0*(1/2) + π1*(1/4) + π2*(3/4)) with hc | hc",ind)
        w("· -- (0,1,0) affordable: agent 1's piece A prefers it",ind)
        w("  have key := hO1.2.2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)",ind)
        w("  have := hA 0 1 0",ind); w("  rw [he1] at key",ind); w("  linarith",ind)
        w("· -- good 1 expensive: agent 2's piece C prefers (0,s,1)",ind)
        w("  obtain ⟨s, hs⟩ := mk_s (π0/2 + 3/4*π1 - 3/4*π2) hp1",ind)
        w(f"  have hsl : (3/5:ℝ) ≤ s := lb_of_mul hp1 hs (by linarith only {hs})",ind)
        w(f"  have hsu : s ≤ 1 := ub_of_mul hp1 hs (by linarith only {hs})",ind)
        w("  have htl : (2/3:ℝ) ≤ a0 := lb_of_mul hp0 (show π0 * a0 = π0/2 + π1/4 - π2/4 by linarith)",ind)
        w(f"    (by linarith only {hs})",ind)
        w("  have key := hO2.2.2 0 s 1 (by norm_num) (by norm_num) (by linarith) hsu (by norm_num) (by norm_num) (by linarith)",ind)
        w("  have := hC 0 s 1",ind); w("  rw [he2] at key",ind); w("  linarith",ind)
    else:
        w(f"linarith only {hs}",ind)
def tri_split(idx,pat,ia,ib,ind):
    if idx==3:
        leaf(pat,ia,ib,ind); return
    w(f"rcases tri hx{idx} hx{idx}' with rfl | ⟨h{idx}, h{idx}'⟩ | rfl",ind)
    for c in '0f1':
        w("· "+"-- a%d %s"%(idx,{'0':'= 0','f':'in (0,1)','1':'= 1'}[c]),ind)
        tri_split(idx+1,pat+[c],ia,ib,ind+1)
w("rcases act1 with ⟨he1, hact1⟩ | ⟨he1, hact1⟩",1)
for ia in range(2):
    w("· rw [he1] at ir1",1)
    w("rcases act2 with ⟨he2, hact2⟩ | ⟨he2, hact2⟩",2)
    for ib in range(2):
        w("· rw [he2] at ir2",2)
        tri_split(0,[],ia,ib,3)
open('leaves.lean','w').write("\n".join(L)+"\n")
print(len(L))
