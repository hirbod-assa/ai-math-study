pieces = [
 ("0 ≤ s", "s ≤ 1/10", "230/1504*(10*s)"),
 ("1/10 ≤ s", "s ≤ 2/10", "(230 + 190*(10*s-1))/1504"),
 ("2/10 ≤ s", "s ≤ 3/10", "(420 + 180*(10*s-2))/1504"),
 ("3/10 ≤ s", "s ≤ 4/10", "(600 + 150*(10*s-3))/1504"),
 ("4/10 ≤ s", "s ≤ 5/10", "(750 + 130*(10*s-4))/1504"),
 ("5/10 ≤ s", "s ≤ 6/10", "(880 + 50*(10*s-5))/1504"),
 ("6/10 ≤ s", "s ≤ 7/10", "(930 + 21*(10*s-6))/1504"),
 ("7/10 ≤ s", "s ≤ 8/10", "(951 + 61*(10*s-7))/1504"),
 ("8/10 ≤ s", "s ≤ 9/10", "(1012 + 201*(10*s-8))/1504"),
 ("9/10 ≤ s", "s ≤ 1", "(1213 + 291*(10*s-9))/1504"),
]
disj = " ∨ ".join(f"({lo} ∧ {hi} ∧ w3 s = {f})" for lo,hi,f in pieces)
alts = []
for i in range(10):
    core = "⟨by linarith, by linarith, rfl⟩" if i==9 else "Or.inl ⟨by linarith, by linarith, rfl⟩"
    alts.append("exact " + "Or.inr (" * i + core + ")" * i)
first = "\n    ".join(f"| {a}" for a in alts)
lemma_pieces = f"""lemma w3_pieces (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    {disj} := by
  unfold w3
  split_ifs <;> first
    {first.replace(chr(10)+'    ', chr(10)+'    ')}
"""
open("/tmp/claude-1000/c1b_check/pieces.lean.txt","w").write(lemma_pieces)
print(lemma_pieces[:1500])
