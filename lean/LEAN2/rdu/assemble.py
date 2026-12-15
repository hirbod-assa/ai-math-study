#!/usr/bin/env python3
"""rdu: assemble self-contained Lean files from src/ fragments and src/hdr/ headers."""
import os, sys
D = os.path.dirname(os.path.abspath(__file__))
S = os.path.join(D, 'src')
def build(out, hdr, frags, axioms):
    txt = open(os.path.join(S, 'hdr', hdr)).read()
    body = []
    for n in frags:
        t = open(os.path.join(S, n)).read()
        t = t.replace('import Mathlib\n', '') if t.lstrip().startswith('import') or '\nimport Mathlib\n' in t[:3000] else t
        body.append(t)
    full = txt.rstrip() + '\nimport Mathlib\n\nopen Finset\n' + ''.join(body)
    full += '\n' + ''.join(f'#print axioms {a}\n' for a in axioms)
    open(out, 'w').write(full)
