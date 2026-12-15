# assemble a self-contained Lean file: header docstring + import + preamble + body
import sys
head, pre, body, out = sys.argv[1:]
p = open(pre).read()
if head != '-':
    h = open(head).read()
else:
    h = ''
open(out, 'w').write(h + p + open(body).read())
