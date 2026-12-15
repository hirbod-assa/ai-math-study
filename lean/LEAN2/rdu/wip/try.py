import sys
sys.path.insert(0, '<PROOF>/LEAN2/rdu/gen')
from gen import block
D = '<PROOF>/LEAN2/rdu/wip/'
names = sys.argv[1].split(','); shape = sys.argv[2] if len(sys.argv) > 2 else None
open(D + 'try.lean', 'w').write('import Mathlib\nimport Inst\n\nset_option profiler true\nset_option profiler.threshold 1000\nopen Finset\n' + block(names, shape))
