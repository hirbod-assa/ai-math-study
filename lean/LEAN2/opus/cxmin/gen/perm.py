import itertools, sys
from fractions import Fraction as Fr
A=[int(x) for x in sys.argv[1].split(',')]; ts=[int(x) for x in sys.argv[2].split(',')]
k=len(A); P=list(itertools.permutations(range(k)))
for t in ts:
    best=None
    for s2 in P:
        for s3 in P:
            v=sum(max(A[j]+A[s2[j]]+A[s3[j]]-t,0) for j in range(k))
            if best is None or v<best[0]: best=(v,s2,s3)
    print(t, Fr(best[0],k), best[1], best[2], [(A[j],A[best[1][j]],A[best[2][j]]) for j in range(k)])
