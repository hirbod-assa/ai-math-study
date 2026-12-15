# exact check of the two certificates and emission of the Lean index data
import itertools
from fractions import Fraction as Fr
laws = {
 'L1': dict(a=[0,1,5,7,13], v=[-4,-4,0,2,8], t=(15,17), c=(1,1),
   C={15:[[0,0,13],[0,13,5],[1,0,13],[1,7,7],[5,5,5],[5,13,0],[7,1,7],[7,7,1],[13,1,1],[13,5,0]],
      17:[[0,13,1],[1,0,13],[5,7,5],[7,1,7],[13,5,0]]}),
 'L2': dict(a=[0,1,4,5,7,12], v=[-14,-14,-2,1,7,28], t=(14,15), c=(3,6),
   C={14:[[0,7,7],[0,12,4],[1,1,12],[1,12,1],[4,0,12],[4,5,5],[5,4,5],[5,5,4],[7,0,7],[7,7,0],[12,1,1],[12,4,0]],
      15:[[0,0,12],[1,7,7],[4,12,0],[5,5,5],[7,4,4],[12,1,1]]}),
}
for name,L in laws.items():
    a,v,(t1,t2),(c1,c2)=L['a'],L['v'],L['t'],L['c']; k=len(a)
    ok=all(v[i]+v[j]+v[l] <= c1*max(a[i]+a[j]+a[l]-t1,0)+c2*max(a[i]+a[j]+a[l]-t2,0) for i,j,l in itertools.product(range(k),repeat=3))
    lower=Fr(3*sum(v),k)
    ups={}
    for t,sc in L['C'].items():
        m=len(sc); r=m//k; assert m==r*k
        for i in range(3):
            col=[s[i] for s in sc]
            assert all(col.count(x)==r for x in a), (name,t,i)
        ups[t]=Fr(sum(max(sum(s)-t,0) for s in sc),m)
        idx=[[a.index(x) for x in s] for s in sc]
        print(name,t,"m=",m,"r=",r,"value",ups[t])
        print("  ![" + ", ".join("![%d, %d, %d]"%tuple(s) for s in idx) + "]")
    upper=c1*ups[t1]+c2*ups[t2]
    print(name,"pointwise ok",ok,"lower",lower,"upper",upper,"gap(normalised)",(lower-upper)/(c1+c2))
