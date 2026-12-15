from lp0b import *
m=M(23,8,0.1,0.3,0.0)
star=([0.,0.541,0.837,1.073,1.094],[0.3,0.073,0.055,0.0291])
x=run2(m,[star],iters=80,verbose=False)
print('t',x[m.it]); print('gp',np.round(x[:24],3)); print('c',np.round(x[m.ic:m.ic+8],5),'cs',x[m.ics])
g,c,cs=m.fun(x); print('Fstar',Fv(g,c,cs,m,[np.array(v) for v in star[0]],star[1]))
np.save('x0b.npy',x)
