from lp0 import *
m=M(23,8,0.1,0.3,0.0)
star=([0.0,0.046,0.301,0.907,1.018],[0.3,0.0735,0.0615,0.0553])
x=run(m,[star],iters=100,verbose=True)
np.save('x0.npy',x)
g,c,cs=m.fun(x)
print('v',np.round(x[:24],3)); print('c',np.round(x[24:32],5),'cs',x[32],'t',x[33])
print('F star',Fv(g,c,cs,m,[np.array(v) for v in star[0]],star[1]))
