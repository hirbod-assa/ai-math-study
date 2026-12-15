from lp1 import *
r,v,g0,obj=run(0.03,0.2,(0.5,0.8,0.08),cut_iters=60)
np.save('v_try.npy',v); print(g0,obj); print(np.round(v,3))
