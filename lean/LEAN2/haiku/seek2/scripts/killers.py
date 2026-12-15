exec(open('exact.py').read().split("names1='AB'")[0])
names1='AB';names2='CD'
def lf_range(poly,num,den):
    vals=[]
    for P in poly:
        pi=(P[0],P[1],1-P[0]-P[1])
        vals.append(sum(a*b for a,b in zip(num,pi))/sum(a*b for a,b in zip(den,pi)))
    return min(vals),max(vals)
def test_info(pat,ia,ib,who,pc,tp):
    # returns (validity cons list, alpha,beta,gamma, snum, sden) with margin = alpha*s+beta*t+gamma>0 needed
    fr=[k for k in range(3) if pat[k]=='f'][0]
    full=[k for k in range(3) if pat[k]=='1']
    unum=[e1[m]-(1 if m in full else 0) for m in range(3)]
    uden=[F(1) if m==fr else F(0) for m in range(3)]
    base=[F(1) if m in full else F(0) for m in range(3)]
    qb=[1-x for x in base]; qb[fr]=F(1)
    e = e1 if who==1 else e2
    tfull=[k for k in range(3) if tp[k]=='1']; tfr=[k for k in range(3) if tp[k]=='f']
    rb=[F(1) if m in tfull else F(0) for m in range(3)]
    piece=(ag1 if who==1 else ag2)[pc]
    if who==1:
        act=ag1[ia]; actval_const=pv(act,base); actval_t=act[1][fr]
    else:
        act=ag2[ib]; actval_const=pv(act,qb); actval_t=-act[1][fr]
    # margin = piece(r) - act(p)
    if tfr:
        m=tfr[0]
        snum=[e[k]-(1 if k in tfull else 0) for k in range(3)]
        sden=[F(1) if k==m else F(0) for k in range(3)]
        alpha=piece[1][m]
    else:
        snum=None;sden=None;alpha=F(0)
    gamma=pv(piece,rb)-actval_const
    beta=-actval_t
    return dict(alpha=alpha,beta=beta,gamma=gamma,snum=snum,sden=sden,unum=unum,uden=uden,tfull=tfull,e=e)
def check_killer(poly,info):
    tmin,tmax=lf_range(poly,info['unum'],info['uden'])
    if info['snum'] is not None:
        smin,smax=lf_range(poly,info['snum'],info['sden'])
        if smin<0 or smax>1: return None
        sb = smin if info['alpha']>0 else smax
    else:
        # affordability of 0/1 bundle: sum_{tfull} pi <= e.pi on poly
        for P in poly:
            pi=(P[0],P[1],1-P[0]-P[1])
            if sum(pi[k] for k in info['tfull'])>sum(a*b for a,b in zip(info['e'],pi)): return None
        sb=F(0)
    tb = tmin if info['beta']>0 else tmax
    marg=info['alpha']*sb+info['beta']*tb+info['gamma']
    return marg if marg>0 else None
tpats=[''.join(x) for x in itertools.product('0f1',repeat=3) if x.count('f')<=1]
def killers_for(pat,ia,ib,poly):
    out=[]
    for who in (1,2):
        for pc in range(2):
            if (who==1 and pc==ia) or (who==2 and pc==ib): continue
            for tp in tpats:
                info=test_info(pat,ia,ib,who,pc,tp)
                m=check_killer(poly,info)
                if m is not None: out.append((m,who,pc,tp))
    out.sort(reverse=True)
    return out
if __name__=='__main__':
    surv=[(tuple("1f0"),0,0),(tuple("0f0"),0,1),(tuple("10f"),1,0),(tuple("f01"),1,1)]
    for pat,ia,ib in surv:
        cons,_=leaf_cons(pat,ia,ib)
        poly=feasible(cons)
        print(''.join(pat),names1[ia],names2[ib], [(float(m),w,pc,tp) for m,w,pc,tp in killers_for(pat,ia,ib,poly)][:5])
