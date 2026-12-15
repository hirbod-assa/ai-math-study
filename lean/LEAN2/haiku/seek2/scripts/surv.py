exec(open('killers.py').read().split("if __name__")[0])
def show(pat,ia,ib,who,pc,tp,extra=[]):
    cons,_=leaf_cons(tuple(pat),ia,ib)
    poly=feasible(cons+extra)
    info=test_info(tuple(pat),ia,ib,who,pc,tp)
    tr=lf_range(poly,info['unum'],info['uden'])
    print(pat,ia,ib,who,pc,tp,'alpha',info['alpha'],'beta',info['beta'],'gamma',info['gamma'])
    print('  t range',tr, [float(x) for x in tr])
    if info['snum']: 
        sr=lf_range(poly,info['snum'],info['sden']); print('  s range',sr,[float(x) for x in sr], 'snum',info['snum'],'sden',info['sden'])
    print('  unum',info['unum'])
show('1f0',0,0,1,1,'10f')
show('0f0',0,1,1,1,'f01')
show('10f',1,0,1,0,'010')
cut=[F(1,2),F(-3,4),F(3,4)]
show('f01',1,1,1,0,'010',[(cut,False)])
show('f01',1,1,2,0,'0f1',[([-x for x in cut],False)])
