exec(open('killers.py').read().split("if __name__")[0])
pat,ia,ib=tuple('f01'),1,1
cons,_=leaf_cons(pat,ia,ib)
cut=[F(1,2),F(-3,4),F(3,4)]  # e1.pi - pi1 >= 0
p1=feasible(cons+[(cut,False)])
p2=feasible(cons+[([-x for x in cut],False)])
print([(float(m),w,pc,tp) for m,w,pc,tp in killers_for(pat,ia,ib,p1)][:4])
print([(float(m),w,pc,tp) for m,w,pc,tp in killers_for(pat,ia,ib,p2)][:4])
