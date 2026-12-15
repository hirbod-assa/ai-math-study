import re, glob, os, collections
rows=[]
for k in "rm dep rdu amb ri agg eq ins".split():
    s=open(f'APPROACH/claims/{k}.tex').read()
    envs=list(re.finditer(r'\\begin\{(theorem|proposition|lemma|corollary|example|remark|definition)\}(\[[^\n]*?\])?(?:\\label\{([^}]*)\})?',s))
    for i,m in enumerate(envs):
        end=envs[i+1].start() if i+1<len(envs) else len(s)
        block=s[m.start():end]
        st=re.search(r'\\status\{([^}]*)\}',block)
        if not st: continue
        ln=re.search(r'\\lean\{([^}]*)\}',block)
        lab=m.group(3)
        if not lab:
            l2=re.search(r'\\label\{([^}]*)\}',block); lab=l2.group(1) if l2 else '-'
        rows.append((k,lab,m.group(1),st.group(1),ln.group(1) if ln else '?',(m.group(2) or '').strip('[]')))
with open('PROOF/LEAN2/inventory.tsv','w') as f:
    f.write('subject\tlabel\tkind\tstatus\tlean\ttitle\n')
    for r in rows: f.write('\t'.join(r)+'\n')
t=collections.Counter()
for r in rows:
    done = r[4].startswith('FULL'); op = r[3]=='open'
    t[(r[0],'full' if done else 'open' if op else 'todo')]+=1
for k in "rm dep rdu amb ri agg eq ins".split():
    print(k, 'full',t[(k,'full')],'todo',t[(k,'todo')],'open',t[(k,'open')])
print(len(rows), sum(v for (k,c),v in t.items() if c=='todo'))
c=collections.Counter((r[3],r[4]) for r in rows if not r[4].startswith('FULL') and r[3]!='open')
for x,v in sorted(c.items()): print(x,v)
