import csv, collections, glob, os
inv=list(csv.DictReader(open('inventory.tsv'),delimiter='\t'))
subj={r['label']:r['subject'] for r in inv}
status={r['label']:r['status'] for r in inv}
lean0={r['label']:r['lean'] for r in inv}
latest={}
for f in ['agg','amb','rdu','ins','ri','ri2','eq','rm','dep','codex/eq','codex/dep','codex/rm','codex2/A','codex2/B','codex2/C','wave5/A','wave5/B','wave5/C','brouwer','t2a','pointlp','cones2','cxstrong','mixweak','spread','layercex','cxweak','mixdecr','wass','dsspec','haiku/cross','haiku/par1','haiku/mixS','haiku/carry','haiku/ri4','haiku/insT0','ds/wass','haiku/cxrest','haiku/mixlim','haiku/mid','haiku/layermain','haiku/tk','opus/rm_prudex','opus/rm_submod','opus/rm_reach','opus/rm_pelve','haiku/seek3','opus/half','opus/riT4','opus/T2b','opus/cross','opus/mid','opus/insS','opus/rm_submod2','opus/two','opus/cxmin','opus/insS6','opus/rm_reach2','opus/C1','opus/Q','opus/rm_main','opus/red','opus/stack','opus/glue','opus/jn','opus/dom','opus/gauss','opus/layer','opus/B56','opus/dim','opus/carry','opus/insS7','opus/mixS','opus/ev', 'opus/wmain', 'opus/three', 'opus/rays', 'opus/gauss2', 'opus/nec', 'opus/upsev', 'opus/wass2', 'opus/p9', 'opus/pool', 'opus/spec2', 'opus/deg', 'opus/cxmin3', 'opus/spec3', 'opus/pool2', 'opus/mixdecr2', 'opus/point2']:
    p=f+'/progress.txt'
    if not os.path.exists(p): continue
    key=f.split('/')[-1].rstrip('2')
    multi=f.startswith(('codex2','wave5','brouwer','t2a','pointlp','cones2','cxstrong','mixweak','spread','layercex','cxweak','mixdecr','wass','dsspec','haiku','opus'))
    for l in open(p):
        if l.startswith('#') or '|' not in l: continue
        lab,v=[x.strip() for x in l.split('|')[:2]]
        if not multi and not lab.startswith(key+':'): lab=key+':'+lab
        latest[lab]=v.split()[0].rstrip(',')
def cat(v):
    v=v.upper()
    if v.startswith('FULL'): return 'FULL'
    for c in ('REFUTED','CONDITIONAL','SPECIALISED','PARTIAL','NOT-DONE'):
        if v.startswith(c): return c
    return 'OTHER:'+v
T=collections.Counter(); per=collections.defaultdict(collections.Counter); unk=[]
for r in inv:
    lab=r['label']; s=r['subject']
    if r['status']=='open': c='open'
    elif lab in latest: c=cat(latest[lab])
    elif r['lean'].startswith('FULL'): c='FULL'
    else: c='not attempted'
    T[c]+=1; per[s][c]+=1
extra=[l for l in latest if l not in subj]
print('TOTAL',len(inv),dict(T))
for s in sorted(per): print(s,dict(per[s]))
print('labels in progress files not in inventory:',extra)
