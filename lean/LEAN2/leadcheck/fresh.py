# usage: python3 fresh.py <folder>  -- rebuild local modules from source into a fresh lib, then compile every file
import os,re,subprocess,sys,collections
F=os.path.abspath(sys.argv[1]); name=F.replace('/','_')[-40:]
L=f'<PROOF>/LEAN2/leadcheck/fresh_{os.path.basename(os.path.dirname(F))}_{os.path.basename(F)}'
R='<PROOF>/LEAN2/leanrun.sh'
subprocess.run(['rm','-rf',L]); os.makedirs(L)
EXTRA=sys.argv[2:]
src={f[:-5]:os.path.join(F,f) for f in os.listdir(F) if f.endswith('.lean')}
local=set(src)
pool={}
for d in EXTRA:
    d=os.path.abspath(d)
    for f in os.listdir(d):
        if f.endswith('.lean'): pool.setdefault(f[:-5],os.path.join(d,f))
changed=True
while changed:
    changed=False
    for m in list(src):
        for i in re.findall(r'^import (\S+)',open(src[m]).read(),re.M):
            if i not in src and i in pool: src[i]=pool[i]; changed=True
files={m:open(p).read() for m,p in src.items()}
imp={m:[i for i in re.findall(r'^import (\S+)',s,re.M) if i in files] for m,s in files.items()}
mods={i for v in imp.values() for i in v}
order=[];seen=set()
def visit(m):
    if m in seen: return
    seen.add(m); [visit(d) for d in imp[m]]; order.append(m)
for m in sorted(files): visit(m)
env=dict(os.environ,LEAN_PATH=L+(':'+os.environ['EXTRA_LP'] if os.environ.get('EXTRA_LP') else ''))
bad=re.compile(r'\b(sorry|admit|native_decide|axiom|opaque)\b')
for m,s in files.items():
    if m not in local: continue
    for i,l in enumerate(s.splitlines()):
        if bad.search(l): print('HIT',m,i+1,l[:100])
ax=collections.Counter()
for m in order:
    cmd=[R,f'--root={os.path.dirname(src[m])}']+(['-o',f'{L}/{m}.olean'] if m in mods else [])+[src[m]]
    r=subprocess.run(cmd,env=env,capture_output=True,text=True)
    out=r.stdout+r.stderr; open(f'{L}/{m}.log','w').write(out)
    reps=re.findall(r"depends on axioms: \[([^\]]*)\]",out.replace('\n',' '))
    for x in reps: ax[' '.join(x.split())]+=1
    print(f"{'' if m in local else '[ext] '}{m} exit={r.returncode} errors={out.count(': error')} axiomreports={len(reps)}{' (module)' if m in mods else ''}",flush=True)
print(dict(ax)); print('DONE')
