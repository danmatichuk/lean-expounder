"""small.py <tag> <out>...: the closure of the failing declarations of runs as a needed list and a module list"""
import re,sys,os,concurrent.futures as cf
tag=sys.argv[1]; bad=set()
for o in sys.argv[2:]:
    for l in open(o,encoding='utf-8',errors='replace'):
        m=re.match(r"    (?:\{[\d,]*\})?(\S+): (PROOF-HEIGHTS|HEIGHTS)",l)
        if m: bad.add(m[1])
deps={}
for l in open('deps.tsv',encoding='utf-8',errors='replace'):
    p=l.rstrip('\n').split('\t')
    if len(p)>2: deps.setdefault(p[1],set()).update(x for x in p[2:] if x)
bad|=set(os.environ.get('NAMES','').split())
for f in os.environ.get('DEPS_OF','').split():
    bad|=set(re.findall(r'const "([^"]*)"',open(f,encoding='utf-8').read()))|set(re.findall(r'^\((?:def|thm) "([^"]*)"',open(f,encoding='utf-8').read(),re.M))
seen=set(); st=list(bad)
while st:
    x=st.pop()
    if x in seen: continue
    seen.add(x); st+=deps.get(x,())
if os.environ.get('LISTFILE'):   # exports with implementations: what only they have (recursors, encodings)
    seen|={l.rstrip('\n') for l in open('neededi.txt',encoding='utf-8')}-set(deps)
    seen|={l.rstrip('\n') for l in open('neededi.txt',encoding='utf-8') if l.startswith('ImplAux')}
pat=re.compile(r'^\((?:def|thm|opaque|axiom|ind|ctor|rec|quot) "((?:[^"\\]|\\.)*)"',re.M)
def has(p): return any(n in seen for n in pat.findall(open(p,encoding='utf-8').read()))
mods=[l.strip() for l in open(os.environ.get('LISTFILE','all.list'))]
if __name__=='__main__':
    with cf.ThreadPoolExecutor(8) as ex: keep=list(ex.map(has,mods))
    open(tag+'.list','w',newline='\n').write(''.join(m+'\n' for m,k in zip(mods,keep) if k))
    open(tag+'.needed','w',encoding='utf-8',newline='\n').write(''.join(n+'\n' for n in sorted(seen)))
    print(len(bad),len(seen),sum(keep))
