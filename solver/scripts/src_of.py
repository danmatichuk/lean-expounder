# src_of.py NAME..: the Lean source of a declaration (first match of its last name parts), N lines
import sys,re,glob,io
N=30
R='CODE/leanabelle-alt/erh435/'
M={}
for l in open('deps_e5.tsv',encoding='utf-8'):
    a=l.split('\t',2)
    if len(a)>1: M[a[1].rstrip('\n')]=a[0]
for n in sys.argv[1:]:
    if n.startswith('-'): N=int(n[1:]); continue
    f=n.replace('E.','OAI.NumberTheory.ExtendedRiemannHypothesis.',1) if n.startswith('E.') else n.replace('T.','OAI.NumberTheory.Transcendence.',1) if n.startswith('T.') else n
    m=M.get(f) or next((M[k] for k in M if k.endswith('.0.'+f)),None)
    if not m: print('??',n); continue
    p=R+re.sub(r'\.impl$','',m).replace('.','/')+'.lean'
    L=open(p,encoding='utf-8').read().split('\n')
    parts=f.split('.')
    done=False
    for k in range(1,4):
        s='.'.join(parts[-k:])
        for i,x in enumerate(L):
            if re.search(r'\b(theorem|lemma|def|structure|inductive|class|instance|abbrev)\s+(\S*\.)?'+re.escape(s)+r'(\s|$|\{|\(|\[|:)',x):
                j=i+1
                while j<len(L) and j<i+N and not re.match(r'(@\[|/--|public |private |theorem|lemma|def|structure|end|namespace|noncomputable|instance|open|section|variable|/-)',L[j]): j+=1
                print('##',n,p[len(R)+17:],i+1); print('\n'.join(L[i:j])); done=True; break
        if done: break
    if not done: print('?? not found',n,p)
