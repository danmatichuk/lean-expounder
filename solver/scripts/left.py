# left.py N PROOF.ndjson [SOLVED.levels.ndjson MODULES]: after a round, N.left.txt: the added modules that N.levels.ndjson does not have because
# nothing in them is needed (the solver wrote none of their declarations, and none failed, or only because a constant is not there: such a
# declaration is not there for other modules either, in a round that solves all). A round that takes its other modules from that level
# file skips these (level_round.sh); an added module that is missing for another reason stops it. With SOLVED and MODULES, the level file used and
# the modules solved again: for the others SOLVED's own list counts. Can be run by itself for a round of before.
import json,os,re,sys
sys.stdout.reconfigure(encoding='utf-8'); N,P=sys.argv[1:3]; S,M=(sys.argv[3:]+['',''])[:2]
rd=lambda f:[l.rstrip('\r\n') for l in open(f,encoding='utf-8',errors='replace') if l.strip()]
strip=lambda m:re.sub(r'\.impl$','',m)
export=set(); own=set()     # the modules of the export, and its declarations
for l in open(P[:-7]+'.modules',encoding='utf-8'): (export if l.startswith('module ') else own).add(l.rstrip('\r\n')[7 if l.startswith('module ') else 1:])
have={json.loads(l)['module'] for l in open(N+'.levels.ndjson',encoding='utf-8') if l.startswith('{"module"')}
order=rd(N+'.order'); only=set(rd(M)) if M else set(order); before=re.sub(r'\.levels\.ndjson$','',S)+'.left.txt'; before=set(rd(before)) if S and os.path.exists(before) else set()
un=[l.split('\t') for l in rd(N+'.unsolved.txt') if not l.startswith('#')]; failed={strip(t[0]) for t in un if t[1] not in own and not t[2].startswith('unknown constant ')}; left=[]; other=[]
for m in order:
    if m in export or m in have: continue
    f='exp_%s/%s.sexp'%(N,m)
    ok=os.path.isfile(f) and re.fullmatch(r'\(\s*\)',open(f,encoding='utf-8').read().strip()) is not None and strip(m) not in failed if m in only else m in before
    (left if ok else other).append(m)
open(N+'.left.txt','w',encoding='utf-8',newline='\n').write(''.join(m+'\n' for m in left))
lack={strip(t[0]) for t in un if t[1] not in own}; lack=[m for m in left if strip(m) in lack]
if left: print(len(left),'added modules left out of the level file, nothing in them is needed%s (%s.left.txt)'%(', or a constant that they use is not there: '+' '.join(lack[:5]) if lack else '',N))
if other: print(len(other),'added modules are not in the level file for another reason: '+' '.join(other[:5]))
