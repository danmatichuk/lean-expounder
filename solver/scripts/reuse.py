# reuse.py choose N PROOF.ndjson INPUT NEED: which modules round N takes from an earlier round in this folder, called by level_round.sh in the
#   solver's own environment. Rewrites N.list and N.out.list; N.mods: the modules to solve; N.earlier: the earlier level file, if one is used.
# reuse.py finish N PROOF.ndjson INPUT NEED: after the level file. Looks at what was reused once more, and writes N.reuse.json, without which a
#   round is not reused. EXPOUNDER, SOLVER, PASS, SAME as in level_round.sh; EARLIER=<level file>: only that round; ALL=1: nothing is reused.
# A module is reused if its key is the same: a hash of what it says and of the keys of all it uses (expounder --modules). The settings with the files
# they name, the programs, levels.sh and the export must be the same, or nothing is reused. See LEVELS.md.
import glob,hashlib,json,os,re,subprocess,sys
from parallel import closure,read_keys
sys.stdout.reconfigure(encoding='utf-8'); what,N,P,INPUT,NEED=sys.argv[1:6]; E=os.environ; here=os.path.dirname(os.path.abspath(__file__)).replace('\\','/'); FORMAT=2
rd=lambda f:[l.rstrip('\r\n') for l in open(f,encoding='utf-8',errors='replace')]
def wr(f,ls): open(f,'w',encoding='utf-8',newline='\n').write(''.join(l+'\n' for l in ls))
def sha(f):
    h=hashlib.sha256()
    with open(f,'rb') as i:
        for b in iter(lambda:i.read(1<<24),b''): h.update(b)
    return h.hexdigest()
def program(p):
    for q in (p,p+'.exe'):
        if os.path.isfile(q): return sha(q)
    sys.exit('no program '+p)
# where the results go, and what the keys have for each module
OWN={'MLCHECK_OUT','MLCHECK_RL_OUT','MLCHECK_NEEDED','EXPOUND_LEVELS','EXPOUND_LEVELS_INPUT'}
def settings():
    s={}
    for k,v in E.items():
        if not k.startswith(('MLCHECK_','EXPOUND_')) or k in OWN: continue
        f=v[1:] if v.startswith('@') else v
        s['setting '+k]='file '+sha(f) if f and os.path.isfile(f) else v
    same=E.get('SAME') or 'same.txt'; s['the list SAME']=sha(same) if os.path.isfile(same) else 'none'
    s['levels.sh']=sha(here+'/levels.sh'); s['mode.sh']=sha(here+'/mode.sh'); s['the solver']=program(E['SOLVER']); s['the expounder']=program(E['EXPOUNDER'])
    return s
stat=lambda:[[os.stat(f).st_size,os.stat(f).st_mtime_ns] if f and os.path.exists(f) else None for f in (P,INPUT,NEED)]
def leftout(T): return {m for m in rd(T+'.left.txt') if m}   # added modules that T's level file does not have, as nothing in them is needed
def rule():
    """the rule and version of this round's mode, as the level file's first line has it"""
    for l in subprocess.run([E['EXPOUNDER'],'--modes'],env={k:v for k,v in E.items() if not k.startswith(('MLCHECK_','EXPOUND_'))},stdout=subprocess.PIPE,check=True).stdout.decode().splitlines():
        m,r,v=l.split('\t')
        if m==E['EXPOUND_MODE']: return {'name':r,'version':int(v)}
    sys.exit('the expounder has no mode '+E['EXPOUND_MODE'])
def rule_of(f):
    with open(f,encoding='utf-8') as i: return json.loads(i.readline())['levels'].get('rule')
said=lambda r:'%s %s'%(r['name'],r['version']) if r else 'none that it says'
def moved(T,old,order,mods):
    """T's level file, for the modules to reuse, against the export of now; None: it could not be made"""
    O=N+'.moved.levels.ndjson'; gone=leftout(T); wr(N+'.moved.left.txt',sorted(gone)); wr(N+'.moved.from',[old['proof']+'#'+m for m in order if m not in mods and m not in gone])
    e={k:v for k,v in E.items() if not k.startswith(('MLCHECK_','EXPOUND_')) and k!='PASS'}; e.update(EXPOUND_LEVELS=os.path.abspath(T+'.levels.ndjson'),EXPOUND_LEVELS_MOVE='1')
    r=subprocess.run([E.get('BASHEXE') or 'bash',here+'/levels.sh','--mode',E['EXPOUND_MODE'],N+'.moved.from',P,O],env=e,stdout=open(N+'.moved.log','wb'),stderr=subprocess.STDOUT)
    return os.path.abspath(O).replace('\\','/') if r.returncode==0 and os.path.isfile(O) else None
def keys():
    """each module's key, None for one that uses a later module, and what it uses"""
    e={k:v for k,v in E.items() if not k.startswith(('MLCHECK_','EXPOUND_'))}; e.update(EXPOUND_IMPLEMENTATIONS='1',EXPOUND_MODE='lean')   # the input has Lean's levels
    if INPUT: e['EXPOUND_LEVELS']=INPUT
    if os.path.exists(NEED): e['EXPOUND_NEEDED']=NEED
    r=subprocess.run([E['EXPOUNDER'],'--modules',P,N+'.keys.tsv'],env=e,stdout=open(N+'.keys.log','wb'),stderr=subprocess.STDOUT)
    if r.returncode: sys.exit('the modules of the export could not be read, see %s.keys.log\n%s'%(N,'\n'.join(l for l in rd(N+'.keys.log') if l.startswith('uncaught'))))
    own={}; export=None; uses,every,rules=read_keys(N+'.keys.tsv')
    for l in rd(N+'.keys.tsv'):
        t=l.split('\t')
        if t[0]=='module': own[t[1]]=t[2]
        elif t[0]=='export': export=t[1]
    order=[l for l in rd(N+'.order') if l]
    if export is None or set(order)!=set(own): sys.exit('%s.keys.tsv does not have the modules of %s.order'%(N,N))
    at={m:i for i,m in enumerate(order)}; key={}; deps,_=closure(order,uses,every,rules)
    for m in order:
        late=[x for x in uses[m] if at[x]>at[m]]; deps[m]+=sorted(set(late),key=at.get)
        h=hashlib.sha256(own[m].encode())
        for x in deps[m]: h.update(('\t%s\t%s'%(x,key.get(x))).encode())
        key[m]=None if late or any(key[x] is None for x in deps[m]) else h.hexdigest()
    return export,order,key,deps
def unsolved(f):
    """module, declaration, reason. The list has X for a module X.impl too: with both in the round, a declaration that the export does not have counts for both"""
    order={l for l in rd(N+'.order') if l}; own={l[1:] for l in rd(P[:-7]+'.modules') if l.startswith(' ')}
    return [[m]+t[1:] for t in (l.split('\t') for l in rd(f) if not l.startswith('#')) if len(t)==3 for m in ([t[0]] if t[1] in own else [x for x in (t[0]+'.impl',t[0]) if x in order] or [t[0]])]
# a limit of time, nodes or memory stopped it: another run may do otherwise
stopped=lambda r:not r.startswith('unknown constant') and re.search('limit|time|memory|stack',r,re.I)
def names(ls): return ', '.join(ls[:4])+(' and %d more'%(len(ls)-4) if len(ls)>4 else '')

if what=='choose':
    now={'format':FORMAT,'proof':os.path.abspath(P).replace('\\','/'),'settings':settings(),'files':stat()}; now['export'],order,now['modules'],deps=keys(); key=now['modules']
    now['rule']=rule(); now['pass']=E.get('PASS') or ''; now['check']=[]; mods=set(order); S=None; best=None; why=[]
    cand=[re.sub(r'(\.levels\.ndjson)?$','',E['EARLIER'])] if E.get('EARLIER') else [f[:-len('.reuse.json')] for f in sorted(glob.glob('*.reuse.json'),key=os.path.getmtime,reverse=True)]
    if E.get('ALL'): why=['ALL is set']; cand=[]
    elif now['pass']: why=['PASS is set, and may change any module after the solver']; cand=[]
    elif not cand: why=['no earlier round with a .reuse.json in this folder']
    for T in cand:
        if T==N: continue
        try: old=json.load(open(T+'.reuse.json',encoding='utf-8')); assert old['format']==FORMAT
        except (OSError,ValueError,KeyError,AssertionError,TypeError): why.append('%s: no %s.reuse.json that can be read'%(T,T)); continue
        try: r=rule_of(T+'.levels.ndjson')
        except (OSError,ValueError,KeyError): why.append('%s: no level file that can be read'%T); continue
        if r!=now['rule']: why.append('%s: its levels are for another rule: %s, now %s'%(T,said(r),said(now['rule']))); continue
        a,b=old['settings'],now['settings']; diff=sorted(k for k in set(a)|set(b) if a.get(k)!=b.get(k))
        if old['export']!=now['export'] and not os.path.isfile(old['proof']): diff.append('the export, and the earlier one is not there any more: '+old['proof'])
        if diff: why.append('%s: other than now: %s'%(T,names(diff))); continue
        if not all(os.path.isfile(T+x) for x in old['results']): why.append('%s: its results are not all there'%T); continue
        limit={}; fail={}
        for m,n,r in unsolved(T+'.unsolved.txt'): (limit if stopped(r) else fail).setdefault(m,n)
        reason={}
        for m in order:
            o=old['modules'].get(m); by=next((x for x in deps[m] if x in reason and reason[x][0]!='fail'),None)
            if m not in old['modules']: reason[m]=('new','not in %s'%T)
            elif m in limit: reason[m]=('limit','a limit stopped %s in %s'%(limit[m],T))
            elif by: reason[m]=('uses','uses '+by)
            elif key[m] is None: reason[m]=('late','uses a later module')
            elif o!=key[m]: reason[m]=('changed','changed')
            elif m in fail: reason[m]=('fail','%s was not solved in %s'%(fail[m],T))
        if best is None or len(reason)<len(best[1]): best=(T,reason,old)
    if best:
        T,reason,old=best
        bad=[T+x for x,h in old['results'].items() if sha(T+x)!=h]
        if bad: why=['%s is not as round %s left it'%(names(bad),T)]; best=None
    move=bool(best) and best[2]['export']!=now['export'] and len(best[1])<len(order)
    if move:
        S=moved(T,old,order,reason)
        if not S: why=['the levels of round %s could not be moved to this export, see %s.moved.log and %s.moved.levels.log'%(T,N,N)]; best=None
    if best and len(best[1])<len(order):
        S=S or os.path.abspath(T+'.levels.ndjson').replace('\\','/'); now['from']=os.path.abspath(T); mods=set(best[1]); gone=leftout(T)
        for f,g in ((N+'.list',lambda m:'given '+P+'#'+m),(N+'.out.list',lambda m:P+'#'+m)):
            ls=rd(f); assert len(ls)==len(order); wr(f,[l if m in mods else g(m) for m,l in zip(order,ls) if m in mods or m not in gone])
        now['check']=[m for m in order if reason.get(m,' ')[0]=='fail']; wr(N+'.earlier',[S]); count={}
        for m in order:
            if m in reason: count.setdefault(reason[m][0],[]).append(m)
        print('REUSED: %d of %d modules, from round %s%s; %d to solve'%(len(order)-len(mods),len(order),T,', which had another export' if move else '',len(mods)))
        for k,s in (('changed','changed'),('new','new'),('uses','use a module that is solved again'),('late','use a later module'),('limit','stopped by a limit in the earlier round, so perhaps not now'),('fail','have declarations that were not solved, which the earlier level file lacks')):
            if k in count: print('  %d %s: %s'%(len(count[k]),s,names(count[k])))
        wr(N+'.reuse.txt',['%s\t%s'%(m,reason[m][1] if m in reason else 'reused from '+T) for m in order])
    else:
        if best: why=['every module changed, or uses one that did, since '+best[0]]
        print('REUSED: 0 of %d modules, all are solved:'%len(order))
        for w in why[:6]: print('  '+w)
        wr(N+'.reuse.txt',['%s\t%s'%(m,'; '.join(why)) for m in order])
    wr(N+'.mods',[m for m in order if m in mods]); json.dump(now,open(N+'.reuse.part','w',encoding='utf-8'))
else:
    now=json.load(open(N+'.reuse.part',encoding='utf-8')); mods=[m for m in rd(N+'.mods') if m]
    hashes=lambda f:{t[1]:t for t in (l.split('\t') for l in rd(f)) if len(t)==5 and t[0]!='export'}
    if os.path.exists(N+'.earlier'):
        T=now['from']; new=hashes(N+'.solved.hash'); old=hashes(T+'.solved.hash'); mods=set(mods); check=set(now['check']); again=set(); same=set()
        for m in mods:
            ns={g.group(1) for g in (re.match(r'\((?:axiom|def|thm|opaque|quot|ind|ctor|rec) "(.*?)" \(',l) for l in open('exp_%s/%s.sexp'%(N,m),encoding='utf-8',errors='replace')) if g}
            again|=ns
            if m in check: same|=ns
        # a declaration that T did not solve and nobody needs: the module's lines have it as Lean has it, and so do both level files
        lean=hashes(E.get('HASHES') or P[:-7]+'.hash') if any(n not in old for n in new) else {}; old={**{n:t for n,t in lean.items() if n not in old},**old}
        # what others were reused with: the modules taken from T, and those solved again only for a declaration that T could not solve
        bad=[l.strip() for l in rd(N+'.out') if ': not given: ' in l]+[n for n in new if (n not in again or n in same) and old.get(n)!=new[n]]
        left=lambda f:{(m,n) for m,n,r in unsolved(f) if m in check or m not in mods}
        bad+=[n for m,n in left(N+'.unsolved.txt')^left(T+'.unsolved.txt')]
        if bad: print('REUSE FAILED: with the same input these came out otherwise than in %s: %s. Do not use %s.levels.ndjson; run the round again with ALL=1'%(T,names(sorted(bad)),N)); sys.exit(1)
    if now['pass']: print('no %s.reuse.json: PASS is set'%N); sys.exit(0)
    if settings()!=now['settings'] or stat()!=now['files']: print('no %s.reuse.json: a setting, a list, a program or the input changed while the round ran'%N); sys.exit(0)
    now['results']={x:sha(N+x) for x in ('.levels.ndjson','.solved.hash','.unsolved.txt','.left.txt')}
    json.dump(now,open(N+'.reuse.json.part','w',encoding='utf-8')); os.replace(N+'.reuse.json.part',N+'.reuse.json')
