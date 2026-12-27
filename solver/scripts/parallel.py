# parallel.py LIST: the solver on LIST (its output on ours, the results in MLCHECK_OUT) with WORKERS processes at a time, called by level_round.sh
# in the solver's own environment. A module is solved once all that it uses are; a worker gets the state of those that it did not solve itself
# (state.c), and has of the modules in between only what it needs. The output is put together in the order of LIST, as from one process.
# KEYS: what the modules use, from "expounder --modules", with the names in LIST (P#module, or <module>.sexp). TIMES: the MLCHECK_OUT of an
# earlier round, else all of them in this folder: which modules take long, so that the longest chain is started first; without any the number of
# modules in the chain counts.
# SEED: a number; of the modules that are ready any one is started, by chance, to test that the order does not count.
# STATES: a new folder for the states, removed at the end (a few GB for the whole proof). LOG: when each module was solved, and by which worker.
# What a module really asked for, by name or not (the solver says it, state.c), must be what KEYS says it uses: a constant of a module that it was not
# given, or had only because its process did, stops the round with both modules named. It is no declaration that could not be solved.
import bisect,glob,os,random,re,shutil,subprocess,sys,threading,time
def closure(order,uses,every,rules):
    """what each module uses, directly, among the earlier ones: [names in order]; and all of it as a set of bits. rules: module of a recursor -> modules
    with its equations; they count for whoever uses the recursor"""
    at={m:i for i,m in enumerate(order)}; deps={}; closed={}; before=[]
    for m in order:
        d={x for x in uses.get(m,()) if at.get(x,len(at))<at[m]}|set(before); c=1<<at[m]
        for x in d: c|=closed[x]
        more=True
        while more:
            more=False
            for t,rs in rules.items():
                if t in at and c>>at[t]&1:
                    for x in rs:
                        if x in at and at[x]<at[m] and x not in d: d.add(x); c|=closed[x]; more=True
        closed[m]=c; deps[m]=sorted(d,key=at.get)
        if m in every: before.append(m)
    return deps,closed
def read_keys(f):
    uses={}; every=set(); rules={}
    for l in open(f,encoding='utf-8',errors='replace'):
        t=l.rstrip('\r\n').split('\t')
        if t[0]=='module': uses[t[1]]=[x for x in t[3:] if x]
        elif t[0]=='all': every.add(t[1])
        elif t[0]=='rule': rules.setdefault(t[2],set()).add(t[1])
    return uses,every,rules
def bits(c):
    while c: b=c&-c; yield b.bit_length()-1; c^=b
number=lambda s:float(s.replace('~','-').replace('E','e'))
def why(out):
    """what a program that stopped said last; one that Windows gave no more memory may say nothing"""
    m=re.findall(rb'^fatal: .*|^uncaught exception: .*',out,re.M); return ': '+m[-1].decode('utf-8','replace').strip() if m else ' without a reason given, perhaps for lack of memory'
def main():
    sys.stdout.reconfigure(encoding='utf-8',errors='surrogateescape',newline='\n'); E=os.environ; t0=time.time(); now=lambda:time.time()-t0
    lines=[l.rstrip('\r\n') for l in open(sys.argv[1],encoding='utf-8') if l.strip()]; n=len(lines); W=int(E['WORKERS']); D=E['STATES']; O=E['MLCHECK_OUT']
    given=[l.startswith('given ') for l in lines]
    name=[l.rsplit('#',1)[1] if '#' in l else re.sub(r'\.sexp$','',re.split(r'[/\\]',l)[-1]) for l in lines]
    if len(set(name))<n: sys.exit('parallel.py: a module is twice in the list')
    uses,every,rules=read_keys(E['KEYS']); miss=[m for m in name if m not in uses]
    if miss: sys.exit('parallel.py: %s does not have %d modules: %s'%(E['KEYS'],len(miss),' '.join(miss[:3])))
    at={m:i for i,m in enumerate(name)}; deps,closed=closure(name,uses,every,rules)
    # of the given modules only those that a module to solve rests on
    want=0
    for i,m in enumerate(name):
        if not given[i]: want|=closed[m]
    todo=set(bits(want)); dep=[[at[x] for x in deps[m]] for m in name]; users=[[] for _ in name]; left=[len(d) for d in dep]
    for i in todo:
        for j in dep[i]: users[j].append(i)
    cost=[1.0]*n; old={}
    for T in [E['TIMES']] if E.get('TIMES') else [f for f in glob.glob('*.tsv') if not re.search(r'\.(check|keys|npair)\.tsv$',f)]:
        for l in open(T,encoding='utf-8',errors='replace') if os.path.isfile(T) else ():
            t=l.rstrip('\r\n').split('\t')
            if t[0]=='M' and len(t)>8 and l.endswith('\n'): m=re.sub(r'\.sexp$','',t[1]); old[m]=max(old.get(m,0),number(t[8]))   # a given module takes next to nothing; no newline: a round that still runs is writing it
    if old:
        mean=sum(old.values())/max(1,len(old)); cost=[old.get(m,old.get(m+'.impl',mean))+.02 for m in name]
    cost=[.02 if g else c for g,c in zip(given,cost)]; chain=[0.0]*n
    for i in range(n-1,-1,-1): chain[i]=cost[i]+max((chain[j] for j in users[i]),default=0)
    ready=sorted((-chain[i],i) for i in todo if not left[i]); lock=threading.Condition(); done=0; stop=None; text=[None]*n; when=[None]*n; procs=[]; rest=[None]*W
    os.makedirs(D); by=random.Random(E['SEED']) if E.get('SEED') else None
    if by: print('any module that is ready is started, seed',E['SEED'])
    def fail(why):
        nonlocal stop
        with lock:
            if stop is None: stop=why
            lock.notify_all()
    owner={}; asked={}   # name -> the first module that declares it; -> modules that did not find it
    def gap(i,said,out):
        """what module i asked for against what KEYS says it uses. A name can belong to a module that is not solved yet: seen once that is"""
        c=closed[name[i]]; other=set(re.findall(rb'unknown constant (\S+)',out)); no='parallel.py: %s asked for %s of %s, which %s does not have among what it uses'
        for t in said[b'@@met']:
            if not c>>(int(t)-1)&1: return no%(name[i],'a declaration',name[int(t)-1],E['KEYS'])
        def lost(j,k,n,raised):   # j did not find n of k. A later module's name is only asked for by chance, unless a term has it
            if j==k or k>j and (not raised or name[k] in uses[name[j]]): return
            return no%(name[j],n.decode('utf-8','replace'),name[k],E['KEYS'])
        for n in said[b'@@decl']:
            owner[n]=min(i,owner.get(n,i))
            for j,raised in asked.get(n,()):
                if lost(j,i,n,raised): return lost(j,i,n,raised)
        for n in said[b'@@miss']:
            if n in owner and lost(i,owner[n],n,n in other): return lost(i,owner[n],n,n in other)
            asked.setdefault(n,[]).append((i,n in other))
    def work(w):
        nonlocal done
        e=dict(E); e['MLCHECK_OUT']='%s/%d.tsv'%(D,w)
        p=subprocess.Popen([os.path.abspath(E['SOLVER']) if os.path.isfile(E['SOLVER']) else E['SOLVER'],'--worker'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,env=e); procs.append(p); has=0; busy=0.0
        def until():
            out=[]; said={b'@@met':[],b'@@miss':[],b'@@decl':[]}
            for l in p.stdout:
                if l.startswith(b'@@'):
                    if l.rstrip(b'\r\n')==b'@@done': return out,said
                    t=l.rstrip(b'\r\n').split(b'\t'); said[t[0]]+=t[1:]
                else: out.append(l)
            return out,None
        while True:
            with lock:
                while not ready and stop is None and done<len(todo): lock.wait()
                if stop is not None or done==len(todo): break
                i=ready.pop(by.randrange(len(ready)) if by else 0)[1]
            s=now(); need=closed[name[i]]&~has&~(1<<i); job=''.join('%d\tstate\t%s/%d\n'%(j+1,D,j+1) for j in bits(need))+'%d\t%s/%d\t%s\n'%(i+1,D,i+1,lines[i])
            try: p.stdin.write(job.encode()); p.stdin.flush()
            except OSError: pass
            out,said=until(); text[i]=b''.join(out); when[i]=(s,now(),w,bin(need).count('1'))
            if said is None: p.wait(); return fail('worker %d stopped at %s, exit %s%s'%(w,name[i],p.returncode,why(b''.join(out))))
            has|=need|1<<i; busy+=now()-s
            with lock:
                wrong=gap(i,said,b''.join(out))
            if wrong: return fail(wrong)
            with lock:
                done+=1
                for j in users[i]:
                    left[j]-=1
                    if not left[j]: bisect.insort(ready,(-chain[j],j))
                lock.notify_all()
        p.stdin.close(); out,_=until(); p.wait(); rest[w]=(busy,b''.join(out).decode('utf-8','replace'))
        if stop is None and p.returncode: fail('worker %d: exit %s'%(w,p.returncode))
    def guarded(w):
        try: work(w)
        except BaseException as x: fail('worker %d: %r'%(w,x))
    ts=[threading.Thread(target=guarded,args=(w,),daemon=True) for w in range(min(W,len(todo)))]
    try:
        for t in ts: t.start()
        while any(t.is_alive() for t in ts):
            time.sleep(.2)
            if stop is not None: break
    finally:
        if stop is not None or any(t.is_alive() for t in ts):
            for p in procs:
                if p.poll() is None: p.kill()
            for p in procs: p.wait()
    for t in ts: t.join(10)
    for x in text:
        if x: sys.stdout.write(x.decode('utf-8','surrogateescape').replace('\r\n','\n'))
    rows={}
    for w in range(len(ts)):
        f='%s/%d.tsv'%(D,w)
        for l in open(f,encoding='utf-8',errors='surrogateescape') if os.path.exists(f) else (): rows.setdefault(l.split('\t',2)[1].rstrip('\n'),[]).append(l)
    tot=[0]*5
    with open(O,'w',encoding='utf-8',errors='surrogateescape',newline='\n') as f:
        for m in name:
            for l in rows.get(m,()):
                f.write(l); t=l.split('\t')
                if t[0]=='M': tot=[a+int(b) for a,b in zip(tot,t[3:8])]
    if E.get('LOG'):
        with open(E['LOG'],'w',encoding='utf-8',newline='\n') as f:
            f.write('module\tstart\tend\tworker\tstates loaded\n')
            for i in sorted((i for i in range(n) if when[i]),key=lambda i:when[i][0]): f.write('%s\t%.2f\t%.2f\t%d\t%d\n'%((name[i],)+when[i]))
    shutil.rmtree(D,ignore_errors=True)
    if stop is not None: print('uncaught exception: '+stop); return 1
    for w,r in enumerate(rest[:len(ts)]): print('worker %d: %.0f s busy; %s'%(w,r[0],next((l for l in r[1].splitlines() if l.startswith('TOTAL')),'').partition('proof tier')[2]))
    lim=[sum(int(x) for x in re.findall(k+r': (\d+)',''.join(r[1] for r in rest[:len(ts)]))) for k in ('at the stack limit','at the node limit','for a too large Nat','at the heap limit')]
    print('TOTAL: %d modules; %d ok, %d fail, %d timeout, %d trusted, %d by statement only; %.1f s; %d workers; timeouts at the stack limit: %d, at the node limit: %d, for a too large Nat: %d, at the heap limit: %d'%((len(todo),)+tuple(tot)+(now(),len(ts))+tuple(lim)))
    return 0
if __name__=='__main__': sys.exit(main())
