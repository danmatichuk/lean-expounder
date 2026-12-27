# unsolved.py T [EARLIER MODULES]: the declarations that round T could not solve, by name, in T.unsolved.txt (module, name, reason;
# tabs between) and in the output. They are not in the level file, so a reader has them as Lean has them. From T.tsv (what failed),
# T.out (what was left out with them) and T.solved.hash (what is solved). With EARLIER, the list of the round whose level file
# was used, and MODULES, the names of those solved again: what the earlier list has in the other modules is still not solved.
# NEED=<file> in the environment: the names the proof needs; the others are listed last and counted apart. A unit whose level
# constraints fail is "ok" in the solver's TOTAL, so this list can be longer than the failures counted there.
import os,re,sys
sys.stdout.reconfigure(encoding='utf-8'); T=sys.argv[1]; rows={}
strip=lambda m:re.sub(r'(\.impl)?(\.sexp)?$','',m)
read=lambda f:open(f,encoding='utf-8',errors='replace')
solved={l.split('\t')[1] for l in read(T+'.solved.hash') if l.count('\t')>2}
if len(sys.argv)>3 and os.path.exists(sys.argv[2]):
    again={strip(l.strip()) for l in read(sys.argv[3]) if l.strip()}
    for l in read(sys.argv[2]):
        t=l.rstrip('\n').split('\t')
        if len(t)==3 and not l.startswith('#') and strip(t[0]) not in again: rows[t[1]]=(t[0],t[2])
for l in read(T+'.tsv'):
    t=l.rstrip('\r\n').split('\t')
    if t[0]=='F': rows[t[2]]=(strip(t[1]),t[4] if len(t)>4 else '')
    elif t[0]=='T': rows[t[2]]=(strip(t[1]),'time or node limit')
cur=[]; lev={}
for l in read(T+'.out'):
    l=l.rstrip('\r\n'); h=re.match(r' *(\S.*?): HEIGHTS (?:\(statement\) )?(\d+) (?:constraints?|parts) fail',l)
    if h: lev[h.group(1)]='levels: stopped by the clock, a time limit' if 'stopped by the clock' in l else 'levels: %s constraints fail'%h.group(2)
    if l.startswith('  left out: '): cur.append(l[12:])
    else:
        m=re.match(r'(\S+): \d+ decls, ',l)
        if m:
            for n in cur: rows.setdefault(n,(strip(m.group(1)),lev.get(n,'left out with a declaration that failed, or its proof was not checked')))
            cur=[]; lev={}
rows={n:r for n,r in rows.items() if n not in solved}
need=os.environ.get('NEED'); need={l.strip() for l in read(need)} if need and os.path.exists(need) else None
own=lambda n:not rows[n][1].startswith(('unknown constant','left out with'))
names=sorted(rows,key=lambda n:(need is not None and n not in need,not own(n)))
tag=lambda n:'' if need is None or n in need else ' (not needed)'
open(T+'.unsolved.txt','w',encoding='utf-8',newline='\n').write('# module, declaration, reason: not solved, in the level file as Lean has it\n'+''.join('%s\t%s\t%s\n'%(rows[n][0],n,rows[n][1]) for n in names))
print('NOT SOLVED: %d declarations, still as Lean has them%s; %d fail by themselves, the others because of these (%s.unsolved.txt)'%(len(names),'' if need is None else ', %d of them needed'%len([n for n in names if n in need]),len([n for n in names if own(n)]),T))
for n in names: print('  %s\t%s%s'%(n,rows[n][1],tag(n)))
