# rel2.py DIR OLDLIST NEWLIST IMPLDIR OLDDEPS NEWDEPS OLDNEED NEWNEED: as relist.py for a few modules exported by themselves: the needed names grow only by what the needed ones rest on
import sys,os,subprocess
exp,ol,nl,imp,od,nd,on,nn=sys.argv[1:]
sys.path.insert(0,'CODE/leanabelle-overnight/k-parallel/Semantic'); import sem_certify as sc
os.makedirs(imp,exist_ok=True); new={}
for b in sorted(os.listdir(exp)):
    p=exp+'/'+b; lines=[l.rstrip('\r\n') for l in open(p,encoding='utf-8',newline='')]; r,changed,dropped=sc.impl_export(lines); q=p
    if changed: q=imp+'/'+b[:-5]+'.impl.sexp'; open(q,'w',encoding='utf-8',newline='\n').writelines(l+'\n' for l in r)
    new[b[:-5]]=os.path.abspath(q).replace('\\','/'); print(b,changed,dropped[:4])
out=[]
for p in open(ol,encoding='utf8').read().split('\n'):
    if not p: continue
    b=os.path.basename(p)[:-5]; m=b[:-5] if b.endswith('.impl') else b
    if m in new:
        assert os.path.basename(new[m])[:-5]==b,(b,new[m]); p=new[m]
    out.append(p)
open(nl,'w',encoding='utf8',newline='\n').write('\n'.join(out)+'\n')
subprocess.run([sys.executable,'deps4.py',od,nd]+list(new.values()),check=True)
D={}
for l in open(nd,encoding='utf8'): r=l.rstrip('\n').split('\t'); D[r[1]]=r[3:]
need=[x for x in open(on,encoding='utf8').read().split('\n') if x]; S=set(need); add=[]; todo=list(need)
while todo:
    for x in D.get(todo.pop(),()):
        if x in D and x not in S: S.add(x); add.append(x); todo.append(x)
open(nn,'w',encoding='utf8',newline='\n').write('\n'.join(need+add)+'\n'); print('needed +',len(add),add[:30]); print(len(out))
