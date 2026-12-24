# isa_t.py DIR LIST CERTS N [SESSION [PARENT]]: the first N modules of LIST with their certificates as a session for Isabelle
import os,sys,subprocess
sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/CIC/Semantic'); import sem_digest
D,L,C,N=sys.argv[1:5]; S=sys.argv[5] if len(sys.argv)>5 else 'Stage_T'; P=sys.argv[6] if len(sys.argv)>6 else 'Stage_Sem'
D=os.path.abspath(D).replace('\\','/'); os.makedirs(D+'/exp',exist_ok=True); os.makedirs(D+'/certs',exist_ok=True); os.makedirs(D+'/th',exist_ok=True)
a,b=(map(int,N.split('-')) if '-' in N else (0,int(N)))
ms=[l.strip() for l in open(L) if l.strip()][a:b]
cyg=lambda p:'/cygdrive/'+p[0].lower()+p[2:]
out=[]
def link(s,t):
    if os.path.exists(t): os.remove(t)
    os.link(s,t)
for m in ms:
    n=os.path.basename(m)[:-5]; base=n[:-5] if n.endswith('.impl') else n
    c=C+'/'+n+'.cert'
    if not os.path.exists(c): print('no certificate',n); continue
    link(m,D+'/exp/'+base+'.sexp'); link(c,D+'/certs/'+base+'.cert')
    sem_digest.write(D+'/certs',D+'/exp/'+base+'.sexp'); out.append(base)
open(D+'/th/%s.thy'%S,'w',newline='\n').write('theory %s\n  imports CIC_Sem_Shallow.Sem_Module\nbegin\n\n%s\n\ndeclare [[sem_survey, sem_out = "%s", sem_code_check, sem_admit_failed, sem_code_show_terms' + os.environ.get('SEM_OPTS','') + ']]\n\nsem_modules\n%s\n\nend\n'%(S,
  '\n'.join('external_file "%s"'%cyg(D+'/certs/'+b+'.sem.sha1') for b in out),cyg(D+'/certs'),'\n'.join('  "%s"'%cyg(D+'/exp/'+b+'.sexp') for b in out)))
open(D+'/ROOT','w',newline='\n').write('session %s in th = %s +\n  options [timeout = 1800]\n  theories\n    %s\n'%(S,P,S))
print(len(out),'modules')
