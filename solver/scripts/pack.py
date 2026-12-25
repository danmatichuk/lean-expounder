# pack.py LIST CERTS OUT: a part's exports and certificates, in order.txt's order
import sys,os,shutil,hashlib
L,C,O=sys.argv[1:]; os.makedirs(O+'/exports',exist_ok=True); os.makedirs(O+'/certs',exist_ok=True); o=[];s=[];no=[]
for l in open(L,encoding='utf-8'):
    p=l.strip()
    if not p: continue
    n=os.path.basename(p)[:-5]; c=C+'/'+n+'.cert'; b=n[:-5] if n.endswith('.impl') else n
    shutil.copyfile(p,O+'/exports/'+b+'.sexp')
    if os.path.exists(c): shutil.copyfile(c,O+'/certs/'+b+'.cert')
    else: no.append(n)
    o.append(b)
open(O+'/order.txt','w',newline='\n',encoding='utf-8').write('\n'.join(o)+'\n')
for r,_,fs in os.walk(O):
    for f in sorted(fs):
        if f!='SHA256SUMS': s.append(hashlib.sha256(open(os.path.join(r,f),'rb').read()).hexdigest()+'  '+os.path.relpath(os.path.join(r,f),O).replace('\\','/'))
open(O+'/SHA256SUMS','w',newline='\n',encoding='utf-8').write('\n'.join(s)+'\n'); print(len(o),len(set(o)),'no certificate:',no)
