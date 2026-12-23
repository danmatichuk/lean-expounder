# tyfields.py EXPDIR REGEX: structures whose constructor has a field that is a type (Sort l as the field's type), with its solved level
import sys,re,glob,os
sys.stdout.reconfigure(encoding='utf-8')
for p in glob.glob(sys.argv[1]+'/*.sexp'):
    t=open(p,encoding='utf-8').read(); E={};L={}
    for l in t.split('\n'):
        if l[:3]=='(L ': f=l[1:-1].split(' ',3); L[f[1]]=f[2:]
        elif l[:3]=='(E ': f=l[1:-1].split(' ',3); E[f[1]]=f[2:]
        elif l.startswith('(ctor ') and re.search(sys.argv[2],l):
            m=re.match(r'\(ctor "([^"]*)" \(([^)]*)\) (\d+) "([^"]*)" (\d+) (\d+)',l)
            if not m: print('?',l[:200]); continue
            def lv(i):
                f=L[i]; return '0' if f[0]=='zero' else f[1] if f[0]=='param' else f[0]+'('+','.join(lv(x) for x in f[1].split())+')'
            i=m[3]; k=0; np=int(m[5]); r=[]
            while E[i][0]=='pi':
                a,b=E[i][1].split()
                if k>=np and E[a][0]=='sort': r.append((k-np,lv(E[a][1])))
                i=b; k+=1
            if r: print(m[1],np,r)
