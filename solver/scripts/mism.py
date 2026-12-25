import re,sys
f,n=sys.argv[1:3]
s=[l for l in open(f,encoding='utf-8') if n+': FAIL' in l][0]
s=re.sub(r'\(\d+\.\d+ s\)\s*$','',s)
s=re.sub(r'_private\.\S*?\.0\.','',s).replace('OAI.NumberTheory.ExtendedRiemannHypothesis','E')
s=re.sub(r'\.\{[^}]*\}','',s)
k=[];d=0
for i,c in enumerate(s):
    if c=='(':d+=1
    elif c==')':d-=1
    elif d==0 and s[i:i+3] in(' : ',' ex'): k.append(i)
a=s[k[-2]+3:k[-1]].strip().rstrip(','); b=s[k[-1]:].split('expected',1)[1].strip()
def parse(t):
    t=t.replace('(',' ( ').replace(')',' ) ').split(); st=[[]]
    for x in t:
        if x=='(': st.append([])
        elif x==')':
            y=st.pop(); y=y[0] if len(y)==1 else y; st[-1].append(y)
        else: st[-1].append(x)
    return st[0]
def flat(t):
    if isinstance(t,str): return t
    h=flat(t[0]); r=[flat(x) for x in t[1:]]
    return (h if isinstance(h,list) else [h])+r
def show(t): return t if isinstance(t,str) else '('+' '.join(map(show,t))+')'
def diff(x,y,p=''):
    if x==y: return
    if isinstance(x,list) and isinstance(y,list) and len(x)==len(y) and x[0]==y[0]:
        for i,(u,v) in enumerate(zip(x,y)): diff(u,v,p+f'/{str(x[0])[:30]}.{i}')
        return
    print(p); print('  got ',show(x)[:1600]); print('  want',show(y)[:1600])
A,B=flat(parse(a)),flat(parse(b)); print(len(A),len(B)); 
if len(A)!=len(B): print(A[-1] if isinstance(A[-1],str) else '',B[-1] if isinstance(B[-1],str) else ''); B=B[:len(A)]; A=A[:len(B)]
diff(A,B)
