import sys,re
a=b=n=f=0;bad=[]
for p in sys.argv[1:]:
  for l in open(p,encoding='utf-8',errors='replace'):
    m=re.search(r'exp/(\S+)\.sexp: (\d+) of (\d+) decl.*?(\d+) facts',l)
    if m:
        n+=1;a+=int(m[2]);b+=int(m[3]);f+=int(m[4])
        if m[2]!=m[3]: bad.append((m[1],m[2],m[3]))
print(n,'modules',a,'of',b,'facts',f,bad[:40])
