import re,collections,sys
F=[l.rstrip('\n').split('\t') for l in open(sys.argv[1]+'.tsv',encoding='utf-8') if l.startswith('F')]
f={x[2]:x[4] for x in F}
R=set(l.rstrip('\n') for l in open(sys.argv[2],encoding='utf-8'))
c=collections.Counter(x[4][17:] for x in F if x[4].startswith('unknown c'))
root=[(n,k,n in R,[x[2] for x in F if x[4][17:]==n][0]) for n,k in c.items() if n not in f]
root.sort(key=lambda t:-t[1]); print(len(root)); [print(*r) for r in root if '-a' in sys.argv or not re.match(r'Lean\.(Syntax|Name|Source|Mac)|String|ByteA',r[0])]
