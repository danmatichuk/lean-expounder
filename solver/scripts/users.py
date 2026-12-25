# users.py NAME..: needed declarations that use NAME, transitively, breadth first, with counts
import sys,collections
sys.stdout.reconfigure(encoding='utf-8')
need=set(l.rstrip('\r\n') for l in open('neededq.txt',encoding='utf-8'))
U=collections.defaultdict(set)
for l in open('deps.tsv',encoding='utf-8'):
    f=l.rstrip('\r\n').split('\t')
    if f[1] in need:
        for x in f[2:]:
            if x: U[x].add(f[1])
for n in sys.argv[1:]:
    print('==',n,'needed' if n in need else 'NOT needed'); seen={n}; cur=[n]
    for d in range(1,5):
        nx=[]
        for c in cur:
            for u in sorted(U[c]):
                if u not in seen: seen.add(u); nx.append(u)
        if not nx: break
        print(' ',d,len(nx),', '.join(nx[:14])); cur=nx
