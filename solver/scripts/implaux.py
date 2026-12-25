# implaux.py ALL NEED: adds to NEED the ImplAux constants of the types in NEED
import sys
A=open(sys.argv[1],encoding='utf-8').read().split('\n'); n=[x for x in open(sys.argv[2],encoding='utf-8').read().split('\n') if x]; s=set(n)
def ok(x):
    if x.startswith(("ImplAux.Iota.Acc","ImplAux.NatOp.","ImplAux.DPair","ImplAux.BPair","ImplAux.NPair")): return True
    p=x.split('.'); return any('.'.join(p[2:i]) in s for i in range(3,len(p)+1))
open(sys.argv[2],'w',encoding='utf-8',newline='\n').write('\n'.join(n+[x for x in A if x.startswith('ImplAux.') and x not in s and ok(x)])+'\n')
