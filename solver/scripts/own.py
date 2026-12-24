# own.py TAG [EXP]: what is not accepted in a round, and which of it has only accepted dependencies.
# accepted: exported (exp_TAG, else exp_gy) and not failing in mlcheck (TAGq.tsv)
import re,sys,os; from functools import lru_cache
T=sys.argv[1]; D=re.compile(r'^\((?:axiom|def|thm|opaque|ind|ctor|rec|quot) (?:"([^"]*)"|\(u((?: \d+)+)\))')
sh=lambda n:n.replace('OAI.NumberTheory.ExtendedRiemannHypothesis','E').replace('OAI.NumberTheory.Transcendence.Tensor','T')
def names(p):
    for l in open(p,encoding='utf8'):
        m=D.match(l)
        if m: yield m[1] if m[1] is not None else bytes(int(x) for x in m[2].split()).decode('utf8')
@lru_cache(None)
def main(T):
    ex=set(); solved=set()
    for l in open(T+'q.list',encoding='utf8'):
        p=l.strip().split(' ')[-1]; b=os.path.basename(p)
        if not p.startswith('exp_gy'): solved.add(b[:-5])
        if os.path.exists(p): ex.update(names(p))
    bad={f[2] for f in (l.rstrip('\n').split('\t') for l in open(T+'q.tsv',encoding='utf8',errors='replace')) if f[0] in 'FT'}
    want=set(open('nr14.txt',encoding='utf8').read().split('\n')); ok=ex-bad; no=set(); dep={}
    for l in open('deps_e12.tsv',encoding='utf8'):
        f=l.rstrip('\n').split('\t')
        if f[1] in want or f[1] in bad:
            dep[f[1]]=f[3:]
            if f[1] not in ok: no.add(f[1])
    return no,{n for n in no if not any(d in no for d in dep[n] if d!=n)}
if __name__=='__main__':
    no,own=main(T); print(T,len(no),'not accepted;',len(own),'by themselves')
    for n in sorted(own): print('  ',sh(n))
