#!/bin/bash
# test_time.sh: function types A -> B -> A -> .. inside one another, whose height is worked out once for each part and not twice for each step (that
# doubled with every arrow), in one process and in the workers of parallel.py. SOLVER as in level_round.sh.
: ${SOLVER:?}; here="$(cd "$(dirname "$0")" && pwd)"; t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT; cd "$t" || exit 1; bad=0; no() { echo "FAILED: $*"; bad=1; }
python - <<'P'
class M:
    def __init__(s): s.o=['(']; s.nl=s.ne=0
    def L(s,x): s.o.append('(L %d %s)'%(s.nl,x)); s.nl+=1; return s.nl-1
    def E(s,x): s.o.append('(E %d %s)'%(s.ne,x)); s.ne+=1; return s.ne-1
    def d(s,x): s.o.append(x)
    def end(s,f): open(f+'.sexp','w',newline='\n').write('\n'.join(s.o+[')',''])) 
b=M(); w=b.L('param "w"'); z=b.L('zero'); p=b.E('pi %d %d'%(b.E('sort %d'%w),b.E('sort %d'%z))); b.d('(axiom "P" ("w") %d)'%p); b.d('(axiom "Q" () %d)'%b.E('sort %d'%b.L('succ %d'%z))); b.end('Base')
def deep(n):
    m=M(); u=m.L('param "u"'); v=m.L('max %d %d'%(m.L('succ %d'%m.L('zero')),m.L('param "v"'))); su=m.E('sort %d'%u); sv=m.E('sort %d'%v)
    # under A : Sort u, B : Sort (max 1 v), and k arrows: A is bvar k+1, B is bvar k. B comes last: not zero, and no successor either
    var=[m.E('bvar %d'%k) for k in range(n+2)]; l=v; t=var[n]
    for k in range(n-1,-1,-1): t=m.E('pi %d %d'%(var[k+1] if k%2==0 else var[k],t)); l=m.L('imax %d %d'%(u if k%2==0 else v,l))
    t=m.E('app %d %d'%(m.E('const "P" (%d)'%l),t)); m.d('(axiom "deep" ("u" "v") %d)'%m.E('pi %d %d'%(su,m.E('pi %d %d'%(sv,t))))); m.end('Deep')
deep(60)
P
printf 'module\tBase\t1\nmodule\tDeep\t2\tBase\nmodule\tHard\t3\tBase\n' > keys.tsv; export MLCHECK_RELEVEL=1 MLCHECK_RL_STAGES=1 MLCHECK_RL_CUMUL=1 KEYS=keys.tsv; printf '%s.sexp\n' Base Deep > deep.list;
# go NAME LIST WORKERS [VAR=..]
go() { local n=$1 l=$2 w=$3; shift 3; mkdir $n; if [ $w = 1 ]; then env MLCHECK_RL_OUT=$n MLCHECK_OUT=$n.tsv "$@" timeout 60 "$SOLVER" $l > $n.out 2>&1; else env MLCHECK_RL_OUT=$n MLCHECK_OUT=$n.tsv WORKERS=$w STATES=st_$n "$@" timeout 60 python "$here/parallel.py" $l > $n.out 2>&1; fi || no "$n: exit $?"; }
for w in 1 2; do
  go d$w deep.list $w MLCHECK_DECL_SECONDS=20; grep '^[FT]' d$w.tsv && no "d$w: deep is not solved"; grep HEIGHTS d$w.out && no "d$w: heights"; grep -q '"deep"' d$w/Deep.sexp || no "d$w: deep is not written"
done
cmp d1/Deep.sexp d2/Deep.sexp || no "one process and workers give other levels"
[ $bad = 0 ] && echo ok; [ -z "$KEEP" ] || cp -r . "$KEEP"; exit $bad
