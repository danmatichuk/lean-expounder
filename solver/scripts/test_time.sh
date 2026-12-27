#!/bin/bash
# test_time.sh: no declaration keeps the solver past its time limit, in one process and in the workers of parallel.py. SOLVER as in level_round.sh.
# Deep: function types A -> B -> A -> .. inside one another, whose height is worked out once for each part and not twice for each step (that
# doubled with every arrow). Hard: a comparison of two levels that takes 2^40 steps is stopped by the clock, as is the solving of the heights
# (here with no time at all for it). What is stopped is listed as unsolved, and the other declarations are solved.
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
def hard(n):
    m=M(); ps=['a']+['u%d'%i for i in range(n)]; L=[m.L('param "%s"'%x) for x in ps]
    def side(q):
        l=m.L('imax %d %d'%(L[0],q[0]))
        for x in q[1:]: l=m.L('max %d %d'%(l,m.L('imax %d %d'%(L[0],x))))
        return l
    x,y=side(L[1:]),side(L[:0:-1]); q=' '.join('"%s"'%i for i in ps)
    # P.{x} applied to a type of Sort y
    m.d('(axiom "T" (%s) %d)'%(q,m.E('sort %d'%y))); t=m.E('const "T" (%s)'%' '.join(map(str,L))); m.d('(axiom "hard" (%s) %d)'%(q,m.E('app %d %d'%(m.E('const "P" (%d)'%x),t)))); 
    m.d('(axiom "easy" () %d)'%m.E('const "Q" ()')); m.end('Hard')
hard(40)
P
printf 'module\tBase\t1\nmodule\tDeep\t2\tBase\nmodule\tHard\t3\tBase\n' > keys.tsv; export MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes MLCHECK_RL_CUMUL=1 KEYS=keys.tsv; printf '%s.sexp\n' Base Deep > deep.list; printf '%s.sexp\n' Base Hard > hard.list
# go NAME LIST WORKERS [VAR=..]
go() { local n=$1 l=$2 w=$3; shift 3; mkdir $n; if [ $w = 1 ]; then env MLCHECK_RL_OUT=$n MLCHECK_OUT=$n.tsv "$@" timeout 60 "$SOLVER" $l > $n.out 2>&1; else env MLCHECK_RL_OUT=$n MLCHECK_OUT=$n.tsv WORKERS=$w STATES=st_$n "$@" timeout 60 python "$here/parallel.py" $l > $n.out 2>&1; fi || no "$n: exit $?"; }
for w in 1 2; do
  go d$w deep.list $w MLCHECK_DECL_SECONDS=20; grep '^[FT]' d$w.tsv && no "d$w: deep is not solved"; grep HEIGHTS d$w.out && no "d$w: heights"; grep -q '"deep"' d$w/Deep.sexp || no "d$w: deep is not written"
  go h$w hard.list $w MLCHECK_DECL_SECONDS=2; [ "$(grep '^[FT]' h$w.tsv | cut -f1-3)" = "$(printf 'T\tHard\thard')" ] || { no "h$w: hard alone should be out of time"; tail -5 h$w.out; }; grep -q '"easy"' h$w/Hard.sexp || no "h$w: easy is not written"
  go n$w deep.list $w MLCHECK_RL_SECONDS=0; grep -q 'deep: HEIGHTS 1 constraints fail: not solved in 0 s' n$w.out && grep -q '^  left out: deep$' n$w.out && ! grep -q '"deep"' n$w/Deep.sexp || { no "n$w: deep should be left out"; tail -5 n$w.out; }
  go c$w deep.list $w MLCHECK_RL_CLOCK=0; grep -q 'deep: HEIGHTS 1 constraints fail: stopped by the clock' c$w.out && ! grep -q '"deep"' c$w/Deep.sexp || { no "c$w: the clock should stop deep"; tail -5 c$w.out; }
  : > c$w.solved.hash; python "$here/unsolved.py" c$w > c$w.txt; grep -q 'deep.levels: stopped by the clock, a time limit$' c$w.unsolved.txt || { no "c$w: deep should be listed"; cat c$w.unsolved.txt; }
  : > n$w.solved.hash; python "$here/unsolved.py" n$w > n$w.txt; grep -q '^Deep.deep.levels: 1 constraints fail$' n$w.unsolved.txt || { no "n$w: deep should be listed"; cat n$w.unsolved.txt; }
done
cmp d1/Deep.sexp d2/Deep.sexp || no "one process and workers give other levels"
[ $bad = 0 ] && echo ok; [ -z "$KEEP" ] || cp -r . "$KEEP"; exit $bad
