#!/bin/bash
# test_reuse.sh: what a round takes from an earlier one (reuse.py), on the small proof of small_export.py, in a folder of its own. Each time something
# is changed, one round takes what it can from round t0 and another solves everything (ALL=1). Both must solve the same declarations, with the same
# levels, leave the same ones unsolved, and check alike; and the modules solved again must be the ones expected. EXPOUNDER, SOLVER, EXPOUND_MODE as in level_round.sh.
here="$(cd "$(dirname "$0")" && pwd)"; X=${EXPOUNDER:?}; Y=${SOLVER:?}; unset EARLIER ALL PASS SAME INPUT; cmp="python -I ${COMPARE:-$(dirname "$X")/tools/compare_hashes.py}"
t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT; cd "$t" || exit 1; bad=0; no() { echo "FAILED: $*"; bad=1; }
python "$here/small_export.py" . || exit 1; cp "$here/same.txt" "$here/nothm.txt" .; W=$(pwd -W 2>/dev/null || pwd)
mkdir r; : > r/lift.txt; { sed -n 's/^ //p' x.modules; for q in '' OAI.; do for k in X W V X1 W1 V1; do echo New.${q}use$k; done; done; } > r/need.txt; cp r/need.txt r/keep.txt
echo 'export MLCHECK_RL_CUMUL=1 MLCHECK_RL_ALT=1 MLCHECK_RL_NOINST=1 MLCHECK_RL_NOIRR=1 MLCHECK_RL_POLYTHM=OAI. MLCHECK_RL_POLYDEF=OAI. MLCHECK_RL_POLYIND=OAI. MLCHECK_RL_WIDEFIELD=OAI. MLCHECK_RL_POLYCANON=def: MLCHECK_CUM_NOTHM=@nothm.txt MLCHECK_CUM_SAME=@same.txt' > r/conf.sh
cp -r in in0; cp -r r r0; cp same.txt same0; cp nothm.txt nothm0
back() { rm -rf in r; cp -r in0 in; cp -r r0 r; cp same0 same.txt; cp nothm0 nothm.txt; export SOLVER=$Y EXPOUNDER=$X; }
# edit FILE NAME same|wrong: a theorem's or definition's proof becomes a longer one of the same statement, or one of another
edit() { python - "$@" <<'P'
import re,sys
f,n,how=sys.argv[1:]; ls=open(f).read().split('\n'); k=next(i for i,l in enumerate(ls) if re.match(r'\((thm|def) "%s" '%re.escape(n),l))
g=re.match(r'(\(\w+ "[^"]*" \([^)]*\) )(\d+) (\d+)(.*)',ls[k]); e=1+max(int(l.split()[1]) for l in ls if l.startswith('(E '))
more=['(E %d bvar 0)'%e,'(E %d lam %s %d)'%(e+1,g[2],e),'(E %d app %d %s)'%(e+2,e+1,g[3])]; ls[k:k+1]=more+['%s%s %d%s'%(g[1],g[2],e+2 if how=='same' else e+1,g[4])]; open(f,'w',newline='\n').write('\n'.join(ls))
P
}
# add FILE LINE..: declarations more, over the expressions Type (T), Prop (P) and the constants bad (B) and obj (O); their names are needed too
add() { python - "$@" <<'P'
import re,sys
f,new=sys.argv[1],sys.argv[2:]; ls=open(f).read().rstrip('\n').split('\n'); end=ls.pop(); e=1+max(int(l.split()[1]) for l in ls if l.startswith('(E ')); v=1+max(int(l.split()[1]) for l in ls if l.startswith('(L '))
ls+=['(L %d zero)'%v,'(L %d succ %d)'%(v+1,v),'(E %d sort %d)'%(e,v+1),'(E %d sort %d)'%(e+1,v),'(E %d const "bad" ())'%(e+2),'(E %d const "obj" ())'%(e+3)]
for l in new: ls.append(re.sub(r'\b[TPBO]\b',lambda g:str(e+'TPBO'.index(g[0])),l)); [open('r/'+x,'a',newline='\n').write(l.split('"')[1]+'\n') for x in ('need.txt','keep.txt')]
open(f,'w',newline='\n').write('\n'.join(ls+[end])+'\n')
P
}
round() { cp -r r r_$1; FROM=${D:-.}/from.list bash "$here/level_round.sh" $1 ${D:-.}/x.ndjson > $1.txt 2>&1 || { tail -5 $1.txt; no "round $1"; return 1; }; }
# try NAME "MODULES" WHAT: two rounds; MODULES: those that must be solved again
try() {
  EARLIER=${E:-t0.levels.ndjson} round $1 && ALL=1 round $1full || return
  got=$(tr '\n' ' ' < $1.mods); [ "$got" = "$2${2:+ }" ] || no "$1: solved again: $got, not $2"
  s=$($cmp $1full.solved.hash $1.solved.hash | grep '^old'); case $s in *" 0 different, 0 only in new, 0 only in old"*) ;; *) no "$1: not as a full round: $s";; esac
  [ $(wc -l < $1full.mods) = ${N:-5} ] || no "$1: ALL=1 did not solve everything"; diff $1full.unsolved.txt $1.unsolved.txt > /dev/null || no "$1: others are unsolved than in a full round"
  diff <(cut -f1,3 $1full.check.tsv | sort) <(cut -f1,3 $1.check.tsv | sort) > /dev/null || no "$1: the check differs"
  echo "$1, $3: $(grep REUSED $1.txt); $(grep -A1 REUSED $1.txt | grep '^  ' | sed 's/^ *//'); ${s#*: }"
}
round t0 || exit 1
try e1 '' 'nothing changed'
# the number of processes: nothing is solved again for it, and a level file is the same to the byte
WORKERS=1 try w1 '' 'one process, t0 had 8'; WORKERS=1 ALL=1 round w1a; WORKERS=2 ALL=1 round w2a; for x in w1a w2a; do cmp -s t0.levels.ndjson $x.levels.ndjson || no "$x: another level file than t0's"; done
edit in/C.impl.sexp useX same; try m1 'C' 'a module that no other uses'; back
edit in/B.sexp getX same; try m2 'B C' 'a module that another uses'; back
edit in/A.sexp Two same; try m3 'A B New.impl Extra.impl C' 'a module that all use'; back
sed -i 's/ MLCHECK_RL_POLYDEF=OAI\.//' r/conf.sh; try s1 'A B New.impl Extra.impl C' 'a setting'; back
echo 'getX' >> same.txt; try l1 'A B New.impl Extra.impl C' 'same.txt'; back
echo 'getX' >> nothm.txt; try l2 'A B New.impl Extra.impl C' 'nothm.txt'; back
echo '# ' >> r/lift.txt; try l3 'A B New.impl Extra.impl C' 'lift.txt'; back
sed -i '/^byX$/d' r/need.txt r/keep.txt; try n1 'C' 'the needed names'; back
echo Extra.unused | tee -a r/need.txt >> r/keep.txt; try n2 'Extra.impl' 'a name needed in a module that was left out'; [ -s n2.left.txt ] && no "n2: Extra.impl is still left out"; back
cp "$Y" solver2.exe; echo >> solver2.exe; SOLVER=$W/solver2.exe; try p1 'A B New.impl Extra.impl C' 'the solver'; back
cp "$X" expounder2.exe; echo >> expounder2.exe; EXPOUNDER=$W/expounder2.exe; try p2 'A B New.impl Extra.impl C' 'the expounder'; back
# u0 cannot solve the definition bad and the proof of getX. The level file has neither: where it is read, bad is there as Lean has it, and what
# is right only by its value (useBad, new in u1) must be refused all the same; and getX stays usable by its statement, with the levels it was solved with
edit in/B.sexp getX wrong; add in/B.sexp '(def "bad" () T T abbrev)'; try u0 'B C' 'declarations that fail'; grep -q '	bad	' u0.unsolved.txt && grep -q '	getX	' u0.unsolved.txt || no "u0: bad and getX should be unsolved"
add in/C.impl.sexp '(def "useBad" () B P abbrev)'; E=u0.levels.ndjson try u1 'B C' 'a module after one with failures'; grep -q '	useBad	' u1.unsolved.txt || no "u1: useBad should be unsolved"; back
E=u0.levels.ndjson try u2 'B C' 'the failures mended'
# an added module B.impl beside the export's B, which names a constant of it: a change in B.impl has B solved again, though B itself is as it was
sed 's|\(.*\)B\.sexp|\1B.impl.sexp\n&|' from.list > from2.list; cp from.list from0.list; cp from2.list from.list; N=6
printf '(\n(L 0 zero)\n(L 1 succ 0)\n(L 2 succ 1)\n(E 0 sort 2)\n(E 1 sort 1)\n(def "obj" () 0 1 abbrev)\n)\n' > in/B.impl.sexp; sed 's/(E 1 sort 1)/(E 1 sort 0)/; s/(E 0 sort 2)/(E 0 sort 1)/' in/B.impl.sexp > other.sexp
echo obj | tee -a r/need.txt >> r/keep.txt; add in/B.sexp '(def "useObj" () O P abbrev)'; ALL=1 round i0 && [ "$(wc -l < i0.mods)" = 6 ] || no "i0: not six modules"
E=i0.levels.ndjson try i1 '' 'X beside X.impl, nothing changed'; cp other.sexp in/B.impl.sexp; E=i0.levels.ndjson try i2 'B.impl B C' 'X.impl changed'; grep -q '	useObj	' i2.unsolved.txt || no "i2: useObj should be unsolved"
E=i2.levels.ndjson try i3 'B.impl B' 'the same, with a declaration unsolved'; back; cp from0.list from.list; N=5
# another export, with a longer proof in B and other numbers from there on: the levels of A and New are moved to it. And with the earlier export gone
python "$here/small_export.py" new getX; D=new try x1 'B C' 'a new export'; grep -q 'which had another export' x1.txt || no "x1: not from t0"; cmp -s x.ndjson new/x.ndjson && no "x1: the same export"
D=new E=x1.levels.ndjson try x2 '' 'a round after that'
mv x.ndjson y; D=new try x3 'A B New.impl Extra.impl C' 'a new export, the earlier one gone'; mv y x.ndjson
# with no EARLIER: the round with the most to take
edit in/C.impl.sexp useX same; round a1 && { grep -q 'REUSED: 5 of 5 modules, from round m1' a1.txt || no "a1: $(grep REUSED a1.txt)"; }; back
# results that are not as the earlier round left them, a round that has not ended, PASS: everything is solved
cp t0.levels.ndjson keep; echo >> t0.levels.ndjson; try d1 'A B New.impl Extra.impl C' 'a damaged level file'; mv keep t0.levels.ndjson
# levels of another rule, or that do not say theirs, are not taken, though all else is as before: also where the round's record fits them
ru=limit-stages; other=size-bounds; [ "$EXPOUND_MODE" != zfc ] || { ru=size-bounds; other=limit-stages; }
for q in "s/$ru/$other/" 's/,"rule":{[^}]*}//'; do cp t0.levels.ndjson keep; cp t0.reuse.json keep.json; sed -i "1$q" t0.levels.ndjson; cmp -s keep t0.levels.ndjson && no "the rule is as it was"
  python -c "import hashlib,json; j=json.load(open('t0.reuse.json')); j['results']['.levels.ndjson']=hashlib.sha256(open('t0.levels.ndjson','rb').read()).hexdigest(); json.dump(j,open('t0.reuse.json','w'))"
  k=$((k+1)); try r$k 'A B New.impl Extra.impl C' 'the level file for another rule'; grep -q 'its levels are for another rule: .*, now '"$ru 1" r$k.txt || no "r$k: another reason"; mv keep t0.levels.ndjson; mv keep.json t0.reuse.json; done
mv t0.reuse.json keep; try d2 'A B New.impl Extra.impl C' 'no record'; mv keep t0.reuse.json
echo 'cp $1 $2' > pass.sh; PASS="bash pass.sh" EARLIER=t0.levels.ndjson round d3; [ "$(wc -l < d3.mods)" = 5 ] && [ ! -e d3.reuse.json ] || no "d3: reuse with PASS"
[ $bad = 0 ] && echo ok; [ -z "$KEEP" ] || cp -r . "$KEEP"; exit $bad
