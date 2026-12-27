# tm.sh TAG LIFT MODULE..: the modules solved with proofs, all before them by statements only
tag=$1; lift=$2; shift 2; . ./conf.sh
python - "$tag" "$@" <<'P'
import sys,os
t,*ms=sys.argv[1:]; L=open('allt.list').read().split(); b=lambda p:os.path.basename(p).replace('.sexp','').replace('.impl','')
ms=set(ms); last=max(i for i,p in enumerate(L) if b(p) in ms)
open(t+'.list','w').write('\n'.join(p if b(p) in ms else 'statements '+p for p in L[:last+1])+'\n')
P
mkdir -p exp_$tag; MLCHECK_RL_OUT=$(pwd -W)/exp_$tag MLCHECK_OUT=$tag.tsv MLCHECK_HEAP_MB=9000 MLCHECK_NEEDED=neededt.txt MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes MLCHECK_RL_LIFT=$lift timeout ${S:-300} ./mlc_tm.exe $tag.list > $tag.out 2>&1
echo "== $tag $(grep -ac decls, $tag.out)/$(wc -l < $tag.list)"; grep -a "HEIGHTS\|TIMEOUT" $tag.out | grep -v Syntax | cut -c1-${W:-260} | head -${N:-20}
