# dp.sh LIST OUT: proofs inside definitions as theorems (CIC/lean/defproofs), on an export with level theorems; list OUT.list
export MLCHECK_STAGES=1 MLCHECK_CUM_STAGETY=Cardinal,Ordinal MLCHECK_CUM_STAGEVAL=Cardinal,Ordinal MLCHECK_CUM_NOT=Cardinal.univ,Ordinal.univ MLCHECK_CUM_SAME=@same.txt MLCHECK_CTOR_STUCK=0 MLCHECK_STACK_MB=1500 PYTHONUTF8=1
W=$(pwd -W); sed "/^.:/!s#^#$W/#" $1 > $2.order
python - $2 <<'P'
import re,sys
o=set(); T=sys.argv[1]
for p in open(T+'.order',encoding='utf8').read().split('\n'):
    if p: o|=set(re.findall(r'^\((?:ind|ctor|def|thm|axiom|opaque) "([^"]*)"',open(p,encoding='utf8').read(),re.M))
open(T+'.needed','w',encoding='utf8',newline='\n').write('\n'.join(sorted(o))+'\n'); print(len(o),'names')
P
python ../CIC/lean/defproofs/run_pass.py --order $2.order --needed $2.needed --exe $W/../CIC/mlcheck/c/mlcheck_st.exe --out $2 --skip ../CIC/lean/defproofs/skip.txt --heap ${HEAP:-8000} 2>&1 | tail -12; cp $2/order.txt $2.list
