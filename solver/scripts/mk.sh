# mk.sh NPDIR PATCHED LIST: the export list with the pairs of NPDIR and the rewrites
python addnpair.py $1/Init.Prelude.impl.sexp
python - $1 <<'P'
import os,sys
d=sys.argv[1]; L=open('alli.list').read().split(); n=set(os.listdir(d)); print(len(n))
open('alln.list','w',newline='\n').write('\n'.join(os.getcwd().replace('\\','/')+'/'+d+'/'+os.path.basename(p) if os.path.basename(p) in n else p for p in L)+'\n')
P
python patch.py $2 alln.list $3 C:/Users/user/machine-a-transfer/universe-rewrites/*.sexp | tail -1 | cut -c1-80
for x in '' .mk .rec .fst .snd; do grep -qx "ImplAux.BPair$x" neededq.txt || echo "ImplAux.BPair$x" >> neededq.txt; done
