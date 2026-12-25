# after.sh TAG: waits for the solver run TAG, prints its failures, then mlcheck's (level theorems wanted; no certificates)
T=$1; until [ -z "$(powershell.exe -NoProfile -Command "(Get-Process mlc_$T -ErrorAction SilentlyContinue).Id" | tr -d '\r')" ]; do sleep 20; done
grep -a TOTAL $T.out | cut -c1-200; bash fails.sh $T 60 | cut -c1-300; grep "^F" $T.tsv | grep "unknown constant" | grep "OAI\|GRH" | wc -l
cp ${LIST:-er13.list} $T.list; HEAP=20000 bash pre2.sh $T exp_$T > pre_$T.log 2>&1; grep "part\|ALL\|theorems" pre_$T.log | cut -c1-200
