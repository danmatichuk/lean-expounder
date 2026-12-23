# small.sh TAG MODULE NAMESFILE: one.sh in the background with a 4 GB heap and the guard; waits for its end
rm -f guard.log; MLCHECK_RENUMBER_AT=900 HEAP=4000 O=$1 SECS=9000 H=60 bash one.sh $2 @$3 > $1.res 2>&1 &
for i in 1 2 3 4 5 6 7 8 9 10 11 12; do sleep 10; p=$(powershell.exe -NoProfile -Command "(Get-Process mlc_$1 -ErrorAction SilentlyContinue).Id" | tr -d '\r'); [ -n "$p" ] && break; done
bash guard.sh $p 4300 > /dev/null 2>&1
sleep 3; cat guard.log 2>/dev/null; tail -2 $1.out | cut -c1-120; grep -c "decls," $1.out; grep -a "HEIGHTS\| FAIL\|TIMEOUT" $1.out | grep -o "^ *[^ ]*:\|TIMEOUT.*" | sort -u | wc -l
