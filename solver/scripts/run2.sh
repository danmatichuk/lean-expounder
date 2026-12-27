#!/bin/bash
# run.sh <tag> <seconds>: one solver run at low priority; arena limit from MLCHECK_HEAP_MB, watchdog by PID at WD_KB (default 9 GB) or under 8 GB free RAM
tag=$1; to=$2; cp -n mlcheck18.exe mlc_$tag.exe
export MLCHECK_OUT=$PWD/$tag.tsv MLCHECK_HEAP_MB=${MLCHECK_HEAP_MB:-7000} MLCHECK_NEEDED=${NEEDED:-$PWD/needed.txt} MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes
./mlc_$tag.exe ${LIST:-all.list} > $tag.out 2>&1 & p=$!; sleep 2; w=$(cat /proc/$p/winpid); echo $w > $tag.pid
powershell -NoProfile -Command "(Get-Process -Id $w).PriorityClass='BelowNormal'"
t0=$SECONDS
while kill -0 $p 2>/dev/null; do
  read kb free <<<$(powershell -NoProfile -Command "\"\$([int]((Get-Process -Id $w -EA SilentlyContinue).WS/1KB)) \$((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory)\"")
  if [ "${kb:-0}" -gt ${WD_KB:-9000000} ] || [ "${free:-99999999}" -lt 8000000 ] || [ $((SECONDS-t0)) -gt $to ]; then echo "WATCHDOG: stopped at $kb KB, free $free KB, $((SECONDS-t0)) s" >> $tag.out; kill -9 $p; break; fi
  sleep 10
done; echo "rc=done $((SECONDS-t0)) s" >> $tag.out
