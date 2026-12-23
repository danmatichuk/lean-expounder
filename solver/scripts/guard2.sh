# guard2.sh: while a program of mine named mst_fx* runs, stop it once less than 16 GB is free
rm -f guard2.log; idle=0
while [ $idle -lt 6 ]; do
  p=$(powershell.exe -NoProfile -Command "(Get-Process mst_fx* -ErrorAction SilentlyContinue).Id" | tr -d '\r' | head -1)
  if [ -z "$p" ]; then idle=$((idle+1)); else idle=0
    free=$(powershell.exe -NoProfile -Command "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory" | tr -d '\r')
    if [ "${free:-99999999}" -lt 16000000 ]; then echo "guard: free $free KB, stopped $p" >> guard2.log; taskkill //PID $p //F; fi
  fi; sleep 20; done; cat guard2.log 2>/dev/null; echo end
