# guard.sh PID MB: stops the process PID (mine) once it uses more than MB, or less than 16 GB is free
while kb=$(powershell.exe -NoProfile -Command "[int]((Get-Process -Id $1 -ErrorAction SilentlyContinue).WorkingSet64/1KB)" | tr -d '\r'); [ "${kb:-0}" != 0 ] && [ -n "$kb" ]; do
  free=$(powershell.exe -NoProfile -Command "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory" | tr -d '\r')
  if [ "$kb" -gt $(($2*1024)) ] || [ "${free:-99999999}" -lt 16000000 ]; then echo "guard: $kb KB, free $free KB" >> guard.log; taskkill //PID $1 //F; break; fi
  sleep 20
done
