. <(grep -v "small6\|fails\|shw\|^for" next3.sh)
bash full.sh fx er13.list nr13.txt lift_L.txt exp_fx; sleep 60
until [ -z "$(powershell.exe -NoProfile -Command '(Get-Process mlc_fx -ErrorAction SilentlyContinue).Id' | tr -d '\r')" ]; do sleep 30; done; tail -3 fx.out | cut -c1-300; DEPS=deps_e12.tsv bash fails.sh fx 60 | cut -c1-400
