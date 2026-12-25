# cpwt.sh: copies the changed solver sources and scripts to the git worktree solver-wt (comparing without CR)
S=CODE/leanabelle-universes/solver; W=CODE/leanabelle-universes/solver-wt
c() { [ -e "$2" ] && cmp -s <(tr -d '\r' < "$1") <(tr -d '\r' < "$2") && return; if [ -e "$2" ] && grep -q $'\r' "$2"; then sed 's/\r*$/\r/' "$1" > "$2"; else tr -d '\r' < "$1" > "$2"; fi; echo "$(basename $1)"; }
for f in $S/src/*.c $S/src/*.h $S/src/*.sh; do c $f $W/src/$(basename $f); done
for f in $S/*.sh $S/*.py $S/lift_r.txt $S/im.txt; do case $f in */edit*) continue;; esac; c $f $W/scripts/$(basename $f); done
