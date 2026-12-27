# levels.sh [--mode MODE] LIST PROOF.ndjson OUT.levels.ndjson: one level file from solved modules, against Lean's export PROOF.ndjson.
# LIST: the solved modules in checking order, one a line: a file <module>.sexp, or PROOF.ndjson#<module> for one that stays as
# it is in an earlier level file (then that one in EXPOUND_LEVELS); "trusted " before a line may be there.
# EXPOUNDER: the expounder program. The hashes of the export are kept in PROOF.hash (or HASHES) and made if they are not there.
# PASS=<command>: run before the file is written, as "<command> LIST NEWLIST": it adds or replaces declarations in the modules'
# files and names the files to take in NEWLIST. MODE (mode.sh): what the modules' levels are for; the level file says its rule. lean: Lean's
# levels, as in the solver's input.
here="$(cd "$(dirname "$0")" && pwd)"; . "$here/mode.sh"; [ -z "$PLAIN" ] || { echo "PLAIN=1 is --mode lean now"; exit 1; }; ruled "$EXPOUND_LEVELS"
L=${1:?list}; P=${2:?export of Lean}; O=${3:?level file to write}; X=${EXPOUNDER:?the expounder program}; H=${HASHES:-${P%.ndjson}.hash}; B=${O%.levels.ndjson}
export EXPOUND_STOP_UNREAD=1   # a module that is empty, cut off or not there ends the run
unset ${!MLCHECK_@}   # the solver's settings: the expounder stops at them
if [ ! -e "$H" ]; then
  echo "trusted $P" > $B.hash.list
  env -u EXPOUND_LEVELS -u EXPOUND_LEVELS_INPUT EXPOUND_IMPLEMENTATIONS=1 EXPOUND_HASHES="$H.part" EXPOUND_OUT=$B.hash.tsv "$X" $B.hash.list > $B.hash.log && mv "$H.part" "$H" || { echo "no hashes of the export, see $B.hash.log"; exit 1; }
fi
if [ -n "$PASS" ]; then EXPOUND_MODE=$MODE $PASS "$L" "$B.pass.list" || { echo "the pass before the level file failed"; exit 1; }; L=$B.pass.list; fi
sed 's/\r$//; /^$/d; s/^trusted //; s/^/trusted /' "$L" > $B.levels.list
export EXPOUND_MODE=$MODE; [ $MODE = lean ] || export EXPOUND_STAGE_NEED=$B.stage_need EXPOUND_CUM_SAME=@${SAME:-same.txt}
EXPOUND_IMPLEMENTATIONS=1 EXPOUND_LEVELS_FROM="$P" EXPOUND_LEVELS_HASHES="$H" EXPOUND_LEVELS_OUT="$O" EXPOUND_HASHES=$B.solved.hash EXPOUND_OUT=$B.levels.tsv "$X" $B.levels.list > $B.levels.log; r=$?
grep '^level file' $B.levels.log | head -20; [ $r = 0 ] || { echo "no level file $O: the expounder stopped, exit $r, see $B.levels.log"; grep -a 'cannot read\|reader failure\|^uncaught\|^fatal' $B.levels.log | head -5; }; exit $r
