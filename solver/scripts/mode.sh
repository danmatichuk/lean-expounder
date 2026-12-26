# mode.sh, read by level_round.sh and levels.sh: [--mode MODE] before their arguments, as EXPOUND_MODE names it. MODE: that one, else what
# EXPOUND_MODE is, else no-universes. ruled FILE..: stops at a level file that does not say the rule of its levels (one from before it was written),
# unless the mode was named: without that, nobody has said what the file is.
named=$EXPOUND_MODE; unset EXPOUND_MODE EXPOUND_STAGES EXPOUND_STRICT MLCHECK_RL_STAGES
if [ "$1" = --mode ]; then [ -z "$named" ] || [ "$named" = "$2" ] || { echo "--mode $2, and EXPOUND_MODE=$named"; exit 1; }; named=${2:?--mode: which one}; shift 2; fi
MODE=${named:-no-universes}
case $MODE in lean|no-universes) ;; zfc) echo "mode zfc: the level solver does not have its rule yet; tools/pass.py and tools/derivs.py take modules that are solved for it"; exit 1;; *) echo "no such mode: $MODE. There are lean and no-universes"; exit 1;; esac
ruled() { local f; for f in "$@"; do [ -n "$named" ] || [ -z "$f" ] || head -1 "$f" | grep -q '"rule":{' || { echo "$f does not say which rule its levels are for: name the mode with --mode"; exit 1; }; done; }
