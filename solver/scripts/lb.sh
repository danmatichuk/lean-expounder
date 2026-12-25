# lb.sh TARGET..: lake build in the Lean copy, output shortened
cd CODE/leanabelle-universes/lean435; export PATH=elan/bin:$PATH ELAN_HOME='elan' MATHLIB_CACHE_DIR='mathlib-cache' LEAN_NUM_THREADS=${TH:-6}
lake build "$@" 2>&1 | grep -v "^warning: batteries\|\.lake/packages.batteries$\|^⚠\|^✔\|Replayed\|^info: Bridge" | grep -v "^trace: .> LEAN_PATH" | cut -c1-1500 | tail -${N:-80}
