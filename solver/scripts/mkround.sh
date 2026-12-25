# mkround.sh N CONF LIFT [module.sexp ..]: packs round_N.tar.gz for round.sh; extra files: a list run.list, changed modules
N=${1:?name}; C=$2; L=$3; shift 3; d=rnd_$N; [ ! -e $d ] || { echo "$d is there already"; exit 1; }; mkdir -p $d/changed; cp src/mlcheck.exe $d/; cp ../CIC/mlcheck/c/mlcheck_st.exe $d/; cp $C $d/conf.sh; cp $L $d/lift.txt
for f in "$@"; do case $f in *.list) sed 's#^[A-Z]:.*/#in/#' $f > $d/run.list;; */giw2/*|giw2/*) mkdir -p $d/giw; cp $f $d/giw/;; nr*.txt) cp $f $d/need.txt;; *) cp $f $d/changed/;; esac; done
tar czf round_$N.tar.gz -C $d . && ls -la round_$N.tar.gz
