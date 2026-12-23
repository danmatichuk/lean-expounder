# small1.sh TAG MODULE NAMESFILE [VAR=val..]: small.sh with extra settings
t=$1; m=$2; n=$3; shift 3; env "$@" bash small.sh $t $m $n
