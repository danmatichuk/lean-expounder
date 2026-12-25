# nexta.sh: build and export (next3.sh without its test), then h5.names and what c1.names has
. <(grep -v "small6\|fails\|shw\|^for" next3.sh)
cat h5.names c1.names | sort -u > d1.names
sed 's/^export DEPS=.*/export DEPS=deps_e12.tsv LIST=er13.list NEED=nr13.txt/' runc.sh > runc12.sh
bash runc12.sh d1 confL.sh lift_L.txt d1.names; grep "fails @\|raised" d1.f | cut -c1-260 | head -60
