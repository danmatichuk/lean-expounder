# part.sh DIR NAME [FACTS] (MSYS2): a part of the proof (DIR/list, DIR/needed.txt from slice.py) up to the sessions NAME_1.. in DIR/thy:
# comparison theorems and the strict check, derivations, bounds, scan, theories
export PATH=WORK/lean/python/cpython-3.12.16-windows-x86_64-none:/ucrt64/bin:/usr/bin PYTHONUTF8=1; P=WORK/plain-hol; Q=WORK/plain-hol; D=$1; cd $Q/$D || exit 1; rm -rf d p
SAME=${SAME:-WORK/strict-runs/next-45/work/same.txt}
python $P/expounder/tools/pass.py --exe $P/expounder/expounder.exe --needed needed.txt --out p --strict --same $SAME --heap ${HEAP:-6000} list newlist | tail -4; head -c 3000 p/check.tsv
grep -q '/Mathlib.SetTheory.Cardinal.Defs.sexp' newlist && { python $P/measure/splitmod.py newlist Mathlib.SetTheory.Cardinal.Defs Mathlib.SetTheory.Cardinal.Defs.Quot Cardinal.isEquivalent._trans || exit 1; }
python $P/ex/derivs.py --exe $P/expounder/expounder.exe --list $P/$D/newlist --needed $P/$D/p/needed.txt --same $SAME --out d --parts ${PARTS:-4} --jobs 1 --heap ${HEAP:-6000} --stop ${STOP:-5000} 2>&1 | tail -6; cut -c1-300 d/failures.tsv | head
NAME=$2 bash $Q/ex/prep.sh $D > prep.out 2>&1; grep '^bounds' prep.out; head -3 bounds.err; grep '^declarations' prep.out | tail -1; du -sh d/derivs
rm -rf thy; python $P/CIC/Semantic/sem_derivs.py --derivs d/derivs --list d/list --scan scan --out thy --name $2 --blocks --parent SC_Top --facts ${3:-1.4e6} | tail -30; sed -i "s/CIC_Sem_Shallow.Sem_Module/SC_Top.Sem_Module/" thy/*/*.thy
