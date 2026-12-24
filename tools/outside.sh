cd WORK/kernel-sample
gcc -O2 -w -o scan scan.c || exit 1
# the counts for the 406 again, by the new code
for k in 00 01 02; do nice ./scan usen$k usep.$k proofs.lst & done; wait
cat usen0?.use.tsv | sort | cmp - <(sort use.tsv) && echo same
awk -F'\t' 'NR>1&&$4==1{print $2}' all.decl.tsv | sort -u > allproofs.lst
awk -F'\t' 'NR>1&&$4!=1{print $2}' all.decl.tsv | sort -u > alldefs.lst; wc -l allproofs.lst alldefs.lst
for k in 00 01 02; do nice ./scan usea$k usep.$k allproofs.lst & done; wait
# the definitions: where derivations name them, and the types and values (not proofs) that do
for k in 00 01 02; do NOPROOFVALUE=1 nice ./scan used$k usep.$k alldefs.lst & done; wait
ls -la usea0* used0*; echo done