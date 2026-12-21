cd WORK/kernel-sample
gcc -O2 -w -o certuse2 certscan.c || exit 1
# the counts for the 406 again, by the new code
for k in 00 01 02; do nice ./certuse2 usen$k usep.$k proofs.lst & done; wait
cat usen0?.use.tsv | sort | cmp - <(sort use.tsv) && echo same
awk -F'\t' 'NR>1&&$4==1{print $2}' all.decl.tsv | sort -u > allproofs.lst
awk -F'\t' 'NR>1&&$4!=1{print $2}' all.decl.tsv | sort -u > alldefs.lst; wc -l allproofs.lst alldefs.lst
for k in 00 01 02; do nice ./certuse2 usea$k usep.$k allproofs.lst & done; wait
# the definitions: where certificates name them, and the types and values (not proofs) that do
for k in 00 01 02; do NOPROOFVALUE=1 nice ./certuse2 used$k usep.$k alldefs.lst & done; wait
ls -la usea0* used0*; echo done