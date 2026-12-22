import os
P="C:/Users/user/AppData/Local/Temp/claude/s/158731196833/scratchpad/"
mods=[l.split('\t')[1] for l in open(P+'mono_cone.tsv',encoding='utf-8') if l.startswith('M\t')]
out=[];miss=[]
for i,m in enumerate(mods):
    c=["CODE/Leanabelle-sort/export/mod/%s.sexp"%m,"CODE/grh-lean/export/mod8/%s.sexp"%m]
    if i>=655: c.reverse()
    p=next((x for x in c if os.path.exists(x)),None)
    (out if p else miss).append(p or m)
open('all.list','w',newline='\n').write('\n'.join(out)+'\n'); print(len(out),miss[:10])
