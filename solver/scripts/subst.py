# subst.py CERTDIR: per certificate, the number of subStage facts with premises
import os,re,sys
n=0
for f in sorted(os.listdir(sys.argv[1])):
    if f.endswith('.cert'):
        s=open(sys.argv[1]+'/'+f,'rb').read(); k=s.count(b'subStage'); n+=k
        if k: print(k,f)
print(n)
