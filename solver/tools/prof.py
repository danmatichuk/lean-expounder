# prof.py mlcheck.exe samples.txt [module-prefix]: the samples of MLCHECK_PROF (src/prof.c) by function: own share and share with
# what it calls, and the callers of the functions with the largest own share.
import collections, subprocess, sys, os
exe, f = sys.argv[1:3]; pre = sys.argv[3] if len(sys.argv) > 3 else ''
sys.stdout.reconfigure(encoding='utf-8')
bindir = 'C:/msys64/ucrt64/bin/'
base = int([l.split()[1] for l in subprocess.run([bindir + 'objdump', '-p', exe], capture_output=True, text=True).stdout.splitlines() if l.startswith('ImageBase')][0], 16)
syms = []
for l in subprocess.run([bindir + 'nm', '-n', exe], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) == 3 and p[1] in 'tT': syms.append((int(p[0], 16) - base, p[2]))
import bisect
at = [s[0] for s in syms]
def nm(a):
    if a == 0: return '(system)'
    i = bisect.bisect_right(at, a) - 1
    return syms[i][1] if i >= 0 else '?'
own = collections.Counter(); inc = collections.Counter(); call = collections.defaultdict(collections.Counter); mods = collections.Counter(); n = 0
memo = {}
for l in open(f, encoding='utf-8', errors='replace'):
    p = l.split()
    if len(p) < 2 or not p[0].startswith(pre): continue
    st = []
    for x in p[1:]:
        if x not in memo: memo[x] = nm(int(x, 16))
        st.append(memo[x])
    n += 1; mods[p[0]] += 1; own[st[0]] += 1
    for s in set(st): inc[s] += 1
    k = next((q for q in range(1, len(st)) if st[q] != st[0]), None)
    if k: call[st[0]][st[k]] += 1
print(n, 'samples')
if not n: sys.exit()
print('own:'); [print('%6.1f%%  %-28s %s' % (100 * c / n, s, ', '.join('%s %.0f%%' % (a, 100 * b / c) for a, b in call[s].most_common(4)))) for s, c in own.most_common(25)]
print('with callees:'); [print('%6.1f%%  %s' % (100 * c / n, s)) for s, c in inc.most_common(60)]
print('modules:', ', '.join('%s %.0f%%' % (m, 100 * c / n) for m, c in mods.most_common(12)))
