"""deps4.py OLD NEW FILES..: the dependency table with the declarations of FILES in place of those of the same modules"""
import re, sys, os
old, new, files = sys.argv[1], sys.argv[2], sys.argv[3:]
def nm(s):
    s = s.strip()
    return s[1:-1] if s[0] == '"' else bytes(int(x) for x in s[3:-1].split()).decode('utf-8')
N = r'("[^"]*"|\(u [\d ]*\))'
out = {}
for f in files:
    mod = os.path.basename(f)[:-5]; E = {}; rows = []
    for l in open(f, encoding='utf-8'):
        if l.startswith('(E '):
            _, i, k, r = l[1:].rstrip().rstrip(')').split(' ', 3) if l.count(' ') > 2 else (0, 0, 0, '')
            m = re.match(r'\(E (\d+) const ' + N, l)
            if m: E[int(m[1])] = (nm(m[2]), ())
            else:
                m = re.match(r'\(E (\d+) (\w+) (.*)\)$', l.rstrip())
                if m: E[int(m[1])] = (None, tuple(int(x) for x in (re.sub(N, '', m[3]).split() if m[2] in ('app', 'lam', 'pi') else m[3].split()[-1:] if m[2] == 'proj' else m[3].split() if m[2] == 'let' else ()) if x.isdigit()))
        elif l[0] == '(' and not l.startswith(('(N ', '(L ', '(size', '(module')):
            m = re.match(r'\((\w+) ' + N + r' \(([^)]*)\)(.*)\)$', l.rstrip())
            if not m: continue
            ds = set(); st = [int(x) for x in re.findall(r'(?<!["\w.])\d+(?![\w."])', re.sub(N, '', m[4]))] ; seen = set()
            if m[1] in ('ind', 'ctor', 'rec'): st = st
            ds |= {nm(x) for x in re.findall(N, m[4])}
            while st:
                i = st.pop()
                if i in seen or i not in E: continue
                seen.add(i); c, ch = E[i]
                if c: ds.add(c)
                st += ch
            rows.append('\t'.join([mod, nm(m[2]), m[1]] + sorted(ds)))
    out[mod] = rows
w = open(new, 'w', encoding='utf-8', newline='\n'); n = 0
for l in open(old, encoding='utf-8'):
    if l.split('\t', 1)[0] in out: n += 1; continue
    w.write(l)
for rows in out.values(): w.write('\n'.join(rows) + '\n')
print('rows out', n, 'in', {k: len(v) for k, v in out.items()})
