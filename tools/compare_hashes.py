"""compare_hashes.py OLD NEW: two files of EXPOUND_HASHES compared, declaration by declaration.

Printed are the counts, then the declarations that differ (D: kind before/after, then = or X for the type, the value and the
rest) and those only in NEW (N). Exit code 1 if any differ."""
import sys
sys.stdout.reconfigure(encoding='utf-8')
def read(p):
    r = {}
    for l in open(p, encoding='utf-8'):
        a = l.rstrip('\r\n').split('\t')
        if a[0] != 'export': r[a[1]] = a
    return r
old, new = read(sys.argv[1]), read(sys.argv[2])
diff = [n for n in new if n in old and old[n] != new[n]]; added = [n for n in new if n not in old]
print('old %d, new %d: %d the same, %d different, %d only in new, %d only in old'
      % (len(old), len(new), len(new) - len(diff) - len(added), len(diff), len(added), len(old.keys() - new.keys())))
for n in diff: print('D', n, old[n][0] + '/' + new[n][0], *('=' if x == y else 'X' for x, y in zip(old[n][2:], new[n][2:])))
for n in added: print('N', new[n][0], n)
sys.exit(1 if diff else 0)
