// merge.cpp: fewer level parameters per declaration in solved modules (MODULE.sexp, a list in checking order).
//
// Users first: for each declaration all the level instances at which it is used are known when it is reached. Parameters that
// have the same value in every use (up to a fixed offset), or a fixed value, become one parameter (or a number). A parameter of
// a theorem that its statement does not mention is taken as 0. No use changes its levels, so nothing has to be solved again.
//
//   merge LIST OUT.tsv [-only PREFIX,PREFIX..] [-roots FILE] [-one] [-keep FILE] [-write DIR] [-nophantom]
// -only: only declarations of modules with these prefixes change; -roots: declarations that keep their statement's parameters;
// -one: a declaration that nothing uses gets a single parameter for all (one of -roots does not);
// -keep: declarations left as they are; -write: the changed modules, and DIR/list
// The rule for the levels plays no part: a declaration becomes an instance of itself, and every use has the levels that it had. Lean's quotient constants stay
// as they are, the checkers have them built in. A list that is not in checking order is refused: a use would come after its declaration has been merged.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static void die(const string &s) { fprintf(stderr, "%s\n", s.c_str()); exit(1); }

// ---- strings
static unordered_map<string, int> sid; static vector<string> str_;
static int S(const string &s) { auto it = sid.find(s); if (it != sid.end()) return it->second; int i = (int)str_.size(); sid.emplace(s, i); str_.push_back(s); return i; }

// ---- levels in normal form: a maximum of atoms with offsets, and a number if it is above all offsets. Atom: a parameter or imax
struct VecHash { size_t operator()(const vector<int> &v) const { u64 h = 1469598103934665603ull; for (int x : v) { h ^= (u32)x; h *= 1099511628211ull; h ^= h >> 29; } return (size_t)h; } };
static unordered_map<vector<int>, int, VecHash> lvId; static vector<vector<int>> lv;   // [const, atom, off, atom, off, ..], atoms ascending
static int mk(vector<int> v) { auto it = lvId.find(v); if (it != lvId.end()) return it->second; int i = (int)lv.size(); lvId.emplace(v, i); lv.push_back(move(v)); return i; }
struct Atom { int a, b; };                      // a >= 0: imax(a, b); a = -1: parameter (b: a running number)
static vector<Atom> atoms; static unordered_map<u64, int> imaxAtom;
static int newParam() { atoms.push_back({-1, (int)atoms.size()}); return (int)atoms.size() - 1; }
static int num(int c) { return mk({c}); }
static int norm(int c, vector<pair<int, int>> &a) {
  sort(a.begin(), a.end(), [](const pair<int, int> &x, const pair<int, int> &y) { return x.first != y.first ? x.first < y.first : x.second > y.second; });
  vector<int> r{0}; int top = -1;
  for (auto &p : a) if (r.size() == 1 || r[r.size() - 2] != p.first) { r.push_back(p.first); r.push_back(p.second); top = max(top, p.second); }
  r[0] = c > top ? c : 0; return mk(r);
}
static int atomLv(int a) { return mk({0, a, 0}); }
static int shift(int l, int k) { if (!k) return l; vector<int> v = lv[l]; if (v.size() == 1 || v[0]) v[0] += k; for (size_t i = 2; i < v.size(); i += 2) v[i] += k; return mk(v); }
static int lmax(int x, int y) {
  if (x == y) return x; vector<pair<int, int>> a; int c = max(lv[x][0], lv[y][0]);
  for (int l : {x, y}) for (size_t i = 1; i < lv[l].size(); i += 2) a.push_back({lv[l][i], lv[l][i + 1]});
  return norm(c, a);
}
static bool positive(int l) { if (lv[l][0]) return true; for (size_t i = 2; i < lv[l].size(); i += 2) if (lv[l][i]) return true; return false; }
static int limax(int x, int y) {
  if (positive(y)) return lmax(x, y);
  if (lv[y].size() == 1) return num(0);
  int r = -1; vector<int> v = lv[y];
  for (size_t i = 1; i < v.size(); i += 2) {
    int b = mk({0, v[i], 0}), t;
    if (x == b || x == num(0) || (lv[x].size() == 1 && lv[x][0] <= 1)) t = b;
    else { u64 k = (u64)x << 32 | (u32)b; auto it = imaxAtom.find(k); int a; if (it != imaxAtom.end()) a = it->second; else { a = (int)atoms.size(); atoms.push_back({x, b}); imaxAtom[k] = a; } t = atomLv(a); }
    r = r < 0 ? t : lmax(r, t);
  }
  return r;
}

// ---- modules
enum { SORT, CONST, BVAR, APP, LAM, PI, LET, PROJ, LIT };
struct E { int kind, a, b, c, d; };             // sort: L; const: name, place and number in ls; proj: name, E; let: 3 E, text; lit/bvar: text
struct L { int kind, a, b; };                   // 0 zero, 1 succ, 2 max, 3 imax, 4 param (string)
enum { DEF, THM, OPAQUE, AXIOM, IND, CTOR, REC, QUOT };
static const char *kindName[] = {"def", "thm", "opaque", "axiom", "ind", "ctor", "rec", "quot"};
struct Mod { string file, name; vector<E> e; vector<L> l; vector<int> ls; bool only; vector<int> decls; vector<string> other; };
struct Decl { int mod, name, kind; vector<int> ps; string rest; vector<int> terms; int type; int fam;  // fam: the inductive type of a constructor or recursor, or the recursor of an equation
  vector<int> cls, off; bool used; vector<int> sigma; vector<int> gens; bool fixed; vector<int> fromFam; int uses; };
static vector<Mod> mods; static vector<Decl> ds; static unordered_map<int, int> declOf;

static int parseInt(const char *&p) { while (*p == ' ') p++; int n = 0; bool neg = *p == '-'; if (neg) p++; while (*p >= '0' && *p <= '9') n = n * 10 + (*p++ - '0'); return neg ? -n : n; }
static string parseStr(const char *&p) { while (*p == ' ') p++; if (*p != '"') { const char *q = p; int d = 0; while (*p && !(d == 0 && (*p == ' ' || *p == ')'))) { if (*p == '(') d++; if (*p == ')') d--; p++; } return string(q, p - q); }
  const char *q = p++; while (*p != '"') { if (*p == '\\') p++; p++; } p++; return string(q, p - q); }   // with its quotes

static void load(const string &file, bool only) {
  mods.emplace_back(); Mod &m = mods.back(); m.file = file; m.only = only;
  FILE *f = fopen(file.c_str(), "rb"); if (!f) die("no " + file);
  fseek(f, 0, SEEK_END); size_t n = ftell(f); rewind(f); string buf(n, 0); if (fread(&buf[0], 1, n, f) != n) die("read " + file); fclose(f);
  size_t at = 0; int M = (int)mods.size() - 1;
  while (at < n) {
    size_t e = buf.find('\n', at); if (e == string::npos) e = n; buf[e < n ? e : n - 1] = e < n ? 0 : buf[n - 1]; const char *p = buf.c_str() + at; size_t len = e - at; at = e + 1;
    if (len && p[len - 1] == '\r') len--, buf[at - 2] = 0;
    if (p[0] == '(' && p[1] == 'L' && p[2] == ' ') {
      p += 3; int i = parseInt(p); p++; L l{0, 0, 0};
      if (!strncmp(p, "zero", 4)) l.kind = 0; else if (!strncmp(p, "succ", 4)) { p += 4; l.kind = 1; l.a = parseInt(p); }
      else if (!strncmp(p, "max", 3)) { p += 3; l.kind = 2; l.a = parseInt(p); l.b = parseInt(p); }
      else if (!strncmp(p, "imax", 4)) { p += 4; l.kind = 3; l.a = parseInt(p); l.b = parseInt(p); }
      else if (!strncmp(p, "param", 5)) { p += 5; l.kind = 4; l.a = S(parseStr(p)); } else die(file + ": level " + p);
      if (i != (int)m.l.size()) die(file + ": level number"); m.l.push_back(l);
    } else if (p[0] == '(' && p[1] == 'E' && p[2] == ' ') {
      p += 3; int i = parseInt(p); p++; E x{0, 0, 0, 0, 0}; const char *q = p; while (*q && *q != ' ' && *q != ')') q++; string k(p, q - p); p = q;
      if (k == "sort") x.kind = SORT, x.a = parseInt(p);
      else if (k == "const") { x.kind = CONST; x.a = S(parseStr(p)); while (*p != '(') p++; p++; x.b = (int)m.ls.size(); while (*p != ')') { m.ls.push_back(parseInt(p)); while (*p == ' ') p++; } x.c = (int)m.ls.size() - x.b; }
      else if (k == "app") x.kind = APP, x.a = parseInt(p), x.b = parseInt(p);
      else if (k == "lam") x.kind = LAM, x.a = parseInt(p), x.b = parseInt(p);
      else if (k == "pi") x.kind = PI, x.a = parseInt(p), x.b = parseInt(p);
      else if (k == "let") { x.kind = LET; x.a = parseInt(p); x.b = parseInt(p); x.c = parseInt(p); while (*p == ' ') p++; string t(p); t.pop_back(); x.d = S(t); }
      else if (k == "proj") { x.kind = PROJ; x.a = S(parseStr(p)); while (*p == ' ') p++; x.c = parseInt(p); x.b = parseInt(p); }
      else { x.kind = k == "bvar" ? BVAR : LIT; string t = k + p; t.pop_back(); x.a = S(t); }
      if ((k == "lam" || k == "pi" || k == "app") && *p != ')') die(file + ": more in " + k);
      if (i != (int)m.e.size()) die(file + ": term number"); m.e.push_back(x);
    } else {
      int k = -1; if (p[0] == '(' && p[1] >= 'a') for (int j = 0; j < 8; j++) { size_t z = strlen(kindName[j]); if (!strncmp(p + 1, kindName[j], z) && p[z + 1] == ' ') k = j, p += z + 2; if (k >= 0) break; }
      if (k < 0) { if (len > 1) m.other.push_back(p); continue; }
      Decl d; d.mod = M; d.kind = k; d.name = S(parseStr(p)); d.fam = -1; d.used = false; d.uses = 0; d.type = -1;
      while (*p == ' ') p++; if (*p == '(') { p++; while (*p != ')') { d.ps.push_back(S(parseStr(p))); while (*p == ' ') p++; } p++; }
      d.rest = p; d.type = parseInt(p); d.terms.push_back(d.type); if (k <= OPAQUE) d.terms.push_back(parseInt(p));
      if (k == CTOR) d.fam = S(parseStr(p));
      d.fixed = !only || k == QUOT; d.cls.assign(d.ps.size(), 0); d.off.assign(d.ps.size(), 0);
      if (declOf.count(d.name)) die("twice: " + str_[d.name]);
      declOf[d.name] = (int)ds.size(); m.decls.push_back((int)ds.size()); ds.push_back(move(d));
    }
  }
}

// ---- walks over the terms of a declaration
static vector<u32> eSt, lSt; static vector<int> lVal; static u32 stamp;
template <class F> static void walk(const Mod &m, const vector<int> &roots, F f) {
  if (eSt.size() < m.e.size()) eSt.resize(m.e.size(), 0); stamp++; vector<int> st(roots);
  while (!st.empty()) { int i = st.back(); st.pop_back(); if (eSt[i] == stamp) continue; eSt[i] = stamp; const E &x = m.e[i]; f(i, x);
    if (x.kind == APP || x.kind == LAM || x.kind == PI) st.push_back(x.a), st.push_back(x.b); else if (x.kind == LET) st.push_back(x.a), st.push_back(x.b), st.push_back(x.c); else if (x.kind == PROJ) st.push_back(x.b); }
}
static u32 lStamp; static unordered_map<int, int> env;    // parameter's name -> level
static int level(const Mod &m, int i) {
  if (lSt.size() < m.l.size()) lSt.resize(m.l.size(), 0), lVal.resize(m.l.size(), 0);
  if (lSt[i] == lStamp) return lVal[i]; const L &l = m.l[i]; int r;
  if (l.kind == 0) r = num(0); else if (l.kind == 1) r = shift(level(m, l.a), 1); else if (l.kind == 2) { int a = level(m, l.a); r = lmax(a, level(m, l.b)); }
  else if (l.kind == 3) { int a = level(m, l.a); r = limax(a, level(m, l.b)); } else { auto it = env.find(l.a); if (it == env.end()) die(m.file + ": no parameter " + str_[l.a]); r = it->second; }
  lSt[i] = lStamp; lVal[i] = r; return r;
}

// ---- one more use of a declaration, at the levels v: its classes are split
static void use(Decl &d, const vector<int> &v) {
  size_t n = d.ps.size(); if (v.size() != n) die("number of levels: " + str_[d.name]); d.uses++;
  if (!n) { d.used = true; return; }
  struct K { int c, l; bool operator==(const K &o) const { return c == o.c && l == o.l; } }; struct H { size_t operator()(const K &k) const { return (size_t)k.c * 1000003u ^ (size_t)k.l * 7919u; } };
  if (!d.used) {
    d.used = true; unordered_map<int, int> g; int c = 0;
    for (size_t p = 0; p < n; p++) { const vector<int> &w = lv[v[p]]; if (w.size() == 1) { d.cls[p] = 0; d.off[p] = w[0]; continue; }
      int k = w[2]; for (size_t i = 2; i < w.size(); i += 2) k = min(k, w[i]); d.off[p] = k; vector<int> s = w; if (s[0]) s[0] -= k; for (size_t i = 2; i < s.size(); i += 2) s[i] -= k;
      auto r = g.emplace(mk(s), c + 1); if (r.second) c++; d.cls[p] = r.first->second; }
    return;
  }
  int M = 0; for (int o : d.off) M = max(M, o); unordered_map<K, int, H> g; vector<int> c2(n); int c = 0; bool some = false; int zero = num(M);
  for (size_t p = 0; p < n; p++) { int s = shift(v[p], M - d.off[p]); if (d.cls[p] == 0 && s == zero) { c2[p] = 0; continue; } auto r = g.emplace(K{d.cls[p], s}, c + 1); if (r.second) c++; c2[p] = r.first->second; some = true; }
  (void)some; d.cls = c2;
}
// the classes as levels over the parameters that stay (sigma), their places (gens)
static bool phantom = true, one = false;
static void close(Decl &d, bool root) {
  size_t n = d.ps.size(); d.sigma.assign(n, -1); d.gens.clear();
  vector<char> inType(n, 1);
  if (d.kind == THM && n && phantom) { const Mod &m = mods[d.mod]; unordered_map<int, int> at; for (size_t p = 0; p < n; p++) at[d.ps[p]] = (int)p; fill(inType.begin(), inType.end(), 0);
    lStamp++; vector<int> todo; if (lSt.size() < m.l.size()) lSt.resize(m.l.size(), 0), lVal.resize(m.l.size(), 0);
    walk(m, {d.type}, [&](int, const E &x) { if (x.kind == SORT) todo.push_back(x.a); else if (x.kind == CONST) for (int j = 0; j < x.c; j++) todo.push_back(m.ls[x.b + j]); });
    while (!todo.empty()) { int i = todo.back(); todo.pop_back(); if (lSt[i] == lStamp) continue; lSt[i] = lStamp; const L &l = m.l[i]; if (l.kind == 4) inType[at.at(l.a)] = 1; else if (l.kind) { todo.push_back(l.a); if (l.kind > 1) todo.push_back(l.b); } }
    lStamp++; }
  if (one && !d.fixed && !d.used && !root) { int a = -1; for (size_t p = 0; p < n; p++) if (!inType[p]) d.sigma[p] = num(0); else { if (a < 0) a = atomLv(newParam()), d.gens.push_back((int)p); d.sigma[p] = a; } return; }
  if (d.fixed || !d.used || root) { for (size_t p = 0; p < n; p++) if (inType[p] || d.fixed) { d.gens.push_back((int)p); d.sigma[p] = atomLv(newParam()); } else d.sigma[p] = num(0); return; }
  unordered_map<int, vector<int>> c; vector<int> order;
  for (size_t p = 0; p < n; p++) { if (!inType[p]) { d.sigma[p] = num(0); continue; } if (d.cls[p] == 0) { d.sigma[p] = num(d.off[p]); continue; } auto &x = c[d.cls[p]]; if (x.empty()) order.push_back(d.cls[p]); x.push_back((int)p); }
  vector<pair<int, int>> gs;
  for (int k : order) { auto &x = c[k]; int b = x[0]; for (int p : x) if (d.off[p] < d.off[b]) b = p; int a = atomLv(newParam()); for (int p : x) d.sigma[p] = shift(a, d.off[p] - d.off[b]); gs.push_back({b, 0}); }
  for (auto &g : gs) d.gens.push_back(g.first); sort(d.gens.begin(), d.gens.end());
}

// ---- written again: terms and levels numbered anew, equal ones once
struct Out { string s; vector<int> lnum; unordered_map<u64, int> lk; unordered_map<int, int> ofLv, ofParam; int nl = 0, ne = 0; unordered_map<vector<int>, int, VecHash> ek; };
static unordered_map<int, int> atomName;        // parameter atom -> name
static int outL(Out &o, int kind, int a, int b) { u64 k = (u64)kind << 60 | (u64)(u32)a << 28 | (u32)b; auto it = o.lk.find(k); if (it != o.lk.end()) return it->second; char t[80]; int i = o.nl++;
  if (kind == 0) snprintf(t, 80, "(L %d zero)\n", i); else if (kind == 1) snprintf(t, 80, "(L %d succ %d)\n", i, a); else if (kind < 4) snprintf(t, 80, "(L %d %s %d %d)\n", i, kind == 2 ? "max" : "imax", a, b); else snprintf(t, 80, "(L %d param ", i);
  o.s += t; if (kind == 4) o.s += str_[a] + ")\n"; o.lk[k] = i; return i; }
static int outLv(Out &o, int l) {
  auto it = o.ofLv.find(l); if (it != o.ofLv.end()) return it->second; vector<int> v = lv[l]; int r = -1;
  auto num_ = [&](int k) { int x = outL(o, 0, 0, 0); while (k--) x = outL(o, 1, x, 0); return x; };
  if (v.size() == 1 || v[0]) r = num_(v[0]);
  for (size_t i = 1; i < v.size(); i += 2) { int x; Atom a = atoms[v[i]]; if (a.a < 0) x = outL(o, 4, atomName.at(v[i]), 0); else { int p = outLv(o, a.a); x = outL(o, 3, p, outLv(o, a.b)); } for (int k = v[i + 1]; k--;) x = outL(o, 1, x, 0); r = r < 0 ? x : outL(o, 2, r, x); }
  o.ofLv[l] = r; return r;
}

int main(int argc, char **argv) {
  if (argc < 3) die("merge LIST OUT.tsv [options]"); vector<string> only; string roots, keep, write;
  for (int i = 3; i < argc; i++) { string a = argv[i]; if (a == "-only") { string s = argv[++i]; size_t p; while ((p = s.find(',')) != string::npos) only.push_back(s.substr(0, p)), s = s.substr(p + 1); only.push_back(s); } else if (a == "-roots") roots = argv[++i]; else if (a == "-keep") keep = argv[++i]; else if (a == "-write") write = argv[++i]; else if (a == "-one") one = true; else if (a == "-nophantom") phantom = false; else die("option " + a); }
  num(0); FILE *f = fopen(argv[1], "rb"); if (!f) die("no list"); char b[4096]; vector<string> files; while (fgets(b, 4096, f)) { string s = b; while (!s.empty() && (s.back() == '\n' || s.back() == '\r')) s.pop_back(); if (s.compare(0, 8, "trusted ") == 0) s = s.substr(8); if (!s.empty()) files.push_back(s); } fclose(f);
  mods.reserve(files.size());
  for (auto &s : files) { string n = s.substr(s.find_last_of("/\\") + 1); n = n.substr(0, n.size() - 5); bool o = only.empty(); for (auto &x : only) if (!n.compare(0, x.size(), x)) o = true; load(s, o); mods.back().name = n; }
  auto names = [&](const string &fn) { unordered_set<int> r; if (fn.empty()) return r; FILE *f = fopen(fn.c_str(), "rb"); if (!f) die("no " + fn); char b[8192]; while (fgets(b, 8192, f)) { string s = b; while (!s.empty() && (s.back() == '\n' || s.back() == '\r')) s.pop_back(); string q = "\""; for (char c : s) { if (c == '"' || c == '\\') q += '\\'; q += c; } q += '"'; auto it = sid.find(q); if (it != sid.end()) r.insert(it->second); } fclose(f); return r; };
  unordered_set<int> R = names(roots), K = names(keep);
  for (int r : R) if (!declOf.count(r)) die("no declaration " + str_[r] + ", named in " + roots);
  if (!roots.empty() && R.empty()) die("no declaration of the modules is named in " + roots);
  size_t ne = 0, nl = 0; for (auto &m : mods) ne += m.e.size(), nl += m.l.size(); fprintf(stderr, "%d modules, %d declarations, %zu terms, %zu levels\n", (int)mods.size(), (int)ds.size(), ne, nl);
  for (auto &d : ds) { if (K.count(d.name)) d.fixed = true; }
  // families: constructors and true recursors follow their type; an equation of an implemented recursor follows the recursor
  vector<vector<int>> fam(ds.size()); int nIota = 0, late = 0, noDecl = 0;
  for (int i = 0; i < (int)ds.size(); i++) { Decl &d = ds[i]; int o = -1;
    if (d.kind == CTOR) o = declOf.at(d.fam);
    else if (d.kind == REC) { string n = str_[d.name]; size_t p = n.rfind(".rec"); if (p == string::npos) die("recursor " + n); auto it = sid.find(n.substr(0, p) + "\""); if (it == sid.end() || !declOf.count(it->second)) die("type of " + n); o = declOf[it->second]; }
    else if (d.kind == THM && str_[d.name].compare(0, 14, "\"ImplAux.Iota.") == 0) { // the head of the left side
      const Mod &m = mods[d.mod]; int t = d.type; while (m.e[t].kind == PI) t = m.e[t].b; vector<int> as; while (m.e[t].kind == APP) as.push_back(m.e[t].b), t = m.e[t].a;
      if (as.size() >= 2 && m.e[t].kind == CONST) { int h = as[as.size() == 3 ? 1 : 0]; while (m.e[h].kind == APP) h = m.e[h].a; if (m.e[h].kind == CONST) { auto it = declOf.find(m.e[h].a); if (it != declOf.end()) { const E &c = m.e[h]; bool ok = true; unordered_map<int, int> at; for (size_t p = 0; p < d.ps.size(); p++) at[d.ps[p]] = (int)p; vector<int> fr(d.ps.size(), -1); for (int j = 0; j < c.c; j++) { const L &l = m.l[m.ls[c.b + j]]; if (l.kind != 4) { ok = false; break; } fr[at.at(l.a)] = j; } for (int x : fr) if (x < 0) ok = false; if (ok) { o = it->second; d.fromFam = fr; nIota++; } else fprintf(stderr, "equation at special levels: %s\n", str_[d.name].c_str()); } } }
    }
    if (o >= 0) { d.fam = o; fam[o].push_back(i); } else d.fam = -1; }
  fprintf(stderr, "%d equations of recursors\n", nIota);
  // a member is reached with its owner, so the owner's users must all be done: owners in order from the last; members' own uses are counted there too
  struct Sum { long long decls = 0, before = 0, after = 0, occB = 0, occA = 0; }; Sum tot, own;
  auto push = [&](int i) { Decl &d = ds[i]; const Mod &m = mods[d.mod]; env.clear(); for (size_t p = 0; p < d.ps.size(); p++) env[d.ps[p]] = d.sigma[p]; lStamp++;
    vector<int> t = d.terms; if (d.kind == REC) { const char *p = d.rest.c_str(); string r = d.rest; size_t q = r.find("(("); if (q != string::npos) { p = r.c_str() + q + 1; while (*p == '(' || *p == ' ') { if (*p == ' ') { p++; continue; } p++; parseStr(p); parseInt(p); t.push_back(parseInt(p)); while (*p == ')') { p++; break; } } } }
    d.terms = t;
    walk(m, t, [&](int, const E &x) { if (x.kind != CONST) return; auto it = declOf.find(x.a); if (it == declOf.end()) { noDecl++; return; } int j = it->second; if (j == i) return; Decl &c = ds[j]; vector<int> v(x.c); for (int k = 0; k < x.c; k++) v[k] = level(m, m.ls[x.b + k]);
      int o = c.fam; if (o >= 0 && c.kind != THM) { if (o == d.fam || o == i) return; vector<int> w(v.begin() + (c.kind == REC ? x.c - (int)ds[o].ps.size() : 0), v.end()); if (o > i) late++; if (!ds[o].fixed) use(ds[o], w); else ds[o].uses++; return; }
      if (d.fam == j) return; if (j > i) { late++; if (late < 10) fprintf(stderr, "late: %s uses %s\n", str_[d.name].c_str(), str_[c.name].c_str()); }
      if (!c.fixed) use(c, v); else c.uses++; }); };
  // order: an owner is closed when it is reached from the end; members come after it in the files, so their uses must be pushed when? after the owner is closed.
  // A member's own terms are walked right after the owner is closed (they use only earlier declarations).
  vector<char> done(ds.size(), 0); int unusedN = 0;
  for (int i = (int)ds.size() - 1; i >= 0; i--) { Decl &d = ds[i]; if (d.fam >= 0) continue; bool root = R.count(d.name); if (!d.used && !root && !d.fixed) unusedN++; close(d, root); push(i); done[i] = 1;
    for (int j : fam[i]) { Decl &c = ds[j]; size_t n = c.ps.size(); c.sigma.assign(n, -1);
      if (d.fixed) { c.fixed = true; close(c, false); }
      else if (c.kind == THM) { for (size_t p = 0; p < n; p++) { int s = c.fromFam[p]; c.sigma[p] = d.sigma[s]; if (find(d.gens.begin(), d.gens.end(), s) != d.gens.end()) c.gens.push_back((int)p); } }
      else { size_t k = n - d.ps.size(); for (size_t p = 0; p < k; p++) { c.sigma[p] = atomLv(newParam()); c.gens.push_back((int)p); } for (size_t p = k; p < n; p++) c.sigma[p] = d.sigma[p - k]; for (int g : d.gens) c.gens.push_back(g + (int)k); }
      push(j); done[j] = 1; } }
  fprintf(stderr, "uses before their declaration: %d; constants without one: %d; declarations nothing uses: %d; %zu levels\n", late, noDecl, unusedN, lv.size());
  if (late) die("the list is not in checking order");
  FILE *t = fopen(argv[2], "wb"); fprintf(t, "module\tname\tkind\tbefore\tafter\tuses\n");
  for (auto &d : ds) { const Mod &m = mods[d.mod]; fprintf(t, "%s\t%s\t%s\t%d\t%d\t%d\n", m.name.c_str(), str_[d.name].c_str(), kindName[d.kind], (int)d.ps.size(), (int)d.gens.size(), d.uses); tot.decls++; tot.before += d.ps.size(); tot.after += d.gens.size(); if (m.only) own.decls++, own.before += d.ps.size(), own.after += d.gens.size(); }
  fclose(t); printf("all: %lld declarations, %lld parameters before, %lld after\nchanged modules: %lld, %lld, %lld\n", tot.decls, tot.before, tot.after, own.decls, own.before, own.after);
  if (write.empty()) return 0;
  FILE *ls = fopen((write + "/list").c_str(), "wb"); if (!ls) die("no folder " + write); size_t bytesB = 0, bytesA = 0, neA = 0;
  for (auto &m : mods) { if (!m.only) { fprintf(ls, "%s\n", m.file.c_str()); bytesB += 0; continue; }
    Out o; o.s = "(\n"; vector<int> en; vector<u32> es(m.e.size(), 0); en.assign(m.e.size(), -1); u32 st = 0; atomName.clear();
    for (int i : m.decls) { Decl &d = ds[i]; env.clear(); for (size_t p = 0; p < d.ps.size(); p++) env[d.ps[p]] = d.sigma[p]; lStamp++; st++; o.ofLv.clear(); atomName.clear();
      for (int g : d.gens) atomName[lv[d.sigma[g]][1]] = d.ps[g];
      for (int r : d.terms) { vector<int> stk{r}; while (!stk.empty()) { int q = stk.back(); if (es[q] == st) { stk.pop_back(); continue; } const E &x = m.e[q]; int ch[3], nc = 0; if (x.kind == APP || x.kind == LAM || x.kind == PI) ch[0] = x.a, ch[1] = x.b, nc = 2; else if (x.kind == LET) ch[0] = x.a, ch[1] = x.b, ch[2] = x.c, nc = 3; else if (x.kind == PROJ) ch[0] = x.b, nc = 1;
          bool ready = true; for (int c = nc; c--;) if (es[ch[c]] != st) stk.push_back(ch[c]), ready = false; if (!ready) continue; stk.pop_back();
          vector<int> k{x.kind}; if (x.kind == SORT) k.push_back(outLv(o, level(m, x.a)));
          else if (x.kind == CONST) { k.push_back(x.a); auto it = declOf.find(x.a); if (it == declOf.end()) for (int c = 0; c < x.c; c++) k.push_back(outLv(o, level(m, m.ls[x.b + c]))); else for (int g : ds[it->second].gens) k.push_back(outLv(o, level(m, m.ls[x.b + g]))); }
          else if (x.kind == BVAR || x.kind == LIT) k.push_back(x.a); else { if (x.kind == PROJ) k.push_back(x.a), k.push_back(x.c); for (int c = 0; c < nc; c++) k.push_back(en[ch[c]]); if (x.kind == LET) k.push_back(x.d); }
          auto it = o.ek.find(k); if (it != o.ek.end()) en[q] = it->second; else { int id = o.ne++; en[q] = id; o.ek[k] = id; o.s += "(E " + to_string(id) + " ";
            switch (x.kind) { case SORT: o.s += "sort " + to_string(k[1]); break; case CONST: o.s += "const " + str_[x.a] + " ("; for (size_t c = 2; c < k.size(); c++) { if (c > 2) o.s += ' '; o.s += to_string(k[c]); } o.s += ')'; break;
              case APP: case LAM: case PI: o.s += (x.kind == APP ? "app " : x.kind == LAM ? "lam " : "pi ") + to_string(k[1]) + " " + to_string(k[2]); break;
              case LET: o.s += "let " + to_string(k[1]) + " " + to_string(k[2]) + " " + to_string(k[3]) + " " + str_[x.d]; break; case PROJ: o.s += "proj " + str_[x.a] + " " + to_string(x.c) + " " + to_string(k[3]); break; default: o.s += str_[x.a]; }
            o.s += ")\n"; }
          es[q] = st; } }
      o.s += string("(") + kindName[d.kind] + " " + str_[d.name] + " ("; for (size_t g = 0; g < d.gens.size(); g++) { if (g) o.s += ' '; o.s += str_[d.ps[d.gens[g]]]; } o.s += ")";
      // the rest of the line with its terms' new numbers
      const char *p = d.rest.c_str();
      { parseInt(p); o.s += " " + to_string(en[d.terms[0]]); if (d.kind <= OPAQUE) { parseInt(p); o.s += " " + to_string(en[d.terms[1]]); }
        if (d.kind != REC) o.s += p; else { const char *q = strstr(p, "(("); if (!q) o.s += p; else { o.s.append(p, q + 1 - p); p = q + 1; size_t k = 1; while (*p == '(' || *p == ' ') { if (*p == ' ') { o.s += *p++; continue; } p++; string cn = parseStr(p); int nf = parseInt(p); parseInt(p); o.s += "(" + cn + " " + to_string(nf) + " " + to_string(en[d.terms[k++]]) + ")"; if (*p == ')') p++; } o.s += p; } } }
      o.s += "\n"; }
    for (auto &x : m.other) if (x[0] != '(' || x.size() > 1) o.s += x + "\n"; o.s += ")\n"; string fn = write + "/" + m.name + ".sexp"; FILE *w = fopen(fn.c_str(), "wb"); fwrite(o.s.data(), 1, o.s.size(), w); fclose(w); fprintf(ls, "%s\n", fn.c_str()); bytesA += o.s.size(); neA += o.ne; }
  fclose(ls); size_t neB = 0; for (auto &m : mods) if (m.only) neB += m.e.size(); for (auto &m : mods) if (m.only) { FILE *g = fopen(m.file.c_str(), "rb"); fseek(g, 0, SEEK_END); bytesB += ftell(g); fclose(g); }
  printf("written: %zu bytes before, %zu after; %zu terms before, %zu after\n", bytesB, bytesA, neB, neA);
}
