/* The driver (main.sml): checks a list of module files in order, in one environment. */
#include "expounder.h"
#include "ndjson.h"

static const char *envs(const char *v, const char *d) { const char *s = getenv(v); return s ? s : d; }
static long envl(const char *v, long d) { const char *s = getenv(v); return s ? strtol(s, NULL, 10) : d; }

/* SML's Real.toString */
static void realStr(char *buf, size_t n, double x) {
  char t[64]; snprintf(t, sizeof t, "%.12g", x);
  char o[64]; size_t k = 0;
  bool hasDot = strchr(t, '.') || strchr(t, 'e');
  for (char *p = t; *p && k < sizeof o - 1; p++) {
    if (*p == '-') o[k++] = '~';
    else if (*p == 'e') { o[k++] = 'E'; if (p[1] == '+') p++; }
    else o[k++] = *p;
  }
  o[k] = 0;
  if (!hasDot) snprintf(buf, n, "%s.0", o); else snprintf(buf, n, "%s", o);
}
static double memMB(void) { extern size_t g_scratch_bytes, g_map_bytes, g_derivation_bytes; if (getenv("EXPOUND_MEMDEBUG")) printf("[mem] terms+fvs %.0f MB, permanent %.0f MB, scratch %.0f MB, maps %.0f MB, derivation %.0f MB, ids %.1f%%\n", term_bytes() / 1048576.0, g_palloc_bytes / 1048576.0, g_scratch_bytes / 1048576.0, g_map_bytes / 1048576.0, g_derivation_bytes / 1048576.0, 100 * term_idsUsed()); return (term_bytes() + g_palloc_bytes + g_scratch_bytes + g_map_bytes + g_derivation_bytes) / 1048576.0; }

/* The settings were MLCHECK_... until the program was renamed. One still set under its old name would
   be ignored and the run be a different one than asked for, so it stops the run. */
static void refuseOldSettings(void) {
#ifdef _WIN32
  char **e = _environ;
#else
  extern char **environ; char **e = environ;
#endif
  int n = 0;
  for (; e && *e; e++) {
    if (strncmp(*e, "MLCHECK_", 8) != 0) continue;
    const char *v = *e + 8, *end = strchr(v, '='); if (!end) continue;
    fprintf(stderr, "expounder: MLCHECK_%.*s is an old name, use EXPOUND_", (int)(end - v), v);
    /* CERT as a word of the name is DERIVATION now */
    while (v < end) {
      const char *w = v; while (w < end && *w != '_') w++;
      if (w - v == 4 && strncmp(v, "CERT", 4) == 0) fputs("DERIVATION", stderr); else fwrite(v, 1, (size_t)(w - v), stderr);
      if (w < end) { fputc('_', stderr); w++; }
      v = w;
    }
    fputc('\n', stderr); n++;
  }
  if (n) exit(2);
}

/* sample.c, linked into development builds only */
extern void sample_start(void) __attribute__((weak));
extern void sample_module(const char *m) __attribute__((weak));

/* a module's end: its line, its results to the results file */
static FILE *outS; static long tot[5]; static int doneCount = 0, unread = 0; static bool stopped = false;
static void finishModule(const char *m, double dt) {
  long ok = 0, fl = 0, to = 0, tr = 0, np = 0;
  for (int k = 0; k < g_nresults; k++) switch (g_results[k].kind) {
    case O_OK: ok++; break; case O_FAILED: fl++; break; case O_TIMEDOUT: to++; break;
    case O_TRUSTED: tr++; break; case O_NOPROOF: np++; break; default: break;
  }
  tot[0] += ok; tot[1] += fl; tot[2] += to; tot[3] += tr; tot[4] += np;
  printf("%s: %d decls, %ld ok, %ld fail, %ld timeout, %ld trusted, %ld by statement only; %.2f s; nodes perm %llu env-cache %llu temp %llu; heap %.0f MB\n",
         m, g_nresults, ok, fl, to, tr, np, dt, (unsigned long long)permCount(), (unsigned long long)envGenCount(),
         (unsigned long long)tempCount(), memMB());
  char rs[64]; realStr(rs, sizeof rs, dt);
  fprintf(outS, "M\t%s\t%d\t%ld\t%ld\t%ld\t%ld\t%ld\t%s\n", m, g_nresults, ok, fl, to, tr, np, rs);
  for (int k = 0; k < g_nresults; k++) {
    Result *r = &g_results[k];
    realStr(rs, sizeof rs, r->secs);
    if (r->kind == O_OK) { if (r->secs > 1.0) fprintf(outS, "S\t%s\t%s\t%s\n", m, r->name, rs); }
    else if (r->kind == O_FAILED) {
      for (char *p = r->msg; *p; p++) if (*p == '\n' || *p == '\t') *p = ' ';
      fprintf(outS, "F\t%s\t%s\t%s\t%s\n", m, r->name, rs, r->msg);
    } else if (r->kind == O_TIMEDOUT) fprintf(outS, "T\t%s\t%s\t%s\n", m, r->name, rs);
    free(r->name); free(r->msg);
  }
  g_nresults = 0;
  fflush(outS); fflush(stdout);
  doneCount++;
}
/* EXPOUND_OVERLAP: the module's end once its proofs are merged (dt: the main thread's time) */
typedef struct { char m[4096]; double dt; } ModEnd;
static void finishCb(void *arg) { ModEnd *e = arg; finishModule(e->m, e->dt); free(e); }

/* a line of the list that names a whole export of Lean becomes one line for each of its modules */
static char **lines = NULL; static int nl = 0, cl = 0;
static void addLine(const char *s) {
  if (nl == cl) { cl = cl ? 2 * cl : 64; lines = xrealloc(lines, cl * sizeof(char *)); }
  lines[nl++] = xstrdup(s);
}
static void addLines(const char *s) {
  const char *path = strncmp(s, "statements ", 11) == 0 ? s + 11 : strncmp(s, "trusted ", 8) == 0 ? s + 8 : s;
  if (!nd_isPath(path) || strchr(path, '#')) { addLine(s); return; }
  Nd *d = nd_open(path); Str b;
  for (int k = 0; k < d->nmods; k++) { str_init(&b); str_addf(&b, "%s#%s", s, d->mods[k].name); addLine(b.s); str_free(&b); }
}

/* EXPOUND_DERIVATION_DIR: <dir>/sources.sha256, the export and the level file that the derivations are made from, as sha256sum
   writes them. A line that is not there yet is added: a folder can have derivations of several runs */
static void sourceLine(const char *dir, const char *sha, const char *path) {
  const char *b = path + strlen(path); while (b > path && b[-1] != '/' && b[-1] != '\\') b--;
  char f[4200], l[4200], x[4200]; snprintf(f, sizeof f, "%s/sources.sha256", dir); snprintf(l, sizeof l, "%s *%s\n", sha, b);
  FILE *in = fopen(f, "rb"); bool there = false;
  if (in) { while (!there && fgets(x, sizeof x, in)) there = strcmp(x, l) == 0; fclose(in); }
  if (there) return;
  FILE *o = fopen(f, "ab"); bool ok = o && fputs(l, o) >= 0; if (o && fclose(o) != 0) ok = false;
  if (!ok) fatal("cannot write %s", f);
}
static void sources(const char *dir, const char *path) {
  static Nd *last = NULL; Nd *d = nd_open(path); if (d == last) return;
  last = d; sourceLine(dir, d->sha, d->path);
  const char *lv = getenv("EXPOUND_LEVELS"); char sha[65]; if (!lv) return;
  if (!nd_fileSha(lv, sha)) fatal("cannot read %s", lv);
  sourceLine(dir, sha, lv);
}

int main(int argc, char **argv) {
  refuseOldSettings();
  if (sample_start) sample_start();
  char here; g_stack_base = &here;
  /* expounder --index x.deriv: the index of a finished derivation (index.c) */
  if (argc > 2 && strcmp(argv[1], "--index") == 0) { extern int derivation_index(const char *); return derivation_index(argv[2]); }
  /* expounder --modes: the names for EXPOUND_MODE, with the rule and version that a derivation says (shared/mode.c) */
  if (argc > 1 && strcmp(argv[1], "--modes") == 0) { mode_list(); return 0; }
  /* expounder --text x.deriv [out]: a binary derivation as text */
  if (argc > 2 && strcmp(argv[1], "--text") == 0) { extern int derivation_to_text(const char *, const char *); return derivation_to_text(argv[2], argc > 3 ? argv[3] : NULL); }
  /* expounder --post outdir list ...: finished derivations reorganized, without checking (post.c) */
  if (argc > 1 && strcmp(argv[1], "--post") == 0) { extern int derivation_postMain(int, char **); return derivation_postMain(argc - 2, argv + 2); }
  /* expounder --check x.ndjson: 0 if Lean's export is accepted, 1 if a declaration is rejected, 2 if the
     answer is not known (a limit, a file that is not read), as the Lean Kernel Arena asks */
  bool check = argc > 2 && strcmp(argv[1], "--check") == 0; if (check) argv++, argc--;
  bool keys = argc > 3 && strcmp(argv[1], "--modules") == 0; if (keys) argv++, argc--;
  mode_get();   /* a wrong EXPOUND_MODE stops the run here */
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  memset(&cfg, 0, sizeof cfg);
  const char *list = argc > 1 ? argv[1] : envs("EXPOUND_LIST", "files.txt");
  cfg.declTime = (double)envl("EXPOUND_DECL_SECONDS", 30);
  cfg.tempLimit = envl("EXPOUND_TEMP_LIMIT", 1000000);
  cfg.keepTerms = strcmp(envs("EXPOUND_KEEP_TERMS", "1"), "0") != 0;
  cfg.verbose = strcmp(envs("EXPOUND_VERBOSE", "0"), "1") == 0;
  const char *outPath = envs("EXPOUND_OUT", "results.tsv");
  cfg.instArgsSameFvs = strcmp(envs("EXPOUND_INST_ARGS", "fvs"), "all") != 0;
  cfg.cheapBeta = strcmp(envs("EXPOUND_CHEAP_BETA", "1"), "0") != 0;
  /* small closed arithmetic unfolded by definitions in a derivation: from before the replay had
     the literal rule (nat); 0 (the default) computes wherever that rule can be used */
  cfg.derivationNatUnfold = envl("EXPOUND_DERIVATION_NAT_UNFOLD", 0);
  cfg.nodeLimit = envl("EXPOUND_NODE_LIMIT", 6000000);
  /* a worker's: it reads none of the environment tier's caches of reductions (their facts are
     the main thread's), so it makes more nodes for the same proof */
  cfg.workerNodeLimit = envl("EXPOUND_WORKER_NODE_LIMIT", 2 * cfg.nodeLimit);
  /* a worker's proof stopped at the node or the time limit is checked again alone with these (0:
     it is not): a few proofs take ten times the conversions with a derivation, since every
     step's arguments are typed in it, and a busy machine makes others late. The limits above
     stay small, so that a search that does not end is seen early */
  cfg.againTime = (double)envl("EXPOUND_AGAIN_SECONDS", 300);
  cfg.againNodeLimit = envl("EXPOUND_AGAIN_NODE_LIMIT", getenv("EXPOUND_DERIVATION_DIR") ? 100000000 : 0);
  /* a worker frees its facts, caches and nodes after a proof when they take more than this */
  cfg.workerResetBytes = (size_t)envl("EXPOUND_WORKER_RESET_MB", 512) * 1048576;
  cfg.envCacheLimit = envl("EXPOUND_ENV_CACHE_LIMIT", 2000000);
  cfg.errDepth = (int)envl("EXPOUND_ERR_DEPTH", 6);
  cfg.abbrevArgs = strcmp(envs("EXPOUND_ABBREV_ARGS", ""), "1") == 0;
  cfg.inheritTypes = strcmp(envs("EXPOUND_INHERIT_TYPES", "1"), "0") != 0;
  const char *ar = envs("EXPOUND_ARGS_RULE", "near");
  cfg.argsRule = strcmp(ar, "lean") == 0 ? 1 : strcmp(ar, "all") == 0 ? 2 : strcmp(ar, "table") == 0 ? 0 : 3;
  cfg.stackLimit = (size_t)envl("EXPOUND_STACK_MB", 1536) * 1048576;
  cfg.heapLimit = (size_t)envl("EXPOUND_HEAP_MB", 12288) * 1048576;
  /* above this share of the heap limit, a worker frees its own after each proof, and no worker
     starts a proof while another is running */
  cfg.heapGate = cfg.heapLimit / 100 * (size_t)envl("EXPOUND_HEAP_GATE_PCT", 60);
  level_init(); term_init(); tc_init();
  mkSort(lv_zero);   /* node 0, as Derivation.dummy in the SML version */
  const char *classes = getenv("EXPOUND_CLASSES");
  if (classes) {
    FILE *in = fopen(classes, "rb"); int n = 0; char line[4096];
    if (in) {
      while (fgets(line, sizeof line, in)) {
        size_t k = strlen(line); while (k && (line[k - 1] == '\n' || line[k - 1] == '\r')) line[--k] = 0;
        if (k) { im_update(&tc_classes, (uint64_t)name_intern(line), 1); n++; }
      }
      fclose(in);
    }
    printf("classes: %d from %s\n", n, classes);
  }
  /* expounder --modules x.ndjson out: what each module says and uses (nd_moduleKeys), with EXPOUND_LEVELS and EXPOUND_NEEDED */
  if (keys) {
    extern bool onlyWanted(const char *kind, const char *name); char part[4200]; snprintf(part, sizeof part, "%.4000s.part", argv[2]); FILE *out = fopen(part, "wb"); Handler hk;
    if (!out) { printf("cannot write %s\n", part); return 2; }
    if (TRY(hk)) { nd_moduleKeys(argv[1], out, onlyWanted); try_pop(&hk); } else { printf("uncaught exception: %s\n", g_exmsg ? g_exmsg : ""); return 2; }
    bool ok = !ferror(out); if (fclose(out) != 0) ok = false; remove(argv[2]); return ok && rename(part, argv[2]) == 0 ? 0 : 2;
  }
  const char *derivationPath = getenv("EXPOUND_DERIVATION");
  { extern bool g_ctrace; g_ctrace = strcmp(envs("EXPOUND_CTRACE", ""), "1") == 0; }
  if (derivationPath) derivation_open(derivationPath);
  /* with EXPOUND_DERIVATION_DIR, derivations are on from the start (trusted modules before the first
     checked one load as they do in a run that writes derivations), the first one nowhere */
  else if (getenv("EXPOUND_DERIVATION_DIR")) derivation_open("NUL");
  if (getenv("EXPOUND_DERIVATION_DIR")) nd_shaOn();

  /* the list */
  char buf[8192]; FILE *lf = NULL; Handler hl;
  if (TRY(hl)) {
  if (nd_isPath(list)) addLines(list);
  else {
  lf = fopen(list, "rb");
  if (!lf) { printf("uncaught exception: cannot read %s\n", list); return check || getenv("EXPOUND_LEVELS_OUT") || getenv("EXPOUND_STOP_UNREAD") ? 2 : 0; }
  while (fgets(buf, sizeof buf, lf)) {
    size_t k = 0; char clean[8192];
    for (char *p = buf; *p; p++) if (*p != '\n' && *p != '\r') clean[k++] = *p;
    clean[k] = 0;
    if (!k) continue;
    addLines(clean);
  }
  fclose(lf);
  }
  if (nd_theorems()) for (int k = 0; k < nl; k++) {
    const char *s = strncmp(lines[k], "statements ", 11) == 0 ? lines[k] + 11 : strncmp(lines[k], "trusted ", 8) == 0 ? lines[k] + 8 : lines[k];
    if (!nd_isPath(s)) raise_fail("EXPOUND_THEOREMS is for exports of Lean: the list has another file");
    Nd *d = nd_open(s); if (d->ndecls) nd_need(d, 0);
  }
  extern bool onlyNamed(const char *); Nd *fits = NULL;
  if (getenv("EXPOUND_LEVELS")) for (int k = 0; k < nl; k++) {
    const char *s = strncmp(lines[k], "statements ", 11) == 0 ? lines[k] + 11 : strncmp(lines[k], "trusted ", 8) == 0 ? lines[k] + 8 : lines[k];
    if (!nd_isPath(s)) continue;
    Nd *d = nd_open(s); if (d != fits) nd_fits(d, getenv("EXPOUND_IMPLEMENTATIONS") != NULL, onlyNamed);
    fits = d;
  }
  try_pop(&hl);
  } else { printf("uncaught exception: %s\n", g_exmsg ? g_exmsg : "Fail"); return 2; }
  outS = fopen(outPath, "w");
  if (!outS) { printf("uncaught exception: cannot write %s\n", outPath); return check || getenv("EXPOUND_LEVELS_OUT") || getenv("EXPOUND_STOP_UNREAD") ? 2 : 0; }
  extern bool hash_close(bool); extern void hash_left(const char *, const char *); bool written = true;
  double t0 = now_sec();
  const char *budgetS = getenv("EXPOUND_BUDGET");
  double budget = budgetS ? strtod(budgetS, NULL) : -1;
  Handler h;
  if (TRY(h)) {
    /* EXPOUND_OVERLAP=<n>: the main thread goes on with the next modules while the workers
       check a module's proofs, at most n modules waiting for theirs */
    int ovDepth = (int)envl("EXPOUND_OVERLAP", 0);
    g_overlap = ovDepth > 0 && par_threads() > 1;
    /* EXPOUND_OVERLAP_HEAP_MB: no new module while the heap is over it (default half the heap limit) */
    size_t ovHeap = (size_t)envl("EXPOUND_OVERLAP_HEAP_MB", (long)(cfg.heapLimit / 2 / 1048576)) * 1048576;
    for (int li = 0; li < nl; li++) {
      if (g_overlap) { overlap_wait(ovDepth); overlap_waitHeap(ovHeap); }
      if (budget >= 0 && now_sec() - t0 > budget) break;
      const char *line = lines[li];
      /* EXPOUND_IDS_AGAIN_PCT: past this share of the node ids (or of the fresh variables) the
         numbering starts again, what was not permanent being gone */
      {
        static double at = -1; if (at < 0) at = atof(envs("EXPOUND_IDS_AGAIN_PCT", "50")) / 100;
        static double last = 0;   /* 1: cannot (the facts are kept over modules) */
        if (term_idsUsed() - last > at) {
          extern bool checker_idsAgain(void);
          if (g_overlap) overlap_wait(0);
          if (!checker_idsAgain()) last = 1;
        }
      }
      /* EXPOUND_HEAP_STOP_MB=<n>: no module to check is begun once the heap is past n MB (past
         the heap limit every later declaration would time out);
         the run ends, and its caller goes on from that module in a new process */
      {
        static long stopMB = -2; if (stopMB == -2) { const char *e = getenv("EXPOUND_HEAP_STOP_MB"); stopMB = e ? atol(e) : -1; }
        /* with overlap, the heap includes the waiting modules' proofs: measured again once they end */
        if (stopMB > 0 && g_overlap && strncmp(line, "trusted ", 8) != 0 && memMB() > (double)stopMB) overlap_wait(0);
        if (stopMB > 0 && strncmp(line, "trusted ", 8) != 0 && memMB() > (double)stopMB) {
          printf("stopping before %s: heap %.0f MB\n", line, memMB());
          break;
        }
        /* EXPOUND_HEAP_GROW_MB=<n>: the same, once the modules checked so far have added n MB
           (what each checked module adds, not the trusted modules between them: those grow along
           the chain and are the environment, not what a run's checking leaves behind) */
        static long growMB = -2; static double lastMB = -1, grownMB = 0; static bool lastChecked = false;
        if (growMB == -2) { const char *e = getenv("EXPOUND_HEAP_GROW_MB"); growMB = e ? atol(e) : -1; }
        if (growMB > 0) {
          double now = memMB();
          if (lastChecked) grownMB += now - lastMB;
          lastMB = now; lastChecked = strncmp(line, "trusted ", 8) != 0;
          if (lastChecked && grownMB > (double)growMB && g_overlap) {
            overlap_wait(0);
            double n2 = memMB(); grownMB += n2 - now; lastMB = now = n2;
          }
          if (lastChecked && grownMB > (double)growMB) {
            printf("stopping before %s: heap %.0f MB, %.0f MB added by the modules checked\n", line, now, grownMB);
            break;
          }
        }
      }
      /* "statements <path>": theorems by their statements; "trusted <path>": every declaration
         added unchecked, nothing of it in the derivation (a part's earlier parts) */
      extern bool g_trustModule;
      bool skip = strncmp(line, "statements ", 11) == 0;
      bool trust = strncmp(line, "trusted ", 8) == 0;
      const char *path = skip ? line + 11 : trust ? line + 8 : line;
      cfg.skipProofs = skip;
      g_trustModule = trust;
      const char *b = path + strlen(path);
      while (b > path && b[-1] != '/' && b[-1] != '\\') b--;
      char m[4096]; snprintf(m, sizeof m, "%s", b);
      size_t ml = strlen(m); if (ml > 5 && strcmp(m + ml - 5, ".sexp") == 0) m[ml - 5] = 0;
      if (nd_isPath(path)) { const char *h = strrchr(path, '#'); if (h) snprintf(m, sizeof m, "%s", h + 1); else if (ml > 7) m[ml - 7] = 0; }
      if (sample_module) sample_module(m);
      /* EXPOUND_DERIVATION_DIR=<dir>: a derivation for each module checked, <dir>/<module>.deriv */
      const char *derivationDir = getenv("EXPOUND_DERIVATION_DIR");
      /* a trusted module is loaded with the derivation off: nothing of it is written, and the
         facts its inductive types made would only fill the memory (in a run over a long chain of
         trusted modules, most of it). What a later module needs of it is made then (with
         EXPOUND_DERIVATION_FORGET, a type known from before gets its fact when one is asked for).
         EXPOUND_TRUST_DERIVATION=1: derivation on, as before */
      static int trustDerivation = -1; if (trustDerivation < 0) trustDerivation = getenv("EXPOUND_TRUST_DERIVATION") ? 1 : 0;
      if (derivationDir && trust && !trustDerivation) derivation_on = false;
      if (derivationDir && !trust) {
        char cp[4200]; snprintf(cp, sizeof cp, "%s/%s.deriv", derivationDir, m);
        derivation_on = true;
        derivation_switch(cp);
      }
      if (skip) strncat(m, " [statements only]", sizeof m - strlen(m) - 1);
      g_nresults = 0;
      double t1 = now_sec();
      Handler hm;
      if (TRY(hm)) { load_module(path, m); if (derivationDir && !trust && nd_isPath(path)) sources(derivationDir, path); try_pop(&hm); }
      else {
        unread++;
        if (g_ex == EX_FAIL) printf("  module %s: reader failure %s\n", m, g_exmsg ? g_exmsg : "");
        else if (g_ex == EX_FAIL + 100) printf("  module %s: cannot read\n", m);
        else rethrow();
        hash_left(m, g_exmsg ? g_exmsg : "cannot read");
        if (getenv("EXPOUND_STOP_UNREAD")) { stopped = true; char s[4200]; snprintf(s, sizeof s, "stopped at the first module that cannot be read: %s", path); raise_fail(s); }
      }
      if (!trust) hash_left(m, "its line in the list does not begin with \"trusted\"");
      double dt = now_sec() - t1;
      /* a checked module's derivation closed and, with EXPOUND_DERIVATION_FORGET, its facts and nodes
         freed now, not at the next checked module: the heap counted below is what it leaves */
      if (derivationDir && !trust && getenv("EXPOUND_DERIVATION_FORGET")) derivation_switch("NUL");
      if (g_overlap) { ModEnd *e = xmalloc(sizeof *e); snprintf(e->m, sizeof e->m, "%s", m); e->dt = dt; overlap_moduleEnd(finishCb, e); }
      else finishModule(m, dt);
    }
    if (g_overlap) overlap_wait(0);
    const char *prog = getenv("EXPOUND_PROGRESS");
    if (prog) { FILE *p = fopen(prog, "wb"); if (p) { fprintf(p, "%d\n", doneCount); fclose(p); } }
    stage_finish();
    double dt = now_sec() - t0;
    if (g_overlap) printf("overlap: modules finished early for the heap gate %ld times\n", g_ovHeapWaits);
    printf("TOTAL: %d modules; %ld ok, %ld fail, %ld timeout, %ld trusted, %ld by statement only; %.1f s; proof tier dropped %ld times, environment caches %ld times; timeouts at the stack limit: %ld, at the node limit: %ld, for a too large Nat: %ld, at the heap limit: %ld (full GCs for the heap check: 0); failures checked again with empty caches: %ld then ok, %ld again failed; nodes made %llu, constructions that found the node %llu\n",
           doneCount, tot[0], tot[1], tot[2], tot[3], tot[4], dt, cfg.clears, cfg.envClears, cfg.stackStops, cfg.nodeStops,
           cfg.bigNatStops, cfg.heapStops, cfg.retried, cfg.retryFail, (unsigned long long)g_built, (unsigned long long)g_found);
    if (eqRuleSteps || eqRuleMisses) printf("equations of implemented recursors: %ld steps, %ld left sides that differed\n", eqRuleSteps, eqRuleMisses);
    stats_report();
    fclose(outS);
    derivation_close();
    written = hash_close(doneCount >= nl);
    try_pop(&h);
  } else {
    unread++;
    derivation_partWait();
    printf("uncaught exception: %s\n", g_ex == EX_TYPE ? "TypeError" : g_ex == EX_SUBSCRIPT ? "Subscript" :
           g_ex == EX_TIMEOUT ? "Timeout" : g_ex == EX_UNKNOWN ? "Unknown" : (g_exmsg ? g_exmsg : "Fail"));
    written = hash_close(false);
  }
  fflush(stdout);
  return !written || stopped ? 2 : !check ? 0 : tot[1] ? 1 : tot[2] || tot[4] || unread || doneCount < nl ? 2 : 0;
}
