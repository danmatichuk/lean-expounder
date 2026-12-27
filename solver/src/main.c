/* The driver (main.sml): checks a list of module files in order, in one environment. */
#include "mlc.h"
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
static double memMB(void) { extern size_t g_scratch_bytes;
#ifdef MEMSITES
  ms_dump();
#endif
  if (getenv("MLCHECK_MEMDEBUG")) { extern size_t fvs_bytes(void); printf("[mem] fvs %.0f MB; ", fvs_bytes() / 1048576.0); } printf("[mem] terms+fvs %.0f MB, permanent %.0f MB, scratch %.0f MB\n", term_bytes() / 1048576.0, g_palloc_bytes / 1048576.0, g_scratch_bytes / 1048576.0); return (term_bytes() + g_palloc_bytes + g_scratch_bytes) / 1048576.0; }

/* what EXPOUND_MODE=zfc sets for solving, unless the environment does: how the solver searches, for any proof. Which declarations the search concerns
   (MLCHECK_RL_POLYTHM and the like) and the limits of time and memory are the run's. With MLCHECK_RL_STRICT instead these stay to be given */
static const char *const zfcSettings[][2] = {
  {"MLCHECK_RL_CUMUL", "1"}, {"MLCHECK_RL_ALT", "1"}, {"MLCHECK_RL_NOINST", "1"}, {"MLCHECK_RL_NOIRR", "1"},
  {"MLCHECK_CUM_STAGETY", "Cardinal,Ordinal"}, {"MLCHECK_CUM_STAGEVAL", "Cardinal,Ordinal"}, {"MLCHECK_CUM_NOT", "Cardinal.univ,Ordinal.univ"},
  {"MLCHECK_RL_POLYSTORE", "1"}, {"MLCHECK_RL_MAXSEEDS", "256"}, {"MLCHECK_RL_SEEDREPAIR", "1"}, {"MLCHECK_RL_SEEDGUIDE", "1"}, {"MLCHECK_RL_STMTFREE", "1"},
};
static void modeSettings(void) {
  if (!getenv("EXPOUND_MODE") || !getenv("MLCHECK_RELEVEL") || !rl_strict()) return;
  for (size_t i = 0; i < sizeof zfcSettings / sizeof *zfcSettings; i++) if (!getenv(zfcSettings[i][0])) {
    char b[200]; snprintf(b, sizeof b, "%s=%s", zfcSettings[i][0], zfcSettings[i][1]); if (putenv(xstrdup(b)) != 0) { fprintf(stderr, "cannot set %s\n", b); exit(2); }
  }
}

int main(int argc, char **argv) {
  char here; g_stack_base = &here;
  /* mlcheck --index x.cert: the index of a finished certificate (certidx.c) */
  if (argc > 2 && strcmp(argv[1], "--index") == 0) { extern int cert_index(const char *); return cert_index(argv[2]); }
  /* a wrong EXPOUND_MODE stops the run here (shared/mode.c) */
  if (!rl_stages() && getenv("EXPOUND_MODE") && getenv("MLCHECK_RELEVEL")) { fprintf(stderr, "EXPOUND_MODE=%s: MLCHECK_RELEVEL is for no-universes and zfc; without their rules the solver has an older one, whose levels are not Lean's\n", getenv("EXPOUND_MODE")); return 2; }
  if (rl_stages() && !rl_strict() && getenv("EXPOUND_MODE") && getenv("MLCHECK_RL_NOINDRULE")) { fprintf(stderr, "MLCHECK_RL_NOINDRULE leaves out a part of the rule of EXPOUND_MODE=%s\n", getenv("EXPOUND_MODE")); return 2; }
  modeSettings();
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  memset(&cfg, 0, sizeof cfg);
  const char *list = argc > 1 ? argv[1] : envs("MLCHECK_LIST", "files.txt");
  cfg.declTime = (double)envl("MLCHECK_DECL_SECONDS", 30);
  cfg.tempLimit = envl("MLCHECK_TEMP_LIMIT", 1000000);
  cfg.keepTerms = strcmp(envs("MLCHECK_KEEP_TERMS", "1"), "0") != 0;
  cfg.verbose = strcmp(envs("MLCHECK_VERBOSE", "0"), "1") == 0;
  const char *outPath = envs("MLCHECK_OUT", "results.tsv");
  cfg.instArgsSameFvs = strcmp(envs("MLCHECK_INST_ARGS", "fvs"), "all") != 0;
  cfg.cheapBeta = strcmp(envs("MLCHECK_CHEAP_BETA", "1"), "0") != 0;
  cfg.certNatUnfold = envl("MLCHECK_CERT_NAT_UNFOLD", 16);
  cfg.nodeLimit = envl("MLCHECK_NODE_LIMIT", 6000000);
  cfg.envCacheLimit = envl("MLCHECK_ENV_CACHE_LIMIT", 2000000);
  cfg.errDepth = (int)envl("MLCHECK_ERR_DEPTH", 6);
  cfg.abbrevArgs = strcmp(envs("MLCHECK_ABBREV_ARGS", ""), "1") == 0;
  cfg.inheritTypes = strcmp(envs("MLCHECK_INHERIT_TYPES", "1"), "0") != 0;
  const char *ar = envs("MLCHECK_ARGS_RULE", "table");
  cfg.argsRule = strcmp(ar, "lean") == 0 ? 1 : strcmp(ar, "all") == 0 ? 2 : 0;
  cfg.stackLimit = (size_t)envl("MLCHECK_STACK_MB", 1536) * 1048576;
  cfg.heapLimit = (size_t)envl("MLCHECK_HEAP_MB", 12288) * 1048576;
  level_init(); term_init(); tc_init();
  mkSort(lv_zero);   /* node 0, as Cert.dummy in the SML version */
  rl_on = rlRelevel = getenv("MLCHECK_RELEVEL") != NULL;
  if (rl_on) cfg.keepTerms = false;   /* relevelling drops and recycles the nodes of a unit */
  rl_forget = rl_on && strcmp(envs("MLCHECK_RL_FORGET", "1"), "0") != 0;
  { extern bool g_free_dropped; g_free_dropped = getenv("MLCHECK_FREE_DROPPED") ? strcmp(getenv("MLCHECK_FREE_DROPPED"), "0") != 0 : rl_on; rl_recycle = rl_on && g_free_dropped && !getenv("MLCHECK_RL_NORECYCLE"); }
  const char *classes = getenv("MLCHECK_CLASSES");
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
  const char *certPath = getenv("MLCHECK_CERT");
  { extern bool g_ctrace; g_ctrace = strcmp(envs("MLCHECK_CTRACE", ""), "1") == 0; }
  if (certPath) cert_open(certPath);
  /* with MLCHECK_CERT_DIR, certificates are on from the start (trusted modules before the first
     checked one load as they do in a certified run), the first one nowhere */
  else if (getenv("MLCHECK_CERT_DIR")) cert_open("NUL");

#ifdef PROF
  { extern void prof_start(void); prof_start(); }
#endif

  /* the list */
  /* mlcheck --worker: the list comes line by line on the input, from scripts/parallel.py. "<number> state <file>": the
     state of a module that another worker solved; "<number> <file> <line of a list>": the module, whose state goes to
     the file. "@@done" on the output after each module */
  bool worker = strcmp(list, "--worker") == 0;
  FILE *lf = worker ? NULL : fopen(list, "rb");
  if (!lf && !worker) { printf("uncaught exception: cannot read %s\n", list); return getenv("MLCHECK_STOP_UNREAD") ? 2 : 0; }
  char **lines = NULL; int nl = 0, cl = 0; char buf[8192];
  while (!worker && fgets(buf, sizeof buf, lf)) {
    size_t k = 0; char clean[8192];
    for (char *p = buf; *p; p++) if (*p != '\n' && *p != '\r') clean[k++] = *p;
    clean[k] = 0;
    if (!k) continue;
    if (nl == cl) { cl = cl ? 2 * cl : 64; lines = xrealloc(lines, cl * sizeof(char *)); }
    /* a whole export of Lean: a line for each of its modules */
    extern bool g_given; g_given = strncmp(clean, "given ", 6) == 0;
    const char *lp = strchr(clean, ' ') && (g_given || strncmp(clean, "trusted ", 8) == 0 || strncmp(clean, "statements ", 11) == 0) ? strchr(clean, ' ') + 1 : clean;
    if (nd_isPath(lp) && !strchr(lp, '#')) {
      extern int nd_moduleCount(const char *); extern const char *nd_moduleName(const char *, int);
      Handler hl; if (!TRY(hl)) { printf("uncaught exception: %s\n", g_exmsg ? g_exmsg : "Fail"); return 1; }
      for (int q = 0, n = nd_moduleCount(lp); q < n; q++) {
        char one[8192]; snprintf(one, sizeof one, "%s#%s", clean, nd_moduleName(lp, q));
        if (nl == cl) { cl = cl ? 2 * cl : 64; lines = xrealloc(lines, cl * sizeof(char *)); }
        lines[nl++] = xstrdup(one);
      }
      try_pop(&hl); continue;
    }
    lines[nl++] = xstrdup(clean);
  }
  if (lf) fclose(lf);
  FILE *outS = fopen(outPath, "w");
  if (!outS) { printf("uncaught exception: cannot write %s\n", outPath); return 0; }
  double t0 = now_sec();
  long tot[5] = {0};
  const char *budgetS = getenv("MLCHECK_BUDGET");
  double budget = budgetS ? strtod(budgetS, NULL) : -1;
  int doneCount = 0; static bool stopped = false;   /* MLCHECK_STOP_UNREAD: end at a module that cannot be read, exit code 2 */
  Handler h;
  if (TRY(h)) {
    static char job[16384]; const char *stateOut = NULL;
    for (int li = 0; worker || li < nl; li++) {
      if (budget >= 0 && now_sec() - t0 > budget) break;
      const char *line;
      if (worker) {
        if (!fgets(job, sizeof job, stdin)) break;
        job[strcspn(job, "\r\n")] = 0;
        char *a = strchr(job, '\t'), *c = a ? strchr(a + 1, '\t') : NULL; if (!c) raise_fail("a line for the worker that it does not know");
        *a = *c = 0; int at = atoi(job);
        if (strcmp(a + 1, "state") == 0) { st_on = false; g_modAt = at; st_read(c + 1); continue; }
        stateOut = a + 1; line = c + 1; st_begin(at);
      } else line = lines[li];
      /* "statements <path>": theorems by their statements; "trusted <path>": every declaration
         added unchecked, nothing of it in the certificate (a part's earlier parts) */
      extern bool g_trustModule;
      bool skip = strncmp(line, "statements ", 11) == 0;
      extern bool g_given; g_given = strncmp(line, "given ", 6) == 0;
      bool trust = g_given || strncmp(line, "trusted ", 8) == 0;
      const char *path = skip ? line + 11 : g_given ? line + 6 : trust ? line + 8 : line;
      cfg.skipProofs = skip;
      g_trustModule = trust;
      const char *b = path + strlen(path);
      while (b > path && b[-1] != '/' && b[-1] != '\\') b--;
      char m[4096]; snprintf(m, sizeof m, "%s", b);
      size_t ml = strlen(m); if (ml > 5 && strcmp(m + ml - 5, ".sexp") == 0) m[ml - 5] = 0;
      if (nd_isPath(path)) { const char *h = strrchr(path, '#'); if (h) snprintf(m, sizeof m, "%s", h + 1); }
      /* MLCHECK_CERT_DIR=<dir>: a certificate for each module checked, <dir>/<module>.cert */
      const char *certDir = getenv("MLCHECK_CERT_DIR");
      if (certDir && !trust) {
        char cp[4200]; snprintf(cp, sizeof cp, "%s/%s.cert", certDir, m);
        cert_switch(cp);
      }
      if (skip) strncat(m, " [statements only]", sizeof m - strlen(m) - 1);
      g_nresults = 0;
#ifdef PROF
      { extern void prof_module(const char *); prof_module(m); }
#endif
      double t1 = now_sec();
      Handler hm;
      if (TRY(hm)) { load_module(path, m); try_pop(&hm); }
      else {
        if (g_ex == EX_FAIL) printf("  module %s: reader failure %s\n", m, g_exmsg ? g_exmsg : "");
        else if (g_ex == EX_FAIL + 100) printf("  module %s: cannot read\n", m);
        else rethrow();
        if (getenv("MLCHECK_STOP_UNREAD")) { stopped = true; char s[4200]; snprintf(s, sizeof s, "stopped at the first module that cannot be read: %s", path); raise_fail(s); }
      }
      double dt = now_sec() - t1;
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
      if (worker) { st_said(); if (*stateOut) st_write(stateOut); printf("@@done\n"); }
      fflush(outS); fflush(stdout);
      doneCount++;
    }
    const char *prog = getenv("MLCHECK_PROGRESS");
    if (prog) { FILE *p = fopen(prog, "wb"); if (p) { fprintf(p, "%d\n", doneCount); fclose(p); } }
    double dt = now_sec() - t0;
    printf("TOTAL: %d modules; %ld ok, %ld fail, %ld timeout, %ld trusted, %ld by statement only; %.1f s; proof tier dropped %ld times, environment caches %ld times; timeouts at the stack limit: %ld, at the node limit: %ld, for a too large Nat: %ld, at the heap limit: %ld (full GCs for the heap check: 0); failures checked again with empty caches: %ld then ok, %ld again failed; nodes made %llu, constructions that found the node %llu\n",
           doneCount, tot[0], tot[1], tot[2], tot[3], tot[4], dt, cfg.clears, cfg.envClears, cfg.stackStops, cfg.nodeStops,
           cfg.bigNatStops, cfg.heapStops, cfg.retried, cfg.retryFail, (unsigned long long)g_built, (unsigned long long)g_found);
    if (eqRuleSteps || eqRuleMisses) printf("equations of implemented recursors: %ld steps, %ld left sides that differed\n", eqRuleSteps, eqRuleMisses);
    stats_report();
    fclose(outS);
    cert_close();
    try_pop(&h);
  } else {
    printf("uncaught exception: %s\n", g_ex == EX_TYPE ? "TypeError" : g_ex == EX_SUBSCRIPT ? "Subscript" :
           g_ex == EX_TIMEOUT ? "Timeout" : g_ex == EX_UNKNOWN ? name_str(g_exconst) : (g_exmsg ? g_exmsg : "Fail"));
  }
#ifdef PROF
  { extern void prof_stop(void); prof_stop(); }
#endif
  fflush(stdout);
  return stopped ? 2 : 0;
}
