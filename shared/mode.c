/* The modes. EXPOUND_MODE=<name> chooses one, for the expounder and the level solver. Without it the switches from before say which:
   EXPOUND_STAGES (1: no-universes, unset or 0: lean), with it EXPOUND_STRICT (1: zfc); for the solver MLCHECK_RL_STAGES (set: no-universes), with it MLCHECK_RL_STRICT (set: zfc).
   A rule's version goes up when a checker made for the version before could not check what is written now, or would check it by
   another rule; also when something new is accepted under the rule (docs/format.md). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "mode.h"

static const Mode modes[] = {
  {"lean",         "lean-universes", 1, false, false},   /* Lean's own levels */
  {"no-universes", "limit-stages",   1, true,  false},   /* sorts are limit stages, sets that ZFC has: no universe axioms */
  {"zfc",          "size-bounds",    1, true,  true},    /* the plain HOL model: each sort bounds the size of its types, and there are 32 of them */
};
#define NMODES (int)(sizeof modes / sizeof *modes)

/* what EXPOUND_MODE sets for the stage model, in both modes, unless the environment does. With EXPOUND_STAGES=1 instead these stay to be given */
static const char *const stageSettings[][2] = {
  {"EXPOUND_CTOR_STUCK", "0"}, {"EXPOUND_CUM_STAGETY", "Cardinal,Ordinal"}, {"EXPOUND_CUM_STAGEVAL", "Cardinal,Ordinal"},
  {"EXPOUND_CUM_NOT", "Cardinal.univ,Ordinal.univ"},
};

static _Noreturn void stop(const char *what, const char *x) {
  fprintf(stderr, "EXPOUND_MODE=%s: %s. The modes:", x, what);
  for (int i = 0; i < NMODES; i++) fprintf(stderr, " %s", modes[i].name);
  fputc('\n', stderr); exit(2);
}
static void agree(const Mode *m, const char *sw, bool on, bool has) {
  if (!sw || !getenv(sw) || on == has) return;
  char b[200]; snprintf(b, sizeof b, "%s=%.40s says another", sw, getenv(sw)); stop(b, m->name);
}
const Mode *mode_of(const char *stageSwitch, bool stages, const char *strictSwitch, bool strict) {
  const char *e = getenv("EXPOUND_MODE"); const Mode *r = NULL;
  if (!e && strict && !stages) { fprintf(stderr, "%s without %s: the strict rule is one for the stage model\n", strictSwitch, stageSwitch); exit(2); }
  for (int i = 0; i < NMODES && !r; i++) if (e ? strcmp(e, modes[i].name) == 0 : modes[i].stages == stages && modes[i].strict == strict) r = &modes[i];
  if (!r) stop("no such mode", e);
  if (e) { agree(r, stageSwitch, stages, r->stages); agree(r, strictSwitch, strict, r->strict); }
  return r;
}
static const Mode *used = NULL;
void mode_use(const Mode *m) { used = m; }
const Mode *mode_get(void) {
  if (used) return used;
  const char *s = getenv("EXPOUND_STAGES"), *t = getenv("EXPOUND_STRICT");
  return used = mode_of("EXPOUND_STAGES", s && strcmp(s, "0") != 0, "EXPOUND_STRICT", t && strcmp(t, "0") != 0);
}
bool mode_named(void) { return getenv("EXPOUND_MODE") != NULL; }
const Mode *mode_lean(void) { return &modes[0]; }
bool mode_isEntry(const char *s, size_t n) { return n >= 3 && memcmp(s, "(m ", 3) == 0; }
static void entryOf(const Mode *m, char *b, size_t cap) { snprintf(b, cap, "(m \"%s\" %d)", m->rule, m->version); }
const char *mode_entry(void) { static char b[128]; entryOf(mode_get(), b, sizeof b); return b; }
bool mode_isKnown(const char *s, size_t n) {
  for (int i = 0; i < NMODES; i++) { char b[128]; entryOf(&modes[i], b, sizeof b); if (strlen(b) == n && memcmp(b, s, n) == 0) return true; }
  return false;
}
const char *mode_env(const char *setting) {
  const char *e = getenv(setting); if (e || !getenv("EXPOUND_MODE") || !mode_get()->stages) return e;
  for (size_t i = 0; i < sizeof stageSettings / sizeof *stageSettings; i++) if (strcmp(setting, stageSettings[i][0]) == 0) return stageSettings[i][1];
  return NULL;
}
void mode_list(void) { for (int i = 0; i < NMODES; i++) printf("%s\t%s\t%d\n", modes[i].name, modes[i].rule, modes[i].version); }
