/* The modes. EXPOUND_MODE=<name> chooses one, for the expounder and the level solver; without it: lean.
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

/* what the two modes of the stage model set, unless the environment does */
static const char *const stageSettings[][2] = {
  {"EXPOUND_CTOR_STUCK", "0"}, {"EXPOUND_CUM_STAGETY", "Cardinal,Ordinal"}, {"EXPOUND_CUM_STAGEVAL", "Cardinal,Ordinal"},
  {"EXPOUND_CUM_NOT", "Cardinal.univ,Ordinal.univ"},
};

static _Noreturn void stop(const char *what, const char *x) {
  fprintf(stderr, "EXPOUND_MODE=%s: %s. The modes:", x, what);
  for (int i = 0; i < NMODES; i++) fprintf(stderr, " %s", modes[i].name);
  fputc('\n', stderr); exit(2);
}
/* the switches from before EXPOUND_MODE: a run that still sets one would check by another rule than it asks for */
static const char *const gone[] = {"EXPOUND_STAGES", "EXPOUND_STRICT", "MLCHECK_RL_STAGES", "MLCHECK_RL_STRICT", "MLCHECK_RL_NOINDRULE"};
const Mode *mode_get(void) {
  static const Mode *used = NULL; if (used) return used;
  for (size_t i = 0; i < sizeof gone / sizeof *gone; i++) if (getenv(gone[i])) {
    fprintf(stderr, "%s is no setting any more: EXPOUND_MODE=no-universes or zfc says the whole rule, for structures too\n", gone[i]); exit(2);
  }
  const char *e = getenv("EXPOUND_MODE"); if (!e) return used = &modes[0];
  for (int i = 0; i < NMODES; i++) if (strcmp(e, modes[i].name) == 0) return used = &modes[i];
  stop("no such mode", e);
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
  const char *e = getenv(setting); if (e || !mode_get()->stages) return e;
  for (size_t i = 0; i < sizeof stageSettings / sizeof *stageSettings; i++) if (strcmp(setting, stageSettings[i][0]) == 0) return stageSettings[i][1];
  return NULL;
}
void mode_list(void) { for (int i = 0; i < NMODES; i++) printf("%s\t%s\t%d\n", modes[i].name, modes[i].rule, modes[i].version); }
