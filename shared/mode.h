/* The modes: the rules for the universe levels that a check can use (mode.c) */
#ifndef MODE_H
#define MODE_H
#include <stdbool.h>
#include <stddef.h>
typedef struct {
  const char *name;            /* what EXPOUND_MODE is set to; only here, in no file that is written */
  const char *rule;            /* the rule's own name, and its version: what a derivation says (docs/format.md) */
  int version;
  bool stages;                 /* the stage model: larger sorts contain the smaller, dependent function types above their domain */
} Mode;
/* the mode by EXPOUND_MODE, or by a switch from before it (on: how that is set); if both are set they must agree */
const Mode *mode_of(const char *oldSwitch, bool on);
const Mode *mode_get(void);                     /* the expounder's: mode_of EXPOUND_STAGES */
bool mode_isEntry(const char *s, size_t n);     /* is the record an entry of a rule: (m ...) */
const char *mode_entry(void);                   /* the run's entry: (m "rule" version) */
bool mode_isKnown(const char *s, size_t n);     /* an entry that this program can write in one of the modes */
const char *mode_env(const char *setting);      /* a setting that has a value of its own in each mode: the environment's, else this one */
void mode_list(void);                           /* the table, on stdout */
#endif
