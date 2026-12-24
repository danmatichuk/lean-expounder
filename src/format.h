/* Derivation records, text or binary (format.c) */
#ifndef CFMT_H
#define CFMT_H
#include "expounder.h"

/* a record. k: 't' term, 'p'/'q' mark, 'e'/'y' fact, 'x' a line kept as text (levels,
   declarations), 'r' a rule definition (only to a reader that asks for them) */
typedef struct {
  char k;
  int tk;                 /* a term's kind (K_*) */
  long id;
  long a, b; bool hasB;   /* a term's children; sort: its level; var: type, value; proj: e */
  long x;                 /* var: its index; proj: its field */
  const char *s; size_t slen;   /* const, proj: the name (unescaped); lit: digits; 'x': the line */
  const long *ls; int nls;      /* const: its levels; fact: its premises */
  const char *rule;
  long lhs, rhs;
  const long *aux; int naux;
  const long *nums; int nnums;
} Rec;

/* a worker's records in memory: address space reserved, committed as it grows, never moved (the
   main thread reads a finished job's range while the worker writes the next) */
typedef struct MBuf_ { unsigned char *base; size_t len, commit, reserve; } MBuf;
void mb_init(MBuf *m, size_t reserve);
void mb_reset(MBuf *m);                 /* emptied; memory past a little given back */
typedef struct {
  FILE *f; MBuf *mb; bool bin;
  bool seq;               /* the final format: ids in order, implicit (else explicit, a worker's) */
  long prevT, prevF;
  IMap ruleByPtr; bool rulesInit;
  char **rules; int nrules, caprules;
} CW;

typedef struct {
  FILE *f; const unsigned char *mem;
  unsigned char buf[1 << 20];
  unsigned char *pos, *end;
  uint64_t base, recOff;
  long prevT, prevF;
  bool seq;
  char **rules; int nrules, caprules, newRule;
  bool wantRules;
  char *sb[1]; size_t scap[1];
  long *lb[3]; int lcap[3];
} CR;

void cw_init(CW *w, FILE *f, bool bin);
void cw_init_seq(CW *w, FILE *f, long terms, long facts);
void cw_part(CW *w);
void cw_reset_rules(CW *w);
int cw_nrules(CW *w);
void cw_redefine(CW *w, int k0);
void cw_known_rule(CW *w, int code, const char *name);
void cw_rec(CW *w, const Rec *r);
void cr_init(CR *c, FILE *f);
void cr_seek(CR *c, FILE *f, uint64_t off);
void cr_seekMem(CR *c, const MBuf *m, uint64_t off);
void cw_initMem(CW *w, MBuf *m);
bool cr_next(CR *c, Rec *r);
uint64_t cr_offset(const CR *c);
bool derivation_is_binary(const char *path);
int derivation_format(const char *path);
int derivation_to_text(const char *path, const char *outPath);
#endif
