/* What the passes over finished derivations share (part.c, post.c) */
#ifndef CPART_H
#define CPART_H
#include "expounder.h"
#include "format.h"

/* a growable array of items of one size */
typedef struct { void *p; size_t n, cap, sz; } Vec;
static inline void vinit(Vec *v, size_t sz) { v->p = NULL; v->n = v->cap = 0; v->sz = sz; }
static inline void *vpush(Vec *v) {
  if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 1024; v->p = xrealloc(v->p, v->cap * v->sz); }
  return (char *)v->p + v->sz * v->n++;
}
static inline void vfree(Vec *v) { free(v->p); v->p = NULL; v->n = v->cap = 0; }
#define VAT(v, T, i) (((T *)(v).p)[i])

/* a declaration's text: (d "name" kind (lps) ty [v] (roots) rest) */
typedef struct {
  const char *name; size_t nameLen;          /* with its quotes */
  const char *kind; size_t kindLen;
  const char *lps; size_t lpsLen;            /* with its parentheses */
  long ty; bool hasV; long v;
  int nroots; long roots[16]; bool rootRefl[16];
  const char *rest; size_t restLen;          /* up to (not with) the last parenthesis */
} Decl;
bool cpart_parseDecl(const char *s, size_t n, Decl *d);
/* its text up to its value and roots; those; what follows them */
void cpart_declHead(Str *b, const Decl *d, long ty);
void cpart_putRefl(Str *b, bool refl, long x);
int derivation_partition(const char *in, const char *path);
/* expounder --post (post.c) */
int derivation_postMain(int argc, char **argv);
#endif
