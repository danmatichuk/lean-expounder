/* Lean's own export (NDJSON, https://github.com/leanprover/lean4export), read into tables.
   The loader makes a module's levels, expressions and declarations from them (loader.c, exportModule). */
#ifndef NDJSON_H
#define NDJSON_H
#include "expounder.h"

enum { NE_BVAR, NE_SORT, NE_CONST, NE_APP, NE_LAM, NE_PI, NE_LET, NE_NAT, NE_STR, NE_PROJ };
/* BVAR a: index; SORT a: level; CONST a: name, b: where its levels begin in us, c: how many; APP, LAM, PI a b;
   LET a: type, b: value, c: body; NAT, STR a: position in text, b: length; PROJ a: type's name, b: field, c: term */
typedef struct { uint32_t a, b, c; uint8_t k; } NdExpr;
typedef struct { uint32_t a, b; uint8_t k; } NdLevel;   /* k as L_ZERO...; L_PARAM a: name */
typedef struct { uint32_t pre; uint32_t s, n; bool num; int id; } NdName;   /* s, n: the last component in text; id: interned, -1 not yet */

enum { ND_AXIOM, ND_DEF, ND_THM, ND_OPAQUE, ND_QUOT, ND_IND, ND_CTOR, ND_REC };
typedef struct {
  uint8_t kind; const char *bad;            /* bad: why it is refused without being checked, or NULL */
  uint32_t name, type, value;               /* value: also a constructor's inductive type (a name) */
  uint32_t *lps; int nlps;
  int hint;                                 /* a definition's: -1 abbrev, -2 opaque, else its height */
  int np, ni, nmot, nmin, nf; bool flag;    /* flag: a type's isRec, a recursor's k */
  uint32_t *list; int nlist;                /* a type's constructors; a recursor's rules, three numbers each */
  bool level;                               /* from the level file: taken as it is */
  bool left;                                /* the level file says that it does not fit its levels (nd_misfits) */
} NdDecl;

typedef struct { char *name; int *decls; int n, cap; } NdModule;
typedef struct NdIds { IMap other; uint64_t direct; } NdIds;   /* the file's numbers to positions in the tables */
typedef struct Nd {
  char *path; struct Nd *next;
  char *text; size_t ntext, captext;
  NdName *names; size_t nnames, capnames; NdIds nameIds;
  NdLevel *levels; size_t nlevels, caplevels; NdIds levelIds;
  NdExpr *exprs; size_t nexprs, capexprs; NdIds exprIds;
  uint32_t *us; size_t nus, capus;
  NdDecl *decls; int ndecls, capdecls;
  IMap declOf;                              /* interned name -> declaration */
  IMap owner;                               /* interned name -> the name that prints so (constName) */
  NdModule *mods; int nmods, capmods;
  IMap projFn, isProjFn; bool projFnMade;             /* a structure and a field (interned name, number) -> its projection function */
  char sha[65]; bool hashed;                /* of the file, if asked for; whether its declarations go to EXPOUND_HASHES */
  uint8_t *need;                            /* by declaration: whether it is read (nd_need), NULL: not known yet */
  struct Nd *plain, *input;                 /* nd_plain and nd_input, NULL: itself */
  size_t first[3];                          /* the export's own numbers of names, levels and expressions */
} Nd;

/* "<file>.ndjson" or "<file>.ndjson#<module>" */
bool nd_isPath(const char *path);
/* the export of a path, read the first time it is asked for. Raises Fail with the line and the reason */
Nd *nd_open(const char *path);
Nd *nd_openAlone(const char *path);         /* without the level files, which are for another export */
/* the export as it is without the level file of EXPOUND_LEVELS: its own declarations, modules and numbers, in the same tables */
Nd *nd_plain(Nd *d);
/* the export with the level file of EXPOUND_LEVELS_INPUT, if there is one: for the level solver, which starts from that and
   not from what EXPOUND_LEVELS has, the levels it found before */
Nd *nd_input(Nd *d);
/* the module that a path names (NULL: there is no such module) */
NdModule *nd_module(Nd *d, const char *path);
/* a name of a constant, interned; two different names that print alike are refused */
int nd_constName(Nd *d, uint32_t name);
/* any other name (a level parameter), interned */
int nd_name(Nd *d, uint32_t name);
/* the implementations in place (EXPOUND_IMPLEMENTATIONS): declaration k as it is checked, a copy, and the constant it
   declares; false: it is left out. Impl.x is x: a constant with an implementation keeps its statement and has the
   implementation's value; an inductive type that has none, is no structure and is not one of the model's is left out */
bool nd_implemented(Nd *d, int k, NdDecl *out, int *name);
int nd_implName(int c);                     /* x of Impl.x, any other name itself */
NdDecl *nd_decl(Nd *d, const char *pre, int c);   /* the declaration of <pre><name of c>, or NULL */
/* the projection function of a structure's field (interned names), -1: none. nd_projFns first, on the main thread */
void nd_projFns(Nd *d);
int nd_projFn(Nd *d, int s, int field);
bool nd_projFnOf(Nd *d, int c);             /* whether c is one */
/* The level file (EXPOUND_LEVELS=<file>.levels.ndjson), read after the export. First line
     {"levels":{"format":2,"export":"sha256:<of the export>","in":N,"il":N,"ie":N,"rule":{"name":"<rule>","version":N}}}
   with the last number of a name, level and expression in the export; then lines as in the export, whose numbers go on
   from those and which may name any earlier number of either file. A declaration takes the place of the one of its name
   (or of Impl.<name>, if only that is there). Any other is new, and its line says where it goes, next to "thm", "def"...:
   "before":<name of a declaration of the export>, or "after": at the end of that one's module, or "of":"<module>": at the
   end of that module, which is one of the export or one that the level file adds with a line
     {"module":"<name>","after":"<module of the export>"}            ("after":"": before all of the export's)
   anywhere in the file. Modules added after the same one come in the order of their lines, declarations "of" a module in
   the order of theirs. Format 1 had no modules, and is still read.
   What the file declares is taken as it is: no implementation is put in its place. "implementations":true in the first
   line: written for EXPOUND_IMPLEMENTATIONS, where Impl.x stands for x, and refused without it. "rule": the rule that the
   levels are for, as a derivation names it (mode.h), and refused in a run with another one; a file without it, from before it was
   written, is read only if EXPOUND_MODE names the mode. A file of EXPOUND_LEVELS_INPUT has Lean's levels: "lean-universes". */
/* A constant can have another number of levels in the level file than in the export. What the export says about it, and the file does not
   declare, then does not fit: a type's recursor that nothing uses, say, which the solver has left out. The file names all of these:
     {"without":[<names>]}
   They are not read. One that has to be (EXPOUND_NEEDED and EXPOUND_THEOREMS name it, or something needs it) fails.
   nd_misfits: what of the export does not fit, or uses what does not, 1 by declaration; impl: the implementations in place; other: a
   name's number of levels + 1 where it is another than d's, or NULL. *n: how many. nd_fits: a level file that leaves out less than it has
   to is refused, but for declarations that are not wanted anyway */
uint8_t *nd_misfits(Nd *d, bool impl, const IMap *other, int *n);
void nd_fits(Nd *d, bool impl, bool (*wanted)(const char *name));
/* EXPOUND_THEOREMS=<names, with commas>, or @<file> with a name a line, or "module <name>" for a module's theorems, "optional <name>" for one that need not be there: of an
   export only the declarations that these need are read, by nd_need(d, k) for a module's declaration k. That is: the
   constants in what a declaration says, and on from there; an inductive type with its constructors and recursors; and what
   the checker uses without its name being there (needImplicit in ndjson.c) */
const char *nd_theorems(void);
bool nd_need(Nd *d, int k);
/* for reuse of an earlier round (solver/scripts/reuse.py): each module's content as it is checked, implementations in place, as a
   hash of 128 bits, up to the names of bound variables, and the modules that it uses. wanted: which definitions, theorems, opaque
   constants and axioms are read; of others only the name counts. Lines, tabs between: "module" name hash used..; "all" name: it has
   something that the programs use where no term names it; "rule" name of: equations of a recursor of module <of>; "export" SHA-256 */
void nd_moduleKeys(const char *path, FILE *out, bool (*wanted)(const char *kind, const char *name));
Nd *nd_first(void);                         /* the exports read, the last one first; then by next */
void nd_shaOn(void);                        /* from now on an export's hash is computed as it is read */
bool nd_fileSha(const char *path, char out[65]);   /* the SHA-256 of any file; not while an export is read */
/* The expressions and levels by content, for the writer of a level file: up to the names and kinds of bound variables; impl:
   a constant Impl.x is x. nd_share gives the number of an expression of the export, or of one given before, whose parts are
   numbers that it gave; else the next number, and *made. In e, a name is the interned one (CONST, PROJ), a number's or a
   string's text too; a CONST's levels are us. nd_shareLevel alike (PARAM a: the interned name) */
void nd_shareInit(Nd *d, bool impl);
uint32_t nd_share(NdExpr e, const uint32_t *us, bool *made);
uint32_t nd_shareLevel(int kind, uint32_t a, uint32_t b, bool *made);
extern size_t nd_shareExprs, nd_shareLevels;   /* the different ones of the export */
extern char nd_sha[65];                     /* of the last export read */
#endif
