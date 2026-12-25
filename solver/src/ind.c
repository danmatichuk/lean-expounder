/* Recursors generated from inductive types and compared with the declared ones (inductive.sml).
   Runs in the proof tier; everything here is scratch or temporary nodes. */
#include "mlc.h"

typedef struct { Term **v; int n, cap; } TV;
static void tv_add(TV *v, Term *x) {
  if (v->n == v->cap) { int nc = v->cap ? 2 * v->cap : 8; Term **nv = salloc(nc * sizeof(Term *)); if (v->n) memcpy(nv, v->v, v->n * sizeof(Term *)); v->v = nv; v->cap = nc; }
  v->v[v->n++] = x;
}
static TV tv_cat(TV a, TV b) { TV r = {0}; for (int i = 0; i < a.n; i++) tv_add(&r, a.v[i]); for (int i = 0; i < b.n; i++) tv_add(&r, b.v[i]); return r; }
static TV tv_of(Term **v, int n) { TV r = {0}; for (int i = 0; i < n; i++) tv_add(&r, v[i]); return r; }

static Term *fresh(Term *ty) { return mkVar(freshId(), ty, NULL); }
static Term *pis(TV vs, Term *body) { for (int i = vs.n - 1; i >= 0; i--) body = mkPi(vs.v[i], body); return body; }
static Term *lams(TV vs, Term *body) { for (int i = vs.n - 1; i >= 0; i--) body = mkLam(vs.v[i], body); return body; }

static Term *instPis(Term *t, Term **as, int n) {
  for (int i = 0; i < n; i++) {
    Term *w = whnf(t);
    if (w->kind != K_PI) err("inductive: telescope too short");
    t = inst1(w->u.c.b, w->u.c.a, as[i]);
  }
  return t;
}
static TV openPis(Term *t, int n, Term **rest) {
  TV xs = {0};
  for (int i = 0; i < n; i++) {
    Term *w = whnf(t);
    if (w->kind != K_PI) err("inductive: telescope too short");
    Term *x = fresh(varTy(w->u.c.a));
    tv_add(&xs, x);
    t = inst1(w->u.c.b, w->u.c.a, x);
  }
  *rest = t;
  return xs;
}
static TV openAll(Term *t, Term **rest) {
  TV xs = {0};
  for (;;) {
    Term *w = whnf(t);
    if (w->kind != K_PI) { *rest = whnf(t); return xs; }
    Term *x = fresh(varTy(w->u.c.a));
    tv_add(&xs, x);
    t = inst1(w->u.c.b, w->u.c.a, x);
  }
}

static bool in_names(const int *names, int n, int c) { for (int i = 0; i < n; i++) if (names[i] == c) return true; return false; }
static bool ma_go(const int *names, int n, IMap *seen, Term *t) {
  uint64_t v;
  if (im_find(seen, t->id, &v)) return v != 0;
  bool b;
  if (t->kind == K_CONST) b = in_names(names, n, t->x);
  else { Term *cs[2]; int k = children(t, cs); b = false; for (int i = 0; i < k && !b; i++) b = ma_go(names, n, seen, cs[i]); }
  im_insert(seen, t->id, b);
  return b;
}
static bool mentionsAny(const int *names, int n, Term *t) {
  size_t m = smark(); IMap seen; im_init_s(&seen, 64);
  bool r = ma_go(names, n, &seen, t);
  srelease(m); return r;
}

typedef struct { int c, nf; Term *t; } ICtor;
typedef struct { int name, ni; Term *idxTele; ICtor *ctors; int nctors; bool aux; int J; LevelList *ls; Term **As; int nAs; } IType;
typedef struct { int an, c; LevelList *ls; Term **As; int nAs; } AuxCtor;

typedef struct {
  int first, np; Level *level; LevelList *lparams;
  TV params; int32_t *paramIds;
  IType *types; int ntypes, captypes;
  uint32_t *auxKeyT; Term **auxKeyS; int *auxKeyN; int nauxKeys, capauxKeys;
  AuxCtor *auxCtors; int nauxCtors, capauxCtors;
  int counter;
} Gen;

static int *g_names(Gen *g) { int *v = salloc((g->ntypes ? g->ntypes : 1) * sizeof(int)); for (int i = 0; i < g->ntypes; i++) v[i] = g->types[i].name; return v; }
static void add_type(Gen *g, IType t) {
  if (g->ntypes == g->captypes) { int nc = g->captypes ? 2 * g->captypes : 8; IType *nv = salloc(nc * sizeof(IType)); if (g->ntypes) memcpy(nv, g->types, g->ntypes * sizeof(IType)); g->types = nv; g->captypes = nc; }
  g->types[g->ntypes++] = t;
}

static int newAux(Gen *g, int J, LevelList *ls, Term **As, int nAs) {
  g->counter++; if (getenv("MLCHECK_AUXDEBUG")) { Str b; str_init(&b); term_toString(&b, 6, mkApps(mkConst(J, ls), As, nAs)); printf("[aux %d] %s\n", g->counter, b.s); }
  char buf[4096];
  snprintf(buf, sizeof buf, "_nested.%s.%d", name_str(g->first), g->counter);
  int auxName = name_intern(buf);
  CDecl *jd = declOf(J);
  if (jd->kind != C_IND) err("nested: not inductive");
  LSubst *s = levelSubst(jd->lps, jd->nlps, ls);
  ICtor *cs = salloc((jd->nctors ? jd->nctors : 1) * sizeof(ICtor));
  for (int k = 0; k < jd->nctors; k++) {
    int c = jd->ctors[k];
    CDecl *cd = declOf(c);
    if (cd->kind != C_CTOR) err("constructor expected");
    snprintf(buf, sizeof buf, "%s.%s", name_str(auxName), name_str(c));
    int an = name_intern(buf);
    if (g->nauxCtors == g->capauxCtors) { int nc = g->capauxCtors ? 2 * g->capauxCtors : 8; AuxCtor *nv = salloc(nc * sizeof(AuxCtor)); if (g->nauxCtors) memcpy(nv, g->auxCtors, g->nauxCtors * sizeof(AuxCtor)); g->auxCtors = nv; g->capauxCtors = nc; }
    AuxCtor ac = { an, c, ls, As, nAs }; g->auxCtors[g->nauxCtors++] = ac;
    cs[k].c = an; cs[k].nf = cd->nf; cs[k].t = instPis(instLevels(s, jd->nlps, cd->ty), As, nAs);
  }
  IType t; t.name = auxName; t.ni = jd->ni; t.idxTele = instPis(instLevels(s, jd->nlps, jd->ty), As, nAs);
  t.ctors = cs; t.nctors = jd->nctors; t.aux = true; t.J = J; t.ls = ls; t.As = As; t.nAs = nAs;
  add_type(g, t);
  return auxName;
}

/* replaces the nested occurrences in a constructor type */
static Term *rn_go(Gen *g, IMap *memo, Term *t);
static Term *rn_go1(Gen *g, IMap *memo, Term *t) {
  switch (t->kind) {
    case K_APP: {
      Spine s = spine(t);
      Term *h = s.h;
      if (h->kind == K_CONST) {
        CDecl *jd = lookup(h->x);
        if (jd && jd->kind == C_IND) {
          int jnp = jd->np;
          int *nms = g_names(g);
          bool nested = !in_names(nms, g->ntypes, h->x) && s.n >= jnp;
          if (nested) {
            bool any = false;
            for (int k = 0; k < jnp && !any; k++) any = mentionsAny(nms, g->ntypes, s.args[k]);
            nested = any;
          }
          if (nested) {
            Term **As = s.args;
            for (int k = 0; k < jnp; k++) {
              Fvs *f = As[k]->fvs;
              for (int q = 0; q < fvs_len(f); q++) {
                bool isp = false;
                for (int p = 0; p < g->params.n; p++) if (g->paramIds[p] == f->v[q]) isp = true;
                if (!isp) err("nested occurrence: parameters mention local variables");
              }
            }
            Term *occ = mkApps(h, As, jnp);
            uint32_t key = (rl_on ? instLevels(rl_strip, 1, occ) : occ)->id;
            int aux = -1;
            for (int k = g->nauxKeys - 1; k >= 0; k--) if (g->auxKeyT[k] == key) {
              aux = g->auxKeyN[k];
              if (rl_on && g->auxKeyS[k] != occ && !defeq(g->auxKeyS[k], occ)) err("nested occurrence: heights differ");
              break;
            }
            if (aux < 0) {
              Term **As2 = salloc((jnp ? jnp : 1) * sizeof(Term *)); memcpy(As2, As, jnp * sizeof(Term *));
              aux = newAux(g, h->x, h->u.ls, As2, jnp);
              if (g->nauxKeys == g->capauxKeys) {
                int nc = g->capauxKeys ? 2 * g->capauxKeys : 8;
                uint32_t *a = salloc(nc * sizeof(uint32_t)); int *b = salloc(nc * sizeof(int)); Term **c = salloc(nc * sizeof(Term *));
                if (g->nauxKeys) { memcpy(a, g->auxKeyT, g->nauxKeys * sizeof(uint32_t)); memcpy(b, g->auxKeyN, g->nauxKeys * sizeof(int)); memcpy(c, g->auxKeyS, g->nauxKeys * sizeof(Term *)); }
                g->auxKeyT = a; g->auxKeyN = b; g->auxKeyS = c; g->capauxKeys = nc;
              }
              g->auxKeyT[g->nauxKeys] = key; g->auxKeyS[g->nauxKeys] = occ; g->auxKeyN[g->nauxKeys] = aux; g->nauxKeys++;
            }
            Term *r = mkApps(mkConst(aux, g->lparams), g->params.v, g->params.n);
            for (int k = jnp; k < s.n; k++) r = mkApp(r, rn_go(g, memo, s.args[k]));
            return r;
          }
        }
      }
      Term *r = rn_go(g, memo, h);
      Term **as = salloc((s.n ? s.n : 1) * sizeof(Term *));
      for (int k = 0; k < s.n; k++) as[k] = rn_go(g, memo, s.args[k]);
      return mkApps(r, as, s.n);
    }
    case K_VAR: { Term *ty = rn_go(g, memo, t->u.c.a); Term *v = t->u.c.b ? rn_go(g, memo, t->u.c.b) : NULL; return mkVar(t->x, ty, v); }
    case K_LAM: { Term *a = rn_go(g, memo, t->u.c.a); Term *b = rn_go(g, memo, t->u.c.b); return mkLam(a, b); }
    case K_PI: { Term *a = rn_go(g, memo, t->u.c.a); Term *b = rn_go(g, memo, t->u.c.b); return mkPi(a, b); }
    case K_LET: { Term *a = rn_go(g, memo, t->u.c.a); Term *b = rn_go(g, memo, t->u.c.b); return mkLet(a, b); }
    case K_PROJ: { Term *e = rn_go(g, memo, t->u.pj.e); return mkProj(t->u.pj.s, t->x, e); }
    default: return t;
  }
}
static Term *rn_go(Gen *g, IMap *memo, Term *t) {
  uint64_t v;
  if (im_find(memo, t->id, &v)) return (Term *)(uintptr_t)v;
  Term *r = rn_go1(g, memo, t);
  im_insert(memo, t->id, (uint64_t)(uintptr_t)r);
  return r;
}
static Term *replaceNested(Gen *g, Term *t) { IMap memo; im_init_s(&memo, 64); return rn_go(g, &memo, t); }

/* ---- the rest of generate ---- */
typedef struct { TV fs; TV idxs; int k; } CParts;
static int indexOf(int *nms, int n, int c) { for (int i = 0; i < n; i++) if (nms[i] == c) return i; return -1; }
static CParts ctorParts(Gen *g, int *nms, int nn, ICtor *c) {
  CParts p; Term *r;
  p.fs = openPis(c->t, c->nf, &r);
  Spine s = spine(whnf(r));
  if (s.h->kind != K_CONST || indexOf(nms, nn, s.h->x) < 0) err("constructor result not in the block");
  bool okp = s.n >= g->np;
  for (int i = 0; okp && i < g->np; i++) okp = s.args[i] == g->params.v[i];
  if (!okp) err("constructor result: parameters");
  p.idxs = tv_of(s.args + g->np, s.n - g->np);
  p.k = indexOf(nms, nn, s.h->x);
  return p;
}
typedef struct { Term *f; TV ys; int k; TV idx; } RecF;
static bool recursive(Gen *g, int *nms, int nn, Term *f, RecF *out) {
  Term *fty = varTy(f);
  if (!mentionsAny(nms, nn, fty)) return false;
  Term *b;
  TV ys = openAll(fty, &b);
  for (int i = 0; i < ys.n; i++) if (mentionsAny(nms, nn, varTy(ys.v[i]))) err("non-positive occurrence");
  Spine s = spine(b);
  if (s.h->kind != K_CONST) err("non-positive occurrence");
  int k = indexOf(nms, nn, s.h->x);
  if (k < 0) err("non-positive occurrence");
  bool okp = s.n >= g->np;
  for (int i = 0; okp && i < g->np; i++) okp = s.args[i] == g->params.v[i];
  if (!okp) err("recursive occurrence with other parameters");
  for (int i = g->np; i < s.n; i++) if (mentionsAny(nms, nn, s.args[i])) err("inductive in an index of a recursive occurrence");
  out->f = f; out->ys = ys; out->k = k; out->idx = tv_of(s.args + g->np, s.n - g->np);
  return true;
}

/* back from the auxiliary types to the nested occurrences */
static bool b_orig(Gen *g, int c, Term **h, Term ***As, int *nAs) {
  for (int i = 0; i < g->ntypes; i++) if (g->types[i].aux && g->types[i].name == c) {
    *h = mkConst(g->types[i].J, g->types[i].ls); *As = g->types[i].As; *nAs = g->types[i].nAs; return true;
  }
  for (int i = g->nauxCtors - 1; i >= 0; i--) if (g->auxCtors[i].an == c) {
    *h = mkConst(g->auxCtors[i].c, g->auxCtors[i].ls); *As = g->auxCtors[i].As; *nAs = g->auxCtors[i].nAs; return true;
  }
  return false;
}
static Term *bk_go(Gen *g, IMap *memo, Term *t);
static Term *bk_go1(Gen *g, IMap *memo, Term *t) {
  switch (t->kind) {
    case K_APP: {
      Spine s = spine(t);
      if (s.h->kind == K_CONST) {
        Term *h2, **As; int nAs;
        if (b_orig(g, s.h->x, &h2, &As, &nAs)) {
          if (s.n < g->np) err("auxiliary type applied to too few parameters");
          SigmaE *sig = salloc((g->np ? g->np : 1) * sizeof(SigmaE));
          for (int i = 0; i < g->np; i++) { sig[i].i = g->paramIds[i]; sig[i].t = bk_go(g, memo, s.args[i]); }
          Term **As2 = salloc((nAs ? nAs : 1) * sizeof(Term *));
          for (int i = 0; i < nAs; i++) As2[i] = substMany(sig, g->np, As[i]);
          Term *r = mkApps(h2, As2, nAs);
          for (int i = g->np; i < s.n; i++) r = mkApp(r, bk_go(g, memo, s.args[i]));
          return r;
        }
        Term **as = salloc((s.n ? s.n : 1) * sizeof(Term *));
        for (int k = 0; k < s.n; k++) as[k] = bk_go(g, memo, s.args[k]);
        return mkApps(s.h, as, s.n);
      }
      Term *r = bk_go(g, memo, s.h);
      Term **as = salloc((s.n ? s.n : 1) * sizeof(Term *));
      for (int k = 0; k < s.n; k++) as[k] = bk_go(g, memo, s.args[k]);
      return mkApps(r, as, s.n);
    }
    case K_CONST: {
      Term *h2, **As; int nAs;
      if (b_orig(g, t->x, &h2, &As, &nAs)) {
        if (g->np == 0) return mkApps(h2, As, nAs);
        err("auxiliary type without parameters");
      }
      return t;
    }
    case K_VAR: { Term *ty = bk_go(g, memo, t->u.c.a); Term *v = t->u.c.b ? bk_go(g, memo, t->u.c.b) : NULL; return mkVar(t->x, ty, v); }
    case K_LAM: { Term *a = bk_go(g, memo, t->u.c.a); Term *b = bk_go(g, memo, t->u.c.b); return mkLam(a, b); }
    case K_PI: { Term *a = bk_go(g, memo, t->u.c.a); Term *b = bk_go(g, memo, t->u.c.b); return mkPi(a, b); }
    case K_LET: { Term *a = bk_go(g, memo, t->u.c.a); Term *b = bk_go(g, memo, t->u.c.b); return mkLet(a, b); }
    case K_PROJ: { Term *e = bk_go(g, memo, t->u.pj.e); return mkProj(t->u.pj.s, t->x, e); }
    default: return t;
  }
}
static Term *bk_go(Gen *g, IMap *memo, Term *t) {
  uint64_t v;
  if (im_find(memo, t->id, &v)) return (Term *)(uintptr_t)v;
  Term *r = bk_go1(g, memo, t);
  im_insert(memo, t->id, (uint64_t)(uintptr_t)r);
  return r;
}
static Term *back(Gen *g, Term *t) { IMap memo; im_init_s(&memo, 64); return bk_go(g, &memo, t); }
static int backName(Gen *g, int c) {
  for (int i = g->nauxCtors - 1; i >= 0; i--) if (g->auxCtors[i].an == c) return g->auxCtors[i].c;
  return c;
}

typedef struct { int cn, nf; Term *m; TV fs; RecF *recs; int nrecs; } Minor;
typedef struct { Term *ty; Rule *rules; int nrules; } GenRec;

void checkRec(const int *block, int nblock, int name, const int *recLps, int nrecLps, Term *ty,
              int np_, int ni_, int nmot, int nmin, bool k_, Rule *rules, int nrules) {
  (void)ni_;
  size_t mark = smark();
  Gen G; memset(&G, 0, sizeof G); Gen *g = &G;
  g->first = block[0];
  CDecl *d0 = declOf(g->first);
  if (d0->kind != C_IND) err("recursor of a non-inductive");
  g->np = d0->np; g->level = d0->level;
  Level **lp = salloc((d0->nlps ? d0->nlps : 1) * sizeof(Level *));
  extern bool g_given;   /* there a seed parameter's level is a pair over zero */
  for (int i = 0; i < d0->nlps; i++) lp[i] = g_given && i >= d0->nlps - d0->nseeds ? lv_dual(lv_zero, lv_param(d0->lps[i])) : lv_param(d0->lps[i]);
  g->lparams = ll_intern(lp, d0->nlps);
  Term *rest;
  g->params = openPis(d0->ty, g->np, &rest);
  g->paramIds = salloc((g->np ? g->np : 1) * sizeof(int32_t));
  for (int i = 0; i < g->np; i++) g->paramIds[i] = varId(g->params.v[i]);
  for (int b = 0; b < nblock; b++) {
    CDecl *d = declOf(block[b]);
    if (d->kind != C_IND) err("inductive expected");
    if (d->np != g->np) err("mutual block: different numbers of parameters");
    IType t; memset(&t, 0, sizeof t);
    t.name = block[b]; t.ni = d->ni; t.idxTele = instPis(d->ty, g->params.v, g->np);
    t.nctors = d->nctors; t.ctors = salloc((d->nctors ? d->nctors : 1) * sizeof(ICtor));
    for (int k = 0; k < d->nctors; k++) {
      CDecl *cd = declOf(d->ctors[k]);
      if (cd->kind != C_CTOR) err("constructor expected");
      t.ctors[k].c = d->ctors[k]; t.ctors[k].nf = cd->nf; t.ctors[k].t = instPis(cd->ty, g->params.v, g->np);
    }
    add_type(g, t);
  }
  /* every constructor of every type, the auxiliary ones as they appear */
  for (int i = 0; i < g->ntypes; i++) {
    int nc = g->types[i].nctors;
    ICtor *cs = salloc((nc ? nc : 1) * sizeof(ICtor));
    for (int k = 0; k < nc; k++) {
      ICtor c = g->types[i].ctors[k];
      cs[k].c = c.c; cs[k].nf = c.nf; cs[k].t = replaceNested(g, c.t);
    }
    g->types[i].ctors = cs;
  }
  int nt = g->ntypes;
  int *nms = g_names(g);
  int np = g->np;

  /* universe of the motives */
  bool largeOK;
  if (lv_leq(lv_succ(lv_zero), g->level)) largeOK = true;
  else if (nt > 1) largeOK = false;
  else if (g->types[0].nctors == 0) largeOK = true;
  else if (g->types[0].nctors == 1) {
    CParts p = ctorParts(g, nms, nt, &g->types[0].ctors[0]);
    largeOK = true;
    for (int i = 0; i < p.fs.n && largeOK; i++) {
      Term *f = p.fs.v[i];
      bool z = lv_isZeroL(sortOf(tyOf(varTy(f))));
      if (!z) { z = false; for (int j = 0; j < p.idxs.n; j++) if (p.idxs.v[j] == f) z = true; }
      largeOK = z;
    }
  } else largeOK = false;
  bool large = mono_on ? mono_large : nrecLps == d0->nlps + 1;
  if (large && !largeOK) err("large elimination declared where only Prop is allowed");
  /* monomorphic: an instance can have the large elimination that the polymorphic type has not (Nonempty of a proposition) */
  if (!large && largeOK && !mono_on) err("recursor declared without the large elimination it has");
  if (!large && !mono_on && nrecLps != d0->nlps) err("recursor: universe parameters");
  Level *elim = mono_on ? (large ? mono_elim : lv_zero) : large ? lv_param(recLps[0]) : lv_zero;
  Level **rl = salloc((d0->nlps + 1) * sizeof(Level *)); int nrl = 0;
  if (large && (!mono_on || mono_elimSym)) rl[nrl++] = lv_param(recLps[0]);
  for (int i = 0; i < d0->nlps; i++) rl[nrl++] = lp[i];
  LevelList *recLevels = ll_intern(rl, nrl);
  bool kflag = nt == 1 && lv_isZero(g->level) && g->types[0].nctors == 1 && g->types[0].ctors[0].nf == 0;

  /* motives */
  Term **Cs = salloc(nt * sizeof(Term *)); TV *idxv = salloc(nt * sizeof(TV)); Term **xs = salloc(nt * sizeof(Term *));
  for (int i = 0; i < nt; i++) {
    Term *r;
    TV idx = openPis(g->types[i].idxTele, g->types[i].ni, &r);
    Term *x = fresh(mkApps(mkConst(g->types[i].name, g->lparams), tv_cat(g->params, idx).v, np + idx.n));
    TV ix = idx; TV ixx = tv_cat(ix, tv_of(&x, 1));
    Term *C = fresh(pis(ixx, mkSort(elim)));
    Cs[i] = C; idxv[i] = idx; xs[i] = x;
  }
  /* minor premises */
  Minor **mins = salloc(nt * sizeof(Minor *));
  TV minors = {0};
  for (int i = 0; i < nt; i++) {
    int nc = g->types[i].nctors;
    mins[i] = salloc((nc ? nc : 1) * sizeof(Minor));
    for (int c = 0; c < nc; c++) {
      ICtor *ct = &g->types[i].ctors[c];
      CParts p = ctorParts(g, nms, nt, ct);
      RecF *recs = salloc((p.fs.n ? p.fs.n : 1) * sizeof(RecF)); int nr = 0;
      for (int j = 0; j < p.fs.n; j++) if (recursive(g, nms, nt, p.fs.v[j], &recs[nr])) nr++;
      TV ihs = {0};
      for (int j = 0; j < nr; j++) {
        TV a = tv_cat(recs[j].idx, tv_of((Term *[]){ mkApps(recs[j].f, recs[j].ys.v, recs[j].ys.n) }, 1));
        tv_add(&ihs, fresh(pis(recs[j].ys, mkApps(Cs[recs[j].k], a.v, a.n))));
      }
      Term *capp = mkApps(mkConst(ct->c, g->lparams), tv_cat(g->params, p.fs).v, np + p.fs.n);
      TV a = tv_cat(p.idxs, tv_of(&capp, 1));
      Term *mm = fresh(pis(tv_cat(p.fs, ihs), mkApps(Cs[p.k], a.v, a.n)));
      mins[i][c].cn = ct->c; mins[i][c].nf = ct->nf; mins[i][c].m = mm; mins[i][c].fs = p.fs;
      mins[i][c].recs = recs; mins[i][c].nrecs = nr;
      tv_add(&minors, mm);
    }
  }
  int *recNames = salloc(nt * sizeof(int));
  for (int i = 0; i < nt; i++) {
    char buf[4096];
    const char *sfx = mono_on ? mono_recSuffix : "";
    if (i < nblock) snprintf(buf, sizeof buf, "%s.rec%s", name_str(block[i]), sfx);
    else snprintf(buf, sizeof buf, "%s.rec_%d%s", name_str(g->first), i - nblock + 1, sfx);
    recNames[i] = name_intern(buf);
  }
  TV pre = tv_cat(tv_cat(g->params, tv_of(Cs, nt)), minors);
  GenRec *recs = salloc(nt * sizeof(GenRec));
  for (int i = 0; i < nt; i++) {
    TV ix = tv_cat(idxv[i], tv_of(&xs[i], 1));
    Term *rty = pis(tv_cat(pre, ix), mkApps(Cs[i], ix.v, ix.n));
    int nc = g->types[i].nctors;
    Rule *rs = salloc((nc ? nc : 1) * sizeof(Rule));
    for (int c = 0; c < nc; c++) {
      Minor *mi = &mins[i][c];
      TV ihv = {0};
      for (int j = 0; j < mi->nrecs; j++) {
        RecF *r = &mi->recs[j];
        Term *fy = mkApps(r->f, r->ys.v, r->ys.n);
        TV a = tv_cat(tv_cat(pre, r->idx), tv_of(&fy, 1));
        tv_add(&ihv, lams(r->ys, mkApps(mkConst(recNames[r->k], recLevels), a.v, a.n)));
      }
      TV body = tv_cat(mi->fs, ihv);
      rs[c].ctor = mi->cn; rs[c].nf = mi->nf; rs[c].rhs = lams(tv_cat(pre, mi->fs), mkApps(mi->m, body.v, body.n));
    }
    recs[i].ty = rty; recs[i].rules = rs; recs[i].nrules = nc;
  }
  for (int i = 0; i < nt; i++) {
    recs[i].ty = back(g, recs[i].ty);
    for (int c = 0; c < recs[i].nrules; c++) {
      recs[i].rules[c].ctor = backName(g, recs[i].rules[c].ctor);
      recs[i].rules[c].rhs = back(g, recs[i].rules[c].rhs);
    }
  }
  /* compare */
  int idx = -1;
  for (int i = 0; i < nt; i++) if (recNames[i] == name) { idx = i; break; }
  if (idx < 0) err("recursor not generated for this block");
  int gnmin = 0; for (int i = 0; i < nt; i++) gnmin += recs[i].nrules;
  if (d0->np != np_) err("recursor: number of parameters");
  if (nt != nmot) err("recursor: number of motives");
  if (gnmin != nmin) err("recursor: number of minor premises");
  if (kflag != k_) err("recursor: K flag");
  if (!defeq(recs[idx].ty, ty)) err("recursor type differs from the generated one");
  if (recs[idx].nrules != nrules) err("recursor: number of rules");
  char buf[4096];
  for (int c = 0; c < nrules; c++) {
    Rule *gr = &recs[idx].rules[c], *r = &rules[c];
    if (gr->ctor != r->ctor) { snprintf(buf, sizeof buf, "recursor rule for %s: expected %s", name_str(r->ctor), name_str(gr->ctor)); err(buf); }
    if (gr->nf != r->nf) { snprintf(buf, sizeof buf, "recursor rule for %s: number of fields", name_str(r->ctor)); err(buf); }
    if (!defeq(gr->rhs, r->rhs)) { snprintf(buf, sizeof buf, "recursor rule for %s differs from the generated one", name_str(r->ctor)); err(buf); }
  }
  srelease(mark);
}
