# The derivation format

A derivation says how each declaration of a module was checked, as a sequence that a second checker can
replay without searching. It is not evidence by itself: a step counts only once it has been replayed.

- A **fact** is an equation `t == s` (definitional equality, or a reduction step), a typing `t : T`, or,
  with `EXPOUND_STAGES`, that one type is a subset of another. It names the rule that gives it and its
  premises, the earlier facts it rests on.
- Facts are numbered in order. A fact shown once is referred to by its number wherever it is needed again.
- Only facts that a declaration's root facts reach are written, premises first. Facts of attempts that
  failed are never written.
- The rules are described where the facts are made, in `src/tc.c`. The rule `missing` marks a fact that
  the recorder did not find; these are counted and reported.

## As text

One s-expression a line (`EXPOUND_DERIVATION_FORMAT=text`, or `expounder --text x.deriv` for a binary file):

```
(l ID zero) (l ID succ L) (l ID max L L) (l ID imax L L) (l ID param "p")   levels
(t ID sort L) (t ID const "c" (L ...)) (t ID var I TY [VAL]) (t ID app F A) (t ID lam V B)
(t ID pi V B) (t ID let V B) (t ID lit N) (t ID proj "S" I E)               terms
(p ID) (q ID)                                                               marks on terms (proofs)
(e ID RULE LHS RHS (PREMISES) (AUX TERMS) (NUMBERS))                        equations
(y ID RULE TERM TYPE (PREMISES) (AUX TERMS) (NUMBERS))                      typings
(d "name" KIND ("u" ...) TYPE [VALUE] (ROOT FACTS))                         declarations
```

## Binary

The same records, smaller; this is the default. The layout is described at the top of `src/format.c`.
Files start with the byte `0xFF` and the marker `MLCB3`. The marker dates from when the program was called
mlcheck. It stays, because existing files and their readers in Isabelle depend on it.

`expounder --index x.deriv` writes `x.deriv.idx`, the places of the records in the file (`src/index.c`).

Files written before the renaming end in `.cert` and have the same contents.
