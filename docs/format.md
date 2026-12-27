# The derivation format

A derivation says how each declaration of a module was checked, as a sequence that a second checker can
replay without searching. It is not evidence by itself: a step counts only once it has been replayed.

- A **fact** is an equation `t == s` (definitional equality, or a reduction step), a typing `t : T`, or,
  in the mode `no-universes`, that one type is a subset of another. It names the rule that gives it and its
  premises, the earlier facts it rests on.
- Facts are numbered in order. A fact shown once is referred to by its number wherever it is needed again.
- Only facts that a declaration's root facts reach are written, premises first. Facts of attempts that
  failed are never written.
- The rules are described where the facts are made, in `src/tc.c`. The rule `missing` marks a fact that
  the recorder did not find; these are counted and reported.

## As text

One s-expression a line (`EXPOUND_DERIVATION_FORMAT=text`, or `expounder --text x.deriv` for a binary file):

```
(m "RULE" VERSION)                                                          the rule for the levels, first
(l ID zero) (l ID succ L) (l ID max L L) (l ID imax L L) (l ID param "p")   levels
(t ID sort L) (t ID const "c" (L ...)) (t ID var I TY [VAL]) (t ID app F A) (t ID lam V B)
(t ID pi V B) (t ID let V B) (t ID lit N) (t ID proj "S" I E)               terms
(p ID) (q ID)                                                               marks on terms (proofs)
(e ID RULE LHS RHS (PREMISES) (AUX TERMS) (NUMBERS))                        equations
(y ID RULE TERM TYPE (PREMISES) (AUX TERMS) (NUMBERS))                      typings
(d "name" KIND ("u" ...) TYPE [VALUE] (ROOT FACTS) SEQ)                     declarations
(i "S" ind NP NI ("c" ...) REC)                                             of an inductive type
(i "c" ctor "S" NP NF)                                                      of a constructor
(i "S.rec" rec NP NI MOTIVES MINORS K)                                      of a recursor
```

The first record names the rule for the universe levels by which the derivation was made; see below.

`SEQ` is the declaration's place in the order in which the module's were checked.

The `(i ...)` record comes after the `(d ...)` record of each inductive type, constructor and recursor. With it a reader
needs no file but the derivation:

- a type: how many parameters and indices, its constructors in order, and whether it is recursive (1 or 0);
- a constructor: its type `S`, the parameters of `S`, and how many fields follow them;
- a recursor: how many parameters, indices, motives and minor premises, and whether it reduces on any proof (`K`, 1 or 0).

What a declaration's facts and terms rest on must come before it in this order, or its proof could be a circle. That includes what a
rule rests on without naming it: `nat`, on the theorems `ImplAux.NatOp.*` of its operation (`src/natops.h`). The program refuses such a
declaration when it writes it ("circular: ..."), one with a step that has no reason ("no reason: ...", rule `missing`), and an inductive type without one of its constructors; `src/scan.c` lists both for finished
derivations (`PREFIX.wrong.tsv`), and `sem_derivs.py` stops at them.

A variable is its number and its type. A reader that goes by the numbers alone, as the kernel checker does, must not meet two variables of
one number where a rule closes one of them: neither may its type name the number, nor may what is under it use the number at another type. Only
the numbers from -2^30 down, which a substitution gives to a binder that it renames, can be in the variable's own type; the reader tells
these apart by how often. `src/scan.c` lists what breaks this in `PREFIX.wrong.tsv`, too (`tests/variables.sh`).

Like the rest of a derivation, this is a claim that the second checker has to compare with the types. Derivations written
before December 2026 have no such records. The readers from before then ignore them in binary files and stop at them in text files.

## The rule for the universe levels

A derivation is right only for the rule by which its levels were checked, and a model proves the steps of one rule. So the first
record of each derivation names it, `(m "RULE" VERSION)`:

| rule | version | `EXPOUND_MODE` | |
|---|---|---|---|
| `lean-universes` | 1 | `lean` | Lean's own levels |
| `limit-stages` | 1 | `no-universes` | sorts are limit stages of the sets, a larger one contains the smaller, and a dependent function type lies above its domain |
| `size-bounds` | 1 | `zfc` | a sort bounds the size of its types, a larger one contains the smaller, and every function type lies above its domain; the typing of `fun x : A => t` has the premises that `A` is in a sort, too |

`expounder --modes` prints the table (`shared/mode.c`).

- The record is there exactly once, in every derivation, those without declarations too, and has exactly these two fields. In a text file
  it is the first line; in a binary one it comes right after the marker, as a text record: the byte `02`, the length, the text. So a binary
  file for `limit-stages` starts with `FF 4D 4C 43 42 33`, `02 14` and `(m "limit-stages" 1)`.
- A reader compares the name and the version with those that it was made for, and refuses any other. It refuses a second entry, too,
  and one in another place.
- In a derivation in blocks it is the first record of the kept part. The part that a run appends to a derivation has none: the run stops if the
  derivation that it extends has another rule, or none. `--post` copies it.
- Settings that only change how a proof is found are not in it.
- **The version goes up** when a checker made for the version before could no longer check what is written, or would check it by another
  rule. It also goes up when the expounder accepts something new under the rule that an older checker may not know.
- Derivations from before December 2026 have no such record. A reader takes one only if it is told which rule to assume
  (`sem_derivs.py --assume-rule`, `sem_assume_rule`), and never if the derivation names a rule itself.
- The `.bnd` files beside the derivations for `size-bounds` have the same record as their first line, as long as there are such files: the
  bounds are to become a part of the derivation. `tools/bounds.c` copies it from the derivation. After it comes a line `(b "NAME" N ("P" K) ...)` for each declaration of the module: the largest of N and of each parameter P plus K bounds the
  levels that its typing needs. The checkers refuse one that is too small.

- A level file has the same name and version in its first line, `"rule":{"name":"limit-stages","version":1}` (`shared/ndjson.h`). Programs from
  before that pass over it.
- A level file can end with a line `{"without":[<names>]}`: declarations of the export that do not fit its levels, as they use a constant that has another number of
  level parameters in the file. They are not read. A file that has such declarations and does not name them is refused, unless the
  list of needed names is without them. Programs from before December 27, 2026 refuse a file with this line.

`src/scan.c` gives the rule in the last column of `PREFIX.mod.tsv`, as `limit-stages 1`, or `-`. `sem_derivs.py` compares all derivations of a set
with it before any session starts. The tests are in `tests/modes.sh`; `tests/rule.sh` checks a type for
each line of the three rules (`tests/rule/expected.tsv`).

## Binary

The same records, smaller; this is the default. The layout is described at the top of `src/format.c`.
Files start with the byte `0xFF` and the marker `MLCB3`. The marker dates from when the program was called
mlcheck. It stays, because existing files and their readers in Isabelle depend on it.

`expounder --index x.deriv` writes `x.deriv.idx`, the places of the records in the file (`src/index.c`).

## The files that a derivation was made from

A run on Lean's export with `EXPOUND_DERIVATION_DIR=<dir>` writes `<dir>/sources.sha256`: the SHA-256 and the name of the
export and of the level file (`EXPOUND_LEVELS`), a line each, in the form of `sha256sum`. If the file is there, lines are
added, so with derivations of several runs in one folder it has the files of all of them. Nothing in a derivation is
checked with it: it says which files to look at if one asks whether this is the proof that Lean checked. Modules read
from `.sexp` files are not in it.

Files written before the renaming end in `.cert` and have the same contents.
