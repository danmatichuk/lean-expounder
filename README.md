# expounder

Lean's elaborator produces proof terms; the expounder expounds them into derivations.

It reads Lean 4 declarations, from Lean's own export (`.ndjson`) or as our `.sexp` module files, type-checks them, and writes for each module
a **derivation**: a numbered sequence of steps, each with its rule, its conclusion and the earlier steps it
rests on. A second checker can replay a derivation step by step without searching. [Leanabelle](https://github.com/danmatichuk/Leanabelle)
does this in Isabelle.

Nothing rests on trusting the expounder. A wrong step is refused when it is replayed. SMT solvers call
similar files proof certificates.

It is written in C, and is a port of mlcheck, a type checker in Standard ML. It isn't an implementation of
Lean: it has no parser, elaborator or tactics.

| | |
|---|---|
| `docs/run.md` | **the whole way, from Lean's export to derivations**, with the commands |
| `solver/` | the level solver, a program of its own that is built with this one: `docs/level-solver.md` |
| `shared/` | what both programs use: Lean's export and level files (`ndjson.c`), the rules for the universe levels (`mode.c`) |
| `src/` | the program; apart from it `scan.c`, which looks through finished derivations, and `sample.c`, a development tool |
| `docs/format.md` | the derivation format |
| `docs/design.md` | design notes and measurements, from the Standard ML version |
| `tests/` | small declarations that must pass and that must fail (`tests/sanity.sh`); `tests/arena.sh` runs the Lean Kernel Arena's, or our own small exports of the same form (`tests/arena.sh tests/small`, written by `make_small.py`); `tests/theorems.sh` tests `EXPOUND_THEOREMS`; `tests/levels.sh`: level files; `tests/left.sh`: declarations of the export that do not fit a level file; `tests/structures.sh`: what a derivation says of inductive types; `tests/circular.sh`, `tests/variables.sh`, `tests/scan.sh`: faults that `src/scan.c` must find; `tests/added.sh`: derivations of the small proof that the solver's `test_small.sh` leaves; `tests/modes.sh`: the rule that a derivation names; `tests/rule.sh`: what each mode takes and refuses, a type for each line of the rules (`tests/rule/`, by `make_small.py` too) |
| `tools/`, `lean/` | scripts around it, some with paths of the machines they were used on |

## Build

    ./build.sh        # both programs; gcc from /c/msys64/ucrt64/bin, -O2, GMP linked statically, 2 GB stack reserve

## Run

    ./run.sh <list file> [ignored] [time limit in seconds]
    ./expounder.exe <list file>             # or EXPOUND_LIST=<list file>

The list file has one module file per line, dependencies first. A line `statements <file>` loads a module
with its theorems taken by their statements. A line `<file>.ndjson` is an export written by Lean's exporter (`leanexport`,
format 3.1), and stands for all its modules; `<file>.ndjson#<module>` is one of them. The export does not say which module a
declaration is of: that is read from `<file>.modules` beside it (a line `module <name>`, then a line for each declaration,
a space before its name). Without that file the export is one module. An export can be given in place of the list.

    ./expounder.exe --check <file>.ndjson     # exit code 0: accepted, 1: rejected, 2: not known (a limit, or not readable)

Console lines (per declaration, TOTAL, `derivation: ...`), the TSV in
`EXPOUND_OUT` (M/S/F/T lines) and the derivation format are as in the Standard ML version. `EXPOUND_DERIVATION_REUSE=1`
extends a derivation: the run reads the existing derivation (`EXPOUND_DERIVATION_BASE`), writes
`<derivation>.part`, and the part is appended when the run succeeds.

### The export of a proof

`lean/ImplModule.lean` and `lean/ExportProof.lean` write the export and its module list, with the implementations of
Leanabelle's model (`Impl.x` for `x`) in it. The first is imported by a small module that is compiled:

    import <the module of the proof>
    import ImplModule
    #implementations "roots.txt" "GenImpl.also"

`roots.txt` has a constant's name a line, or `module <name>` for a module's theorems. Then

    lean/build_export.sh exportProof.exe                                  # once, with Lean 4.35's bin in PATH
    ./exportProof.exe GenImpl roots.txt GenImpl.also proof.ndjson         # LEAN_PATH as for compiling GenImpl

The GRH proof (146,485 constants, 4,303 modules, 1.4 GB): nine minutes for the implementations, two for the export.

### Implementations

With `EXPOUND_IMPLEMENTATIONS=1`, an export is taken as Leanabelle's model has it: `x` with the value of `Impl.x`, a name
`Impl.x` read as `x`, and inductive types left out that have no implementation and are neither structures nor the model's own.
A projection of a proof is written with the structure's projection function if the structure is implemented, else with its
recursor. `--check` on Lean's export alone needs none of this.

`EXPOUND_HASHES=<file>` writes a hash of the content of each declaration that is loaded with a `trusted` line, and
`tools/compare_hashes.py` compares two such files, so two exports in any form. (`EXPOUND_HASHES_BETA=1`: with the types of
binders head-reduced, which our `.sexp` exporter does in the values in which it rewrites a projection.)

### Only what some theorems need

`EXPOUND_THEOREMS=<name>,<name>...` or `EXPOUND_THEOREMS=@roots.txt` (a name a line, or `module <name>` for a module's
theorems) reads of an export, with its level file, only the declarations that these need; the others are not there at all.
Those are the constants in what a declaration says, and on from there; an inductive type with its constructors and
recursors; an implemented recursor with its equations (`ImplAux.Iota`), an operation on `Nat` with its theorems
(`ImplAux.NatOp`); and what literals, `Quot` and the stage settings use without naming it. The run prints how many there are.
A name that the export does not have ends the run with exit code 2. `EXPOUND_NEEDED=<file>` is another setting: it takes the
list as it is. Where a derivation is written, an inductive type is left out with its constructors and recursors if the list names none of
them; without one all types are kept. A line `optional <name>` in `EXPOUND_THEOREMS=@FILE` is for a name that need not be there.

`EXPOUND_SPLIT=<new module>=<module>:<name>,<name>...` puts these declarations of a module, with what they use of it, into a
module of their own right before it; the list then has a line for each (`PROOF.ndjson#<new module>`, `PROOF.ndjson#<module>`).

`tools/pass.py` makes a solved round's modules ready for derivations (proofs inside definitions as theorems, theorems between
levels; `--mode zfc` for the level rule of the plain HOL model), `tools/derivs.py` writes the derivations of a list in parts, with a heap limit, goes on after a stop, and says at the end whether the set is complete (`tools/derivs_check.py`, `--final` with the names that `tools/theory_names.py` takes from the final theories, `--checkers` for what the checkers' own code uses, by `tools/checker_names.py`; in mode `zfc` with the bounds of the levels, `tools/bounds.c`).
`tools/slice.py` cuts what some declarations need out of solved modules, for a quick check of a few.

### Level files

`EXPOUND_LEVELS=<file>.levels.ndjson` gives declarations that take the place of the export's, or are new: what the level
solver changes. `shared/ndjson.h` describes the form. The file holds the hash of its export, and is refused with another one. It also holds the rule for the universe
levels (`EXPOUND_MODE`) of the run that wrote it, and is refused in a run with another rule. One that does not say its rule, from
before December 2026, is read only if `EXPOUND_MODE` names the mode; the older switches do not count for that.
It is written from the solver's modules:

    EXPOUND_IMPLEMENTATIONS=1 EXPOUND_HASHES=export.hash ./expounder.exe list1    # list1: trusted proof.ndjson
    EXPOUND_LEVELS_FROM=proof.ndjson EXPOUND_LEVELS_HASHES=export.hash \
      EXPOUND_LEVELS_OUT=proof.levels.ndjson ./expounder.exe list2                # list2: a line trusted <file>.sexp for each module

The hashes decide what is written, so they must be of that same export: the hash file ends with the export's SHA-256, and is
refused with another export, without that line (an older file, or a run that did not end), or if it was made with a level file
or another `EXPOUND_HASHES_BETA`. A declaration is left to the
export only if it is the same there with every level written the same way (`max u u` is not `u`), up to the names of bound
variables. A module of which the export has nothing is added, after the last module that it uses. Names, levels and
expressions that the export has, or an earlier line, are named by their numbers and not written again.

The file has its name only once it is complete. If a module cannot be read, or a declaration cannot go into the file, the run
prints `level file: left out: ...`, writes no file and ends with exit code 2. A declaration that fails, or uses a constant that
is nowhere, is written all the same: the file says what the solver gave, not that it is right.

A new round can keep part of an earlier one: with `EXPOUND_LEVELS=<earlier file>`, a line `trusted proof.ndjson#<module>` of
list2 takes that module as the earlier file has it, and the new file has both. (`EXPOUND_LEVELS_INPUT` is for the level solver,
which shares `shared/ndjson.c`: what was changed before solving.)

The solver's modules need the settings of its own check, when a level file is written from them, when it is read, and when
they are checked:

    export EXPOUND_MODE=no-universes EXPOUND_STAGE_NEED=<a file that is written> EXPOUND_CUM_SAME=@same.txt   # same.txt comes with the solver's rounds

Without `EXPOUND_STAGE_NEED`, constants are compared at different levels only if their `._stage` theorems are in the modules:
a round's own output has none, and most of it fails. (`src/stages.c` says more.) With it, places are taken as equal that a derivation has
to prove, so a run with both stops.

`EXPOUND_MODE=zfc` is the level rule of the plain HOL model: every function type `A -> B` is a stage
above `A`, whether or not `B` depends on the argument, and a structure is in the maximum of its fields' sorts.
The typing of an abstraction states its domain's sort, which that model's rule asks for.
The model has 32 sorts, so its checkers also need the bounds of each declaration's levels, `X.bnd` beside `X.deriv`, written by
`tools/bounds.c` from the derivations as text.

## Environment variables

A setting under its old name (`MLCHECK_...`) stops the run with a message that gives the new one.

`EXPOUND_MODE` chooses the rule for the universe levels, for the expounder and the level solver (`shared/mode.c`; `expounder --modes` lists them):

- `lean` (the default): Lean's own levels.
- `no-universes`: the stage model, whose sorts are sets of ZFC, without universe axioms.
- `zfc`: the strict rule, for the model in plain HOL. Each sort bounds the size of its types.

The last two also set `EXPOUND_CTOR_STUCK=0`,
`EXPOUND_CUM_STAGETY`, `EXPOUND_CUM_STAGEVAL` (`Cardinal,Ordinal`) and `EXPOUND_CUM_NOT` (`Cardinal.univ,Ordinal.univ`), where they are not set. For the solver `zfc` also sets how it searches (`zfcSettings` in `solver/src/main.c`).

The switches from before (`EXPOUND_STAGES`, `EXPOUND_STRICT`, `MLCHECK_RL_STAGES`, `MLCHECK_RL_STRICT`, `MLCHECK_RL_NOINDRULE`) are gone. One that is set stops the run.
A derivation names its rule in its first record (`docs/format.md`).

Same meaning as in the Standard ML version (`docs/design.md` describes them under their old names):
`EXPOUND_DECL_SECONDS`, `EXPOUND_TEMP_LIMIT`, `EXPOUND_VERBOSE`, `EXPOUND_OUT`, `EXPOUND_INST_ARGS`,
`EXPOUND_CHEAP_BETA`, `EXPOUND_DERIVATION_NAT_UNFOLD`, `EXPOUND_NODE_LIMIT`, `EXPOUND_ENV_CACHE_LIMIT`,
`EXPOUND_ERR_DEPTH`, `EXPOUND_ABBREV_ARGS`, `EXPOUND_INHERIT_TYPES`, `EXPOUND_ARGS_RULE`,
`EXPOUND_CLASSES`, `EXPOUND_DERIVATION`, `EXPOUND_DERIVATION_BASE`, `EXPOUND_DERIVATION_REUSE` (in run.sh),
`EXPOUND_BUDGET`, `EXPOUND_PROGRESS`.

`EXPOUND_REC_DEPTH` (64): how many constructors a type may have for a comparison theorem of a recursor over it, about.

`EXPOUND_STOP_UNREAD=1` ends the run, with exit code 2, at the first module that cannot be read, is empty or is cut off.
Without it such a module is reported, counts as having no declarations, and the run goes on.

New in the C version:

- `EXPOUND_STACK_MB` (default 1536): the recursion depth limit, checked as stack use. Going over it
  gives the same outcome as Poly's stack overflow does in SML.
- `EXPOUND_HEAP_MB` (default 12288): the limit on the checker's own arenas and nodes.
- `EXPOUND_MEMDEBUG=1`: prints the memory used by nodes, variable sets, arenas and tables at the end.
- `EXPOUND_CTRACE=1`: prints every derivation fact made and linked, and every defeq call. The same
  lines from an SML copy with trace prints were used to diff the two versions.
- `EXPOUND_ARGS_RULE` (default `near`): when two applications of the same abbreviation are compared, whether their
  arguments are compared before both are unfolded. `near`: if the inspected arguments have the same head and the same free
  variables. `table` was the only default before 22 December 2026: if they are the same or known equal. OpenAI's GRH proof
  (4,808 modules, with the evaluation equations): 97.0 million facts with `table`, 75.2 million with `near`, nothing that
  passed fails. `all` saves 1.6% more on 17 costly proofs. For the derivations of the older runs, set `table`.
- `EXPOUND_THREADS`: with more than one, a worker cannot use the results that the main thread keeps for closed terms, so
  derivations get larger (10%, 24% and 74% more facts with four threads on three modules). One thread writes the fewest facts.
- `EXPOUND_ONLY=<name>`: checks only that declaration; the others are taken as trusted.
- `EXPOUND_DERIVATION_DIR=<dir>`: one derivation per module that is not trusted, `<dir>/<module>.deriv`, and `<dir>/sources.sha256`
  with the checksums of the export and the level file (`docs/format.md`).
- `EXPOUND_KEEP_TERMS` (default 1): the temporary tier's hash table is never cleared, so a term
  made again is the same node, and a derivation states it once. `EXPOUND_TEMP_LIMIT` then bounds
  only the caches. With 0, the table is cleared past that limit, as in the SML version: the nodes
  stay allocated either way, and re-made terms are written again (BitVec.Lemmas: 709 MB
  of derivation against 397 MB, and slower).
- `EXPOUND_UNFOLDS=1`: counts delta and iota steps per constant and prints the 25 most frequent of
  each at the end. With `EXPOUND_UNFOLDS_OF=<constant>`, every unfolding of that constant is
  printed, with the defeq problem that led to it (lazy delta, whnf or an equation rule) and the
  first place where its two sides differ; `EXPOUND_UNFOLDS_SHOW=<n>` prints the n-th unfolding of
  every constant. Use them with `EXPOUND_ONLY` on a slow declaration. `EXPOUND_UNFOLDS_STOP=<n>`
  traps at the n-th unfolding of `EXPOUND_UNFOLDS_OF`, for a backtrace:
  `gdb -batch -ex run -ex "bt 60" --args ./expounder.exe <list>` (gdb from MSYS2 UCRT64).

## Not implemented

- Tracing and profiling knobs: `EXPOUND_TRACE*`, `EXPOUND_PROFILE*`, `EXPOUND_PROFILE_TIME`,
  `EXPOUND_VARCHECK`, `EXPOUND_APP_NODES`.
- `EXPOUND_GC_DECLS`, `EXPOUND_SAVE` / `EXPOUND_LOAD` (Poly heap save and load),
  `EXPOUND_LOAD_FACTOR`.
- `EXPOUND_CHEAP_PROJ` and `EXPOUND_ARGS_BUDGET` (off by default in SML; the C version always runs
  the default rules).

## Known differences

- Nodes are never freed: dropping a cache tier clears its tables, but the nodes stay allocated. Memory
  is still far below the SML version's (see the measurements in the port report).
- Stack and heap limits are the C ones above, not Poly's; a declaration near a limit may end
  differently.
- The "full GCs for the heap check" count in the statistics is always 0; heap MB means the C arenas.
- Variable ids are int32 and node ids uint32.

## License

BSD 3-Clause ([LICENSE](LICENSE)), except as listed in [NOTICE](NOTICE): `lean/KReplay.lean` is under the Apache License,
Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE)), as Lean is.
