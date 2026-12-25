# The level solver

It finds universe levels for a proof with which Leanabelle's model needs no universe axioms, and writes them as a level file, which
the expounder reads (`EXPOUND_LEVELS`). `docs/run.md` has its place on the way from an export to derivations, `solver/scripts/LEVELS.md` says how a round goes. `build.sh` builds it as `solver/src/mlcheck.exe`,
the name that its scripts use; its settings are called `MLCHECK_...`, except those for exports and level files (`EXPOUND_...`).

| | |
|---|---|
| `solver/src/` | the program |
| `solver/scripts/` | rounds (`level_round.sh`, `levels.sh`), modules solved at the same time (`parallel.py`), what is taken from an earlier round (`reuse.py`), tests (`test_small.sh`, `test_levels.sh`, `test_reuse.sh`, `test_order.sh`, `test_uses.sh`, `test_time.sh`), and the settings and helper scripts of the runs that led to round h7u, some with paths of the machines they were used on |
| `solver/tools/` | reading the solver's listings (`MLCHECK_LUSES`, `MLCHECK_DEPS`, failing units) |
| `shared/` | `ndjson.c`, `ndjson.h`: Lean's export and level files, for both programs. `solver/src/expounder.h` stands for the expounder's header there |

    EXPOUNDER=$PWD/expounder.exe SOLVER=$PWD/solver/src/mlcheck.exe bash solver/scripts/test_small.sh    # and test_reuse.sh

Its history came with it, filtered to these files, from another repository. The tag `level-solver-h7u` is the version that made round h7u. It has the change
"a constant with added level parameters gets its own levels at each use"; without it, constructors, recursors and projections of structures with
parameters for their heights get too few of them (`Tensor.Layout.rec` 5 instead of 9).

## Files that both programs have

Solver and expounder come from the same checker, mlcheck, and went their own ways from December 2026 on. These pairs are not merged; a
correction in one may be needed in the other. Functions: in both, and of these with the same text.

| `solver/src/` | `src/` | functions | how they differ |
|---|---|---|---|
| `ind.c` | `ind.c` | 27, 23 the same | nearly the same. Solver: nested occurrences compared without their heights, seed parameters, recursors of single instances |
| `util.c` | `util.c` | 38, 18 the same | expounder: per thread, names in chunks under a lock, memory counted |
| `term.c` | `term.c` | 68, 48 the same | solver: frees nodes, counts unknowns; expounder: nodes and ids per thread |
| `level.c` | `level.c` | 21, 12 the same | solver: 79 more, the solving itself (pairs of Lean's level and a height, constraints) |
| `tc.c` | `tc.c` | 113, 29 the same | solver: heights and what does not depend on levels (`cum...`, `mono...`), certificates; expounder: stages, inferred facts, cycles, derivations |
| `loader.c` | `loader.c` | 79, 44 the same | solver: relevelling, given modules, certificates; expounder: derivations, level files written, threads. `exportModule` and `implProj` read an export the same way in both: change them together |
| `main.c` | `main.c` | 5, 3 the same | settings, lists |
| `mlc.h` | `expounder.h` | | the main header |

`cert.c`, `certidx.c` (mlcheck's certificates), `state.c` (states of modules for the workers of a parallel run), `prof.c` and `memsites.c` are only the solver's.

## Future work

- The longest chain of modules that need each other (7 minutes) bounds a round. Most of it is in a few modules: `Mathlib.RepresentationTheory.Homological.Resolution`
  (96 s), `OAI.NumberTheory.Transcendence.Arith.Adele.Ray` (91 s), `...CFT.Lower` and `Mathlib.RingTheory.Smooth.Kaehler` (42 s each). The time there goes into
  substitution and the lookup of terms, not into the levels: `PROF=1 bash solver/src/build.sh`, `MLCHECK_PROF=<file>`, `solver/tools/prof.py`.
- **The old names.** The expounder was renamed, the solver not yet. It is still built as `solver/src/mlcheck.exe`; its settings are `MLCHECK_...` (sources, `solver/scripts/`,
  among them the `conf*.sh` of all rounds, and `solver/tools/`); it calls what it can write itself certificates, `.cert` (`cert.c`, `certidx.c`). To be renamed together with these: `build.sh`, which
  names the program, and `src/main.c`, `tools/derivs.py` and `tools/pass.py`, which refuse or drop `MLCHECK_...`. An earlier round's `.reuse.json` holds the names of the
  settings, so the first round after the renaming solves everything. To stay: the marker `MLCB3` in derivations (`docs/format.md`), and `docs/design.md`, which describes the program of then.
- **Two copies of the same code.** The pairs in the table above are kept apart by hand. The variable of a proof's projection (`implProj`) had to be corrected in both in
  December 2026. First candidates for `shared/`: `ind.c`, nearly the same in both, and the reading of an export (`exportModule`, `implProj`); `term.c` and `tc.c` differ in how they keep terms.
