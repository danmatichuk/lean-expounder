# Rounds from Lean's export to one level file

The solver reads a module of Lean's export: a line `proof.ndjson#<module>` of its list, or `proof.ndjson` for all of them, with
`EXPOUND_IMPLEMENTATIONS=1`. It is read by the expounder's own code: `src/ndjson.c` and `src/ndjson.h` are copies, to be replaced
together with the expounder's, and `exportModule` in `src/loader.c` follows the one there. Three files:

| file | what it has | setting |
|---|---|---|
| `proof.ndjson`, `proof.modules` | Lean's export, never changed | |
| `N.input.levels.ndjson` | what differs from it before solving: `ImplAux.DPair` over `Nat`/`Bool` replaced (`MLCHECK_NPAIR`), changed and new modules; Lean's levels | `EXPOUND_LEVELS_INPUT` |
| `N.levels.ndjson` | the round's result, for the expounder | `EXPOUND_LEVELS` |

A line `given proof.ndjson#<module>` takes the module from `EXPOUND_LEVELS`, an earlier round's result, each level paired with the
one before solving: what `given.py` does with `.sexp` modules. Only what `MLCHECK_NEEDED` names is taken.

`level_round.sh N proof.ndjson [modules.txt earlier.levels.ndjson]` does a round: input file, solver, level file, check.
`levels.sh` makes the level file from any list of solved modules; `round.sh` calls it if `LEVELS=proof.ndjson` is set, and packs the
level file in the place of the modules. Without that, and without export lines in a list, all is as before. The solver still writes
a `.sexp` file for each module it solves (`exp_N/`), the passes run on them (`PASS`), and the level file is made last.

`test_levels.sh small.ndjson round-folder modules.txt` runs two rounds and compares: all modules, then only those named.
