# Rounds from Lean's export to one level file

The solver reads a module of Lean's export: a line `proof.ndjson#<module>` of its list, or `proof.ndjson` for all of them, with
`EXPOUND_IMPLEMENTATIONS=1`. It is read by the expounder's own code, `shared/ndjson.c`, and `exportModule` in `solver/src/loader.c` follows the one in
`src/loader.c`. Three files:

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

`FROM=<list>` makes the input file from an earlier round's own input, all its `.sexp` modules with Lean's levels: so the round
starts from the same declarations as that one did, whatever the export has. (`changed/` alone takes whole modules in place of the
export's.)

A round ends with the declarations that it could not solve, by name and with the reason, also in `N.unsolved.txt` (`unsolved.py`).
The level file does not have them, so a reader sees them as Lean has them. A unit whose level constraints fail counts as "ok" in the
solver's TOTAL, but is in this list. Declarations that `need.txt` does not name are not tried, and not listed (inductive types are).

An added module of the input in which nothing is needed is not in the level file. `N.left.txt` names these, and a round that takes
modules from that level file skips them and says how many. An added module that is missing for another reason stops it. For a round made
before there was such a list, `left.py N proof.ndjson` in its folder makes it.

`test_levels.sh small.ndjson round-folder modules.txt` runs two rounds and compares: all modules, then only those named.
