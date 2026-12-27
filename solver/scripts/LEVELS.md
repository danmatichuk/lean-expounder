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

`level_round.sh N proof.ndjson` does a round: input file, solver, level file, check. What an earlier round in the folder has solved
already is taken from it (next section); `ALL=1` solves every module. `level_round.sh N proof.ndjson modules.txt earlier.levels.ndjson`
solves the named modules and takes the others without looking whether they still fit.
`levels.sh` makes the level file from any list of solved modules; `round.sh` calls it if `LEVELS=proof.ndjson` is set, and packs the
level file in the place of the modules. Without that, and without export lines in a list, all is as before. The solver still writes
a `.sexp` file for each module it solves (`exp_N/`), the passes run on them (`PASS`), and the level file is made last.

`FROM=<list>` makes the input file from an earlier round's own input, all its `.sexp` modules with Lean's levels: so the round
starts from the same declarations as that one did, whatever the export has. (`changed/` alone takes whole modules in place of the
export's.)

A round ends with the declarations that it could not solve, by name and with the reason, also in `N.unsolved.txt` (`unsolved.py`).
The level file does not have them, so a reader sees them as Lean has them. A unit whose level constraints fail counts as "ok" in the
solver's TOTAL, but is in this list. Declarations that `need.txt` does not name are not tried, and not listed (inductive types are).

An added module of the input in which nothing is needed is not in the level file, nor one whose declarations all name a constant that is not
there (two in h7u; no other module could use them in a round that solves all). `N.left.txt` names these, and a round that takes
modules from that level file skips them and says how many. An added module that is missing for another reason stops it. For a round made
before there was such a list, `left.py N proof.ndjson` in its folder makes it.

## The rule for the levels

`level_round.sh --mode no-universes N ...` says which rule the levels are solved for (`EXPOUND_MODE`, see the README): this one,
which a round also has without `--mode`, or `zfc`. `levels.sh` takes `lean`, too, for Lean's levels, as in the input file. `mode.sh` has what both
share. Without a mode `MLCHECK_RELEVEL` solves for an older rule, in which the universes are proper classes; `EXPOUND_MODE=lean` refuses it, as
the result does not have Lean's levels.

A level file says its rule. An earlier level file for another rule stops the round, the input file must have Lean's levels, and `reuse.py` takes
nothing from a round whose level file is for another rule or does not say one. `--mode` must be given for an earlier file or an input file that
does not say its rule.

## Modules solved at the same time

`level_round.sh` solves 8 modules at a time; `WORKERS=<number>` sets another number, `WORKERS=1` is one process that takes one module after
the other. `parallel.py` starts the processes (`mlcheck --worker`) and gives each a module as soon as all that it uses are solved, those with
the longest chain of others waiting for them first; how long a module takes it knows from the earlier rounds' `.tsv` files in the folder.
What a module uses comes from `expounder --modules`, as for the next section. A process that needs a module solved by another one loads its
state: the declarations as they were in that process, with the solved heights and without proofs (`state.c`; `states_N/`, removed at the
end). Nothing is checked again for that. What it has of later modules is hidden from it, so that each module is solved with what it would have in one
process. `N.out` and `N.tsv` are in the order of the list as before; `N.workers.txt` says when each module was solved, and by which process.

Whether that list of uses is complete is checked while it runs: each process says of every module which modules' declarations it asked for, also
those that no term names, and which names it did not find. A module that the list does not have among the uses, given or not, stops the round with
an error that names both modules; it is not counted as a declaration that could not be solved. The reuse in the next section takes the same list
(`closure` in `parallel.py`), and `test_uses.sh` tests this with a module X and its X.impl. A constant that is nowhere in the input, because
`need.txt` does not have it, is still an unsolved declaration, with one process and with several.

The level file is the same to the byte for any number of processes and any order in which modules finish. What a process has found out while it
solved a declaration (reductions, equal terms, types of terms) is dropped when it is done, and what is found out about a declaration depends on that
declaration only. `SEED=<number>` starts the modules that are ready in a random order, to test this. The `.sexp` files in `exp_N/` can number their expressions
otherwise; what they say is the same. What can still differ, with one process too, is a declaration that a limit of time stops on a busy computer:
it is in `N.unsolved.txt`, and the next round solves it again.

The levels can depend on how the input is written: the solver gives an expression its levels once for each time it is written, so one that a `.sexp`
file writes twice can get two, and Lean's export, which writes it once, one. In the whole proof this changes one theorem, `rank_le_one_iff`, against
h7u: `fun c => c ≤ 1` on cardinals, twice in h7u's input. Its statement has the same levels, and its proof checks with either.

The whole proof (h7u's 4,870 modules, on machine B, an i9-14900KF) takes 7 minutes with 8 processes, all levels as in round h7u. Together they
solve for 42 minutes. The longest chain of modules that need each other takes 426 s, so more than 8 processes gain nothing; estimated for 4:
11 minutes. The 8 have up to 15 GB of memory together, one of them up to 5;
a limit on committed memory must be higher: 17.5 GB stopped 8 after five minutes, while 5 stayed at 15.1 GB (11 minutes).

A process that stops ends the round. `HEAP` is the limit of each process, not of all together.

## Modules taken from an earlier round

A round that ends writes `N.reuse.json`: the settings, the programs, and a key for each module. The next one (`reuse.py`) takes the
earlier round that has the most to give, or the one named by `EARLIER=<level file>`, and prints how many modules it took and why the
others are solved; `N.reuse.txt` has the reason for each. If in doubt, a module is solved.

All modules are solved if one of these is different, and the output names it:
- a setting (`MLCHECK_...`, `EXPOUND_...`, from `conf.sh`, the environment or `level_round.sh`, `HEAP` too). If it names a file, such as
  `same.txt`, `nothm.txt` or `lift.txt`, the file's content counts. A list counts as a whole: one line more, and all is solved again.
- the solver, the expounder (their files), `levels.sh` or `mode.sh`. The same sources built in the same place give the same file.
- the rule for the levels: the one that the earlier level file names.
- the earlier results: level file, hashes and list of unsolved declarations must be as the round left them.
- `PASS` is set: it may change modules after the solver.

A module's key is a hash of what the solver reads of it (`expounder --modules`): its declarations with implementations and the input
level file in place, only those that `need.txt` names, and the keys of all modules it uses. Among those are what the solver uses
without its name being there: the equations of a recursor for modules that use the recursor's type, and modules with something about `Nat`,
`Bool`, `Quot`, `Eq` or pairs for all modules after them. A module is solved if
- its key is another one, so it or a module that it uses has changed, or it is new;
- it has a declaration that the earlier round could not solve. The level file lacks that one, and a reader would have it as Lean has it.
  Modules that use this one are still taken, and at the end the round looks whether it came out as before;
- a limit of time, nodes or memory stopped one of its declarations, or it uses such a module: another run may get further.

Another export of the proof is no obstacle as long as the earlier one is still in its place: the levels taken are first written
again for the new export (`EXPOUND_LEVELS_MOVE`, `N.moved.levels.ndjson`). This needs both exports in memory.

At the end the round compares: what was taken must have the hashes that it had, and so must the modules solved again only for an
unsolved declaration. If not, it says `REUSE FAILED` and stops; then `ALL=1` is the way. A round with `modules.txt` or `PASS`, or
during which a setting, list, program or input changed, writes no `N.reuse.json`.

The number of processes (`WORKERS`) does not count, as the levels do not depend on it: another number solves nothing again.

`test_order.sh` lets one process go back to an earlier module, as happens with several; `test_reuse.sh` changes one thing at a time on the small proof, and compares each round with one that solves everything.
`test_time.sh`: a height is a graph with shared parts, and each part is worked out once (`seenAt`, `nf_eval` in `level.c`), however long it is written out.
The solving of a declaration's heights has the time of a declaration too (`MLCHECK_DECL_SECONDS`, for the heights alone `MLCHECK_RL_SECONDS`), but in counted
steps and not by the clock (`RL_SECOND` in `level.c`; a counted second is about two on a fast processor), as is what each search in it may take. So the levels do not
depend on how busy the computer is. One that runs out has the line `HEIGHTS .. not solved in N s of counted steps`.
The clock stops the heights of a declaration only after far more than that (`MLCHECK_RL_CLOCK`, 60 s and ten times the counted seconds). Then it is `stopped by the clock`:
listed as unsolved, with Lean's levels, and not taken over by a later round.

`MERGE=<file with the results' names>` merges level parameters after solving (`../src/merge.cpp`, `docs/run.md`); `test_merge.sh` tests it.

`test_levels.sh small.ndjson round-folder modules.txt` runs two rounds and compares: all modules, then only those named.
