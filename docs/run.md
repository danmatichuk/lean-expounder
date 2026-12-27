# From Lean's export to derivations

What is run for a whole proof, in order. `$X` is this repository, built (`build.sh`); all steps in one folder. The checker in Isabelle
goes on from the derivations: `Semantic/README.md` of Leanabelle.

| step | program | gives |
|---|---|---|
| 1. export | Lean, `lean/ExportProof.lean` | `proof.ndjson`, `proof.modules` |
| 2. universe levels | the level solver, `solver/scripts/level_round.sh` | the round's solved modules and level file |
| 3. final level file | `solver/scripts/levels.sh` with `tools/pass.py` | `final.levels.ndjson` |
| 4. derivations | the expounder, `tools/derivs.py` | `d/derivs/<module>.deriv`, `d/list`; for the model in plain HOL also `<module>.bnd` |
| 5. a look at the set | `tools/derivs_check.py`, `src/scan.c` | what makes it useless, if anything; tables of what is in it |

The levels are checked by one rule in all steps, chosen with `EXPOUND_MODE` for the expounder and the level solver: `no-universes` for a proof
that goes to the model without universe axioms, `zfc` for one that goes to the model in plain HOL, `lean` for Lean's own levels. The scripts here
take it as `--mode MODE`, or from `EXPOUND_MODE`, and are for `no-universes` without either. A level
file and each derivation name their rule (`docs/format.md`). A level file from before December 2026 does not: with one, `--mode` must be given.

Nothing after step 5 trusts any of this: a derivation is replayed, and what the theorems say is seen in Isabelle.

## 1. The export

`README.md`, "The export of a proof": a small Lean module adds the implementations of Leanabelle's model, then

    ./exportProof.exe GenImpl roots.txt GenImpl.also proof.ndjson

The export is never changed after this. What is changed goes into level files beside it.

## 2. The levels

The model needs no universe axioms if the levels are chosen for it. The folder `r_g1/` has the settings of a round `g1`:

| file | |
|---|---|
| `conf.sh` | the solver's settings, `MLCHECK_...`; those of the last rounds are in `solver/scripts/conf*.sh`, a short set is in `test_small.sh` |
| `need.txt` | the names to solve for, one a line |
| `lift.txt` | can be empty |

`same.txt` and `nothm.txt` of `solver/scripts/` are copied into the folder itself. Then

    export EXPOUNDER=$X/expounder.exe SOLVER=$X/solver/src/mlcheck.exe
    bash $X/solver/scripts/level_round.sh g1 proof.ndjson

`g1.levels.ndjson` is the round's level file, `g1.levels.list` its modules, `g1.unsolved.txt` the declarations without a solution: they matter only
if a result needs them, which step 4 shows. `solver/scripts/LEVELS.md` has the rest: rounds that start from an earlier one, several
processes, memory.

**For the model in plain HOL** (`zfc`) the round is

    bash $X/solver/scripts/level_round.sh --mode zfc g1 proof.ndjson

This rule asks more of the levels: every sort bounds the size of its types, so a function type can be no lower than its domain and its values. Many types come out
higher than in Lean. What is general in the search for such levels is set by the mode itself (`zfcSettings` in `solver/src/main.c`; `conf.sh` can set each otherwise). `conf.sh` has
what belongs to one proof, above all lists of names: which declarations get level parameters of their own (`MLCHECK_RL_POLYTHM`, `_POLYDEF`, `_POLYIND`, `_WIDEFIELD`), and exceptions to it.
Memory: 8 processes on a whole proof of 4,774 modules needed up to 26.7 GB together, and up to 26.9 GB in mode `no-universes`. Allow 30 GB in both, or set `WORKERS=<number>` lower; `HEAP` limits each process, not all together.
Some proofs have to be changed for the rule; the changed declarations are then in the round's input (`INPUT`). A theorem may say something else at other levels: compare the statements of the results with Lean's.

**Fewer level parameters.** The solver gives declarations many parameters, most of which have the same value wherever the declaration is used.

    echo My.theorem > results.txt
    MERGE=results.txt bash $X/solver/scripts/level_round.sh --mode zfc g1 proof.ndjson

makes such parameters one after solving (`solver/src/merge.cpp`), in both modes. Each declaration becomes an instance of itself, and the results named keep their parameters. `MERGEONLY=<prefix>,..` does it only in the
modules whose names begin so. The outcome is `g1.merged.levels.ndjson` with `g1.merged.list`, and the round's check is of that file. Go on with these two in step 3. `g1.levels.ndjson` keeps all parameters and is
the file for later rounds: which parameters are merged depends on every use in the proof, so a round that takes modules over cannot start from merged levels, and `MERGE` solves all modules.

## 3. The final level file

The round lacks two kinds of theorems that a derivation needs: proofs inside definitions (`x._wp_0`) and those between a constant at
two levels (`x._stage`). `pass.py` adds them to the round's modules, and `levels.sh` writes the level file from these (after a round with `MERGE`, from `g1.merged.list`):

    sed 's/\r$//; s/^trusted //' g1.levels.list > round.list
    export HASHES=proof.hash SAME=same.txt        # proof.hash is from step 2
    PASS="python $X/tools/pass.py --exe $EXPOUNDER --needed r_g1/need.txt --out pass --skip $X/tools/wrap_skip.txt --same same.txt" \
      bash $X/solver/scripts/levels.sh --mode zfc round.list proof.ndjson final.levels.ndjson

`--mode` as in step 2: `zfc` for the model in plain HOL; `pass.py` takes it over.

This takes the solved file of every module, so a round over all of them.

`--skip` is a choice: `pass.py` leaves the definitions listed there as they are, with the proofs inside them. Without it they get `_wp_` theorems too. The checker
takes both forms, but the two sets of derivations do not have the same declarations: to compare with an earlier set, make both the same way.

What nothing needs is not in the round's modules and stays as the export has it. If it uses a constant whose number of level parameters is another one now (a recursor of a type
with merged parameters, for example), it no longer fits, and the level file names it in a last line `"without"` (`docs/format.md`). Such declarations are not read.

## 4. The derivations

`order.list` has a line `proof.ndjson#<module>` for each module, in the round's order (`g1.order`), without the added ones of
`g1.left.txt`, which the level file does not have. `$L` is Leanabelle, `$F` the folder of the final theories:

    touch g1.left.txt; grep -vxFf g1.left.txt g1.order | sed 's|^|proof.ndjson#|' > order.list
    python $X/tools/theory_names.py --modules proof.modules $F/*.thy $L/Semantic/Bridge/* > final.names
    { cat results.txt final.names; python $L/Semantic/sem_keep.py --code-names | tr -d '\r' | sed 's/^/optional /'; } > roots.txt
    python $X/tools/derivs.py --exe $EXPOUNDER --mode zfc --list order.list --levels final.levels.ndjson --theorems roots.txt --final final.names --checkers $L/Semantic --same same.txt --out d

**The roots.** The derivations have what the roots need and nothing else, so `roots.txt` must name all that anything after them uses:

1. the results: the final theorem in Lean (`results.txt`);
2. what the final theories in Isabelle use. They do not only read the result: they port constants and theorems of Lean to HOL (`Sem_Port`), and the final theorem does not need all of these. For the proof of GRH they are those of the
   module `Bridge.GRHPort` and what it rests on, `GRHBridge.nonvanishingElementary` for example; the line `module Bridge.GRHPort` would do as well. `theory_names.py` takes the names from the theories, so there is no list to keep;
3. what the checkers' own code uses without a derivation saying so (`sem_keep.py --code-names`).

With `--final final.names` the set is not complete if it lacks one of the names of 2, and they are listed. With `--checkers $L/Semantic` the same holds for 3, and for the order:
`tools/checker_names.py` reads from the checkers' sources what they use, after what, and between which modules they prove something themselves. If a table there has another form
than it knows, or a name of the set is in a place that it does not know, it says so and the set is not complete. Without the two options `derivs.py` says what was not looked at.
`theory_names.py` ends with exit code 1 if the theories ask for something that the export does not have. A name that is only in an explanation in the theories, in `\<open>..\<close>`, counts too.

- `--mode` is that of the levels, `zfc` for the model in plain HOL. Without it, and without `EXPOUND_MODE`, it is `no-universes`, and a level file for another rule is refused.
- `optional <name>` is for a name that need not be there. A proof without cardinals, or a part of one, does not have all that the checkers' code can use;
  a name without that word which the export does not have ends the run.
- A proof with `Cardinal` needs `--split`, as the checkers prove something about it between two modules: its type, `Cardinal.mk` and the theorems between their levels become a
  module of their own. For a level file of steps 2 and 3
  `--split Mathlib.SetTheory.Cardinal.Defs.Quot=Mathlib.SetTheory.Cardinal.Defs:Cardinal._quot,Cardinal.mk._quot,Cardinal.isEquivalent._stage2,Cardinal.isEquivalent._symm,Cardinal.isEquivalent._trans`.
  All five are needed: none of the first four is used by the last, so they would stay behind in the old module. `--checkers` names those that are lacking.
- `--parts`, `--jobs`, `--heap`, `--stop`: how many parts, how many at once, and the megabytes for each. The same command again goes on after a stop.
  The whole proof of GRH (4,439 modules, 158,737 declarations) took 29 minutes and up to 12.5 GB with `--parts 10 --jobs 2 --heap 11000 --stop 7000`, the bounds and the checks of step 5 included.

Only what the roots need is read. (`--needed LIST` takes a finished list of names instead, as it is. Types that it does not name are left out then, with their constructors and
recursors.)

It ends with exit code 0 and `complete: every step has its reason, every constant is declared before its use`, or with 1 and `not complete: ...`, and names what
is wrong: a declaration without a derivation (`d/failures.tsv` has all), or something in the set that a checker would stop at (`tools/derivs_check.py` has the list). Nothing else has to
be looked at; what the logs in `d/work/` can say besides is under "What the programs print" below.

**The bounds of the levels.** In mode `zfc` each `X.deriv` has a file `X.bnd` beside it, for each declaration a bound of the levels that typing it needs. Both checkers of the model in
plain HOL read it, and stop without it. `derivs.py` writes them once the set is complete (`tools/bounds.c`; `build.sh` builds it). By itself it is

    ls d/derivs                                   # bounds.lst: the modules in their order, from derivs.py
    $X/bounds.exe d/derivs

It goes through the derivations until the bounds no longer change, three times as a rule. If they do not settle it says so, names what still changes, and writes no file.
`d/derivs/bounds.extra` can have lines of the same form for declarations that a checker needs a higher bound for. No checker trusts a bound: it refuses one that is too small.

## 5. The set looked at without Isabelle

`derivs.py` has done this for its own set. For one that comes from elsewhere:

    python $X/tools/derivs_check.py --derivs d/derivs --list d/list --mode zfc --exe $EXPOUNDER --final final.names --checkers $L/Semantic

It ends with `complete`, or names what is wrong, with exit code 1. The tables it looks at are those of `src/scan.c`. `sem_keep.py` and `sem_derivs.py` of Leanabelle want them as files, and then
check the set themselves and write the sessions:

    ls d/derivs/*.deriv > files; $X/scan.exe t files; CONSTS=1 $X/scan.exe t files
    tail -n +2 t.decl.tsv | cut -f2 > t.names; NOPROOFVALUE=1 $X/scan.exe t files t.names
    python $L/Semantic/sem_keep.py --list d/list --scan t --out outside
    python $L/Semantic/sem_derivs.py --derivs d/derivs --list d/list --scan t --outside outside --out code --name Dc --blocks

`Semantic/README.md` there goes on from here (its step 5), with the kernel checker, too: that one gets a copy of `d/derivs`, or a folder of links, with the `.bnd` files.

## What the programs print

`derivs.py` takes a line in a log only if it is one of these (`HARMLESS` in it); any other line counts as wrong, and the set as not complete.

| line | why it is no error |
|---|---|
| `... decls, ... ok, ... fail, ... timeout, ... trusted, ... by statement only`, `TOTAL: ...` | counts. `fail` and `timeout`: each such declaration is in `d/failures.tsv` and an error if it is needed. `trusted`: the four constants of `Quot`, which the model has itself; more than four are an error. `by statement only`: not 0 is an error |
| `NAME: FAIL ...`, `NAME: TIMEOUT`, `[heap limit] declaration stopped` | the same declarations, as above. One that was stopped at the heap limit is made again in a run of its own |
| `failed, then checked after the caches were dropped`, `stopped at the ... limit ..., checked again alone` | the second check is a whole one, and only its derivation is written |
| `[derivation] no fact for ...`, `derivation: ...` | a step was asked for and had no reason. A declaration that would rest on one is made again, or fails with `no reason: ...`; none is written. `derivs_check.py` looks for such steps in the files, too |
| `NAME: no rule (...)`, `rule NAME: not applied`, `the left side differs`, `equations of implemented recursors`, `no theorem for its levels` | an equation or theorem that the expounder does not use as a rule. It can prove less then, never something wrong: a declaration that would need it fails |
| `declarations of the export left out, they do not fit these levels`, `inductive types left out, EXPOUND_NEEDED does not name them`, `of the optional names are not there` | nothing has asked for them. A declaration that uses one fails |
| `stopping before ...: heap`, `cache`, `[mem]`, `[ids]`, `[threads]`, `overlap`, `[big nat]` | memory and time. A run that stops goes on in the next |

A declaration of a form that the expounder does not know, a module that cannot be read, a run that ends without a result: errors. Of `scan`, any line is an error
but the counts of the tables; steps by a rule that the checkers do not have (`no_rule`, `infer_gap`, `iota_fallback`, `nat_fallback` in `.mod.tsv`) are, too. `renamed variable that its type names, told apart by the
kernel` in `.gap.tsv` is no error: the kernel checker does tell them apart. `let_facts` only counts.

Of `bounds`, `settled after N rounds` is the outcome. The lines after it are figures. `with parameters not their own in the bound` is no error: such a parameter comes from a constant
at a level that the declaration itself does not have, and the checkers take it as 0. `facts after the last declaration of X: of one that failed` can come with `--needed` only: the steps belong to a declaration that was not
written, and no reader takes them up.

## Names from before

mlcheck is the program that both came from. The expounder's settings are `EXPOUND_...`, its files `.deriv`. The solver still has the old
names: `mlcheck.exe`, `MLCHECK_...`, and certificates (`.cert`) for what it can write itself, which this way does not use.
