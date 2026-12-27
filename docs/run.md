# From Lean's export to derivations

What is run for a whole proof, in order. `$X` is this repository, built (`build.sh`); all steps in one folder. The checker in Isabelle
goes on from the derivations: `Semantic/README.md` of Leanabelle.

| step | program | gives |
|---|---|---|
| 1. export | Lean, `lean/ExportProof.lean` | `proof.ndjson`, `proof.modules` |
| 2. universe levels | the level solver, `solver/scripts/level_round.sh` | the round's solved modules and level file |
| 3. final level file | `solver/scripts/levels.sh` with `tools/pass.py` | `final.levels.ndjson` |
| 4. derivations | the expounder, `tools/derivs.py` | `d/derivs/<module>.deriv`, `d/list` |
| 5. a look at the set | `src/scan.c` | tables of what is in it, and what makes it useless |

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
    # for zfc: levels.sh --mode zfc, which pass.py takes over, and derivs.py --mode zfc in step 4
    PASS="python $X/tools/pass.py --exe $EXPOUNDER --needed r_g1/need.txt --out pass --skip $X/tools/wrap_skip.txt --same same.txt" \
      bash $X/solver/scripts/levels.sh round.list proof.ndjson final.levels.ndjson

This takes the solved file of every module, so a round over all of them.

`--skip` is a choice: `pass.py` leaves the definitions listed there as they are, with the proofs inside them. Without it they get `_wp_` theorems too. The checker
takes both forms, but the two sets of derivations do not have the same declarations: to compare with an earlier set, make both the same way.

What nothing needs is not in the round's modules and stays as the export has it. If it uses a constant whose number of level parameters is another one now (a recursor of a type
with merged parameters, for example), it no longer fits, and the level file names it in a last line `"without"` (`docs/format.md`). Such declarations are not read.

## 4. The derivations

`order.list` has a line `proof.ndjson#<module>` for each module, in the round's order (`g1.order`), without the added ones of
`g1.left.txt`, which the level file does not have:

    touch g1.left.txt; grep -vxFf g1.left.txt g1.order | sed 's|^|proof.ndjson#|' > order.list
    python $X/tools/derivs.py --exe $EXPOUNDER --list order.list --levels final.levels.ndjson --theorems results.txt --same same.txt --out d

`results.txt` names the results, a name or `module <name>` a line, and what the checker's own code uses without a derivation saying so
(`Semantic/sem_keep.py --code-names`). Only what these need is read, so each line of `d/failures.tsv` counts. A proof with `Cardinal` needs
`--split`, as the checker proves something about it between two modules. The same command again goes on after a stop.

## 5. The set looked at without Isabelle

    gcc -std=c11 -O2 -w -o scan $X/src/scan.c
    ls d/derivs/*.deriv > files; ./scan t files

`t.wrong.tsv` must have its heading only. It lists circular proofs, structures without a constructor, and variables that the kernel checker
cannot tell apart. `sem_derivs.py` in Leanabelle reads these tables, checks that the set is complete, in order and of one rule for the levels, and writes the sessions.

## Names from before

mlcheck is the program that both came from. The expounder's settings are `EXPOUND_...`, its files `.deriv`. The solver still has the old
names: `mlcheck.exe`, `MLCHECK_...`, and certificates (`.cert`) for what it can write itself, which this way does not use.
