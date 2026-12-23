# mlcheck in C

The mlcheck to use: the SML version (`../*.sml`) is deprecated. For the semantic embedding,
`Semantic/sem_certify.py` runs it to write the certificates that `sem_module` reads.

A one-to-one port of the SML mlcheck to C11, including the union-find path compression of the
certificate's link facts. It has the same interface, the same outcomes
and the same certificates: on addcomm and on Init.Prelude the certificates are byte-identical to the
SML ones.

## Build

    ./build.sh        # gcc from /c/msys64/ucrt64/bin, -O2, GMP linked statically, 2 GB stack reserve

## Run

    ./run.sh <list file> [heap: ignored] [time limit in seconds]
    ./mlcheck.exe <list file>             # or MLCHECK_LIST=<list file>

The list file is the same as for `../run.sh`: one module file per line, dependencies first, and
`statements <file>` lines. Console lines (per declaration, TOTAL, `certificate: ...`), the TSV in
`MLCHECK_OUT` (M/S/F/T lines) and the certificate format are as in the SML version. `MLCHECK_CERT_REUSE=1`
works as in `../run.sh`: the run reads the existing certificate (`MLCHECK_CERT_BASE`), writes
`<cert>.part`, and the part is appended when the run succeeds.

## Environment variables

Same meaning as in the SML version:
`MLCHECK_DECL_SECONDS`, `MLCHECK_TEMP_LIMIT`, `MLCHECK_VERBOSE`, `MLCHECK_OUT`, `MLCHECK_INST_ARGS`,
`MLCHECK_CHEAP_BETA`, `MLCHECK_CERT_NAT_UNFOLD`, `MLCHECK_NODE_LIMIT`, `MLCHECK_ENV_CACHE_LIMIT`,
`MLCHECK_ERR_DEPTH`, `MLCHECK_ABBREV_ARGS`, `MLCHECK_INHERIT_TYPES`, `MLCHECK_ARGS_RULE`,
`MLCHECK_CLASSES`, `MLCHECK_CERT`, `MLCHECK_CERT_BASE`, `MLCHECK_CERT_REUSE` (in run.sh),
`MLCHECK_BUDGET`, `MLCHECK_PROGRESS`.

New in the C version:

- `MLCHECK_STACK_MB` (default 1536): the recursion depth limit, checked as stack use. Going over it
  gives the same outcome as Poly's stack overflow does in SML.
- `MLCHECK_HEAP_MB` (default 12288): the limit on the checker's own arenas and nodes.
- `MLCHECK_MEMDEBUG=1`: prints the memory used by nodes, variable sets, arenas and tables at the end.
- `MLCHECK_CTRACE=1`: prints every certificate fact made and linked, and every defeq call. The same
  lines from an SML copy with trace prints were used to diff the two versions.
- `MLCHECK_ARGS_RULE` (default `near`): when two applications of the same abbreviation are compared, whether their
  arguments are compared before both are unfolded. `near`: if the inspected arguments have the same head and the same free
  variables. `table` was the only default before 22 December 2026: if they are the same or known equal. OpenAI's GRH proof
  (4,808 modules, with the evaluation equations): 97.0 million facts with `table`, 75.2 million with `near`, nothing that
  passed fails. `all` saves 1.6% more on 17 costly proofs. For the certificates of the older runs, set `table`.
- `MLCHECK_THREADS`: with more than one, a worker cannot use the results that the main thread keeps for closed terms, so
  certificates get larger (10%, 24% and 74% more facts with four threads on three modules). One thread writes the fewest facts.
- `MLCHECK_ONLY=<name>`: checks only that declaration; the others are taken as trusted.
- `MLCHECK_CERT_DIR=<dir>`: one certificate per module that is not trusted, `<dir>/<module>.cert`.
- `MLCHECK_KEEP_TERMS` (default 1): the temporary tier's hash table is never cleared, so a term
  made again is the same node, and a certificate states it once. `MLCHECK_TEMP_LIMIT` then bounds
  only the caches. With 0, the table is cleared past that limit, as in the SML version: the nodes
  stay allocated either way, and re-made terms are written again (BitVec.Lemmas: 709 MB
  of certificate against 397 MB, and slower).
- `MLCHECK_UNFOLDS=1`: counts delta and iota steps per constant and prints the 25 most frequent of
  each at the end. With `MLCHECK_UNFOLDS_OF=<constant>`, every unfolding of that constant is
  printed, with the defeq problem that led to it (lazy delta, whnf or an equation rule) and the
  first place where its two sides differ; `MLCHECK_UNFOLDS_SHOW=<n>` prints the n-th unfolding of
  every constant. Use them with `MLCHECK_ONLY` on a slow declaration. `MLCHECK_UNFOLDS_STOP=<n>`
  traps at the n-th unfolding of `MLCHECK_UNFOLDS_OF`, for a backtrace:
  `gdb -batch -ex run -ex "bt 60" --args ./mlcheck.exe <list>` (gdb from MSYS2 UCRT64).

## Not implemented

- Tracing and profiling knobs: `MLCHECK_TRACE*`, `MLCHECK_PROFILE*`, `MLCHECK_PROFILE_TIME`,
  `MLCHECK_VARCHECK`, `MLCHECK_APP_NODES`.
- `MLCHECK_GC_DECLS`, `MLCHECK_SAVE` / `MLCHECK_LOAD` (Poly heap save and load),
  `MLCHECK_LOAD_FACTOR`.
- `MLCHECK_CHEAP_PROJ` and `MLCHECK_ARGS_BUDGET` (off by default in SML; the C version always runs
  the default rules).

## Known differences

- Nodes are never freed: dropping a cache tier clears its tables, but the nodes stay allocated. Memory
  is still far below the SML version's (see the measurements in the port report).
- Stack and heap limits are the C ones above, not Poly's; a declaration near a limit may end
  differently.
- The "full GCs for the heap check" count in the statistics is always 0; heap MB means the C arenas.
- Variable ids are int32 and node ids uint32.
