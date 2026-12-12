(* Run settings (set by the driver from environment variables). *)
structure Config =
struct
  val declTime = ref (Time.fromSeconds 30)   (* time limit of one declaration *)
  val tempLimit = ref 3000000                (* temporary nodes / cache entries before they are dropped *)
  val verbose = ref false
  val clears = ref 0
  val envClears = ref 0
  val traceDecl = ref ""      (* name of a declaration whose defeq calls are printed *)
  val traceDepth = ref 8      (* depth of the terms of a traced call (MLCHECK_TRACE_DEPTH) *)
  val traceMin = ref 0.3      (* traced calls: those that take at least this many seconds (MLCHECK_TRACE_MIN) *)
  val traceMax = ref 300      (* at most this many traced calls are printed (MLCHECK_TRACE_MAX) *)
  val traceEnter = ref ~1     (* traced calls at nest <= this are also printed when they start (MLCHECK_TRACE_ENTER) *)
  val traceEnterDepth = ref 12 (* depth of their terms (MLCHECK_TRACE_ENTER_DEPTH) *)
  val traceEnterLines = ref 0
  val traceEnterMax = ref 3000  (* MLCHECK_TRACE_ENTER_MAX *)
  val traceT0 : Time.time option ref = ref NONE
  val abbrevArgs = ref false   (* compare the arguments of same-head applications also under abbreviations (MLCHECK_ABBREV_ARGS=1; the rule before 7 Dec 2026) *)
  (* defeq: whnf_core with cheap projections and lazy a.i =?= b.i, as Lean (MLCHECK_CHEAP_PROJ=1). Off:
     no gain on the cone base, and Init.Data.Range.Polymorphic.SInt went from 0.4 s to 6 timeouts *)
  val cheapProj = ref false
  val inheritTypes = ref true  (* a reduct takes the known type of the term it came from (MLCHECK_INHERIT_TYPES=0 turns off) *)
  val argsRule = ref "table"   (* when same-head arguments are compared before unfolding (MLCHECK_ARGS_RULE: table, lean, all) *)
  val traceNest = ref 0       (* nesting of defeq calls while tracing *)
  val tracing = ref false
  val varCheck = ref false    (* check at each new node that an id names one variable in it (MLCHECK_VARCHECK=1) *)
  val profileDecl = ref ""    (* name of a declaration whose unfoldings and iota steps are counted *)
  val profiling = ref false
  val traceLines = ref 0
  val retried = ref 0          (* failures that checked after all caches were dropped *)
  val retryFail = ref 0
  val errDepth = ref 6         (* depth of terms in error messages *)
  val gcDecls = ref 0          (* > 0: a full GC and the live heap printed every that many declarations *)
  val declCount = ref 0
  fun liveMB () =
    (PolyML.fullGC ();
     let val s = PolyML.Statistics.getLocalStats ()
     in (#sizeHeap s - #sizeHeapFreeLastFullGC s) div 1048576 end)
  val inProof = ref false     (* checking a proof: what is built and cached is dropped after it *)
  val envCacheLimit = ref 4000000
  (* the arguments of a class projection (instances) compared first only if the two instance
     arguments have the same free variables, else the projection unfolded as Lean's kernel does
     (MLCHECK_INST_ARGS=all: always first, the rule of 7 Dec 2026; an algebra built in a let was
     refuted against the default one down to Finsupp's support: exists_crysPeriodAlgebra) *)
  val instArgsSameFvs = ref true
  (* MLCHECK_CHEAP_BETA=0 turns off: the inferred type of a lambda's body is beta reduced where that is cheap,
     as Lean's kernel does (cheap_beta_reduce in infer_lambda) *)
  val cheapBeta = ref true
  (* in certificate mode, Nat.add, sub, mul, pow, beq and ble of literals up to this (and with a
     result up to it) are unfolded by their definitions rather than computed, so the certificate
     proves them definitionally (MLCHECK_CERT_NAT_UNFOLD; 0: always computed) *)
  val certNatUnfold = ref 16
  val skipProofs = ref false                 (* theorems by their statements only (a base for later modules) *)

  (* time limit of a declaration, counted in whnf, defeq, substitution and level instantiation *)
  exception Timeout
  val deadline : Time.time option ref = ref NONE
  val ticks = ref 0
  (* a declaration whose recursion grows the stack past this is stopped as a timeout: Poly/ML
     keeps stacks in the heap, and a deep enough one ended the whole run with "Run out of store" *)
  (* a bounded try (the arguments first under a projection function whose structures are not
     known equal): ticks left, or ~1 when none is running; Budget when they run out *)
  exception Budget
  val budget = ref ~1
  val argsBudget = ref 0        (* ticks of such a try (MLCHECK_ARGS_BUDGET); 0: none (projections out of classes are told apart by MLCHECK_CLASSES instead) *)
  val stackLimit = ref (400 * 1048576)
  val stackStops = ref 0
  (* nodes made by the current declaration (Term.mk counts them); past nodeLimit the declaration
     is stopped as a timeout: within one declaration the proof tier is not trimmed, and a few
     declarations made enough nodes in their 20 s to fill the heap *)
  val declNodes = ref 0
  val appNodes = ref false     (* MLCHECK_APP_NODES=1: nodes made checking applications, by head, printed at the end *)
  val nodeLimit = ref 6000000
  val nodeStops = ref 0
  val bigNatStops = ref 0
  (* heap in use (since the last GC) past which the declaration is stopped, below the 4G cap *)
  val heapLimit = ref (3200 * 1048576)
  val heapStops = ref 0
  val heapChecks = ref 0       (* full GCs forced by the heap check of tick *)
  fun tick () =
    (ticks := !ticks + 1;
     if !budget >= 0 then (if !budget = 0 then raise Budget else budget := !budget - 1) else ();
     if Int.rem (!ticks, 4096) = 0 then
       case !deadline of
         SOME d =>
           if Time.> (Time.now (), d) then raise Timeout
           else if !declNodes > !nodeLimit then (nodeStops := !nodeStops + 1; raise Timeout)
           else
             let val st = PolyML.Statistics.getLocalStats () in
               if #sizeStacks st > !stackLimit then (stackStops := !stackStops + 1; raise Timeout)
               else if #sizeHeap st - #sizeHeapFreeLastGC st > !heapLimit then
                 (* the figure is only as new as the last GC: a full GC, then live data *)
                 (heapChecks := !heapChecks + 1; PolyML.fullGC ();
                  let val st' = PolyML.Statistics.getLocalStats () in
                    if #sizeHeap st' - #sizeHeapFreeLastFullGC st' > !heapLimit then
                      (heapStops := !heapStops + 1;
                       print "    [heap limit] declaration stopped\n"; raise Timeout)
                    else ()
                  end)
               else ()
             end
       | NONE => ()
     else ())
end
