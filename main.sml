(* The driver: checks a list of module files in order, in one environment, and reports. *)

structure Main =
struct
  open Loader

  fun countBy pred mods = List.length (List.filter pred mods)

  fun heapMB () =
    let val s = PolyML.Statistics.getLocalStats ()
    in (#sizeHeap s) div 1048576 end

  fun runList {files: string list, declSeconds: int, tempLimit: int, verbose: bool, out: string} =
    let
      val _ = Config.declTime := Time.fromSeconds (LargeInt.fromInt declSeconds)
      val _ = Config.tempLimit := tempLimit
      val _ = Config.verbose := verbose
      val outS = TextIO.openOut out
      val t0 = Time.now ()
      val totals = ref (0, 0, 0, 0, 0)
      fun modName path =
        let val b = OS.Path.file path
        in if String.isSuffix ".sexp" b then String.substring (b, 0, size b - 5) else b end
      fun one line =
        let
          val (path, skip) =
            if String.isPrefix "statements " line then (String.extract (line, 11, NONE), true) else (line, false)
          val _ = Config.skipProofs := skip
          val m = modName path ^ (if skip then " [statements only]" else "")
          val nBefore = length (!results)
          val t1 = Time.now ()
          val _ = (loadModule (path, m))
                  handle Fail s => print ("  module " ^ m ^ ": reader failure " ^ s ^ "\n")
                       | IO.Io _ => print ("  module " ^ m ^ ": cannot read\n")
          val dt = Time.toReal (Time.- (Time.now (), t1))
          val rs = List.take (!results, length (!results) - nBefore)
          val ok = countBy (fn (_, _, Ok, _) => true | _ => false) rs
          val fl = countBy (fn (_, _, Failed _, _) => true | _ => false) rs
          val to = countBy (fn (_, _, TimedOut, _) => true | _ => false) rs
          val tr = countBy (fn (_, _, Trusted, _) => true | _ => false) rs
          val np = countBy (fn (_, _, NoProof, _) => true | _ => false) rs
          val (a, b, c, d, e) = !totals
        in
          totals := (a + ok, b + fl, c + to, d + tr, e + np);
          print (m ^ ": " ^ Int.toString (length rs) ^ " decls, " ^ Int.toString ok ^ " ok, " ^
                 Int.toString fl ^ " fail, " ^ Int.toString to ^ " timeout, " ^ Int.toString tr ^
                 " trusted, " ^ Int.toString np ^ " by statement only; " ^
                 Real.fmt (StringCvt.FIX (SOME 2)) dt ^ " s; nodes perm " ^ Int.toString (permCount ()) ^
                 " env-cache " ^ Int.toString (envGenCount ()) ^ " temp " ^ Int.toString (tempCount ()) ^ "; heap " ^ Int.toString (heapMB ()) ^ " MB\n");
          TextIO.output (outS, "M\t" ^ m ^ "\t" ^ Int.toString (length rs) ^ "\t" ^ Int.toString ok ^ "\t" ^
                               Int.toString fl ^ "\t" ^ Int.toString to ^ "\t" ^ Int.toString tr ^ "\t" ^
                               Int.toString np ^ "\t" ^ Real.toString dt ^ "\n");
          List.app (fn (_, n, oc, s) =>
            case oc of
              Ok => if s > 1.0 then TextIO.output (outS, "S\t" ^ m ^ "\t" ^ n ^ "\t" ^ Real.toString s ^ "\n") else ()
            | Failed msg => TextIO.output (outS, "F\t" ^ m ^ "\t" ^ n ^ "\t" ^ Real.toString s ^ "\t" ^
                                               String.translate (fn #"\n" => " " | #"\t" => " " | c => String.str c) msg ^ "\n")
            | TimedOut => TextIO.output (outS, "T\t" ^ m ^ "\t" ^ n ^ "\t" ^ Real.toString s ^ "\n")
            | _ => ()) (rev rs);
          TextIO.flushOut outS; TextIO.flushOut TextIO.stdOut;
          results := []   (* keep only the totals *)
        end
      (* MLCHECK_BUDGET: no new module after that many seconds; MLCHECK_PROGRESS: a file that gets
         the number of list lines done *)
      val budget = case OS.Process.getEnv "MLCHECK_BUDGET" of
                     SOME b => Option.map Real.fromInt (Int.fromString b) | NONE => NONE
      val doneCount = ref 0
      fun loop [] = ()
        | loop (l :: rest) =
            if (case budget of SOME b => Time.toReal (Time.- (Time.now (), t0)) > b | NONE => false) then ()
            else (one l; doneCount := !doneCount + 1; loop rest)
      val _ = loop files
      val _ = case OS.Process.getEnv "MLCHECK_PROGRESS" of
                SOME p => let val o' = TextIO.openOut p in TextIO.output (o', Int.toString (!doneCount) ^ "\n"); TextIO.closeOut o' end
              | NONE => ()
      val (ok, fl, to, tr, np) = !totals
      val dt = Time.toReal (Time.- (Time.now (), t0))
    in
      print ("TOTAL: " ^ Int.toString (!doneCount) ^ " modules; " ^ Int.toString ok ^ " ok, " ^
             Int.toString fl ^ " fail, " ^ Int.toString to ^ " timeout, " ^ Int.toString tr ^
             " trusted, " ^ Int.toString np ^ " by statement only; " ^ Real.fmt (StringCvt.FIX (SOME 1)) dt ^
             " s; proof tier dropped " ^ Int.toString (!Config.clears) ^ " times, environment caches " ^
             Int.toString (!Config.envClears) ^ " times; timeouts at the stack limit: " ^ Int.toString (!Config.stackStops) ^ ", at the node limit: " ^ Int.toString (!Config.nodeStops) ^ ", for a too large Nat: " ^ Int.toString (!Config.bigNatStops) ^ ", at the heap limit: " ^ Int.toString (!Config.heapStops) ^ " (full GCs for the heap check: " ^ Int.toString (!Config.heapChecks) ^ "); failures checked again with empty caches: " ^
             Int.toString (!Config.retried) ^ " then ok, " ^ Int.toString (!Config.retryFail) ^ " again failed; nodes made " ^
             Int.toString (!built) ^ ", constructions that found the node " ^ Int.toString (!found) ^ "\n");
      Stats.report ();
      TextIO.closeOut outS
    end

  fun readLines path =
    let
      val ins = TextIO.openIn path
      fun loop acc =
        case TextIO.inputLine ins of
          NONE => rev acc
        | SOME l =>
            let val l = String.translate (fn #"\n" => "" | #"\r" => "" | c => String.str c) l
            in loop (if l = "" then acc else l :: acc) end
    in loop [] before TextIO.closeIn ins end

  fun main () =
    let
      fun env v d = case OS.Process.getEnv v of SOME s => s | NONE => d
      val list = env "MLCHECK_LIST" "files.txt"
      val files = readLines list
      val declSeconds = valOf (Int.fromString (env "MLCHECK_DECL_SECONDS" "30"))
      val tempLimit = valOf (Int.fromString (env "MLCHECK_TEMP_LIMIT" "1000000"))
      val verbose = env "MLCHECK_VERBOSE" "0" = "1"
      val out = env "MLCHECK_OUT" "results.tsv"
      val _ = Util.loadFactor := valOf (Int.fromString (env "MLCHECK_LOAD_FACTOR" "2"))
      val _ = Config.instArgsSameFvs := env "MLCHECK_INST_ARGS" "fvs" <> "all"
      val _ = Config.cheapBeta := env "MLCHECK_CHEAP_BETA" "1" <> "0"
      val _ = Config.certNatUnfold := valOf (Int.fromString (env "MLCHECK_CERT_NAT_UNFOLD" "16"))
      val _ = Config.nodeLimit := valOf (Int.fromString (env "MLCHECK_NODE_LIMIT" "6000000"))
      val _ = Config.appNodes := env "MLCHECK_APP_NODES" "0" = "1"
      val _ = Config.envCacheLimit := valOf (Int.fromString (env "MLCHECK_ENV_CACHE_LIMIT" "2000000"))
      val _ = Config.errDepth := valOf (Int.fromString (env "MLCHECK_ERR_DEPTH" "6"))
      val _ = Config.traceDecl := env "MLCHECK_TRACE" ""
      val _ = Config.traceDepth := valOf (Int.fromString (env "MLCHECK_TRACE_DEPTH" "8"))
      val _ = Config.traceMin := valOf (Real.fromString (env "MLCHECK_TRACE_MIN" "0.3"))
      val _ = Config.traceMax := valOf (Int.fromString (env "MLCHECK_TRACE_MAX" "300"))
      val _ = Config.varCheck := (env "MLCHECK_VARCHECK" "" = "1")
      val _ = Config.abbrevArgs := (env "MLCHECK_ABBREV_ARGS" "" = "1")
      val _ = Config.cheapProj := (env "MLCHECK_CHEAP_PROJ" "0" = "1")
      val _ = Config.inheritTypes := (env "MLCHECK_INHERIT_TYPES" "1" <> "0")
      val _ = Config.argsRule := env "MLCHECK_ARGS_RULE" "table"
      val _ = Config.argsBudget := valOf (Int.fromString (env "MLCHECK_ARGS_BUDGET" "0"))
      (* MLCHECK_CLASSES: the names of the classes, one per line (lean/Classes.lean) *)
      val _ = case OS.Process.getEnv "MLCHECK_CLASSES" of
                NONE => ()
              | SOME path =>
                  let
                    val ins = TextIO.openIn path
                    fun loop n =
                      case TextIO.inputLine ins of
                        NONE => n
                      | SOME l =>
                          let val l = String.translate (fn #"\n" => "" | #"\r" => "" | c => String.str c) l in
                            if l = "" then loop n else (IHT.update TC.classes (Name.intern l, true); loop (n + 1))
                          end
                    val n = loop 0
                  in TextIO.closeIn ins; print ("classes: " ^ Int.toString n ^ " from " ^ path ^ "\n") end
      val _ = Config.traceEnter := valOf (Int.fromString (env "MLCHECK_TRACE_ENTER" "~1"))
      val _ = Config.traceEnterDepth := valOf (Int.fromString (env "MLCHECK_TRACE_ENTER_DEPTH" "12"))
      val _ = Config.traceEnterMax := valOf (Int.fromString (env "MLCHECK_TRACE_ENTER_MAX" "3000"))
      val _ = Config.profileDecl := env "MLCHECK_PROFILE" ""
      (* MLCHECK_CERT=<file>: write the certificate of the run (cert.sml); cheap projections are
         not recorded, so they are off. From an empty environment only (no MLCHECK_LOAD): the
         facts of a loaded state's caches are not known *)
      val _ = case OS.Process.getEnv "MLCHECK_CERT" of
                SOME path => (Cert.openFile path; Config.cheapProj := false)
              | NONE => ()
      val _ = Config.gcDecls := valOf (Int.fromString (env "MLCHECK_GC_DECLS" "0"))
      val completed =
        ((* MLCHECK_PROFILE_TIME=<file>: the run under Poly/ML's time profiler, the profile to the file *)
         case OS.Process.getEnv "MLCHECK_PROFILE_TIME" of
           NONE => runList {files = files, declSeconds = declSeconds, tempLimit = tempLimit, verbose = verbose, out = out}
         | SOME path =>
             let val os = TextIO.openOut path in
               PolyML.Profiling.profileStream (fn l => TextIO.output (os, String.concat (map (fn (n, f) => Int.toString n ^ " " ^ f ^ "\n") l)))
                 PolyML.Profiling.ProfileTime
                 (fn () => runList {files = files, declSeconds = declSeconds, tempLimit = tempLimit, verbose = verbose, out = out}) ();
               TextIO.closeOut os
             end;
          if !Config.profileDecl = "*" then Loader.printProfile 60 else ();
         if !Config.appNodes then Loader.printAppNodes 25 else ();
         Cert.close ();
         true)
        handle e => (print ("uncaught exception: " ^ exnMessage e ^ "\n"); false)
    in
      (* MLCHECK_SAVE: the environment checked so far, as a Poly/ML saved state, for a later run
         (run.sh with MLCHECK_LOAD) to continue from; the proof tier and the caches are dropped
         first *)
      (* not after an interrupted run: its last declaration may be half added *)
      case (if completed then OS.Process.getEnv "MLCHECK_SAVE" else NONE) of
        SOME path =>
          (Term.clearTemp (); TC.clearCaches (); TC.clearEnvCaches ();
           PolyML.fullGC ();
           PolyML.SaveState.saveState path;
           print ("saved state " ^ path ^ "\n"))
      | NONE => ();
      OS.Process.exit OS.Process.success
    end
end
