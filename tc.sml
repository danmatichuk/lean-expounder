(* The environment, weak head normalisation, type inference (the type slot of a node) and
   definitional equality, after Lean 4's kernel (type_checker.cpp, inductive.cpp, quot.cpp),
   on the named terms of Term. All memo tables are keyed by nonces (pairs of nonces for
   definitional equality, a nonce and a variable for instantiation), as SAWCore's Cache. *)

structure TC =
struct
  open Term
  exception TypeError of string
  exception Timeout = Config.Timeout
  exception Unknown of int
  fun err s = raise TypeError s

  datatype cinfo =
      CAx
    | CDef of {value: term, height: int}
    | CThm
    | COpq
    | CInd of {np: int, ni: int, ctors: int list, isRec: bool, level: Level.level}
    | CCtor of {ind: int, np: int, nf: int}
    | CRec of {np: int, ni: int, nmot: int, nmin: int, k: bool,
               rules: (int * int * term) list, ind: int option}
    | CQuot of int
  type cdecl = {lps: int list, ty: term, info: cinfo}

  val env : cdecl IHT.t = IHT.new 65536
  fun lookup c = IHT.find env c
  (* a constant can be added twice (a recursor before and after its rules; a declaration
     checked again after it waited); the newer entry replaces the older *)
  (* How a definition is compared with itself applied to other arguments (lazy delta, equal
     heights, same head): decided once, from the shape of its value, when it is added. Absent:
     the arguments are compared first (constructor applications, type formers, ...: unfolding
     both sides only comes back to the arguments). Otherwise the value inspects a parameter k at
     its head, and unequal arguments can still give equal results:
       k >= 0, a projection of parameter k (projection functions, class methods): the arguments
         first only if the two arguments k are known equal already; the other arguments are
         then applied to what the projection gives, so every route comes to them;
       ~(k+1), a recursor, a matcher or a projection of a recursor application with parameter
         k as major premise: always unfolded, as Lean's kernel does under abbreviations; the
         other arguments are used on the data (List.map F l =?= List.map G l can hold on the
         elements of l with F <> G, and proving F <> G cost seconds: realPairWeil_harmonicPoly). *)
  val inspects : int IHT.t = IHT.new 4096
  (* the structures that are classes (MLCHECK_CLASSES, written by lean/Classes.lean): a projection
     out of a class is compared arguments first (instances reached by different paths are equal,
     and cheap to compare), a projection out of a data structure as above (re z =?= re z') *)
  val classes : bool IHT.t = IHT.new 4096
  (* the definitions whose value is a projection of parameter j out of a class (c -> j): their
     arguments are compared first only if the arguments j have the same free variables
     (Config.instArgsSameFvs) *)
  val classProjs : int IHT.t = IHT.new 4096
  fun recKind k = ~(k + 1)
  fun classifyDef (c, value) =
    let
      fun peel (t, vs) = case node t of Lam (v, b) => peel (b, v :: vs) | _ => (t, rev vs)
      val (body, vs) = peel (value, [])
      fun index e =
        let
          fun go (_, []) = NONE
            | go (k, v :: r) = if tid v = tid e then SOME k else go (k + 1, r)
        in go (0, vs) end
      (* the inspected parameter of t's head, as an entry of the table *)
      fun shape t =
        let val (h, args) = spine t
            fun arg k = if length args > k then SOME (List.nth (args, k)) else NONE
            (* a recursor-like use of argument k: the parameter itself, or a term that inspects one *)
            fun recOn k =
              case arg k of
                NONE => NONE
              | SOME a => (case index a of SOME j => SOME (recKind j) | NONE => Option.map toRec (shape a))
            and toRec e = if e >= 0 then recKind e else e
        in
          case node h of
            Proj (sn, _, e) =>
              (case index e of
                 SOME j => if isSome (IHT.find classes sn) then NONE else SOME j
               | NONE => Option.map toRec (shape e))
          | Const (d, _) =>
              (case lookup d of
                 SOME {info = CRec {np, ni, nmot, nmin, ...}, ...} => recOn (np + nmot + nmin + ni)
               | SOME {info = CDef _, ...} =>
                   (case IHT.find inspects d of
                      SOME e =>
                        if e >= 0 then
                          (case arg e of
                             SOME a => (case index a of SOME j => SOME j | NONE => Option.map toRec (shape a))
                           | NONE => NONE)
                        else recOn (~e - 1)
                    | NONE => NONE)
               | _ => NONE)
          | _ => NONE
        end
    in
      (case shape body of SOME e => IHT.update inspects (c, e) | NONE => ());
      (case node (#1 (spine body)) of
         Proj (sn, _, e) =>
           (case index e of
              SOME j => if isSome (IHT.find classes sn) then IHT.update classProjs (c, j) else ()
            | NONE => ())
       | _ => ())
    end
  fun addDecl (c, d: cdecl) =
    (IHT.update env (c, d);
     case #info d of CDef {value, ...} => classifyDef (c, value) | _ => ())

  val nNat = Name.intern "Nat"
  val nZero = Name.intern "Nat.zero"
  val nSucc = Name.intern "Nat.succ"
  val nTrue = Name.intern "Bool.true"
  val nFalse = Name.intern "Bool.false"
  val nQuotMk = Name.intern "Quot.mk"
  val natBin =
    map (fn (s, f) => (Name.intern s, f))
      [("Nat.add", fn (a, b) => SOME (a + b)),
       ("Nat.sub", fn (a, b) => SOME (if a > b then a - b else 0)),
       ("Nat.mul", fn (a, b) => SOME (a * b)),
       ("Nat.div", fn (a, b) => SOME (if b = 0 then 0 else a div b)),
       ("Nat.mod", fn (a, b) => SOME (if b = 0 then a else a mod b)),
       ("Nat.gcd", fn (a, b) =>
          let fun g (a, 0) = a | g (a, b) = g (b, a mod b) in SOME (g (a, b)) end),
       ("Nat.pow", fn (a, b) =>
          if b > 16777216 then NONE
          else if a > 1 andalso (IntInf.log2 a + 1) * b > 268435456 then
            (* a result over 2^28 bits (32 MB): stopped as a resource limit *)
            (print ("    [big nat] Nat.pow of a " ^ Int.toString (IntInf.log2 a + 1) ^ "-bit number to the " ^
                    Int.toString b ^ "\n");
             Config.bigNatStops := !Config.bigNatStops + 1; raise Config.Timeout)
          else SOME (IntInf.pow (a, b))),
       ("Nat.land", fn (a, b) => SOME (IntInf.andb (a, b))),
       ("Nat.lor", fn (a, b) => SOME (IntInf.orb (a, b))),
       ("Nat.xor", fn (a, b) => SOME (IntInf.xorb (a, b))),
       ("Nat.shiftLeft", fn (a, b) =>
          if b > 16777216 then NONE else SOME (IntInf.<< (a, Word.fromInt b))),
       ("Nat.shiftRight", fn (a, b) =>
          if b > 16777216 then SOME 0 else SOME (IntInf.~>> (a, Word.fromInt b)))]
  val natPred =
    map (fn (s, f) => (Name.intern s, f))
      [("Nat.beq", fn (a: int, b) => a = b), ("Nat.ble", fn (a, b) => a <= b)]
  val nLog2 = Name.intern "Nat.log2"
  val certNatUnfoldable =
    map Name.intern ["Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.beq", "Nat.ble"]

  val natConst = ref NONE
  fun natTy () =
    case !natConst of
      SOME t => t
    | NONE => let val t = mkConst (nNat, []) in promote t; natConst := SOME t; t end

  (* Caches in two tiers. The environment tier (...E) holds what was computed while the
     environment was built (statements, definitions and their values, inductive types,
     recursors) about permanent nodes; its results are made permanent and it is kept. The proof
     tier (...C) holds everything computed while a proof is checked, or about temporary nodes; it
     is dropped with the temporary generation after the proof (or a batch of proofs). *)
  val whnfE : term IHT.t = IHT.new 4096
  val whnfCoreE : term IHT.t = IHT.new 4096
  val defeqE : bool IHT.t = IHT.new 4096
  val unfoldE : term IHT.t = IHT.new 4096
  val tyTmp : term IHT.t = IHT.new 4096   (* types of permanent nodes found while checking a proof *)
  val whnfC : term IHT.t = IHT.new 4096
  val whnfCoreC : term IHT.t = IHT.new 4096
  val defeqC : bool IHT.t = IHT.new 4096
  val unfoldC : term IHT.t = IHT.new 4096
  (* Definitional equality that holds, as equivalence classes (union-find over term ids, as Lean's
     kernel keeps them): a parent link per term, in the environment tier (ufE, between terms of
     the environment, kept) or the proof tier (ufC, dropped with the other proof caches). Two terms
     are equal when their representatives are; a check that holds merges the classes, so
     transitivity comes for free. A link always joins two representatives; links go into ufE only
     while ufC is empty, so the two tables never form a cycle. The pairwise tables defeqE/defeqC
     keep the checks that fail, keyed by the representatives of the two classes. *)
  val ufE : int IHT.t = IHT.new 4096
  val ufC : int IHT.t = IHT.new 4096
  fun repE x = case IHT.find ufE x of SOME p => repE p | NONE => x
  (* the representative, with path compression in the proof tier: a chain of ufC links holds
     only ufC links (ufE links are made only while ufC is empty), so x's parent p, once
     compressed itself, links directly to the representative r; x is then linked to r, its link
     fact composed (Cert.compress). Without it classes grow into long chains (thousands of links
     in Lean.Syntax's encodings) that every find walks *)
  fun repAll x =
    case IHT.find ufE x of
      SOME p => repAll p
    | NONE =>
        (case IHT.find ufC x of
           NONE => x
         | SOME p =>
             let val r = repAll p in
               (if r <> p andalso IHT.find ufC p = SOME r then
                  (Cert.compress (x, p); IHT.update ufC (x, r))
                else ());
               r
             end)
  fun newInst () : (int * int * int, term) HT.t =
    HT.new (fn (a, b, c) => Util.fin (Util.mix (Util.mix (Util.w a, Util.w b), Util.w c)),
            op =) 4096
  val instC = newInst ()
  val localsC : int list IHT.t = IHT.new 4096   (* free variables without a value, by nonce *)
  val instE = newInst ()
  fun tfind (e, tm) k = case IHT.find e k of NONE => IHT.find tm k | r => r
  fun envMode keyEnv = keyEnv andalso not (!Config.inProof)
  fun tstore (e, tm) (keyEnv, k, r) =
    if envMode keyEnv then (promoteEnv r; IHT.insert e (k, r)) else IHT.insert tm (k, r)
  fun bstore (e, tm) (keyPerm, k, b: bool) =
    if envMode keyPerm then IHT.insert e (k, b) else IHT.insert tm (k, b)
  val (whnfH, whnfM) = Stats.counter "whnf"
  val (whnfCoreH, whnfCoreM) = Stats.counter "whnf_core"
  val (defeqH, defeqM) = Stats.counter "defeq"
  val (instH, instM) = Stats.counter "instantiate"
  val (unfoldH, unfoldM) = Stats.counter "unfold (level instance of a value)"
  val (tyH, tyM) = Stats.counter "type slot (infer)"
  fun hit r = r := !r + 1

  fun clearCaches () =
    (IHT.clear whnfC; IHT.clear whnfCoreC; IHT.clear defeqC; IHT.clear unfoldC; HT.clear instC;
     IHT.clear localsC; IHT.clear ufC;
     IHT.clear tyTmp)
  fun cacheEntries () =
    IHT.count whnfC + IHT.count whnfCoreC + IHT.count defeqC + IHT.count unfoldC + HT.count instC +
    IHT.count tyTmp + IHT.count ufC
  fun clearEnvCaches () =
    (IHT.clear whnfE; IHT.clear whnfCoreE; IHT.clear defeqE; IHT.clear unfoldE; HT.clear instE;
     IHT.clear ufE; IHT.clear ufC;
     clearEnvGen ())
  fun envEntries () =
    IHT.count whnfE + IHT.count whnfCoreE + IHT.count defeqE + IHT.count unfoldE + HT.count instE +
    IHT.count ufE

  (* time limit of a declaration *)
  val deadline = Config.deadline
  val tick = Config.tick

  (* b[v := a], cached by (b, v, a) *)
  fun inst1 (b, v, a) =
    let val i = varId v in
      if not (member (i, fvs b)) then b
      else
        let val key = (tid b, i, tid a) in
          case (case HT.find instE key of NONE => HT.find instC key | r => r) of
            SOME r => (hit instH; r)
          | NONE => (hit instM;
                     let val r = substMany [(i, a)] b in
                       if envMode (isEnv b andalso isEnv a) then (promoteEnv r; HT.insert instE (key, r))
                       else HT.insert instC (key, r);
                       r
                     end)
        end
    end

  (* f applied to args, the lambdas of f taken by the arguments at once *)
  fun beta (f, args) =
    let
      fun peel (f, [], sigma) = (f, [], sigma)
        | peel (f, a :: rest, sigma) =
            (case node f of
               Lam (v, b) => peel (b, rest, (varId v, a) :: sigma)
             | _ => (f, a :: rest, sigma))
    in
      case (node f, args) of
        (Lam (v, b), [a]) => inst1 (b, v, a)
      | _ =>
          let val (body, rest, sigma) = peel (f, args, [])
          in mkApps (substMany sigma body, rest) end
    end

  fun declOf c = case lookup c of SOME d => d | NONE => raise Unknown c

  fun levelSubst (lps, ls) =
    if length lps <> length ls then err "wrong number of universe levels"
    else ListPair.zip (lps, ls)

  fun valueOf f =
    case node f of
      Const (c, ls) =>
        (case lookup c of
           SOME {lps, info = CDef {value, ...}, ...} =>
             (case tfind (unfoldE, unfoldC) (tid f) of
                SOME r => (hit unfoldH; SOME r)
              | NONE =>
                  (hit unfoldM;
                   let val r = instLevels (levelSubst (lps, ls)) value
                   in tstore (unfoldE, unfoldC) (isEnv f, tid f, r); SOME r end))
         | _ => NONE)
    | _ => NONE

  (* the height of an abbreviation (reducibility hints abbrev): above every regular one *)
  val abbrevHeight = 1000000000
  fun deltaHeight t =
    case node (headOf t) of
      Const (c, _) => (case lookup c of SOME {info = CDef {height, ...}, ...} => SOME height | _ => NONE)
    | _ => NONE

  (* profile of one declaration (MLCHECK_PROFILE): unfoldings by constant, iota steps by recursor *)
  val profile : int IHT.t = IHT.new 1024
  val counted = ref 0
  fun count k = if !Config.profiling then
                  (IHT.update profile (k, 1 + (case IHT.find profile k of SOME n => n | NONE => 0));
                   counted := !counted + 1;
                   if Int.rem (!counted, 20000) = 0 andalso !Config.profileDecl <> "*" then
                     print ("    [profile] " ^ Int.toString (!counted) ^ " steps, stack " ^
                            Int.toString (#sizeStacks (PolyML.Statistics.getLocalStats ()) div 1048576) ^
                            " MB, now " ^ (if k mod 2 = 0 then "unfold " else "iota ") ^ Name.name (k div 2) ^ "\n")
                   else ())
                else ()
  (* the free variables of a term that have no value (not let-bound), sorted; memo by nonce *)
  fun freeLocals t =
    if null (fvs t) then []
    else
      case IHT.find localsC (tid t) of
        SOME r => r
      | NONE =>
          let
            fun bnd (v, b) =
              let val (i, ty, x) = varParts v
              in union (union (freeLocals ty, case x of SOME y => freeLocals y | NONE => []),
                        remove (i, freeLocals b)) end
            val r =
              case node t of
                Var (i, ty, NONE) => union ([i], freeLocals ty)
              | Var (_, ty, SOME v) => union (freeLocals ty, freeLocals v)
              | App (f, a) => union (freeLocals f, freeLocals a)
              | Lam vb => bnd vb
              | Pi vb => bnd vb
              | Let vb => bnd vb
              | Proj (_, _, e) => freeLocals e
              | _ => []
          in IHT.insert localsC (tid t, r); r end

  (* the type of t if it is known already (its slot, or the table of types of environment nodes
     found while a proof is checked) *)
  fun knownTy t =
    case getTy t of
      SOME u => SOME u
    | NONE => if isEnv t then IHT.find tyTmp (tid t) else NONE
  (* r was reached from t by reduction (delta, beta, zeta, iota, projection): a type of t is one
     of r, so a known one is passed on instead of inferring r's again; placed as tyOf places an
     inferred one *)
  fun inheritTy (t, r) =
    if tid t = tid r orelse not (!Config.inheritTypes) then ()
    else
      case knownTy r of
        SOME _ => ()
      | NONE =>
          (case knownTy t of
             NONE => ()
           | SOME u =>
               (* r : u from t : u and t == r *)
               (if !Cert.on then
                  Cert.typing ("conv", r, u, fn () =>
                    [case Cert.tyKnown t of SOME i => i | NONE => Cert.miss ("type", t, u), Cert.get (t, r)], [], [])
                else ();
               if not (isEnv r) then setTy (r, SOME u)
               else if !Config.inProof andalso gen u < gen r then IHT.insert tyTmp (tid r, u)
               else (promoteEnv u; setTy (r, SOME u))))

  (* betaMems, defined with the type slot below (certificates) *)
  val betaMemsHook : (term * term list -> int list) ref = ref (fn _ => [])

  fun unfold t =
    let val (f, args) = spine t
        val _ = case node f of
                  Const (c, _) =>
                    count (2 * c)
                | _ => ()
    in
      case valueOf f of
        SOME v =>
          let val r = beta (v, args) in
            (* delta: the constant's value (levels instantiated) applied to the arguments, beta reduced *)
            Cert.step ("delta", t, r, fn () => !betaMemsHook (v, args)); inheritTy (t, r); SOME r
          end
      | NONE => NONE
    end

  fun ctorInfo t =
    case node t of
      Const (c, _) => (case lookup c of SOME {info = CCtor x, ...} => SOME x | _ => NONE)
    | _ => NONE
  fun isCtorApp t = isSome (ctorInfo (headOf t))
  fun structLike I =
    case lookup I of
      SOME {info = CInd (x as {ni = 0, ctors = [c], isRec = false, ...}), ...} =>
        (* a constructor not declared yet: the question has no answer yet (a "no" could be
           cached), so the declaration waits for it *)
        (case lookup c of SOME {info = CCtor {nf, ...}, ...} => SOME (x, c, nf) | _ => raise Unknown c)
    | SOME _ => NONE
    | NONE => raise Unknown I

  (* Lean's cheap_beta_reduce: (fun x1 .. xk => b) a1 .. an with b not mentioning the xi, or b
     one of them, reduced; else e unchanged *)
  fun cheapBetaReduce e =
    let val r = cheapBetaReduce0 e in
      if !Cert.on andalso tid r <> tid e then Cert.step ("beta", e, r, fn () => !betaMemsHook (spine e)) else (); r
    end
  and cheapBetaReduce0 e =
    case node e of
      App _ =>
        let val (f0, args) = spine e in
          case node f0 of
            Lam _ =>
              let
                fun peel (f, vs, rest) =
                  case (node f, rest) of
                    (Lam (v, b), a :: r) => peel (b, (varId v, a) :: vs, r)
                  | _ => (f, vs, rest)
                val (b, vs, rest) = peel (f0, [], args)
                val fv = fvs b
              in
                if not (List.exists (fn (i, _) => member (i, fv)) vs) then mkApps (b, rest)
                else case node b of
                       Var (i, _, NONE) =>
                         (case List.find (fn (j, _) => j = i) vs of
                            SOME (_, a) => mkApps (a, rest)
                          | NONE => e)
                     | _ => e
              end
          | _ => e
        end
    | _ => e

  (* ---- the type slot ---- *)
  fun tyOf t =
    case getTy t of
      SOME u => (hit tyH; u)
    | NONE =>
        (case (if isEnv t then IHT.find tyTmp (tid t) else NONE) of
           SOME u => (hit tyH; u)
         | NONE =>
             (hit tyM;
              let val u = infer t in
                if not (isEnv t) then setTy (t, SOME u)
                else if !Config.inProof andalso gen u < gen t then IHT.insert tyTmp (tid t, u)
                else (promoteEnv u; setTy (t, SOME u));
                u
              end))

  and constType (c, ls) =
    let val {lps, ty, ...} = declOf c in instLevels (levelSubst (lps, ls)) ty end

  and sortOf t =
    case node (whnf t) of
      Sort l => l
    | _ => err ("not a type: " ^ toString 4 t)

  (* the typing fact of x (certificates) *)
  and tyFact x =
    (ignore (tyOf x);
     case Cert.tyKnown x of SOME i => i | NONE => Cert.miss ("type", x, x))
  and whnfFact x = Cert.get (x, whnf x)
  (* the fact a == b, proved here if it was not (certificates: side conditions that the checker
     itself never needed, e.g. the argument types of a redex made by reduction) *)
  and eqFact (a, b) =
    case Cert.find (a, b) of
      SOME i => i
    | NONE => (ignore (defeq (a, b)); Cert.get (a, b))
  (* f applied to args, its lambdas taking them: for each argument taken, [a : A, dom == A],
     dom the lambda's domain with the earlier arguments substituted (certificates: the
     memberships a beta step needs in the model) *)
  and betaMems (f, args) =
    let
      fun go (f, a :: rest, sigma, acc) =
            (case node f of
               Lam (v, b) => bind (v, b, a, rest, sigma, acc)
             | Pi (v, b) => bind (v, b, a, rest, sigma, acc)
             | _ => rev acc)
        | go (_, [], _, acc) = rev acc
      and bind (v, b, a, rest, sigma, acc) =
            let val dom = substMany sigma (varTy v) val ta = tyOf a
            in go (b, rest, (varId v, a) :: sigma, eqFact (dom, ta) :: tyFact a :: acc) end
    in go (f, args, [], []) end

  (* the memberships of a constant's arguments, in the domains of its type: a constructor's or a
     recursor's application in proj and iota *)
  and constMems (c, args) = betaMems (tyOf c, args)

  and infer t =
    let val u = infer0 t in if !Cert.on then tyCert (t, u) else (); u end

  and infer0 t =
    case node t of
      Sort l => mkSort (Level.succ l)
    | Const (c, ls) => constType (c, ls)
    | Var (_, a, _) => a
    | App (f, a) =>
        (case node (whnf (tyOf f)) of
           Pi (v, b) => inst1 (b, v, a)
         | _ => err "application of a non-function")
    | Lam (v, b) => mkPi (v, if !Config.cheapBeta then cheapBetaReduce (tyOf b) else tyOf b)
    | Pi (v, b) => mkSort (Level.imax (sortOf (tyOf (varTy v)), sortOf (tyOf b)))
    | Let (v, b) => inst1 (tyOf b, v, varVal v)
    | Lit _ => natTy ()
    | Proj (s, i, e) => projType (s, i, e)

  (* the typing fact of t : u, u just inferred (certificates); its premises from what the
     inference computed (cached), by rule:
       sort, const, var, lit: no premises;
       app: [f : F, F == Pi, a : A', dom == A'] (the argument checked here if it was not);
       var: none, or for a let-bound variable [value : X, X == the variable's type];
       lam: [b : B, B == B'] (B' the cheap beta reduct of B);
       pi: [dom : S1, S1 == Sort, body : S2, S2 == Sort];
       let: [b : B];
       proj: [e : E, E == whnf E, then the whnf facts of the constructor type's walk] *)
  and tyCert (t, u) =
    let fun ty (rule, premF) = Cert.typing (rule, t, u, premF, [], []) in
      case node t of
        Sort _ => ty ("sort", Cert.nil')
      | Const _ => ty ("const", Cert.nil')
      | Var (_, a, NONE) => ty ("var", Cert.nil')
      | Var (_, a, SOME x) =>
          (* a let-bound variable: [value : X, X == declared type] *)
          ty ("var", fn () => [tyFact x, eqFact (tyOf x, a)])
      | Lit _ => ty ("lit", Cert.nil')
      | App (f, a) =>
          let val tf = tyOf f val w = whnf tf in
            ty ("app", fn () =>
              [tyFact f, Cert.get (tf, w)] @
              (case node w of
                 Pi (v, _) => [tyFact a, eqFact (varTy v, tyOf a)]
               | _ => []))
          end
      | Lam (_, b) =>
          let val tb = tyOf b val cb = if !Config.cheapBeta then cheapBetaReduce tb else tb
          in ty ("lam", fn () => [tyFact b, Cert.get (tb, cb)]) end
      | Pi (v, b) =>
          ty ("pi", fn () => [tyFact (varTy v), whnfFact (tyOf (varTy v)), tyFact b, whnfFact (tyOf b)])
      | Let (_, b) => ty ("let", fn () => [tyFact b])
      | Proj (s, i, e) =>
          (* [e : T, T == S ps, memberships of ps in S's type's domains, the walk's whnf steps] *)
          ty ("proj", fn () => [tyFact e, whnfFact (tyOf e)] @ constMems (spine (whnf (tyOf e)))
                               @ #2 (projTypeF (s, i, e)))
    end

  and projType x = #1 (projTypeF x)

  (* the type of field i of e, a structure s; with the whnf facts of the walk (certificates) *)
  and projTypeF (s, i, e) =
    let
      val steps = ref []
      fun note t = if !Cert.on then steps := t :: !steps else ()
      val ety = whnf (tyOf e)
      val (h, args) = spine ety
      val (ls, I) = case node h of Const (c, ls) => (ls, c) | _ => err "projection of a non-structure"
      val _ = if I = s then () else err "projection: wrong structure"
      val _ = case lookup I of
                SOME {info = CInd {ctors = [c], ...}, ...} =>
                  if isSome (lookup c) then () else raise Unknown c
              | _ => ()
      val ({np, ...}, ctor, nf) =
        case structLike I of SOME x => x | NONE => err "projection of a non-structure-like type"
      val _ = if i < nf andalso length args = np then () else err "projection: bad index or parameters"
      fun walk (t, k, args) =
        (note t;
        case node (whnf t) of
          Pi (v, b) =>
            (case args of
               a :: rest => walk (inst1 (b, v, a), k, rest)
             | [] => if k = i then varTy v else walk (inst1 (b, v, mkProj (s, k, e)), k + 1, []))
        | _ => err "projection: constructor type")
      val r = walk (constType (ctor, ls), 0, args)
    in (r, if !Cert.on then map whnfFact (rev (!steps)) else []) end

  and isProp t = Level.isZeroL (sortOf (tyOf t)) handle TypeError _ => false

  (* ---- weak head normal forms ---- *)
  (* whnf_core as a loop of single steps: only the result for the term asked about is cached
     (caching every intermediate term made the stack as deep as the reduction was long) *)
  and whnfCore t =
    if whnfCoreFinal t then t
    else
      case tfind (whnfCoreE, whnfCoreC) (tid t) of
        SOME r => (hit whnfCoreH; r)
      | NONE =>
          (hit whnfCoreM;
           let
             fun loop u =
               if whnfCoreFinal u then u
               else
                 case (if tid u = tid t then NONE else tfind (whnfCoreE, whnfCoreC) (tid u)) of
                   SOME r => (inheritTy (u, r); r)
                 | NONE => (case whnfStep u of SOME u' => (inheritTy (u, u'); loop u') | NONE => u)
             (* with a certificate: the terms passed, t == r as the chain of their steps *)
             fun loopC (u, trail) =
               if whnfCoreFinal u then (u, trail)
               else
                 case (if tid u = tid t then NONE else tfind (whnfCoreE, whnfCoreC) (tid u)) of
                   SOME r => (inheritTy (u, r); (r, r :: trail))
                 | NONE => (case whnfStep u of SOME u' => (inheritTy (u, u'); loopC (u', u' :: trail)) | NONE => (u, trail))
             val r =
               if !Cert.on then let val (r, trail) = loopC (t, [t]) in ignore (Cert.chain (rev trail)); r end
               else loop t
           in tstore (whnfCoreE, whnfCoreC) (isEnv t, tid t, r); r end)

  and whnfCoreFinal t =
    case node t of
      Sort _ => true | Pi _ => true | Lam _ => true | Lit _ => true | Const _ => true
    | Var (_, _, NONE) => true
    | _ => false

  (* one step of whnf_core, or NONE when there is none *)
  (* Certificate rules of the steps: zeta (a let, or a let-bound variable, by its value);
     proj [e == c] (field of the constructor application c); congFun [f0 == f] (the head of an
     application reduced, the arguments kept; nums: their number); beta [a1 : A1, dom1 == A1, ...]
     (the head's lambdas applied to the arguments, a premise pair per argument taken; delta has
     the same, for the lambdas of the constant's value); iota, quot (below) *)
  and whnfStep t =
    (tick ();
     case node t of
       Var (_, _, SOME v) => (Cert.step ("zeta", t, v, Cert.nil'); SOME v)
     | Let (v, b) => let val r = inst1 (b, v, varVal v) in Cert.step ("zeta", t, r, Cert.nil'); SOME r end
     | Proj (_, i, e) => reduceProj (t, i, e)
     | App _ =>
         let
           val (f0, args) = spine t
           val f = whnfCore f0
         in
           case node f of
             Lam _ =>
               let val r = beta (f, args) in
                 (if !Cert.on then
                    let val t' = mkApps (f, args) in
                      Cert.stepA ("congFun", t, t', fn () => [Cert.get (f0, f)], [], [length args]);
                      Cert.step ("beta", t', r, fn () => betaMems (f, args));
                      ignore (Cert.chain [t, t', r])
                    end
                  else ());
                 SOME r
               end
           | _ =>
               if tid f = tid f0 then reduceRec (f, args)
               else
                 let val r = mkApps (f, args) in
                   Cert.stepA ("congFun", t, r, fn () => [Cert.get (f0, f)], [], [length args]); SOME r
                 end
         end
     | _ => NONE)

  and reduceProj (t, i, e) =
    let val w = whnf e in
      case projOfCtor (i, w) of
        SOME r =>
          ((* certificate: proj [e == c ps fs, memberships of ps fs in c's type's domains] *)
           Cert.step ("proj", t, r, fn () => Cert.get (e, w) :: constMems (spine w)); SOME r)
      | NONE => NONE
    end

  (* field i of c, if c is a constructor application *)
  and projOfCtor (i, c) =
    let val (h, args) = spine c in
      case ctorInfo h of
        SOME {np, nf, ...} =>
          if length args = np + nf then SOME (List.nth (args, np + i)) else NONE
      | NONE => NONE
    end

  (* whnf_core with cheap projections, as Lean's kernel in definitional equality: a projection
     is reduced only if its structure is a constructor application after this same reduction (not
     after whnf), so that a.i =?= b.i can first be tried by unfolding a and b lazily side by
     side (lazyDeltaProj) instead of evaluating both. Not cached; a cached full whnf_core result
     is used when there is one. *)
  and whnfCoreCheap t =
    if not (!Config.cheapProj) then whnfCore t
    else if whnfCoreFinal t then t
    else
      case tfind (whnfCoreE, whnfCoreC) (tid t) of
        SOME r => (inheritTy (t, r); r)
      | NONE =>
          let
            fun loop u =
              if whnfCoreFinal u then u
              else case whnfStepCheap u of SOME u' => (inheritTy (u, u'); loop u') | NONE => u
          in loop t end

  and whnfStepCheap t =
    (tick ();
     case node t of
       Var (_, _, SOME v) => SOME v
     | Let (v, b) => SOME (inst1 (b, v, varVal v))
     | Proj (_, i, e) => projOfCtor (i, whnfCoreCheap e)
     | App _ =>
         let
           val (f0, args) = spine t
           val f = whnfCoreCheap f0
         in
           case node f of
             Lam _ => SOME (beta (f, args))
           | _ =>
               if tid f = tid f0 then reduceRec (f, args)
               else SOME (mkApps (f, args))
         end
     | _ => NONE)

  and reduceRec (f, args) =
    case node f of
      Const (c, ls) =>
        (case lookup c of
           SOME {lps, info = CRec r, ...} => (count (2 * c + 1); iota (r, f, lps, ls, args))
         | SOME {info = CQuot 2, ...} => quotRed (f, args, 5, 3)
         | SOME {info = CQuot 3, ...} => quotRed (f, args, 4, 3)
         | _ => NONE)
    | _ => NONE

  (* certificate: quot [major == Quot.mk ...] *)
  and quotRed (f, args, qi, fi) =
    if length args <= qi then NONE
    else
      let val m = whnf (List.nth (args, qi)) val (h, margs) = spine m in
        case node h of
          Const (c, _) =>
            if c = nQuotMk andalso length margs = 3 then
              let val r = mkApps (mkApp (List.nth (args, fi), List.nth (margs, 2)),
                                  List.drop (args, qi + 1))
              in
                if !Cert.on then Cert.step ("quot", mkApps (f, args), r, fn () => [Cert.get (List.nth (args, qi), m)])
                else ();
                SOME r
              end
            else NONE
        | _ => NONE
      end

  and natLitToCtor n =
    if n = 0 then mkConst (nZero, []) else mkApp (mkConst (nSucc, []), mkLit (n - 1))

  and iota ({np, ni, nmot, nmin, k, rules, ind}, f, lps, ls, args) =
    let val majorIdx = np + nmot + nmin + ni in
      if length args <= majorIdx then NONE
      else
        let
          val major0 = List.nth (args, majorIdx)
          val major1 = if k then toCtorWhenK (ind, rules, major0) else major0
          val major2 = whnf major1
          val major3 = case node major2 of Lit n => natLitToCtor n | _ => major2
          val _ = Cert.step ("natLit", major2, major3, Cert.nil')
          val major =
            case ind of
              SOME I => if isCtorApp major3 then major3 else toCtorWhenStruct (I, major3)
            | NONE => major3
          val (mf, margs) = spine major
          (* certificate: iota [major == constructor application, t : T, memberships of the
             recursor's arguments before the major in its type's domains, memberships of the
             constructor's arguments]: the recursor's rule for that constructor (nums: its
             fields, the major's index), applied to the parameters, motives, minor premises and
             fields, then to the remaining arguments *)
          fun record (r, nf) =
            if !Cert.on then
              let val t = mkApps (f, args) in
                Cert.stepA ("iota", t, r, fn () =>
                              [Cert.chain [major0, major1, major2, major3, major], tyFact t]
                              @ constMems (f, List.take (args, majorIdx)) @ constMems (mf, margs),
                            [], [nf, majorIdx])
              end
            else ()
        in
          case node mf of
            Const (c, _) =>
              (case List.find (fn (c', _, _) => c' = c) rules of
                 SOME (_, nf, rhs) =>
                   let val nma = length margs in
                     if nma < nf then NONE
                     else
                       let
                         val key = Util.pairKey (tid rhs, tid f)
                         val rhs' =
                           case tfind (unfoldE, unfoldC) key of
                             SOME r => r
                           | NONE =>
                               let val r = instLevels (levelSubst (lps, ls)) rhs
                               in tstore (unfoldE, unfoldC) (isEnv f, key, r); r end
                         val pre = List.take (args, np + nmot + nmin)
                         val fields = List.drop (margs, nma - nf)
                         val rest = List.drop (args, majorIdx + 1)
                         val r = mkApps (beta (rhs', pre @ fields), rest)
                       in record (r, nf); SOME r end
                   end
               | NONE => NONE)
          | _ => NONE
        end
    end

  and toCtorWhenK (SOME I, [(ctor, _, _)], major) =
        let
          val ty = whnf (tyOf major)
          val (h, targs) = spine ty
        in
          case (node h, lookup I) of
            (Const (c, ls), SOME {info = CInd {np, ...}, ...}) =>
              if c <> I orelse length targs < np then major
              else
                let val m = mkApps (mkConst (ctor, ls), List.take (targs, np))
                in
                  if defeq (ty, tyOf m) then
                    (* certificate: pirr, premises as in defeq (K: a proof of a proposition with one
                       constructor without fields) *)
                    (Cert.step ("pirr", major, m, fn () =>
                       [Cert.trans [Cert.get (tyOf major, ty), Cert.get (ty, tyOf m)], tyFact major, tyFact m,
                        tyFact (tyOf major), whnfFact (tyOf (tyOf major))]);
                     m)
                  else major
                end
          | _ => major
        end
    | toCtorWhenK (_, _, major) = major

  and toCtorWhenStruct (I, major) =
    case structLike I of
      NONE => major
    | SOME ({np, ...}, ctor, nf) =>
        let
          val ty = whnf (tyOf major)
          val (h, targs) = spine ty
        in
          case node h of
            Const (c, ls) =>
              if c <> I orelse length targs <> np orelse isProp ty then major
              else
                let val m = mkApps (mkConst (ctor, ls),
                                    targs @ List.tabulate (nf, fn j => mkProj (I, j, major)))
                in
                  (* certificate: etaCtor [major : T, T == whnf T]: a value of a structure is the
                     constructor applied to its projections *)
                  Cert.step ("etaCtor", major, m, fn () => [tyFact major, whnfFact (tyOf major)]);
                  inheritTy (major, m); m
                end
          | _ => major
        end

  and natValue t =
    case node (whnf t) of
      Lit n => SOME n
    | Const (c, []) => if c = nZero then SOME 0 else NONE
    | _ => NONE

  (* as Lean's reduce_nat: not on terms with free variables (forcing their arguments to whnf
     would evaluate open Nat terms in unary, e.g. toNat x + 2^31). Let-bound variables do not
     count: Lean's kernel substitutes a let value into the body, so there they are no variables *)
  (* certificate: nat [each argument == its whnf (a literal or Nat.zero)] *)
  and reduceNat t =
    if !Cert.on andalso !Config.certNatUnfold > 0 andalso certUnfoldsNat t then NONE else
    case reduceNat0 t of
      SOME r =>
        (Cert.step ("nat", t, r, fn () => map whnfFact (#2 (spine t)));
         SOME r)
    | NONE => NONE
  (* in certificate mode: small arithmetic of structural definitions goes by the definitions *)
  and certUnfoldsNat t =
    let
      val (h, args) = spine t
      val lim = IntInf.fromInt (!Config.certNatUnfold)
      fun small x = case natValue x of SOME n => n <= lim | NONE => false
    in
      case node h of
        Const (c, []) =>
          List.exists (fn d => d = c) certNatUnfoldable andalso length args = 2 andalso
          List.all small args andalso null (freeLocals t) andalso
          (case reduceNat0 t of
             SOME r => (case node r of Lit n => n <= lim | _ => true)
           | NONE => false)
      | _ => false
    end

  and reduceNat0 t =
    if not (null (freeLocals t)) then NONE else
    let val (h, args) = spine t in
      case (node h, args) of
        (Const (c, []), [a]) =>
          if c = nSucc then
            (case natValue a of SOME n => SOME (mkLit (n + 1)) | NONE => NONE)
          else if c = nLog2 then
            (case natValue a of
               SOME n => SOME (mkLit (if n <= 0 then 0 else IntInf.log2 n))
             | NONE => NONE)
          else NONE
      | (Const (c, []), [a, b]) =>
          (case List.find (fn (d, _) => d = c) natBin of
             SOME (_, f) =>
               (case natValue a of
                  NONE => NONE
                | SOME x =>
                    (case natValue b of
                       NONE => NONE
                     | SOME y =>
                         (if IntInf.log2 (Int.max (Int.abs x, 1)) > 1048576 orelse IntInf.log2 (Int.max (Int.abs y, 1)) > 1048576
                          then print ("    [big nat] " ^ Name.name c ^ " of " ^ Int.toString (IntInf.log2 (Int.max (x, 1))) ^
                                      " and " ^ Int.toString (IntInf.log2 (Int.max (y, 1))) ^ " bits\n")
                          else ();
                          case f (x, y) of
                            SOME r =>
                              (if r > 0 andalso IntInf.log2 r > 67108864 then
                                 (print ("    [big nat] " ^ Name.name c ^ ": a result of " ^ Int.toString (IntInf.log2 r) ^ " bits\n");
                                  Config.bigNatStops := !Config.bigNatStops + 1; raise Config.Timeout)
                               else SOME (mkLit r))
                          | NONE => NONE)))
           | NONE =>
               (case List.find (fn (d, _) => d = c) natPred of
                  SOME (_, f) =>
                    (case natValue a of
                       NONE => NONE
                     | SOME x =>
                         (case natValue b of
                            NONE => NONE
                          | SOME y => SOME (mkConst (if f (x, y) then nTrue else nFalse, []))))
                | NONE => NONE))
      | _ => NONE
    end

  and whnf t =
    case node t of
      Sort _ => t | Pi _ => t | Lam _ => t | Lit _ => t
    | Var (_, _, NONE) => t
    | _ =>
        (case tfind (whnfE, whnfC) (tid t) of
           SOME r => (hit whnfH; r)
         | NONE =>
             (hit whnfM;
              let
                fun loop t =
                  let val t1 = whnfCore t in
                    inheritTy (t, t1);
                    case reduceNat t1 of
                      SOME r => (inheritTy (t1, r); loop r)
                    | NONE => (case unfold t1 of SOME r => loop r | NONE => t1)
                  end
                (* with a certificate: the terms passed, t == r as the chain of their steps *)
                fun loopC (t, trail) =
                  let val t1 = whnfCore t in
                    inheritTy (t, t1);
                    case reduceNat t1 of
                      SOME r => (inheritTy (t1, r); loopC (r, r :: t1 :: trail))
                    | NONE => (case unfold t1 of SOME r => loopC (r, r :: t1 :: trail) | NONE => (t1, t1 :: trail))
                  end
                val r =
                  if !Cert.on then let val (r, trail) = loopC (t, [t]) in ignore (Cert.chain (rev trail)); r end
                  else loop t
              in tstore (whnfE, whnfC) (isEnv t, tid t, r); r end))

  (* ---- definitional equality ---- *)
  and defeq (t, s) =
    if !Config.tracing then
      (* the calls that take more than 0.3 s, innermost first *)
      let
        val t0 = Time.now ()
        val nest = !Config.traceNest
        val _ = Config.traceNest := nest + 1
        val _ = if nest <= !Config.traceEnter andalso !Config.traceEnterLines < !Config.traceEnterMax then
                  (Config.traceEnterLines := !Config.traceEnterLines + 1;
                   print ("  [enter nest " ^ Int.toString nest ^ " at " ^
                          Real.fmt (StringCvt.FIX (SOME 2))
                            (Time.toReal (Time.- (t0, case !Config.traceT0 of SOME z => z
                                                      | NONE => (Config.traceT0 := SOME t0; t0)))) ^ "] " ^ toString (!Config.traceEnterDepth) t ^
                          "  =?=  " ^ toString (!Config.traceEnterDepth) s ^ "\n"); TextIO.flushOut TextIO.stdOut)
                else ()
        val r = defeq0 (t, s) handle e => (Config.traceNest := nest; raise e)
        val _ = Config.traceNest := nest
        val dt = Time.toReal (Time.- (Time.now (), t0))
      in
        if dt >= !Config.traceMin andalso !Config.traceLines < !Config.traceMax then
          (Config.traceLines := !Config.traceLines + 1;
           print ("  [slow defeq " ^ Real.fmt (StringCvt.FIX (SOME 2)) dt ^ " s -> " ^ Bool.toString r ^
                  " nest " ^ Int.toString nest ^ "] " ^
                  toString (!Config.traceDepth) t ^ "  =?=  " ^ toString (!Config.traceDepth) s ^ "\n"))
        else ();
        r
      end
    else defeq0 (t, s)
  (* Certificate rules of definitional equality (premises in brackets):
       sort (Sort a == Sort b, a and b equal levels); levels (c.{ls} == c.{ms}, equal levels);
       binder [domains, bodies] (aux: the variable the bodies are in);
       pirr [types equal, t : T, s : S, T : U, U == Sort 0] (proof irrelevance);
       congApp [heads, arguments...]; congProj [structures];
       eta [type of s == Pi, domains, body == s x] (aux: x);
       etaStruct [types, proj j t == field j of s ...];
       natSucc [n-1 == x] (literal n == Nat.succ x); natLit (0 == Nat.zero);
       unit [type == whnf, whnf == type of s, t : _, s : _];
       trans, sym: the rest (reductions on either side, union-find classes) *)
  and ufParent x = case IHT.find ufE x of SOME p => SOME p | NONE => IHT.find ufC x
  and defeq0 (t, s) =
    tid t = tid s orelse
    (case (node t, node s) of
       (Sort a, Sort b) => Level.eq (a, b) andalso Cert.ok ("sort", t, s, Cert.nil')
     | (Lit n, Lit m) => n = m
     | _ =>
         let
           val rt = repAll (tid t)
           val rs = repAll (tid s)
         in
           if rt = rs andalso Cert.sameClass (t, s, ufParent) then (hit defeqH; true)
           else if rt = rs then defeqCore (t, s)
           else
             (* a failure is a fact about the two classes (if t /= s, then t' /= s' for every t' in
                t's class and s' in s's), so it is keyed by the representatives; after a merge the
                old key is only not found again *)
             let val key = Util.pairKey (Int.min (rt, rs), Int.max (rt, rs)) in
               case tfind (defeqE, defeqC) key of
                 SOME b => (hit defeqH; b)
               | NONE =>
                   (hit defeqM;
                    let val b = defeqCore (t, s) in
                      if b then
                        (if envMode (isEnv t andalso isEnv s) andalso IHT.count ufC = 0 then
                           let val a = repE (tid t) val c = repE (tid s)
                           in if a = c then () else (Cert.link (a, t, s, ufParent); IHT.insert ufE (a, c)) end
                         else
                           let val a = repAll (tid t) val c = repAll (tid s)
                           in if a = c then () else (Cert.link (a, t, s, ufParent); IHT.insert ufC (a, c)) end)
                      else bstore (defeqE, defeqC) (isEnv t andalso isEnv s, key, false);
                      b
                    end)
             end
         end)

  and binderEq (t, v1, b1, s, v2, b2) =
    let
      fun bodies (x, c1, c2) =
        defeq (c1, c2) andalso
        Cert.okA ("binder", t, s, fn () => [Cert.get (varTy v1, varTy v2), Cert.get (c1, c2)], [x], [])
    in
      defeq (varTy v1, varTy v2) andalso
      (if tid v1 = tid v2 then bodies (v1, b1, b2)
       else if not (member (varId v1, fvs s)) then bodies (v1, b1, inst1 (b2, v2, v1))
       else
         let val x = mkVar (freshId (), varTy v1, NONE)
         in bodies (x, inst1 (b1, v1, x), inst1 (b2, v2, x)) end)
    end

  and quick (t, s) =
    case (node t, node s) of
      (Sort a, Sort b) => SOME (Level.eq (a, b) andalso Cert.ok ("sort", t, s, Cert.nil'))
    | (Lit n, Lit m) => SOME (n = m)
    | (Lam (v1, b1), Lam (v2, b2)) => SOME (binderEq (t, v1, b1, s, v2, b2))
    | (Pi (v1, b1), Pi (v2, b2)) => SOME (binderEq (t, v1, b1, s, v2, b2))
    | _ => NONE

  and defeqCore (t, s) =
    (tick ();
     case quick (t, s) of
       SOME b => b
     | NONE =>
         let val ty = tyOf t in
           if isProp ty then
             defeq (ty, tyOf s) andalso
             Cert.ok ("pirr", t, s, fn () =>
               [Cert.get (ty, tyOf s), tyFact t, tyFact s, tyFact ty, whnfFact (tyOf ty)])
           else
             let
               val t1 = whnfCoreCheap t
               val s1 = whnfCoreCheap s
             in
               if tid t1 <> tid t orelse tid s1 <> tid s then
                 (tid t1 = tid s1 orelse
                  (case quick (t1, s1) of SOME b => b | NONE => lazyDelta (t1, s1)))
                 andalso Cert.okVia (t, s, t1, s1)
               else lazyDelta (t1, s1)
             end
         end)

  and step (t, s) =
    let
      val t1 = whnfCoreCheap t
      val s1 = whnfCoreCheap s
    in
      (tid t1 = tid s1 orelse (case quick (t1, s1) of SOME b => b | NONE => lazyDelta (t1, s1)))
      andalso Cert.okVia (t, s, t1, s1)
    end

  (* t and s with the same height: are the arguments compared before unfolding? Lean's kernel:
     only under a regular definition. Here (MLCHECK_ARGS_RULE): table (default), as Lean under a
     regular definition and under an abbreviation that inspects no parameter; under one that
     inspects parameter k, only if the two arguments there are known equal already (the same
     node, or the same class of the union-find), else both are unfolded. lean: Lean's rule.
     all: always (the rule before 7 Dec 2026; also MLCHECK_ABBREV_ARGS=1). *)
  and argsFirst (h, t, s) =
    h < abbrevHeight orelse !Config.abbrevArgs orelse
    (case !Config.argsRule of
       "lean" => false
     | "all" => true
     | _ =>
         (case node (headOf t) of
            Const (c, _) =>
              (case (if !Config.instArgsSameFvs then IHT.find classProjs c else NONE) of
                 SOME j =>
                   let val (_, xs) = spine t val (_, ys) = spine s in
                     length xs <= j orelse length ys <= j orelse
                     fvs (List.nth (xs, j)) = fvs (List.nth (ys, j))
                   end
               | NONE =>
              case IHT.find inspects c of
                 NONE => true
               | SOME k =>
                   k >= 0 andalso
                   let val (_, xs) = spine t val (_, ys) = spine s in
                     length xs <= k orelse length ys <= k orelse
                     let val a = List.nth (xs, k) val b = List.nth (ys, k) in
                       tid a = tid b orelse repAll (tid a) = repAll (tid b)
                     end
                   end)
          | _ => true))

  (* under a projection function whose structures are not known equal: the arguments are tried
     first within a budget of ticks (MLCHECK_ARGS_BUDGET), then both sides unfolded. Instances
     reached by different paths compare quickly; re z =?= re z' with z, z' unequal is cut off.
     A try that runs out caches nothing (results are stored when a call returns). Inside a try,
     a further one runs within what is left of it. *)
  and argsBounded (t, s) =
    !Config.argsRule = "table" andalso !Config.argsBudget > 0 andalso
    (case node (headOf t) of
       Const (c, _) => (case IHT.find inspects c of SOME k => k >= 0 | NONE => false)
     | _ => false)

  and bounded f =
    if !Config.budget >= 0 then f ()
    else
      (Config.budget := !Config.argsBudget;
       (f () before Config.budget := ~1)
       handle Config.Budget => (Config.budget := ~1; false)
            | e => (Config.budget := ~1; raise e))

  and sameHeadArgs (t, s) =
    let
      val (f, xs) = spine t
      val (g, ys) = spine s
    in
      case (node f, node g) of
        (Const (c, ls), Const (d, ms)) =>
          c = d andalso length xs = length ys andalso
          ListPair.allEq Level.eq (ls, ms) andalso ListPair.allEq defeq (xs, ys) andalso
          Cert.ok ("congApp", t, s, fn () =>
            (Cert.step ("levels", f, g, Cert.nil'); Cert.get (f, g) :: ListPair.map Cert.get (xs, ys)))
      | _ => false
    end

  (* both sides unfolded, then compared *)
  and stepBoth (t, s) =
    let val t' = valOf (unfold t) val s' = valOf (unfold s)
    in step (t', s') andalso Cert.okVia (t, s, t', s') end
  and stepL (t, s) = let val t' = valOf (unfold t) in step (t', s) andalso Cert.okVia (t, s, t', s) end
  and stepR (t, s) = let val s' = valOf (unfold s) in step (t, s') andalso Cert.okVia (t, s, t, s') end

  and lazyDelta (t, s) =
    case reduceNat t of
      SOME t' => defeq (t', s) andalso Cert.okVia (t, s, t', s)
    | NONE =>
    case reduceNat s of
      SOME s' => defeq (t, s') andalso Cert.okVia (t, s, t, s')
    | NONE =>
        (case (deltaHeight t, deltaHeight s) of
           (NONE, NONE) => stuck (t, s)
         | (SOME _, NONE) => stepL (t, s)
         | (NONE, SOME _) => stepR (t, s)
         | (SOME ht, SOME hs) =>
             if ht < hs then stepR (t, s)
             else if hs < ht then stepL (t, s)
             (* the arguments first only under a regular definition, as Lean's kernel: under an
                abbreviation (structure projections, instances) unequal arguments can still give
                equal results (re (a) = re (b) with a <> b), and proving the arguments unequal
                cost seconds (realPairWeil_harmonicPoly) *)
             else if argsFirst (ht, t, s) then
               sameHeadArgs (t, s) orelse stepBoth (t, s)
             else if argsBounded (t, s) then
               bounded (fn () => sameHeadArgs (t, s)) orelse stepBoth (t, s)
             else stepBoth (t, s))

  and stuck (t, s) =
    (case (node t, node s) of
       (Const (c, ls), Const (d, ms)) =>
         c = d andalso ListPair.allEq Level.eq (ls, ms) andalso Cert.ok ("levels", t, s, Cert.nil')
     | (Proj (_, i, e), Proj (_, j, f)) =>
         i = j andalso
         (if !Config.cheapProj then lazyDeltaProj (i, e, f)
          else defeq (e, f) andalso Cert.ok ("congProj", t, s, fn () => [Cert.get (e, f)]))
     | _ => false)
    orelse
    (* whnf_core again, now with projections reduced through whnf *)
    let val t' = whnfCore t val s' = whnfCore s in
      if tid t' <> tid t orelse tid s' <> tid s then defeq (t', s') andalso Cert.okVia (t, s, t', s')
      else stuckWhnf (t, s)
    end

  (* e.i =?= f.i: e and f unfolded lazily side by side until they are equal, or neither unfolds;
     then the fields, if both are constructor applications, else e =?= f (Lean's
     lazy_delta_proj_reduction) *)
  and lazyDeltaProj (i, e, f) =
    let
      fun fin (e, f) =
        case (projOfCtor (i, e), projOfCtor (i, f)) of
          (SOME a, SOME b) => defeq (a, b)
        | _ => defeq (e, f)
      fun next (e, f) =
        let val e1 = whnfCoreCheap e val f1 = whnfCoreCheap f in
          tid e1 = tid f1 orelse
          (case quick (e1, f1) of
             SOME true => true
           | SOME false => fin (e1, f1)
           | NONE => lazyDeltaProj (i, e1, f1))
        end
    in
      tid e = tid f orelse
      (case (deltaHeight e, deltaHeight f) of
         (NONE, NONE) => fin (e, f)
       | (SOME _, NONE) => next (valOf (unfold e), f)
       | (NONE, SOME _) => next (e, valOf (unfold f))
       | (SOME he, SOME hf) =>
           if he < hf then next (e, valOf (unfold f))
           else if hf < he then next (valOf (unfold e), f)
           else if argsFirst (he, e, f) andalso sameHeadArgs (e, f) then true
           else if he >= abbrevHeight andalso argsBounded (e, f) andalso bounded (fn () => sameHeadArgs (e, f)) then true
           else next (valOf (unfold e), valOf (unfold f)))
    end

  and stuckWhnf (t, s) =
    appEq (t, s)
    orelse etaExp (t, s) orelse etaExp (s, t)
    orelse etaStruct (t, s) orelse etaStruct (s, t)
    orelse natSucc (t, s) orelse natSucc (s, t)
    orelse unitLike (t, s)

  and appEq (t, s) =
    case (node t, node s) of
      (App _, App _) =>
        let
          val (f, xs) = spine t
          val (g, ys) = spine s
        in
          length xs = length ys andalso defeq (f, g) andalso ListPair.allEq defeq (xs, ys) andalso
          Cert.ok ("congApp", t, s, fn () => Cert.get (f, g) :: ListPair.map Cert.get (xs, ys))
        end
    | _ => false

  and etaExp (t, s) =
    case (node t, node s) of
      (Lam (v, b), Lam _) => false
    | (Lam (v, b), _) =>
        let
          val ts = tyOf s
          val w0 = whnf ts
          fun body (w, x, c, sx) =
            defeq (c, sx) andalso
            Cert.okA ("eta", t, s, fn () => [Cert.get (ts, w0), Cert.get (varTy v, varTy w), Cert.get (c, sx)], [x], [])
        in
          case node w0 of
            Pi (w, _) =>
              defeq (varTy v, varTy w) andalso
              (if not (member (varId v, fvs s)) then body (w, v, b, mkApp (s, v))
               else
                 let val x = mkVar (freshId (), varTy v, NONE)
                 in body (w, x, inst1 (b, v, x), mkApp (s, x)) end)
          | _ => false
        end
    | _ => false

  and etaStruct (t, s) =
    let val (h, args) = spine s in
      case ctorInfo h of
        SOME {ind, np, nf} =>
          (case structLike ind of
             SOME _ =>
               length args = np + nf andalso defeq (tyOf t, tyOf s) andalso
               List.all (fn j => defeq (mkProj (ind, j, t), List.nth (args, np + j)))
                 (List.tabulate (nf, fn j => j)) andalso
               Cert.ok ("etaStruct", t, s, fn () =>
                 Cert.get (tyOf t, tyOf s) ::
                 List.tabulate (nf, fn j => Cert.get (mkProj (ind, j, t), List.nth (args, np + j))))
           | NONE => false)
      | NONE => false
    end

  and natSucc (t, s) =
    case node t of
      Lit n =>
        let val (h, args) = spine s in
          case (node h, args) of
            (Const (c, []), [x]) =>
              c = nSucc andalso n > 0 andalso defeq (mkLit (n - 1), x) andalso
              Cert.ok ("natSucc", t, s, fn () => [Cert.get (mkLit (n - 1), x)])
          | (Const (c, []), []) => c = nZero andalso n = 0 andalso Cert.ok ("natLit", t, s, Cert.nil')
          | _ => false
        end
    | _ => false

  and unitLike (t, s) =
    let val ty = whnf (tyOf t) in
      case node (headOf ty) of
        Const (I, _) =>
          (case structLike I of
             SOME (_, _, 0) =>
               defeq (ty, tyOf s) andalso
               Cert.ok ("unit", t, s, fn () => [whnfFact (tyOf t), Cert.get (ty, tyOf s), tyFact t, tyFact s])
           | _ => false)
      | _ => false
    end
  val _ = betaMemsHook := betaMems
end
