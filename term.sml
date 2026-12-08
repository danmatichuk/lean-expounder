(* Terms, after SAWCore's Term (Term/Raw.hs, Term/Functor.hs, SharedTerm.hs):

   - every node is hash-consed and has a nonce (id); two nodes in the tables are the same object
     iff they are syntactically equal, so equality and memo lookups go by the nonce;
   - every node has a slot for its type (ty), attached to the node: filled when an input node is
     checked, and on first demand for nodes built by reduction;
   - one kind of variable: Var (id, type, value option). Binders hold the variable they bind
     (Lam (v, body), Pi (v, body), Let (v, body), v a Var node); a free variable and a bound
     one are the same thing. There are no de Bruijn indices: instantiation is substitution of a
     variable, capture-avoiding as SAWCore's scInstantiate (a binder whose variable occurs free in
     the substituted terms is renamed).
   - each node records its free variables (sorted ids; SAWCore's varTypes) and whether it
     mentions universe parameters.

   Variables read from the input get canonical ids: a binder's id is 1 + the largest binder id
   inside its body (so alpha-equivalent input terms are the same node, and an inner binder never
   captures an outer variable). Fresh variables made by the checker have negative ids.

   Three generations of nodes, each with its table: the permanent one holds the nodes of the
   environment (statements, definitions and their values, inductive types, recursors); the
   environment-cache one holds the results of the caches of the environment tier, and is dropped
   with those caches when they are too large; the temporary one holds everything made while a
   proof is checked, and is dropped with the proof caches after a proof (or a batch of proofs).
   Every node in any table is well typed: nodes are only made from checked input or by
   type-preserving operations. *)

structure Term =
struct
  (* one mutable cell per node: its generation and its type slot (the hash is recomputed from
     the node when a table grows, not stored) *)
  datatype term = T of {id: int, node: node, fvs: int list, lp: bool, h: int, s: slot ref}
  (* the generation and the type of a node: a node without a type holds a constant (no record
     made), as most temporary nodes never get one *)
  and slot = Gen0 | Gen1 | Gen2 | Slot of int * term option
  and node =
      Sort of Level.level
    | Const of int * Level.level list
    | Var of int * term * term option
    | App of term * term
    | Lam of term * term
    | Pi of term * term
    | Let of term * term
    | Lit of int
    | Proj of int * int * term

  fun tid (T {id, ...}) = id
  fun node (T {node, ...}) = node
  fun fvs (T {fvs, ...}) = fvs
  fun lp (T {lp, ...}) = lp
  fun sRef (T {s, ...}) = s
  (* the node's hash (hashNode), kept: a lookup compares it before the nodes, and a growing table
     does not compute it again *)
  fun hsh (T {h, ...}) = h
  fun slotOf (g, NONE) = (case g of 0 => Gen0 | 1 => Gen1 | _ => Gen2)
    | slotOf (g, x) = Slot (g, x)
  fun getTy t = case !(sRef t) of Slot (_, x) => x | _ => NONE
  fun gen t = case !(sRef t) of Gen0 => 0 | Gen1 => 1 | Gen2 => 2 | Slot (g, _) => g
  fun setTy (t, x) = sRef t := slotOf (gen t, x)
  fun setGen (t, g) = sRef t := slotOf (g, getTy t)
  (* generation: 0 temporary (proof tier), 1 results of the environment caches, 2 permanent *)
  fun isPerm t = gen t = 2
  fun isEnv t = gen t >= 1

  (* sorted lists of variable ids *)
  fun merge ([], b) = b
    | merge (a, []) = a
    | merge (a as x :: xs, b as y :: ys) =
        if x < y then x :: merge (xs, b)
        else if y < x then y :: merge (a, ys)
        else x :: merge (xs, ys)
  fun subset ([], _) = true
    | subset (_, []) = false
    | subset (a as x :: xs, y :: ys) =
        if x = y then subset (xs, ys) else if x > y then subset (a, ys) else false
  (* the union shares an argument when it is the result (a node's list is mostly its child's):
     fresh lists per node made the free-variable lists the largest part of the heap *)
  fun union (a, b) =
    if subset (a, b) then b else if subset (b, a) then a else merge (a, b)
  fun remove (i, l) =
    case l of
      [] => []
    | x :: xs => if x = i then xs else if x > i then l else x :: remove (i, xs)
  fun member (i, l) =
    case l of [] => false | x :: xs => x = i orelse (x < i andalso member (i, xs))

  fun hashNode n =
    let
      open Util
      fun oid NONE = 0w0 | oid (SOME t) = w (tid t)
    in
      fin (case n of
             Sort l => mix (0w1, w (Level.lid l))
           | Const (c, ls) => List.foldl (fn (l, h) => mix (h, w (Level.lid l))) (mix (0w2, w c)) ls
           | Var (i, t, v) => mix (mix (mix (0w3, w i), w (tid t)), oid v)
           | App (f, a) => mix (mix (0w4, w (tid f)), w (tid a))
           | Lam (v, b) => mix (mix (0w5, w (tid v)), w (tid b))
           | Pi (v, b) => mix (mix (0w6, w (tid v)), w (tid b))
           | Let (v, b) => mix (mix (0w7, w (tid v)), w (tid b))
           | Lit n => mix (0w8, w (n mod 1000000007))
           | Proj (s, i, e) => mix (mix (mix (0w9, w s), w i), w (tid e)))
    end

  fun eqNode (Sort a, Sort b) = Level.lid a = Level.lid b
    | eqNode (Const (c, ls), Const (d, ms)) =
        c = d andalso ListPair.allEq (fn (a, b) => Level.lid a = Level.lid b) (ls, ms)
    | eqNode (Var (i, t, v), Var (j, u, x)) =
        i = j andalso tid t = tid u andalso
        (case (v, x) of (NONE, NONE) => true | (SOME a, SOME b) => tid a = tid b | _ => false)
    | eqNode (App (f, a), App (g, b)) = tid f = tid g andalso tid a = tid b
    | eqNode (Lam (v, b), Lam (u, c)) = tid v = tid u andalso tid b = tid c
    | eqNode (Pi (v, b), Pi (u, c)) = tid v = tid u andalso tid b = tid c
    | eqNode (Let (v, b), Let (u, c)) = tid v = tid u andalso tid b = tid c
    | eqNode (Lit n, Lit m) = n = m
    | eqNode (Proj (s, i, e), Proj (t, j, f)) = s = t andalso i = j andalso tid e = tid f
    | eqNode _ = false

  type table = {arr: term list array ref, cnt: int ref}
  fun newTable n : table = {arr = ref (Array.array (Util.pow2 n, [])), cnt = ref 0}
  val permT = newTable 65536
  val envT = ref (newTable 65536)
  val tempT = ref (newTable 65536)

  fun tfind ({arr, ...}: table) h n =
    let
      fun look [] = NONE
        | look ((t as T {node = m, h = h', ...}) :: r) = if h = h' andalso eqNode (n, m) then SOME t else look r
    in look (Array.sub (!arr, Util.slot (h, Array.length (!arr)))) end
  fun tinsert ({arr, cnt}: table) t =
    (if !cnt > !Util.loadFactor * Array.length (!arr) then
       let
         val old = !arr
         val na = Array.array (2 * Array.length old, [])
         fun put t = let val i = Util.slot (hsh t, Array.length na) in Array.update (na, i, t :: Array.sub (na, i)) end
       in Array.app (List.app put) old; arr := na end
     else ();
     let val i = Util.slot (hsh t, Array.length (!arr))
     in Array.update (!arr, i, t :: Array.sub (!arr, i)); cnt := !cnt + 1 end)

  val counter = ref 0
  val freshCounter = ref 0
  fun freshId () = (freshCounter := !freshCounter - 1; !freshCounter)
  val built = ref 0       (* nodes made *)
  val found = ref 0       (* constructions that found the node already there *)

  fun varParts t = case node t of Var x => x | _ => raise Fail "not a variable"
  fun varTy t = #2 (varParts t)
  fun varId t = #1 (varParts t)
  fun varVal t = case #3 (varParts t) of SOME v => v | NONE => raise Fail "not a let variable"

  fun binderFvs (v, b) =
    let val (i, t, x) = varParts v
    in union (case x of NONE => fvs t | SOME y => union (fvs t, fvs y), remove (i, fvs b)) end

  fun computeFvs n =
    case n of
      Sort _ => [] | Const _ => [] | Lit _ => []
    | Var (i, t, v) => union ([i], case v of NONE => fvs t | SOME x => union (fvs t, fvs x))
    | App (f, a) => union (fvs f, fvs a)
    | Lam vb => binderFvs vb
    | Pi vb => binderFvs vb
    | Let vb => binderFvs vb
    | Proj (_, _, e) => fvs e

  fun computeLp n =
    case n of
      Sort l => Level.hasParam l
    | Const (_, ls) => List.exists Level.hasParam ls
    | Lit _ => false
    | Var (_, t, v) => lp t orelse (case v of SOME x => lp x | NONE => false)
    | App (f, a) => lp f orelse lp a
    | Lam (v, b) => lp v orelse lp b
    | Pi (v, b) => lp v orelse lp b
    | Let (v, b) => lp v orelse lp b
    | Proj (_, _, e) => lp e

  fun children n =
    case n of
      Var (_, t, v) => t :: (case v of SOME x => [x] | NONE => [])
    | App (f, a) => [f, a]
    | Lam (v, b) => [v, b]
    | Pi (v, b) => [v, b]
    | Let (v, b) => [v, b]
    | Proj (_, _, e) => [e]
    | _ => []

  (* into the permanent table, with what it refers to; a type kept on the node only if it is
     permanent already *)
  fun promote t =
    if isPerm t then ()
    else
      (setGen (t, 2);
       tinsert permT t;
       List.app promote (children (node t));
       case getTy t of
         SOME u => if isPerm u then () else setTy (t, NONE)
       | NONE => ())

  (* into the generation of the environment caches *)
  fun promoteEnv t =
    if isEnv t then ()
    else
      (setGen (t, 1);
       tinsert (!envT) t;
       List.app promoteEnv (children (node t));
       case getTy t of
         SOME u => if isEnv u then () else setTy (t, NONE)
       | NONE => ())

  val checkHook : (term -> unit) ref = ref (fn _ => ())

  (* the lowest generation among the children: a table holds only nodes whose children are of its
     generation or above, so a node with a temporary child is looked up in the temporary table
     alone (two failed lookups saved for most nodes made while a proof is checked: the core
     111.8 s to 92.0 s) *)
  fun minGen n =
    case n of
      Var (_, t, v) => (case v of NONE => gen t | SOME x => Int.min (gen t, gen x))
    | App (a, b) => Int.min (gen a, gen b)
    | Lam (a, b) => Int.min (gen a, gen b)
    | Pi (a, b) => Int.min (gen a, gen b)
    | Let (a, b) => Int.min (gen a, gen b)
    | Proj (_, _, e) => gen e
    | _ => 2
  fun findNode (h, n) =
    let val g = minGen n in
      case (if g >= 2 then tfind permT h n else NONE) of
        SOME t => SOME t
      | NONE =>
          (case (if g >= 1 then tfind (!envT) h n else NONE) of
             SOME t => SOME t
           | NONE => tfind (!tempT) h n)
    end
  fun lookupNode n = findNode (hashNode n, n)

  fun mk n =
    let val h = hashNode n in
      case findNode (h, n) of
        SOME t => (found := !found + 1; t)
      | NONE =>
               let
                 val t = T {id = !counter, node = n, fvs = computeFvs n, lp = computeLp n, h = h,
                            s = ref Gen0}
               in counter := !counter + 1; built := !built + 1; Config.declNodes := !Config.declNodes + 1;
                  tinsert (!tempT) t; if !Config.varCheck then !checkHook t else (); t end
    end

  fun mkSort l = mk (Sort l)
  fun mkConst (c, ls) = mk (Const (c, ls))
  fun mkVar (i, t, v) = mk (Var (i, t, v))
  fun mkApp (f, a) = mk (App (f, a))
  fun mkLam (v, b) = mk (Lam (v, b))
  fun mkPi (v, b) = mk (Pi (v, b))
  fun mkLet (v, b) = mk (Let (v, b))
  fun mkLit n = mk (Lit n)
  fun mkProj (s, i, e) = mk (Proj (s, i, e))
  fun mkApps (f, args) = List.foldl (fn (a, f) => mkApp (f, a)) f args

  fun spine t =
    let
      fun go (t, acc) = case node t of App (f, a) => go (f, a :: acc) | _ => (t, acc)
    in go (t, []) end
  fun headOf t = case node t of App (f, _) => headOf f | _ => t

  fun clearTemp () = tempT := newTable 65536
  (* drops the generation of the environment caches; the type slots of permanent nodes that
     hold its nodes are emptied, so that nothing keeps them *)
  fun clearEnvGen () =
    (envT := newTable 65536;
     Array.app (List.app (fn t =>
       case getTy t of
         SOME u => if isPerm u then () else setTy (t, NONE)
       | NONE => ())) (!(#arr permT)))
  fun envGenCount () = !(#cnt (!envT))
  fun tempCount () = !(#cnt (!tempT))
  (* the temporary nodes: their number, the cells of their free-variable lists, how many have a
     type in their slot, and how many are applications / variables / binders *)
  fun tempStats () =
    let
      val n = ref 0 val cells = ref 0 val typed = ref 0 val apps = ref 0 val vars = ref 0 val binders = ref 0
      fun one t =
        (n := !n + 1; cells := !cells + length (fvs t);
         (case getTy t of SOME _ => typed := !typed + 1 | NONE => ());
         case node t of
           App _ => apps := !apps + 1 | Var _ => vars := !vars + 1
         | Lam _ => binders := !binders + 1 | Pi _ => binders := !binders + 1 | Let _ => binders := !binders + 1
         | _ => ())
    in
      Array.app (List.app one) (!(#arr (!tempT)));
      "temporary nodes " ^ Int.toString (!n) ^ ", free-variable list cells " ^ Int.toString (!cells) ^
      ", typed " ^ Int.toString (!typed) ^ ", applications " ^ Int.toString (!apps) ^ ", variables " ^
      Int.toString (!vars) ^ ", binders " ^ Int.toString (!binders)
    end
  fun permCount () = !(#cnt permT)

  (* substitution of variables (by id) by terms; capture-avoiding; per call memo by nonce, as
     SAWCore's scInstantiate *)
  fun substGo (sigma: (int * term) list, rfv: int list) t0 =
    let
      val memo : term IHT.t = IHT.new 64
      fun touches t =
        case fvs t of
          [] => false
        | fv => List.exists (fn (i, _) => member (i, fv)) sigma
      fun go t =
        if not (touches t) then t
        else case IHT.find memo (tid t) of
               SOME r => r
             | NONE => let val r = go1 t in IHT.insert memo (tid t, r); r end
      and go1 t =
        (Config.tick ();
        case node t of
          Var (i, _, _) =>
            (case List.find (fn (j, _) => j = i) sigma of SOME (_, r) => r | NONE => t)
        | App (f, a) => mkApp (go f, go a)
        | Lam vb => binder mkLam vb
        | Pi vb => binder mkPi vb
        | Let vb => binder mkLet vb
        | Proj (s, i, e) => mkProj (s, i, go e)
        | _ => t)
      and binder mkB (v, b) =
        let
          val (i, ty, vo) = varParts v
          val ty' = go ty
          val vo' = Option.map go vo
          val capture = member (i, rfv)
          val same = not capture andalso tid ty' = tid ty andalso
                     (case (vo, vo') of (SOME a, SOME c) => tid a = tid c | _ => true)
          val v' = if same then v else mkVar (if capture then freshId () else i, ty', vo')
          val shadow = List.exists (fn (j, _) => j = i) sigma
          val b' =
            if same andalso not shadow then go b
            else
              let
                val sig1 = List.filter (fn (j, _) => j <> i) sigma
                val sig2 = if same then sig1 else (i, v') :: sig1
              in
                if null sig2 then b
                else substGo (sig2, if same then rfv else union (fvs v', rfv)) b
              end
        in mkB (v', b') end
    in go t0 end

  fun substMany sigma t =
    if null sigma then t
    else
      let
        val rfv = List.foldl (fn ((_, r), acc) => union (fvs r, acc)) [] sigma
        val dom = List.exists (fn (i, _) => member (i, fvs t)) sigma
      in if dom then substGo (sigma, rfv) t else t end

  (* instantiate universe parameters; variables keep their ids *)
  fun instLevels (s: (int * Level.level) list) t0 =
    if null s then t0
    else
      let
        val memo : term IHT.t = IHT.new 64
        fun go t =
          if not (lp t) then t
          else case IHT.find memo (tid t) of
                 SOME r => r
               | NONE => let val r = go1 t in IHT.insert memo (tid t, r); r end
        and go1 t =
          (Config.tick ();
          case node t of
            Sort l => mkSort (Level.inst s l)
          | Const (c, ls) => mkConst (c, map (Level.inst s) ls)
          | Var (i, ty, v) => mkVar (i, go ty, Option.map go v)
          | App (f, a) => mkApp (go f, go a)
          | Lam (v, b) => mkLam (go v, go b)
          | Pi (v, b) => mkPi (go v, go b)
          | Let (v, b) => mkLet (go v, go b)
          | Proj (p, i, e) => mkProj (p, i, go e)
          | Lit _ => t)
      in go t0 end

  fun toString depth t =
    if depth <= 0 then "..."
    else
      let val d = depth - 1 in
        case node t of
          Sort l => "Sort " ^ Level.toString l
        | Const (c, ls) => Name.name c ^
            (if null ls then "" else ".{" ^ String.concatWith "," (map Level.toString ls) ^ "}")
        | Var (i, _, _) => "x" ^ (if i < 0 then "'" ^ Int.toString (~i) else Int.toString i)
        | App (f, a) => "(" ^ toString d f ^ " " ^ toString d a ^ ")"
        | Lam (v, b) => "(fun " ^ toString d v ^ " : " ^ toString d (varTy v) ^ " => " ^ toString d b ^ ")"
        | Pi (v, b) => "((" ^ toString d v ^ " : " ^ toString d (varTy v) ^ ") -> " ^ toString d b ^ ")"
        | Let (v, b) => "(let " ^ toString d v ^ " := " ^ toString d (varVal v) ^ "; " ^ toString d b ^ ")"
        | Lit n => Int.toString n
        | Proj (s, i, e) => toString d e ^ "." ^ Name.name s ^ "." ^ Int.toString i
      end

  (* the invariant substitution relies on: within one term, the same id is the same variable
     (MLCHECK_VARCHECK=1). Checked at each new node; its children were checked when they were
     made, so one occurrence of an id per child stands for all of them there. *)
  val varViolations = ref 0
  fun repOf (i, t) =
    case node t of
      Var (j, ty, vo) =>
        if j = i then SOME t
        else if member (i, fvs ty) then repOf (i, ty)
        else (case vo of SOME x => repOf (i, x) | NONE => NONE)
    | App (f, a) => if member (i, fvs f) then repOf (i, f) else repOf (i, a)
    | Lam vb => repB (i, vb) | Pi vb => repB (i, vb) | Let vb => repB (i, vb)
    | Proj (_, _, e) => repOf (i, e)
    | _ => NONE
  and repB (i, (v, b)) =
    let val (_, ty, vo) = varParts v in
      if member (i, fvs ty) then repOf (i, ty)
      else case vo of
             SOME x => if member (i, fvs x) then repOf (i, x) else repOf (i, b)
           | NONE => repOf (i, b)
    end
  fun violation (what, i, a, b, t) =
    (varViolations := !varViolations + 1;
     if !varViolations <= 20 then
       print ("[var invariant] " ^ what ^ ": id " ^ Int.toString i ^ " is two variables, of types " ^
              toString 6 (varTy a) ^ "  and  " ^ toString 6 (varTy b) ^ "\n    in " ^ toString 10 t ^ "\n")
     else ())
  fun checkVars t =
    let
      fun binderParts (v, b) =
        let val (i, ty, vo) = varParts v in
          (if member (i, fvs b) then
             (case repOf (i, b) of
                SOME u => if tid u = tid v then () else violation ("binder", i, v, u, t)
              | NONE => ())
           else ();
           (ty, NONE) :: (b, SOME i) :: (case vo of SOME x => [(x, NONE)] | NONE => []))
        end
      (* the parts of the node, with the id they bind (if any) left out of their free variables *)
      val parts =
        case node t of
          Var (i, ty, vo) =>
            (if member (i, fvs ty) then print ("[var invariant] id " ^ Int.toString i ^ " in its own type\n") else ();
             (ty, NONE) :: (case vo of SOME x => [(x, NONE)] | NONE => []))
        | App (f, a) => [(f, NONE), (a, NONE)]
        | Lam vb => binderParts vb | Pi vb => binderParts vb | Let vb => binderParts vb
        | _ => []
      fun ids (p, NONE) = fvs p | ids (p, SOME i) = remove (i, fvs p)
      fun pairs [] = ()
        | pairs (p :: rest) =
            (List.app (fn q =>
               List.app (fn i =>
                 if member (i, ids q) then
                   (case (repOf (i, #1 p), repOf (i, #1 q)) of
                      (SOME a, SOME b) => if tid a = tid b then () else violation ("children", i, a, b, t)
                    | _ => ())
                 else ()) (ids p)) rest;
             pairs rest)
    in pairs parts end
  val _ = checkHook := checkVars
end
