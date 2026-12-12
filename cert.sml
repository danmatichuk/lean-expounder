(* Certificates (MLCHECK_CERT=<file>): how each declaration was checked, as a derivation another
   checker can follow without searching (the Isabelle interpreter of Semantic/).

   A fact is an equation t == s (definitional equality, or a reduction step) or a typing t : T,
   with the rule that proves it and the facts it rests on (premises). Facts have global numbers,
   in the order they were made; a fact proved once is used by number wherever it is needed again
   (a cache hit, a union-find class, a later declaration). Only facts reachable from a
   declaration's roots are written, after the declaration, premises first; facts of branches
   that failed are never written.

   Every equation proved is registered under its pair of nodes (eqF), so a fact is found by the
   two terms it relates: whnf results, union-find classes and defeq successes all go through it.
   Each union-find link holds the fact that justifies it (linkF: child == parent).

   Output, one s-expression per line:
     (l ID zero) (l ID succ L) (l ID max L L) (l ID imax L L) (l ID param "p")   levels
     (t ID sort L) (t ID const "c" (L ...)) (t ID var I TY [VAL]) (t ID app F A) (t ID lam V B)
     (t ID pi V B) (t ID let V B) (t ID lit N) (t ID proj "S" I E)               terms (node ids)
     (e ID RULE LHS RHS (PREMISES) (AUX TERMS) (NUMBERS))                         equations
     (y ID RULE TERM TYPE (PREMISES) (AUX TERMS) (NUMBERS))                       typings
     (d "name" KIND ("u" ...) TYPE [VALUE] (ROOT FACTS))                          declarations
   Rules are described where the facts are made (tc.sml); "missing" marks a fact the recorder
   did not find (a gap in the instrumentation, counted and reported). *)

structure Cert =
struct
  open Term
  val on = ref false
  val out : TextIO.outstream option ref = ref NONE

  datatype kind = Eq | Ty
  type fact = {kind: kind, rule: string, lhs: term, rhs: term, prem: int list, aux: term list, nums: int list}
  val dummy = mkSort Level.zero
  val facts : fact option GArr.t = GArr.new NONE
  (* the variables a fact's proof assumes (an interpreter's hypotheses x : A): those free in its
     terms and its premises', less those its rule binds *)
  val hyps : int list GArr.t = GArr.new []
  val nFacts = ref 0
  val writtenF : bool GArr.t = GArr.new false
  val eqF : int IHT.t = IHT.new 4096       (* pairKey (lhs, rhs) -> fact *)
  val tyF : int IHT.t = IHT.new 4096       (* node -> its typing fact *)
  val linkF : int IHT.t = IHT.new 4096     (* union-find child -> fact child == parent *)
  val reflF : int IHT.t = IHT.new 4096
  val symF : int IHT.t = IHT.new 4096
  val writtenT : unit IHT.t = IHT.new 4096
  val writtenL : unit IHT.t = IHT.new 1024
  val missing = ref 0
  val missingShown = ref 0
  val written = ref 0
  val reused = ref 0                       (* references to facts written for an earlier declaration *)

  fun key (a, b) = Util.pairKey (tid a, tid b)
  fun fact i = valOf (GArr.get facts i)

  fun bound (f: fact) =
    case (#kind f, #rule f) of
      (Eq, "binder") => map varId (#aux f)
    | (Eq, "eta") => map varId (#aux f)
    | (Ty, r) =>
        if r = "lam" orelse r = "pi" orelse r = "let" then
          (case node (#lhs f) of
             Lam (v, _) => [varId v] | Pi (v, _) => [varId v] | Let (v, _) => [varId v] | _ => [])
        else []
    | _ => []

  fun hypsOf (f: fact) =
    let val h = List.foldl (fn (p, acc) => union (GArr.get hyps p, acc)) [] (#prem f)
    in union (union (fvs (#lhs f), fvs (#rhs f)), List.foldl remove h (bound f)) end

  fun new (f: fact) =
    (nFacts := !nFacts + 1;
     GArr.set facts (!nFacts) (SOME f);
     GArr.set hyps (!nFacts) (hypsOf f);
     (case #kind f of
        Eq => IHT.update eqF (key (#lhs f, #rhs f), !nFacts)
      | Ty => IHT.update tyF (tid (#lhs f), !nFacts));
     !nFacts)

  fun refl t =
    case IHT.find reflF (tid t) of
      SOME i => i
    | NONE =>
        let val i = new {kind = Eq, rule = "refl", lhs = t, rhs = t, prem = [], aux = [], nums = []}
        in IHT.insert reflF (tid t, i); i end

  fun isRefl i = #rule (fact i) = "refl"

  fun sym i =
    if isRefl i then i
    else
      case IHT.find symF i of
        SOME j => j
      | NONE =>
          let
            val f = fact i
            val j = if #rule f = "sym" then hd (#prem f)
                    else new {kind = Eq, rule = "sym", lhs = #rhs f, rhs = #lhs f, prem = [i], aux = [], nums = []}
          in IHT.insert symF (i, j); j end

  fun miss (rule, a, b) =
    (missing := !missing + 1;
     if !missingShown < 20 then
       (missingShown := !missingShown + 1;
        print ("    [cert] no fact for " ^ rule ^ ": " ^ toString 5 a ^ "  ==  " ^ toString 5 b ^ "\n"))
     else ();
     new {kind = if rule = "type" then Ty else Eq, rule = "missing", lhs = a, rhs = b, prem = [], aux = [], nums = []})

  (* the fact a == b, if one was proved *)
  fun find (a, b) =
    if tid a = tid b then SOME (refl a)
    else
      case IHT.find eqF (key (a, b)) of
        SOME i => SOME i
      | NONE => Option.map sym (IHT.find eqF (key (b, a)))
  fun get (a, b) = case find (a, b) of SOME i => i | NONE => miss ("equation", a, b)

  (* a == c from a == b, b == c, ...; refl steps left out *)
  fun trans [] = raise Fail "Cert.trans"
    | trans l =
        case List.filter (not o isRefl) l of
          [] => hd l
        | [i] => i
        | l' =>
            let val a = #lhs (fact (hd l')) val c = #rhs (fact (List.last l')) in
              if tid a = tid c then refl a
              else new {kind = Eq, rule = "trans", lhs = a, rhs = c, prem = l', aux = [], nums = []}
            end
  (* the fact for a path of terms t0, t1, ..., each step proved *)
  fun chain l =
    let fun pairs (a :: (r as b :: _)) = get (a, b) :: pairs r | pairs _ = []
    in case pairs l of [] => refl (hd l) | ps => trans ps end
  fun nil' () : int list = []

  (* a == b by rule, unless a and b are the same node *)
  fun eq (rule, a, b, prem, aux, nums) =
    if tid a = tid b then refl a
    else new {kind = Eq, rule = rule, lhs = a, rhs = b, prem = prem, aux = aux, nums = nums}
  (* in the checker: record when on; the premises are computed only then *)
  fun step (rule, a, b, premF: unit -> int list) =
    if !on then ignore (eq (rule, a, b, premF (), [], [])) else ()
  fun stepA (rule, a, b, premF: unit -> int list, aux, nums) =
    if !on then ignore (eq (rule, a, b, premF (), aux, nums)) else ()
  (* a == b through a == a1, a1 == b1, b1 == b *)
  fun via (a, b, a1, b1) =
    if !on andalso tid a <> tid b then ignore (trans [get (a, a1), get (a1, b1), get (b1, b)]) else ()
  fun ok (rule, a, b, premF) = (step (rule, a, b, premF); true)
  fun okA (rule, a, b, premF, aux, nums) = (stepA (rule, a, b, premF, aux, nums); true)
  fun okVia (a, b, a1, b1) = (via (a, b, a1, b1); true)

  fun typing (rule, t, ty, premF: unit -> int list, aux, nums) =
    if !on then ignore (new {kind = Ty, rule = rule, lhs = t, rhs = ty, prem = premF (), aux = aux, nums = nums})
    else ()
  fun tyKnown t = IHT.find tyF (tid t)

  (* union-find: the fact x == representative, along the links *)
  fun path (t, parentOf: int -> int option) =
    let
      fun go (x, acc) =
        case parentOf x of
          NONE => rev acc
        | SOME p =>
            (case IHT.find linkF x of
               SOME i => go (p, i :: acc)
             | NONE => rev (miss ("union-find link", t, t) :: acc))
    in case go (tid t, []) of [] => refl t | l => trans l end
  (* a link a -> c made for t == s, a and c the representatives of t and s *)
  fun link (a, t, s, parentOf) =
    if !on then IHT.update linkF (a, trans [sym (path (t, parentOf)), get (t, s), path (s, parentOf)])
    else ()
  (* the variables the links from t to its representative assume *)
  fun pathHyps (t, parentOf: int -> int option) =
    let
      fun go (x, acc) =
        case (parentOf x, IHT.find linkF x) of
          (SOME p, SOME i) => go (p, union (GArr.get hyps i, acc))
        | _ => acc
    in go (tid t, []) end
  (* t == s from their common representative, if the links assume only variables free in t or s
     (a class joins terms of different scopes: its proof may pass through another binder's
     variable, which an interpreter could not discharge here); false: prove t == s anew *)
  fun sameClass (t, s, parentOf) =
    not (!on) orelse
    (subset (union (pathHyps (t, parentOf), pathHyps (s, parentOf)), union (fvs t, fvs s)) andalso
     (ignore (trans [path (t, parentOf), sym (path (s, parentOf))]); true))

  (* ---- output ---- *)
  fun pr s = case !out of SOME o' => TextIO.output (o', s) | NONE => ()
  fun quote s = "\"" ^ s ^ "\""
  fun ints l = "(" ^ String.concatWith " " (map Int.toString l) ^ ")"

  fun level l =
    if isSome (IHT.find writtenL (Level.lid l)) then ()
    else
      let
        val i = Int.toString (Level.lid l)
        val body =
          case Level.lnode l of
            Level.Zero => "zero"
          | Level.Succ a => (level a; "succ " ^ Int.toString (Level.lid a))
          | Level.Max (a, b) => (level a; level b; "max " ^ Int.toString (Level.lid a) ^ " " ^ Int.toString (Level.lid b))
          | Level.IMax (a, b) => (level a; level b; "imax " ^ Int.toString (Level.lid a) ^ " " ^ Int.toString (Level.lid b))
          | Level.Param p => "param " ^ quote (Name.name p)
      in IHT.insert writtenL (Level.lid l, ()); pr ("(l " ^ i ^ " " ^ body ^ ")\n") end

  fun term t =
    if isSome (IHT.find writtenT (tid t)) then ()
    else
      let
        val _ = IHT.insert writtenT (tid t, ())
        val _ = List.app term (children (node t))
        fun id u = Int.toString (tid u)
        val body =
          case node t of
            Sort l => (level l; "sort " ^ Int.toString (Level.lid l))
          | Const (c, ls) => (List.app level ls; "const " ^ quote (Name.name c) ^ " " ^ ints (map Level.lid ls))
          | Var (i, ty, v) => "var " ^ Int.toString i ^ " " ^ id ty ^ (case v of SOME x => " " ^ id x | NONE => "")
          | App (f, a) => "app " ^ id f ^ " " ^ id a
          | Lam (v, b) => "lam " ^ id v ^ " " ^ id b
          | Pi (v, b) => "pi " ^ id v ^ " " ^ id b
          | Let (v, b) => "let " ^ id v ^ " " ^ id b
          | Lit n => "lit " ^ Int.toString n
          | Proj (s, i, e) => "proj " ^ quote (Name.name s) ^ " " ^ Int.toString i ^ " " ^ id e
      in pr ("(t " ^ id t ^ " " ^ body ^ ")\n") end

  (* the facts reachable from i not yet written, premises first; an explicit stack, as a
     derivation can be as deep as a reduction is long *)
  fun writeFact i0 =
    let
      fun visit [] = ()
        | visit ((i, expanded) :: rest) =
            if GArr.get writtenF i then visit rest
            else if expanded then
              let
                val f = fact i
                val _ = List.app term (#lhs f :: #rhs f :: #aux f)
                val k = case #kind f of Eq => "e" | Ty => "y"
              in
                GArr.set writtenF i true; written := !written + 1;
                pr ("(" ^ k ^ " " ^ Int.toString i ^ " " ^ #rule f ^ " " ^ Int.toString (tid (#lhs f)) ^ " " ^
                    Int.toString (tid (#rhs f)) ^ " " ^ ints (#prem f) ^ " " ^ ints (map tid (#aux f)) ^ " " ^
                    ints (#nums f) ^ ")\n");
                visit rest
              end
            else
              visit (map (fn p => (p, false)) (List.filter (fn p => not (GArr.get writtenF p)) (#prem (fact i)))
                     @ (i, true) :: rest)
    in
      (if GArr.get writtenF i0 then reused := !reused + 1 else ());
      visit [(i0, false)]
    end

  fun decl (name, kind, lps: int list, ty, value: term option, roots: int list) =
    if not (!on) then ()
    else
      (List.app writeFact roots;
       term ty; Option.app term value;
       pr ("(d " ^ quote name ^ " " ^ kind ^ " (" ^ String.concatWith " " (map (quote o Name.name) lps) ^ ") " ^
           Int.toString (tid ty) ^
           (case value of SOME v => " " ^ Int.toString (tid v) | NONE => "") ^ " " ^ ints roots ^ ")\n"))

  fun openFile path = (on := true; out := SOME (TextIO.openOut path))
  fun close () =
    case !out of
      SOME o' =>
        (TextIO.closeOut o'; out := NONE;
         print ("certificate: " ^ Int.toString (!nFacts) ^ " facts made, " ^ Int.toString (!written) ^
                " written, " ^ Int.toString (!reused) ^ " roots written before, " ^
                Int.toString (!missing) ^ " missing\n"))
    | NONE => ()
end
