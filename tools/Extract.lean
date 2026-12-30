import Lean
/-! Lists the rules, the objects, the subjects and the settled pairs of the compiled library as JSON lines. A rule: name, sources, axioms, whether it is watched. A node: a declaration, what it uses, its place.
An object is any other declaration written in a file, except theorems, instances and the parts of a structure: name, documentation, place, shape.
Built by lake and run by tools/verify.py:  lake env extract <i> <n> <file>   The file names a module of the library on each line, after `1` if its declarations are wanted, else `0`. n processes share the work, and this one is the i-th. -/
open Lean Meta

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let m := env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]!
  if (`FiveG).isPrefixOf m && m != `FiveG.Rule then some m else none

/-- The declaration written in a file that `n` comes from: `n` itself, or the parent of a generated name. -/
partial def written (n : Name) : CoreM (Option (Name × DeclarationRange)) := do
  if n.isAnonymous then return none
  if let some r ← findDeclarationRanges? n then return some (n, r.range)
  written n.getPrefix

/-- One declaration of the library, the ones that its meaning rests on, and where it is written. Proofs do not count: nothing goes through a theorem. tools/verify.py follows these arrows from a rule to all that a reader must see. -/
def node (env : Environment) (n : Name) (i : ConstantInfo) : CoreM (Option Json) := do
  if i matches .thmInfo _ then return none
  let uses := i.type.getUsedConstants ++ (match i.value? with | some v => v.getUsedConstants | none => #[])
    ++ (match i with | .inductInfo v => v.ctors.toArray | .ctorInfo v => #[v.induct] | _ => #[])
  let uses := uses.toList.eraseDups.filter fun u => (moduleOf env u).isSome && !(env.find? u matches some (.thmInfo _) | none)
  let at_ : Json := match ← written n with
    | some (o, r) => match moduleOf env o with
      | some m => toJson [toJson o.toString, toJson m.toString, toJson r.pos.line, toJson r.endPos.line]
      | none => toJson [toJson o.toString]
    | none => .null
  return some <| Json.mkObj [("node", toJson n.toString), ("uses", toJson (uses.map toString)), ("at", at_)]

def str (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | _ => return "?"

partial def list (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then return e.getArg! 1 :: (← list (e.getArg! 2))
  if e.isAppOf ``List.nil then return []
  throwError "a list that cannot be read: {e}"

partial def strings (e : Expr) : MetaM (List (String × String)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then
    let s := e.getArg! 1
    return (← str (← mkAppM `FiveG.Source.ts #[s]), ← str (← mkAppM `FiveG.Source.clause #[s])) :: (← strings (e.getArg! 2))
  return if e.isAppOf ``List.nil then [] else [("?", "?")]

def rule (n : Name) : MetaM Json := do
  let env ← getEnv; let c := mkConst n; let w := n ++ `watch
  let watched := match env.find? w with | some i => i.type.isAppOf `FiveG.Watch && i.type.getAppArgs.back? == some c | none => false
  let axioms := (← collectAxioms n) ++ (← if watched then collectAxioms w else pure #[])
  return Json.mkObj [("rule", toJson n.toString), ("at", toJson (((if watched then moduleOf env w else moduleOf env n).getD .anonymous).toString)), ("sources", toJson (← strings (← mkAppM `FiveG.Rule.sources #[c]))),
    ("strength", toJson ((← whnf (← mkAppM `FiveG.Rule.strength #[c])).constName?.map (·.getString!) |>.getD "?")),
    ("actors", toJson (← (← list (← mkAppM `FiveG.Rule.actors #[c])).mapM str)), ("on", toJson (toString (← instantiateMVars (← inferType c)).appArg!)),
    ("unobservable", toJson (← str (← mkAppM `FiveG.Rule.unobservable #[c]))), ("watched", toJson watched),
    ("axioms", toJson (axioms.toList.eraseDups.map toString))]

/-- What makes two objects the same thing under two names: fields and their types, constructors, or the body. -/
def shape (env : Environment) (n : Name) (i : ConstantInfo) : MetaM String := do
  match i with
  | .inductInfo v =>
    if isStructure env n then
      let ctor := env.find? v.ctors.head! |>.get!
      Meta.forallTelescope ctor.type fun xs _ => do
        let parts ← xs.mapM fun x => do return s!"{← x.fvarId!.getUserName} : {← ppExpr (← inferType x)}"
        return "structure " ++ "; ".intercalate parts.toList
    else return "inductive " ++ " | ".intercalate (v.ctors.map fun c => c.getString!)
  | .defnInfo v => return s!"def {← ppExpr v.type} := {← ppExpr v.value}"
  | _ => return ""

def subject (n : Name) : MetaM Json := do
  let c := mkConst n
  let rules ← (← list (← mkAppM `FiveG.Subject.members #[c])).mapM fun m => do
    let some r := (← whnf m).getAppArgs[1]? | throwError "{n}: a member that cannot be read"
    unless r.isConst do throwError "{n}: a member must be the watch of a named rule"
    return r.constName!.toString
  return Json.mkObj [("subject", toJson n.toString), ("title", toJson (← str (← mkAppM `FiveG.Subject.title #[c]))), ("rules", toJson rules),
    ("scenario", toJson ((← list (← mkAppM `FiveG.Subject.scenario #[c])).length)), ("axioms", toJson ((← collectAxioms n).toList.map toString))]

/-- `Agree`, `Apart` or `Clash` between two named rules. -/
def pair (n : Name) (t : Expr) : MetaM Json := do
  let a := t.getAppArgs
  unless a[1]!.isConst && a[2]!.isConst do throwError "{n}: it must be about two named rules"
  return Json.mkObj [("pair", toJson n.toString), ("kind", toJson t.getAppFn.constName!.getString!), ("rules", toJson [a[1]!.constName!.toString, a[2]!.constName!.toString]),
    ("axioms", toJson ((← collectAxioms n).toList.map toString))]

def isPair (t : Expr) : Bool := [`FiveG.Agree, `FiveG.Apart, `FiveG.Clash].any fun k => t.isAppOfArity k 3

def object (n : Name) (i : ConstantInfo) : MetaM (Option Json) := do
  let env ← getEnv
  if n.isInternalDetail || env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n || (← isInstance n) then return none
  unless i matches .inductInfo _ | .defnInfo _ do return none
  if i.type.getForallBody.isAppOf `FiveG.Rule || i.type.getForallBody.isAppOf `FiveG.Watch || i.type.isAppOf `FiveG.Subject || isPair i.type then return none
  let some r ← findDeclarationRanges? n | return none
  -- generated parts, such as `casesOn`, carry the range of their type
  if let some p ← findDeclarationRanges? n.getPrefix then if p.range.pos == r.range.pos then return none
  let isType ← Meta.forallTelescopeReducing i.type fun _ b => return b.isSort && !b.isProp
  return some <| Json.mkObj [("object", toJson n.toString), ("type", toJson isType), ("doc", toJson ((← findDocString? env n).getD "")),
    ("module", toJson ((moduleOf env n).get!.toString)), ("line", toJson r.range.pos.line), ("shape", toJson (← shape env n i))]

unsafe def main (all : List String) : IO Unit := do
  let i := all[0]!.toNat!; let n := all[1]!.toNat!
  let files := (← IO.FS.lines all[2]!).toList.map fun l => (l.startsWith "1", (l.drop 2).toString.toName)
  let wanted : NameSet := files.foldl (init := {}) fun s (w, m) => if w then s.insert m else s
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules ((files.map fun (_, m) => {module := m : Import}).toArray) {} (loadExts := true)
  -- the declarations of the files that are wanted, the i-th of n shares
  let mine := env.constants.map₁.fold (init := #[]) fun a c x => match moduleOf env c with
    | some m => if wanted.contains m && c.hash.toNat % n == i then a.push (m, c, x) else a
    | none => a
  for (m, c, x) in mine do
    let say (j : Json) : IO Unit := IO.println (j.mergeObj (Json.mkObj [("in", toJson m.toString)])).compress
    let work : MetaM Unit := do
      if x.type.isAppOfArity `FiveG.Rule 1 && !c.isInternal then say (← rule c)
      if let some j ← object c x then say j
      if let some j ← node env c x then say j
      if !c.isInternal then
        if isPair x.type then say (← pair c x.type) else if x.type.isAppOf `FiveG.Subject then say (← subject c)
    let _ ← work.run'.toIO {fileName := "", fileMap := default} {env}
