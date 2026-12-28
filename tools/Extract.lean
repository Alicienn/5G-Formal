import Lean
/-! Lists the rules of the compiled library as JSON lines: name, sources, axioms, and the source ranges a reader must see.
Run by tools/verify.py:  lake env lean --run tools/Extract.lean <module>... -/
open Lean Meta

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let m := env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]!
  if (`FiveG).isPrefixOf m && m != `FiveG.Rule then some m else none

/-- The declaration written in a file that `n` comes from: `n` itself, or the parent of a generated name. -/
partial def written (n : Name) : CoreM (Option (Name × DeclarationRange)) := do
  if n.isAnonymous then return none
  if let some r ← findDeclarationRanges? n then return some (n, r.range)
  written n.getPrefix

/-- Everything of the library that the meaning of `start` rests on. Proofs do not count. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || (moduleOf env n).isNone then closure env rest seen else
    match env.find? n with
    | some (.thmInfo _) | none => closure env rest seen
    | some i =>
      let more := i.type.getUsedConstants.toList ++ (match i.value? with | some v => v.getUsedConstants.toList | none => [])
        ++ (match i with | .inductInfo v => v.ctors | .ctorInfo v => [v.induct] | _ => [])
      closure env (more ++ rest) (seen.insert n)

def str (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | _ => return "?"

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
  let mut ranges : Array Json := #[]
  for d in (closure env ([n] ++ (if watched then [w] else [])) {}).toList do
    let some (o, r) ← written d | throwError "{d} is written nowhere: a reader could not see it"
    do
      if let some m := moduleOf env o then ranges := ranges.push (toJson [toJson (o == n || o == w), toJson m.toString, toJson r.pos.line, toJson r.endPos.line])
  return Json.mkObj [("rule", toJson n.toString), ("sources", toJson (← strings (← mkAppM `FiveG.Rule.sources #[c]))),
    ("unobservable", toJson (← str (← mkAppM `FiveG.Rule.unobservable #[c]))), ("watched", toJson watched),
    ("axioms", toJson (axioms.toList.eraseDups.map toString)), ("ranges", toJson ranges)]

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules ((args.map fun a => {module := a.toName : Import}).toArray) {} (loadExts := true)
  let names := env.constants.map₁.fold (init := #[]) fun a n i =>
    if (moduleOf env n).isSome && i.type.isAppOfArity `FiveG.Rule 1 && !n.isInternal then a.push n else a
  for n in names.qsort (fun a b => a.toString < b.toString) do
    let (j, _) ← (rule n).run'.toIO {fileName := "", fileMap := default} {env}
    IO.println j.compress
