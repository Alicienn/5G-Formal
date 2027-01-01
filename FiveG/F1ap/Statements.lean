import FiveG.F1ap.Tables

/-! What the conditions of presence and the semantics descriptions of the tables say, as data. Each clause has its own list of each kind, beside its rules:
* `PresenceCondition`: an IE is there when something is so, and only then; or only then.
* `Content`: what an IE contains, or which values it takes.
* `MessageMeaning`: what is so when the sender writes an IE, or a value of it.
* `ReceiverDuty`: what the receiver does with an IE, or does not do.
An IE is found by the names of the rows that lead to it, without CHOICEs and items. What a statement says of an IE in a list holds for each item. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie IeValue Written)

/-- When a statement holds. `has`, `is` and `bit` look at an IE beside the one in question, in the same item; within `top`, at an IE of the message itself; within `inside`, at what an IE has in it, in any of its items if it is a list, and nothing is judged if the message leaves that out. `is`: it is there with one of these words as its value; `bit`: its bit with this number is 1, the first being 1.
`fact`: something that no message shows is so; while it is not known, the statement is not judged.
From: 38.473 9.2 -/
inductive When where
  | always
  | has (ie : String)
  | is (ie : String) (words : List String)
  | bit (ie : String) (n : Nat)
  | fact (what : String)
  | top (w : When)
  | inside (ie : String) (w : When)
  | not (w : When)
  | both (a b : When)
  | either (a b : When)
deriving DecidableEq

/-- Whether the bit of a BIT STRING with this number, the first being 1, is 1; nothing if the value is not written as bits. -/
def bitOf (v : IeValue) (n : Nat) : Option Bool := v.bits?.bind fun l => l[n - 1]?
/-- Whether an IE has one of these words as its value. -/
def isOneOf (words : List String) (i : Ie) : Bool := match i.word? with | some w => words.any (FiveG.Ngap.sameWord w) | none => false

/-- `top`: the IEs of the message; `here`: those beside the IE in question. -/
def When.holds (top : List Ie) (facts : List KnownFact) : List Ie → When → Option Bool
  | _, .always => some true
  | here, .has n => some !(named n here).isEmpty
  | here, .is n words => some ((named n here).any (isOneOf words))
  | here, .bit n k => match named n here with
    | i :: _ => bitOf i.value k
    | [] => some false
  | _, .fact f => (facts.find? (·.what == f)).map (·.yes)
  | _, .top w => w.holds top facts top
  | here, .inside n w =>
    let l := (named n here).flatMap (·.parts)
    if l.isEmpty && !(named n here).isEmpty then none else w.holds top facts (l.flatMap fun i => if i.name == "Item" then i.parts else [i])
  | here, .not w => (w.holds top facts here).map (!·)
  | here, .both a b => match a.holds top facts here, b.holds top facts here with
    | some false, _ => some false
    | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | here, .either a b => match a.holds top facts here, b.holds top facts here with
    | some true, _ => some true
    | _, some true => some true
    | some false, some false => some false
    | _, _ => none

/-- The places where the last IE of the path can be: for each, the items that it is in, and the IEs there. -/
def scopes : List String → List Ie → List (List Nat × List Ie)
  | [], _ => []
  | [_], l => [([], l)]
  | n :: path, l => (named n l).flatMap fun i =>
    if i.parts.any (·.name == "Item") then i.parts.zipIdx.flatMap fun (k, j) => (scopes path k.parts).map fun (p, h) => ((j + 1) :: p, h)
    else scopes path i.parts
/-- The IEs at the end of the path that are in this place. -/
def lastOf (path : List String) (here : List Ie) : List Ie := named (path.getLast?.getD "") here

/-- When an IE is there. `whenever`: it is there each time that the condition holds. In all cases, it is not there when the condition does not hold.
From: 38.473 9.2 -/
structure PresenceCondition where
  ie : List String
  when : When
  whenever : Bool := true
deriving DecidableEq

/-- Where the condition can be judged: whether it holds, and whether the IE is there. -/
def PresenceCondition.cases (c : PresenceCondition) {name : String} (x : MessageSent name) : List (Bool × Bool) :=
  (scopes c.ie x.ies).filterMap fun (_, here) => (c.when.holds x.ies x.facts here).map fun w => (w, !(lastOf c.ie here).isEmpty)
/-- The IEs that are not there though their condition holds. -/
def MessageSent.withheld {name : String} (x : MessageSent name) (l : List PresenceCondition) : List (List String) := (l.filter fun c => c.whenever && (c.cases x).contains (true, false)).map (·.ie)
/-- The IEs that are there though their condition does not hold. -/
def MessageSent.uncalled {name : String} (x : MessageSent name) (l : List PresenceCondition) : List (List String) := (l.filter fun c => (c.cases x).contains (false, true)).map (·.ie)

/-- What an IE has in it: `holds`, one of these messages or IEs, by its name; `oneOf`, one of these values; `noneOf`, another value than these.
From: 38.473 9.2 -/
inductive Held where
  | holds (names : List String)
  | oneOf (values : List IeValue)
  | noneOf (values : List IeValue)
deriving DecidableEq

/-- What an IE has in it, when the condition holds.
From: 38.473 9.2 -/
structure Content where
  ie : List String
  held : Held
  when : When := .always
deriving DecidableEq

/-- Whether it is as said; nothing for a container that nobody has opened. -/
def Held.fits : Held → Ie → Option Bool
  | .holds names, i => if i.parts.isEmpty then none else some (i.parts.any fun k => names.contains k.name)
  | .oneOf values, i => some (values.contains i.value)
  | .noneOf values, i => some !(values.contains i.value)
/-- For each place where the IE is there and the condition holds: whether its content is as said. -/
def Content.cases (c : Content) {name : String} (x : MessageSent name) : List Bool :=
  (scopes c.ie x.ies).flatMap fun (_, here) => if c.when.holds x.ies x.facts here == some true then (lastOf c.ie here).filterMap c.held.fits else []
/-- The IEs whose content is another one than it has to be. -/
def MessageSent.misfilled {name : String} (x : MessageSent name) (l : List Content) : List (List String) := (l.filter fun c => (c.cases x).contains false).map (·.ie)

/-- What the sender says by an IE: when it is written so, `fact` is so, or with `so := false` is not. Without an IE: by sending the message.
From: 38.473 9.2 -/
structure MessageMeaning where
  ie : List String
  written : Written
  fact : String
  so : Bool := true
deriving DecidableEq

/-- Whether an IE is written so. -/
def isWritten : Written → List Ie → Bool
  | .word w, l => l.any (isOneOf [w])
  | .number n, l => l.any fun i => i.number? == some n
  | .bit n one, l => l.any fun i => bitOf i.value n == some one
  | .noBit, l => l.any fun i => i.value.bits?.any fun b => b.all (!·)
  | .any, l => !l.isEmpty
  | .nothing, l => l.isEmpty
  | .whole, _ => true
/-- The message says this, in this place. -/
def MessageMeaning.isSaid (m : MessageMeaning) (ies : List Ie) (place : List Nat) : Bool := m.ie == [] || (scopes m.ie ies).any fun (p, here) => p == place && isWritten m.written (lastOf m.ie here)
/-- What the message says, and that its sender knew to be so or not: what it says of it, and what it knew. -/
def MessageSent.said {name : String} (x : MessageSent name) (l : List MessageMeaning) : List (Bool × Bool) :=
  x.facts.flatMap fun f => (l.filter fun m => m.fact == f.what && m.ie == f.ie && m.isSaid x.ies f.place).map fun m => (m.so, f.yes)

/-- What the receiver of the message does with an IE when the condition holds, or with `yes := false` does not do. The IE can be absent, if the condition allows it.
From: 38.473 9.2 -/
structure ReceiverDuty where
  ie : List String
  deed : String
  when : When := .always
  yes : Bool := true
deriving DecidableEq

/-- The duty is about what the receiver does here. -/
def ReceiverDuty.calls (d : ReceiverDuty) {name : String} (x : Handled name) : Bool :=
  d.ie == x.deed.ie && d.deed == x.deed.what && (d.ie == [] || (scopes d.ie x.ies).any fun (p, here) => p == x.deed.place && d.when.holds x.ies [] here == some true)
/-- What the receiver has to do, or not to do, of this. -/
def Handled.due {name : String} (x : Handled name) (l : List ReceiverDuty) : List Bool := (l.filter (·.calls x)).map (·.yes)

/-- The message itself. -/
def MessageSent.message {name : String} (x : MessageSent name) : FiveG.Ngap.Message := { name, ies := x.ies, criticality := x.criticality }
/-- How many of the IEs at the end of these paths have this word as their value. -/
def MessageSent.countOf {name : String} (x : MessageSent name) (paths : List (List String)) (word : String) : Nat :=
  ((paths.flatMap fun p => (scopes p x.ies).flatMap fun (_, here) => lastOf p here).filter (isOneOf [word])).length

end FiveG.F1ap
