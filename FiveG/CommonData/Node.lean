import FiveG.Sbi.Node
import FiveG.CommonData.Events
import FiveG.CommonData.Tables

/-! How a course of events is cut into the situations that the rules on the common data types judge: a value that a message carries, what a node takes from a value, and what it does because of it (29.571 5). No rule demands that a node agrees with this file. -/
namespace FiveG.CommonData
open FiveG.Gtpu (say)
open FiveG.Sbi

/-! ## Situations -/

/-- A value of a common data type in a message, looked at in one aspect. `told`: circumstances, and whether each holds; `known`: what its sender knows that it has to give, each as JSON.
From: 29.571 5.2, 29.571 5.3, 29.571 5.4 -/
structure CommonValue (aspect : String) where
  type : String
  value : Json
  told : List (String × Bool) := []
  known : List (String × String) := []
/-- What a node takes from a value that it received. `field`: what it looks for; `beside`: what else it uses.
From: 29.571 5.2, 29.571 5.4 -/
structure CommonConclusion (aspect : String) where
  type : String
  value : Json
  field : String := ""
  beside : List (String × String) := []
  result : String
/-- A node does this because of a value, or does not.
From: 29.571 5.2, 29.571 5.4 -/
structure DataDeed (aspect : String) where
  deed : String
  told : List (String × Bool) := []
  done : Bool
deriving DecidableEq

/-- Each of these circumstances is said to hold. -/
def allHold (told : List (String × Bool)) (case : List String) : Bool := case.all fun c => told.contains (c, true)
/-- One of these circumstances is said not to hold. -/
def someFails (told : List (String × Bool)) (case : List String) : Bool := case.any fun c => told.contains (c, false)
def givenFor (l : List (String × String)) (name : String) : List String := (l.filter (·.1 == name)).map (·.2)

/-! ## Values in messages -/

/-- The values at the end of this path. -/
def placesIn : List String → Json → List Json
  | [], j => [j]
  | "*" :: r, .array l => l.flatMap (placesIn r)
  | "*" :: r, .object l => l.flatMap fun (_, v) => placesIn r v
  | "#" :: _, .object l => l.map fun (k, _) => .string k
  | n :: r, j => (j.values n).flatMap (placesIn r)
/-- A parameter of a URI with a value of this type: a text if the type is written as a string, JSON otherwise. -/
def parameterValue (type text : String) : Json := if fitsType type (.string text) then .string text else match Json.read (ascii text) with
  | some (.string _) | none => .string text
  | some j => if (simpleFormOf type).any (fun | .such _ | .oneOf _ => true | _ => false) then .string text else j
def queryTexts (r : Http.Request) (name : String) : List String := match r.query with
  | some q => (Http.pieces '&' q.toList []).filterMap fun p => if percentDecode (String.ofList (p.toList.takeWhile (· != '='))) == name then some (percentDecode (String.ofList ((p.toList.dropWhile (· != '=')).drop 1))) else none
  | none => []
/-- The values at this place of a message. -/
def valuesAt (m : Http.Message) (place type : String) : List Json := match cut '/' place with
  | "body" :: path => match Json.read (match m with | .request r => r.body | .response r => r.body) with | some j => placesIn path j | none => []
  | ["query", name] => match m with | .request r => (queryTexts r name).map (parameterValue type) | _ => []
  | ["path", i] => match m, decimalNumber i.toList with | .request r, some i => ((r.path[i]?).map fun t => parameterValue type (percentDecode t)).toList | _, _ => []
  | _ => []

/-- What the nodes said of the message that each sends next in an exchange.
From: none, a view of a course of events -/
structure DataMemory where
  nodes : Std.TreeMap Nat SbiNode := ∅
  /-- For a node and an exchange: place, type, circumstances and what is known. -/
  said : Std.TreeMap Nat (List (String × String × List (String × Bool) × List (String × String))) := ∅
def DataMemory.judges (m : DataMemory) (node : String) : Bool := (m.nodes.get? (textKey [node])).any (·.judged)

/-- The values of common data types in the messages of the nodes that are judged: those announced, with what was said of them, and those inside them. What is said of a value of a nullable type holds for it as a value of the type without null too. -/
def commonValues (aspect : String) (es : List Event) : List (Nat × CommonValue aspect) :=
  (es.foldl (fun (done, (m : DataMemory)) e => match SbiEvent.of e with
    | some (_, _, node, .act (.configured c)) => (done, { m with nodes := m.nodes.insert (textKey [node]) c })
    | some (n, _, node, .message _ x) => match m.said.get? (textKey [node] x.exchange) with
      | none => (done, m)
      | some l => (if m.judges node then (l.flatMap fun (place, t0, c, k) => (valuesAt x.message place t0).flatMap fun j => (valuesInside 24 (.ofType t0) j).zipIdx.map fun ((t, v), i) =>
          (n, let itself := i == 0 || (i == 1 && (nullableBase t0).isSome); { type := t, value := v, told := if itself then c else [], known := if itself then k else [] })).reverse ++ done else done, { m with said := m.said.erase (textKey [node] x.exchange) })
    | some _ => (done, m)
    | none => match e with
      | .inside _ _ node w o => match CommonAct.ofWords w o with
        | some (.carriesValue x p t c k) => (done, { m with said := m.said.insert (textKey [node] x) (((m.said.get? (textKey [node] x)).getD []) ++ [(p, t, c, k)]) })
        | _ => (done, m)
      | .packet _ => (done, m)) (([] : List (Nat × CommonValue aspect)), ({} : DataMemory))).1.reverse

/-! ## Conclusions and deeds -/

/-- The acts of the nodes that are judged. -/
def commonActs {α : Type} (f : CommonAct → Option α) (es : List Event) : List (Nat × α) :=
  (es.foldl (fun (done, (m : DataMemory)) e => match SbiEvent.of e with
    | some (_, _, node, .act (.configured c)) => (done, { m with nodes := m.nodes.insert (textKey [node]) c })
    | some _ => (done, m)
    | none => match e with
      | .inside n _ node w o => (match (CommonAct.ofWords w o).bind f with | some x => if m.judges node then (n, x) :: done else done | none => done, m)
      | .packet _ => (done, m)) (([] : List (Nat × α)), ({} : DataMemory))).1.reverse
def commonConclusions (aspect : String) : List Event → List (Nat × CommonConclusion aspect) := commonActs fun
  | .concludes t v f g r => some { type := t, value := readJson v, field := f, beside := g, result := r }
  | _ => none
def commonDeeds (aspect : String) : List Event → List (Nat × DataDeed aspect) := commonActs fun
  | .performs d l b => some { deed := d, told := l, done := b }
  | _ => none

/-! ## Questions to a value and to the tables -/

namespace CommonValue
def holds {a : String} (x : CommonValue a) (case : List String) : Bool := allHold x.told case
def knows {a : String} (x : CommonValue a) (name : String) : List String := givenFor x.known name
/-- It is a value of one of these objects, and not null. -/
def isOf {a : String} (x : CommonValue a) (l : List CommonType) : Bool := l.any (·.name == x.type)
/-- The rows of its type. -/
def rows {a : String} (x : CommonValue a) : List CommonAttribute := ((objectType x.type).map (·.attributes)).getD []
def text {a : String} (x : CommonValue a) (field : String := "") : String := textIn x.value field
end CommonValue

/-- The attributes that the circumstances call for. -/
def neededRows {a : String} (x : CommonValue a) : List CommonAttribute := x.rows.filter fun r => r.needed.any x.holds
def wantedRows {a : String} (x : CommonValue a) : List CommonAttribute := x.rows.filter fun r => r.wanted.any x.holds
/-- The attributes that may be there in these circumstances. -/
def offeredRows {a : String} (x : CommonValue a) : List CommonAttribute := x.rows.filter fun r => r.offered.any x.holds
/-- The attributes that the circumstances shut out: one of `barred` is so, or no case of `offered` is there. -/
def barredRows {a : String} (x : CommonValue a) : List CommonAttribute := x.rows.filter fun r => r.barred.any x.told.contains || (!r.offered.isEmpty && r.offered.all (someFails x.told))
/-- The attributes of its type that are there or not as the sender likes. -/
def freeRows {a : String} (x : CommonValue a) : List CommonAttribute := x.rows.filter fun r => r.optional && r.needed.isEmpty && r.offered.isEmpty
/-- The attributes that are there and of which the sender knows what they have to give. -/
def knownRows {a : String} (x : CommonValue a) : List CommonAttribute := x.rows.filter fun r => x.value.has r.name && !(x.knows r.says).isEmpty
def givesWhatIsKnown {a : String} (x : CommonValue a) (r : CommonAttribute) : Bool := (x.value.values r.name).all fun v => (x.knows r.says).any fun t => sameContent 24 v (readJson t)
def bondsOf (type : String) : List CommonBond := ((objectType type).map (·.bonds)).getD []

/-- How the sender tells what it wants to say with an attribute, or with the value itself. -/
def meaningOf (field : String) : String := if field == "" then "meaning" else "meaning of " ++ field
/-- The rows of this table for the meanings that the sender wants to give. -/
def meantRows {a : String} (l : List CommonMeaning) (x : CommonValue a) : List CommonMeaning := l.filter fun m => m.type == x.type && (x.knows (meaningOf m.field)).contains m.says
/-- For each meaning that the sender wants to give, the value is one that has it. -/
def saysWhatIsMeant {a : String} (l : List CommonMeaning) (x : CommonValue a) : Bool := (meantRows l x).all fun m => l.any fun n => n.type == x.type && n.field == m.field && n.says == m.says && n.written == x.text n.field
/-- The rows of this table for the value that was received. -/
def readRows {a : String} (l : List CommonMeaning) (x : CommonConclusion a) : List CommonMeaning := l.filter fun m => m.type == x.type && m.field == x.field && m.written == textIn x.value m.field

/-- The cases of this table whose circumstances hold for the value. -/
def casesFor {a : String} (l : List CommonCase) (x : CommonValue a) : List CommonCase := l.filter fun c => c.type == x.type && x.holds c.occasion

/-- Something that a node does in one of these cases, each a list of circumstances that hold together.
From: 29.571 5.2, 29.571 5.3, 29.571 5.4 -/
structure CommonDuty where
  deed : String
  cases : List (List String)
/-- This table has the deed, for circumstances that hold. -/
def isCalledFor {a : String} (l : List CommonDuty) (x : DataDeed a) : Bool := l.any fun d => d.deed == x.deed && d.cases.any (allHold x.told)

/-! ## Examples as courses of events -/

/-- The course in which a node, the `i`th, sends this value in the body of a request. The node that receives it is not judged. -/
def courseOfValue {a : String} (i : Nat) (x : CommonValue a) : List Event :=
  let node := "Node " ++ toString i; let next := "Next " ++ toString i; let n := 10 * i
  [say n n node (SbiAct.configured { nfType := "AMF" }), say (n + 1) (n + 1) next (SbiAct.configured { nfType := "SMF", judged := false }), say (n + 2) (n + 2) node (CommonAct.carriesValue n "body/value" x.type x.told x.known),
    asks (n + 3) (n + 3) node next n { method := "POST", path := ["n", "v1", "values"], query := none, headers := [("content-type", "application/json")], body := ascii ("{\"value\":" ++ writeJson 24 x.value ++ "}") }]
def courseOfConclusion {a : String} (i : Nat) (x : CommonConclusion a) : List Event :=
  let node := "Node " ++ toString i; let n := 10 * i
  [say n n node (SbiAct.configured { nfType := "AMF" }), say (n + 1) (n + 1) node (CommonAct.concludes x.type (writeJson 24 x.value) x.field x.beside x.result)]
def courseOfDeed {a : String} (i : Nat) (x : DataDeed a) : List Event :=
  let node := "Node " ++ toString i; let n := 10 * i
  [say n n node (SbiAct.configured { nfType := "AMF" }), say (n + 1) (n + 1) node (CommonAct.performs x.deed x.told x.done)]

end FiveG.CommonData
