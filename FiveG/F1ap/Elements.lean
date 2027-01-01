import FiveG.F1ap.Statements

/-! How the information elements of 38.473 clause 9.3 are found in the messages, and judged wherever a message has them.

No event is added: an element is what a message of 9.2 has under the names that the tables of 9.2 and 9.3 give it, at any depth, and each rule of 9.3 looks at every place of every message where its element is. How to write it: see `Events.lean`. Each clause says with an `ElementPlaces` under which names its element is found; these names are computed from the tables of all the messages and elements.

What `MessageSent` is for a message, `ElementSent` is for one element in it, with the same functions of `Tables.lean` and `Statements.lean`: its IEs are the rows of the table of the element, and the places of the facts, of the deeds and of the criticalities are counted from there. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie IeValue IeCriticality Message getNat getText)

/-- How a message writes an element. `parts`: the rows of the table are in the IE. `single`: the table has one row, and the IE, under the name that the message gives it, is this row; `listed`: the same, where this row has rows in it or repeats.
From: 38.473 9.3 -/
inductive Shape where
  | parts
  | single (row : String)
  | listed (row : String)
deriving DecidableEq

/-- Where the messages have an element: an IE is this element when the names that lead to it end with one of `ends`, the outermost first; the first name of all is that of the message. CHOICEs and items do not count.
`looksAround`: the clause asks for something that is beside the element: then its IEs have two more behind them, `word "the message"` with the name of the message, and `group "around it"` with the IEs beside the element and beside each row that it is in.
From: 38.473 9.2, 38.473 9.3 -/
structure ElementPlaces where
  ends : List (List String)
  shape : Shape := .parts
  looksAround : Bool := false

/-- An element with this title in a message that a node sends: the two nodes, the rows of the element, their criticality, and what the sender knew of it or of the whole message.
Differs: FiveG.F1ap.MessageSent, the same about a whole message, by its name; FiveG.Ngap.ElementSent, an element of another protocol, with the facts and the nodes of NGAP
From: 38.473 9.3 -/
structure ElementSent (title : String) extends MessageSent title
deriving DecidableEq

/-- What a node does, or does not do, with an element with this title in a message that it has received.
Differs: FiveG.F1ap.Handled, the same about a whole message, by its name
From: 38.473 9.3 -/
structure ElementHandled (title : String) extends Handled title
deriving DecidableEq

/-- An IE in a message: the names that lead to it, its own first and that of the message last; the numbers of the items that it is in, the innermost first; the IEs around it.
Differs: FiveG.Ngap.Placed, which has what the conditions of NGAP look for around an IE
From: none, a step of the search for the elements in a message -/
structure Placed where
  names : List String
  place : List Nat
  around : List Ie
  ie : Ie

mutual
/-- The IEs with one of these ends, in an IE and below. -/
def placedIn (ends : List (List String)) (names : List String) (place : List Nat) (around : List Ie) : Ie → List Placed
  | .mk n v parts =>
    let names := n :: names
    let below := placedAmong ends names place (if parts.any (·.name == "Item") then around else parts ++ around) 1 parts
    if ends.any (·.isPrefixOf names) then ⟨names, place, around, .mk n v parts⟩ :: below else below
def placedAmong (ends : List (List String)) (names : List String) (place : List Nat) (around : List Ie) (k : Nat) : List Ie → List Placed
  | [] => []
  | .mk n v parts :: r =>
    (if n == "Item" then placedAmong ends names (k :: place) (parts ++ around) 1 parts else placedIn ends names place around (.mk n v parts)) ++ placedAmong ends names place around (k + 1) r
end

/-- The rows of the element, or nothing if the message only has a stand-in for it. -/
def Shape.content : Shape → Ie → Option (List Ie)
  | .parts, i => if i.parts.isEmpty && i.value != .none_ then none else some i.parts
  | .single row, i => some [.mk row i.value i.parts]
  | .listed row, i => if i.parts.isEmpty && i.value != .none_ then none else some [.mk row i.value i.parts]
/-- The place of something, counted from the element. -/
def Shape.inside : Shape → List String → List String
  | .parts, l => l
  | .single row, l => row :: l
  | .listed row, l => row :: l

/-- What is said of the element or of a part of it, with its place counted from the element; what is said of the whole message stays. -/
def Placed.fact (p : Placed) (shape : Shape) (f : KnownFact) : Option KnownFact :=
  if f.ie.isEmpty then some f else
  let path := (p.names.reverse).drop 1; let place := p.place.reverse
  if path.isPrefixOf f.ie && place.isPrefixOf f.place then some { f with ie := shape.inside (f.ie.drop path.length), place := f.place.drop place.length } else none
/-- The criticality that the message gives to a part of the element, by its place in the element. -/
def Placed.criticality (p : Placed) (shape : Shape) (l : List (String × IeCriticality)) : List (String × IeCriticality) :=
  let start := (" > ".intercalate ((p.names.reverse).drop 1) ++ " > ").toList
  l.filterMap fun (k, c) => if start.isPrefixOf k.toList then some (" > ".intercalate (shape.inside [String.ofList (k.toList.drop start.length)]), c) else none
/-- The element in this place, with what is around it if the clause looks there. -/
def ElementPlaces.at (e : ElementPlaces) (message : String) (p : Placed) : Option (List Ie) :=
  (e.shape.content p.ie).map fun l => if e.looksAround then l ++ [.mk "the message" (.word message) [], .mk "around it" .none_ p.around] else l
/-- Every place where a message has the element. -/
def ElementPlaces.find (e : ElementPlaces) (m : Message) : List Placed := placedAmong (e.ends.map List.reverse) [m.name] [] m.ies 1 m.ies

def elementsFrom (title : String) (e : ElementPlaces) (known : List ((String × Nat × String) × KnownFact)) : List Event → List (Nat × ElementSent title)
  | [] => []
  | .inside _ _ node what data :: r =>
    if what.startsWith "knows: " then
      match (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map ((node, about, what), ·) with
      | some k => elementsFrom title e (known ++ [k]) r
      | none => elementsFrom title e known r
    else elementsFrom title e known r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
      match headOf p.data with
      | some (about, n, l) =>
        let what := "knows: " ++ n
        let facts := (known.filter (·.1 == (p.src, about, what))).map (·.2)
        let rest := elementsFrom title e (if facts.isEmpty then known else known.filter (·.1 != (p.src, about, what))) r
        match Message.ofOctets l with
        | some m => ((e.find m).filterMap fun q => (e.at n q).map fun ies =>
            (p.number, { source := kindOf p.src, target := kindOf p.dst, ies, criticality := q.criticality e.shape m.criticality, facts := facts.filterMap (q.fact e.shape) })) ++ rest
        | none => rest
      | none => elementsFrom title e known r
    else elementsFrom title e known r
/-- The element with this title, in each place of each message, with what its sender knew. -/
def elements (title : String) (e : ElementPlaces) (l : List Event) : List (Nat × ElementSent title) := elementsFrom title e [] l

def elementsHandledFrom (title : String) (e : ElementPlaces) (received : List ((Nat × String × String) × List UInt8)) : List Event → List (Nat × ElementHandled title)
  | [] => []
  | .inside number _ node what data :: r =>
    if what.startsWith "does: " then
      (match (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map (about, ·) with
      | some (about, f) => if f.ie.isEmpty then [] else
        match (received.find? (·.1 == (about, node, what))).bind fun k => Message.ofOctets k.2 with
        | some m => (e.find m).filterMap fun q => (e.at m.name q).bind fun ies => (q.fact e.shape f).map fun deed => (number, { receiver := kindOf node, ies, deed })
        | none => []
      | none => []) ++ elementsHandledFrom title e received r
    else elementsHandledFrom title e received r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
      match headOf p.data with
      | some (about, n, l) => elementsHandledFrom title e (((about, p.dst, "does: " ++ n), l) :: received) r
      | none => elementsHandledFrom title e received r
    else elementsHandledFrom title e received r
/-- What the receivers of messages do with the element with this title, in each of its places. -/
def elementsHandled (title : String) (e : ElementPlaces) (l : List Event) : List (Nat × ElementHandled title) := elementsHandledFrom title e [] l

/-! ## What only the elements need -/

/-- What the message gives another criticality than the table of the element assigns. -/
def misassignedIn (rows : List Row) (l : List (String × IeCriticality)) : List (String × IeCriticality) := l.filter fun g => (assignedIn "" rows).any fun a => a.1 == g.1 && a.2 != g.2

/-- What the receiver does, or with `yes := false` does not do, when an IE is this number.
From: 38.473 9.3 -/
structure NumberDuty where
  ie : List String
  number : Nat
  deed : String
  yes : Bool := true
deriving DecidableEq

/-- The duty is about what the receiver does here. -/
def NumberDuty.calls (d : NumberDuty) {name : String} (x : Handled name) : Bool :=
  d.ie == x.deed.ie && d.deed == x.deed.what && (scopes d.ie x.ies).any fun (p, here) => p == x.deed.place && (lastOf d.ie here).any (·.number? == some d.number)
/-- What the receiver has to do, or not to do, of this because of a number. -/
def Handled.dueByNumber {name : String} (x : Handled name) (l : List NumberDuty) : List Bool := (l.filter (·.calls x)).map (·.yes)

/-- The lists at the end of this path, each with its items. -/
def listsAt (path : List String) (l : List Ie) : List (List (List Ie)) := (scopes path l).flatMap fun (_, here) => (lastOf path here).map fun i => i.parts.map (·.parts)
/-- For each list at the end of this path: what its items have in the IE with this name, as far as they have it. -/
def MessageSent.across {name : String} (x : MessageSent name) (path : List String) (ie : String) : List (List Ie) := (listsAt path x.ies).map fun items => items.flatMap (named ie)
/-- For each list at the end of this path that has items: whether its first item has the IE with this name. -/
def MessageSent.firsts {name : String} (x : MessageSent name) (path : List String) (ie : String) : List Bool := (listsAt path x.ies).filterMap fun items => items.head?.map fun h => !(named ie h).isEmpty

end FiveG.F1ap
