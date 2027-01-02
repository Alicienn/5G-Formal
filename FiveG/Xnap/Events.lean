import FiveG.F1ap.Statements

/-! # The vocabulary of XnAP (TS 38.423): how to write what happens between two NG-RAN nodes

A course is a list of events, in the order of time. Its nodes have any names: `"gNB1"`, `"ng-eNB7"`. What a node is for a UE, such as its source NG-RAN node or its M-NG-RAN node, is not in its name, since the same node has other roles for other UEs: an event tells it.

**Four kinds of events**
* `acts`: what a node is, from now on, for the UE or for the interface: all its roles, by the names that the clauses give them, letter for letter. `["M-NG-RAN node", "source NG-RAN node"]`, `["gNB"]`, `["NG-RAN node1"]`, `["new NG-RAN node"]`, `["F1-terminating IAB-donor"]`.
* `sends`: a node sends an XnAP message to another.
* `knows`: what a node knows before it sends a message, and that no message shows, such as whether what the message says is true.
* `does`: what a node does, or does not do, with a message that it has received.

`about` is what the message is about: a number of your choice for the UE, and 0 for the interface itself. The four kinds of events must give the same number.

**How to write a message**: `{ name, ies, criticality }`, as in F1AP, whose vocabulary (`FiveG/F1ap/Events.lean`) says it in full.
* `name` is the title of the clause in capitals: `"XN SETUP REQUEST"`. It stands for the Message Type IE, which is not written.
* IEs have the names of the tables, letter for letter, with a plain hyphen where the text has a dash: `"PDU Session Resource Setup Info - SN terminated"`.
* A list is `list name items`; the row "... Item" is not written, its IEs are those of an item. A row that repeats without a row of a list around it, such as `"List of Served Cells NR"`, is written in the same way.
* A row with rows in it that does not repeat is `group name ies`. A CHOICE is written by the alternative that is chosen, without the CHOICE: `group "gNB" [...]`. An alternative with nothing in it is `group name []`.
* An IE defined in 9.2 has the content that its clause gives, or a stand-in such as a number where its content does not matter.
* A container is a `group` with what it contains, by its name: `group "RRC Context" [group "HandoverPreparationInformation of TS 38.331" []]`. The specification is in the name where two of them have a message or an IE with this name, or where the text has a message within another. Written as octets, nobody has opened it, and no rule judges what is in it.
* A BIT STRING is a word of 0 and 1, the first bit first.
* `criticality` has the Criticality Information of as many IEs as you want to look at, by their place in the table: `("UE Context Information > RRC Context", .reject)`, without CHOICEs and items; the Message Type is `"Message Type"`, a CHOICE as an IE of its own is `"CHOICE "` and its name.

**What an event does to what is already there**
* `acts` takes the place of all the roles that the node had for this `about`. Its roles for another `about`, and the messages sent before, stay as they are.
* `sends` uses up what the sender was said to know about this message name and this `about`: a `knows` counts for the next such message only. At the receiver, the message takes the place of the earlier one with the same name and the same `about`, for the `does` that follow. It also opens a request, if it is one, and ends the request that it answers. It changes no role.
* `knows` adds to what is known. Saying the same fact again with another `yes` does not take the first one back: say each fact once for a message.
* `does` changes nothing: it is judged at once, against the last message with this name that the node received about the same thing. Before such a message, it says nothing.
* None of the four changes an element that an earlier message had. What a node keeps of a message is the matter of the procedures of clause 8.

**Silence**: a rule judges only what the course says. The direction of a message is not judged while the roles of one of the two nodes are not given. A condition that rests on a fact is not judged while the fact is not given: not true, and not false.

To extend: a new message needs its table and its rules, and no new event. A fact or a deed is free text, listed in the definitions that the rules of each clause rest on: `...Meanings`, `...Conditions`, `...Contents`, `...Duties`. How to read a table: `FiveG/F1ap/Tables.lean`; a statement: `FiveG/F1ap/Statements.lean`. The bounds are written as numbers, and "..." adds no value. -/
namespace FiveG.Xnap

open FiveG.Ngap (Ie IeCriticality Message putNat putText getNat getText)
open FiveG.F1ap (KnownFact Known headOf getTexts PresenceCondition Content MessageMeaning ReceiverDuty)

/-- From now on, these are all the roles of the node for this UE, or for the interface: 0. -/
def acts (number time : Nat) (node : String) (about : Nat) (roles : List String) : Event := .inside number time node "acts as" (putNat about ++ putNat roles.length ++ roles.flatMap putText)
/-- A node sends this message to another one, about this UE, or about the interface: 0. -/
def sends (number time : Nat) (source target : String) (about : Nat) (m : Message) : Event := .packet ⟨number, time, "xnap-ies", source, target, putNat about ++ m.octets, none⟩
/-- Before it sends the next message with this name about this, the node knows that the fact is so, or is not. -/
def knows (number time : Nat) (node : String) (about : Nat) (message : String) (f : KnownFact) : Event := .inside number time node ("knows in XnAP: " ++ message) (putNat about ++ f.octets)
/-- The node does this, or does not, with the last message with this name that it has received about this. -/
def does (number time : Nat) (node : String) (about : Nat) (message : String) (f : KnownFact) : Event := .inside number time node ("does in XnAP: " ++ message) (putNat about ++ f.octets)

/-- A message with this name that a node sends to another: what is in it, and what the sender knew.
From: 38.423 9.1
Differs: FiveG.F1ap.MessageSent, which has the kinds of the two nodes, known from their names in F1AP -/
structure MessageSent (name : String) where
  ies : List Ie
  criticality : List (String × IeCriticality) := []
  facts : List KnownFact := []
deriving DecidableEq

/-- Between which nodes a message with this name goes: all the roles of its sender and of its receiver, and what the sender knew.
From: 38.423 9.1 -/
structure BetweenRoles (name : String) where
  sender : List String
  receiver : List String
  facts : List KnownFact := []
deriving DecidableEq

/-- What a node does, or does not do, with a message with this name that it has received.
From: 38.423 9.1
Differs: FiveG.F1ap.Handled, which has the kind of the receiver, known from its name in F1AP -/
structure Handled (name : String) where
  ies : List Ie
  deed : KnownFact
deriving DecidableEq

/-- A message with this name that is sent, and the requests that its sender had received from the other node about the same thing, and that no message had ended.
From: 38.423 9.1
Differs: FiveG.F1ap.Reply, whose messages are those of F1AP: some have the same names -/
structure Reply (name : String) where
  asked : List String
deriving DecidableEq

/-! ## What the definitions of F1AP say of a message of XnAP -/

/-- The message as F1AP would have it, with no word of its nodes. -/
def MessageSent.plain {name : String} (x : MessageSent name) : FiveG.F1ap.MessageSent name := { source := "", target := "", ies := x.ies, criticality := x.criticality, facts := x.facts }
/-- The message itself. -/
def MessageSent.message {name : String} (x : MessageSent name) : Message := { name, ies := x.ies, criticality := x.criticality }
/-- For each place where a condition can be judged: whether it holds, and whether the IE is there. -/
def MessageSent.cases {name : String} (x : MessageSent name) (l : List PresenceCondition) : List (Bool × Bool) := l.flatMap (·.cases x.plain)
/-- The IEs that are not there though their condition holds. -/
def MessageSent.withheld {name : String} (x : MessageSent name) (l : List PresenceCondition) : List (List String) := x.plain.withheld l
/-- The IEs that are there though their condition does not hold. -/
def MessageSent.uncalled {name : String} (x : MessageSent name) (l : List PresenceCondition) : List (List String) := x.plain.uncalled l
/-- For each IE whose content is laid down: whether it is as said. -/
def MessageSent.filled {name : String} (x : MessageSent name) (l : List Content) : List Bool := l.flatMap (·.cases x.plain)
/-- The IEs whose content is another one than it has to be. -/
def MessageSent.misfilled {name : String} (x : MessageSent name) (l : List Content) : List (List String) := x.plain.misfilled l
/-- What the message says, and that its sender knew to be so or not: what it says of it, and what it knew. -/
def MessageSent.said {name : String} (x : MessageSent name) (l : List MessageMeaning) : List (Bool × Bool) := x.plain.said l
/-- How many times the IE at the end of this path is in the message, over all the items on the way. -/
def MessageSent.timesOf {name : String} (x : MessageSent name) (path : List String) : Nat := ((FiveG.F1ap.scopes path x.ies).flatMap fun (_, here) => FiveG.F1ap.lastOf path here).length
/-- How many items the list at the end of this path has. -/
def MessageSent.itemsIn {name : String} (x : MessageSent name) (path : List String) : Nat := (((FiveG.F1ap.scopes path x.ies).flatMap fun (_, here) => FiveG.F1ap.lastOf path here).map (·.parts.length)).sum
/-- What the receiver has to do, or not to do, of what it does. -/
def Handled.due {name : String} (x : Handled name) (l : List ReceiverDuty) : List Bool := FiveG.F1ap.Handled.due (name := name) ⟨"", x.ies, x.deed⟩ l

/-- A direction that a clause gives for its message, by the roles of the two nodes. `case`: the case for which the clause gives it, or nothing if it names none.
From: 38.423 9.1 -/
structure GivenDirection where
  sender : String
  receiver : String
  case : String := ""
deriving DecidableEq

/-- Whether the case is known to be so, or not to be so. -/
def knownAs (yes : Bool) (facts : List KnownFact) (d : GivenDirection) : Bool := facts.any fun f => f.what == d.case && f.yes == yes
/-- The directions that are open to the message: those of the cases that are known to be so; without any, all but those of the cases that are known not to be so. -/
def openTo (facts : List KnownFact) (l : List GivenDirection) : List GivenDirection := if l.any (knownAs true facts) then l.filter (knownAs true facts) else l.filter fun d => !knownAs false facts d
/-- The message goes in one of these directions. -/
def BetweenRoles.follows {name : String} (x : BetweenRoles name) (l : List GivenDirection) : Bool := (openTo x.facts l).any fun d => x.sender.contains d.sender && x.receiver.contains d.receiver

/-! ## How the watches read a course -/

def sentFrom (name key : String) (known : Known) : List Event → List (Nat × MessageSent name)
  | [] => []
  | .inside _ _ node what data :: r =>
    if what == key then
      match (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map ((node, about), ·) with
      | some k => sentFrom name key (known ++ [k]) r
      | none => sentFrom name key known r
    else sentFrom name key known r
  | .packet p :: r =>
    if p.proto == "xnap-ies" then
      match headOf p.data with
      | some (about, n, l) =>
        if n == name then
          match Message.ofOctets l with
          | some m => (p.number, { ies := m.ies, criticality := m.criticality, facts := (known.filter (·.1 == (p.src, about))).map (·.2) }) :: sentFrom name key (known.filter (·.1 != (p.src, about))) r
          | none => sentFrom name key known r
        else sentFrom name key known r
      | none => sentFrom name key known r
    else sentFrom name key known r
/-- The messages with this name, each with what its sender knew. -/
def sent (name : String) (l : List Event) : List (Nat × MessageSent name) := sentFrom name ("knows in XnAP: " ++ name) [] l

/-- The roles of each node, about each thing.
From: none, the state of a watch -/
abbrev Roles := List ((String × Nat) × List String)

def rolesOf (roles : Roles) (node : String) (about : Nat) : Option (List String) := (roles.find? (·.1 == (node, about))).map (·.2)

def passagesFrom (name key : String) (roles : Roles) (known : Known) : List Event → List (Nat × BetweenRoles name)
  | [] => []
  | .inside _ _ node what data :: r =>
    if what == "acts as" then
      match (getNat data).bind fun (about, l) => (getNat l).bind fun (n, l) => (getTexts n l).map fun (names, _) => ((node, about), names) with
      | some k => passagesFrom name key (k :: roles.filter (·.1 != k.1)) known r
      | none => passagesFrom name key roles known r
    else if what == key then
      match (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map ((node, about), ·) with
      | some k => passagesFrom name key roles (known ++ [k]) r
      | none => passagesFrom name key roles known r
    else passagesFrom name key roles known r
  | .packet p :: r =>
    if p.proto == "xnap-ies" then
      match headOf p.data with
      | some (about, n, _) =>
        if n == name then
          (match rolesOf roles p.src about, rolesOf roles p.dst about with
            | some sender, some receiver => [(p.number, { sender, receiver, facts := (known.filter (·.1 == (p.src, about))).map (·.2) })]
            | _, _ => []) ++ passagesFrom name key roles (known.filter (·.1 != (p.src, about))) r
        else passagesFrom name key roles known r
      | none => passagesFrom name key roles known r
    else passagesFrom name key roles known r
/-- The messages with this name whose two nodes have known roles, each with these roles. -/
def passages (name : String) (l : List Event) : List (Nat × BetweenRoles name) := passagesFrom name ("knows in XnAP: " ++ name) [] [] l

def handledFrom (name key : String) (received : List ((String × Nat) × List Ie)) : List Event → List (Nat × Handled name)
  | [] => []
  | .inside number _ node what data :: r =>
    if what == key then
      match (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map (about, ·) with
      | some (about, f) => ((received.find? (·.1 == (node, about))).map fun k => (number, { ies := k.2, deed := f })).toList ++ handledFrom name key received r
      | none => handledFrom name key received r
    else handledFrom name key received r
  | .packet p :: r =>
    if p.proto == "xnap-ies" then
      match headOf p.data with
      | some (about, n, l) =>
        if n == name then
          match Message.ofOctets l with
          | some m => handledFrom name key (((p.dst, about), m.ies) :: received.filter (·.1 != (p.dst, about))) r
          | none => handledFrom name key received r
        else handledFrom name key received r
      | none => handledFrom name key received r
    else handledFrom name key received r
/-- What the receivers of the messages with this name do with them. -/
def handled (name : String) (l : List Event) : List (Nat × Handled name) := handledFrom name ("does in XnAP: " ++ name) [] l

def answerFrom (name : String) (requests ends : List String) (asked : List ((String × String × Nat) × String)) : List Event → List (Nat × Reply name)
  | [] => []
  | .inside .. :: r => answerFrom name requests ends asked r
  | .packet p :: r =>
    if p.proto == "xnap-ies" then
      match headOf p.data with
      | some (about, n, _) =>
        let mine := asked.filter (·.1 == (p.src, p.dst, about)); let others := asked.filter (·.1 != (p.src, p.dst, about))
        (if n == name then [(p.number, { asked := mine.map (·.2) })] else []) ++
          answerFrom name requests ends (if requests.contains n then ((p.dst, p.src, about), n) :: asked else if ends.contains n then others else asked) r
      | none => answerFrom name requests ends asked r
    else answerFrom name requests ends asked r
/-- The messages with this name, each with the requests that waited at its sender. `requests` are those that it can answer; the messages `ends` end them. -/
def answers (name : String) (requests ends : List String) (l : List Event) : List (Nat × Reply name) := answerFrom name requests ends [] l

end FiveG.Xnap
