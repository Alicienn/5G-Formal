import FiveG.Ngap.Elements
import FiveG.Ngap.ElementMeanings

/-! # The vocabulary of F1AP (TS 38.473): how to write what happens between the two halves of a gNB

A course is a list of events, in the order of time. Its nodes are `"gNB-CU"` and `"gNB-DU"`, or these names followed by anything that tells several apart: `"gNB-DU2"`, `"gNB-DU/IAB3"`. What the name begins with is what the node is. An IAB-DU or an IAB-donor-DU is a gNB-DU, an IAB-donor-CU is a gNB-CU.

**Three kinds of events**
* `sends`: a node sends an F1AP message to another.
* `knows`: what a node knows before it sends a message, and that no message shows, such as whether what the message says is true.
* `does`: what a node does, or does not do, with a message that it has received.

`about` is what the message is about: a number of your choice for the UE, or for the MBS session, and 0 for the interface itself. The three kinds of events must give the same number.

**How to write a message**: `{ name, ies, criticality }`, with `Ie` of NGAP: `num`, `word`, `raw`, `bits`, `below`, `group`, `list`.
* `name` is the title of the clause in capitals: `"F1 SETUP REQUEST"`. It stands for the Message Type IE, which is not written.
* IEs have the names of the tables, letter for letter, with a plain hyphen where the text has a dash: `"E-UTRA - NR Cell Resource Coordination Request Container"`. An IE that the text names as being optional is left out when it is absent.
* A list is `list name items`; the row "... Item" is not written, its IEs are those of an item. A row that repeats without a row of a list around it, such as `"SSBs activated List"` or `"Flows Mapped to DRB Item"`, is written in the same way, as a list with the name of the row.
* A row with rows in it that does not repeat is `group name ies`.
* A CHOICE is written by the alternative that is chosen, without the CHOICE: `group "Joint" [...]`. An alternative with one IE of its own name in it is written once: `num "gNB-CU Name" 3`, not a group in a group. An alternative with nothing in it (NULL) is `group name []`.
* An IE defined in 9.3 has the content that its clause gives: a number, a word, octets or a `group`. The rules on 9.2 do not look into it, but where the message itself says something of its content; those on 9.3 do, in every message: see below. Leave its parts out where they do not matter: `num "NR CGI" 7` is as good as the two parts of an NR CGI.
* A container (an OCTET STRING, or an RRC-Container) is a `group` with what it contains, by its name: `group "RRC-Container" [group "DL-DCCH-Message" []]`. Written as octets, nobody has opened it, and no rule judges what is in it.
* A BIT STRING is a word of 0 and 1, the first bit first.

**The elements of 9.3** (`Elements.lean`) need no event of their own: each rule on an element looks at every place of every message that has it, under the names that the messages give it.
* An element whose table has several rows, or a row with rows in it, is a `group` or a `list` with them. A number in its place is a stand-in: no rule of 9.3 judges it.
* An element whose table has one row without rows in it is written once, by the name that the message gives it and with the value of this row: `num "NR PCI" 1`, `raw "PLMN Identity" [0x62, 0xF2, 0x10]`, `word "SFN Offset" "1001..."`. It is the value that is judged, so that no stand-in is possible here.
* An element that the text writes within its own row of the same name is written once as well, as the alternatives of a CHOICE are.
* Facts, deeds and criticalities have the full path from the top of the message, as for the message itself, with `place` for the lists on the way: `ie := ["Served Cells To Add List", "Served Cell Information", "SFN Offset"], place := [1]`. The rules count the path from the element, and say so in their definitions: `ie := ["SFN Time Offset"]`. A fact without `ie` is about the whole message, and holds for each element in it.
* Some clauses ask for something that is beside the element, such as another IE of the same item. In their definitions, `"the message"` is the name of the message, and `"around it"` has the IEs beside the element and beside each row that leads to it. A course does not write these two.

**Criticality**: `criticality` has the Criticality Information that the message gives, for as many IEs as you want to look at. The key is the place of the IE in the table, with " > " between the rows, without the CHOICEs and without the row of the item: `("DRB to Be Setup List > DRB ID", .reject)`. The Message Type is `"Message Type"`; a CHOICE, as an IE of its own, is `"CHOICE "` and its name; for the repetitions of an item, all alike, the key ends with the name of the row of the item: `"Cause List > Cause Item"`.

**What an event does to what is already there**
* `sends` uses up what the sender was said to know about this message name and this `about`: a `knows` counts for the next such message only. At the receiver, the message takes the place of the earlier one with the same name and the same `about`, for the `does` that follow. It also opens a request, if it is one, and ends the request that it answers.
* `knows` adds to what is known. Saying the same fact again with another `yes` does not take the first one back: say each fact once for a message.
* `does` changes nothing: it is judged at once, against the last message with this name that the node received about the same thing. Before such a message, it says nothing.
* None of the three changes an element that an earlier message had: a message is judged by what is in it and by what its own sender knew, and a deed by the message that it is done with. An element that is absent from a later message is not taken back by it in the eyes of these rules; what a node keeps is the matter of the procedures of clause 8.

**Silence**: a rule judges only what the course says. A condition that rests on a fact is not judged while the fact is not given: not true, and not false.

To extend: a new message needs its table (see `Tables.lean`) and no new event. A fact or a deed is free text, listed in the definitions that the rules of each clause rest on: `...Meanings`, `...Conditions`, `...Contents`, `...Duties`. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie IeValue IeCriticality Message putNat putText getNat getText)

/-- Something that is so for a node or that a node does, or is not with `yes := false`. `ie`: the IE that it is about, by the names of the rows that lead to it, without CHOICEs and items, or nothing for the message as a whole.
`place`: for an IE in a list, which item it is in, from 1 on, one number for each list on the way.
From: none, a notation for what no message shows -/
structure KnownFact where
  what : String
  yes : Bool := true
  ie : List String := []
  place : List Nat := []
deriving DecidableEq

def KnownFact.octets (f : KnownFact) : List UInt8 :=
  putText f.what ++ [f.yes.toUInt8] ++ putNat f.ie.length ++ f.ie.flatMap putText ++ putNat f.place.length ++ f.place.flatMap putNat
def getTexts : Nat → List UInt8 → Option (List String × List UInt8)
  | 0, l => some ([], l)
  | n + 1, l => (getText l).bind fun (s, l) => (getTexts n l).map fun (r, l) => (s :: r, l)
def getNats : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, l => some ([], l)
  | n + 1, l => (getNat l).bind fun (s, l) => (getNats n l).map fun (r, l) => (s :: r, l)
def KnownFact.ofOctets (l : List UInt8) : Option KnownFact := do
  let (what, l) ← getText l
  let (yes, l) ← getNat (1 :: l)
  let (n, l) ← getNat l
  let (ie, l) ← getTexts n l
  let (n, l) ← getNat l
  let (place, _) ← getNats n l
  pure { what, yes := yes == 1, ie, place }

/-- A node sends this message to another one, about this UE or MBS session, or about the interface: 0. -/
def sends (number time : Nat) (source target : String) (about : Nat) (m : Message) : Event := .packet ⟨number, time, "f1ap-ies", source, target, putNat about ++ m.octets, none⟩
/-- Before it sends the next message with this name about this, the node knows that the fact is so, or is not. -/
def knows (number time : Nat) (node : String) (about : Nat) (message : String) (f : KnownFact) : Event := .inside number time node ("knows: " ++ message) (putNat about ++ f.octets)
/-- The node does this, or does not, with the last message with this name that it has received about this. -/
def does (number time : Nat) (node : String) (about : Nat) (message : String) (f : KnownFact) : Event := .inside number time node ("does: " ++ message) (putNat about ++ f.octets)

/-- What a node is, by its name. -/
def kindOf (node : String) : String := if node.startsWith "gNB-DU" then "gNB-DU" else if node.startsWith "gNB-CU" then "gNB-CU" else node

/-- A message with this name that a node sends to another: what the two are, what is in it, and what the sender knew.
From: 38.473 9.2 -/
structure MessageSent (name : String) where
  source : String
  target : String
  ies : List Ie
  criticality : List (String × IeCriticality) := []
  facts : List KnownFact := []
deriving DecidableEq

/-- What a node does, or does not do, with a message with this name that it has received.
From: 38.473 9.2 -/
structure Handled (name : String) where
  receiver : String
  ies : List Ie
  deed : KnownFact
deriving DecidableEq

/-- A message with this name that is sent, and the requests that its sender had received from the other node about the same thing, and that no message had ended.
From: 38.473 9.2 -/
structure Reply (name : String) where
  asked : List String
deriving DecidableEq

/-! ## How the watches read a course -/

/-- What a message on the line is about, and its name, without reading the rest. -/
def headOf (data : List UInt8) : Option (Nat × String × List UInt8) := (getNat data).bind fun (about, l) => (getText l).map fun (name, _) => (about, name, l)

/-- What is known of each node about a message to come: the node, what the message will be about, and the fact.
From: none, the state of a watch -/
abbrev Known := List ((String × Nat) × KnownFact)

def sentFrom (name key : String) (known : Known) : List Event → List (Nat × MessageSent name)
  | [] => []
  | .inside _ _ node what data :: r =>
    if what == key then
      match (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map ((node, about), ·) with
      | some k => sentFrom name key (known ++ [k]) r
      | none => sentFrom name key known r
    else sentFrom name key known r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
      match headOf p.data with
      | some (about, n, l) =>
        if n == name then
          match Message.ofOctets l with
          | some m => (p.number, { source := kindOf p.src, target := kindOf p.dst, ies := m.ies, criticality := m.criticality, facts := (known.filter (·.1 == (p.src, about))).map (·.2) }) ::
              sentFrom name key (known.filter (·.1 != (p.src, about))) r
          | none => sentFrom name key known r
        else sentFrom name key known r
      | none => sentFrom name key known r
    else sentFrom name key known r
/-- The messages with this name, each with what its sender knew. -/
def sent (name : String) (l : List Event) : List (Nat × MessageSent name) := sentFrom name ("knows: " ++ name) [] l

def handledFrom (name key : String) (received : List ((String × Nat) × List Ie)) : List Event → List (Nat × Handled name)
  | [] => []
  | .inside number _ node what data :: r =>
    if what == key then
      match (getNat data).bind fun (about, l) => (KnownFact.ofOctets l).map (about, ·) with
      | some (about, f) => ((received.find? (·.1 == (node, about))).map fun k => (number, { receiver := kindOf node, ies := k.2, deed := f })).toList ++ handledFrom name key received r
      | none => handledFrom name key received r
    else handledFrom name key received r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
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
def handled (name : String) (l : List Event) : List (Nat × Handled name) := handledFrom name ("does: " ++ name) [] l

def answerFrom (name : String) (requests ends : List String) (asked : List ((String × String × Nat) × String)) : List Event → List (Nat × Reply name)
  | [] => []
  | .inside .. :: r => answerFrom name requests ends asked r
  | .packet p :: r =>
    if p.proto == "f1ap-ies" then
      match headOf p.data with
      | some (about, n, _) =>
        let mine := asked.filter (·.1 == (p.src, p.dst, about)); let others := asked.filter (·.1 != (p.src, p.dst, about))
        (if n == name then [(p.number, { asked := mine.map (·.2) })] else []) ++
          answerFrom name requests ends (if requests.contains n then ((p.dst, p.src, about), n) :: asked else if ends.contains n then others else asked) r
      | none => answerFrom name requests ends asked r
    else answerFrom name requests ends asked r
/-- The messages with this name, each with the requests that waited at its sender. `requests` are those that it can answer; the messages `ends` end them. -/
def answers (name : String) (requests ends : List String) (l : List Event) : List (Nat × Reply name) := answerFrom name requests ends [] l

end FiveG.F1ap
