import FiveG.Ngap.TransferTables

/-! The elements of the messages (38.413 9.3.1 to 9.3.6: the radio network layer, the transport network layer, NAS, and the containers exchanged with the SMF, the MB-SMF and the AIOTF): that each one has what its table asks for, how often, with which values and under which criticality.
An element is judged wherever it is in a message, in another element or in a transfer. What is written with a value of another kind than its table gives, or without any of its parts, is a stand-in (see the vocabulary) and is not judged. -/
namespace FiveG.Ngap

/-! ## Reading an element -/

/-- Two words of the specification are the same: it writes one word with different capitals from one place to another. -/
def sameWord (a b : String) : Bool := a == b || a.toList.map Char.toLower == b.toList.map Char.toLower

/-- What is in an IE: each item of a list, or its parts. An IE without parts says nothing of them. -/
def insideOf (i : Ie) : List (List Ie) := if i.parts.isEmpty then [] else if i.parts.all (·.name == "Item") then i.parts.map (·.parts) else [i.parts]
/-- The same, at the end of a path. -/
def insideAt : List String → List Ie → List (List Ie)
  | [], l => [l]
  | x :: r, l => (l.filter (·.name == x)).flatMap fun i => (insideOf i).flatMap (insideAt r)

/-- The bits of a BIT STRING, the first one first, if the value gives them: a word of 0 and 1, or whole octets. -/
def IeValue.bits? : IeValue → Option (List Bool)
  | .word w => let l := w.toList; if l.all fun c => c.toNat == 48 || c.toNat == 49 then some (l.map (·.toNat == 49)) else none
  | .octets o => some (o.flatMap fun b => [7, 6, 5, 4, 3, 2, 1, 0].map fun k => b.toNat / 2 ^ k % 2 == 1)
  | _ => none
/-- The digits of a word, read as a number. -/
def digitsOf (l : List Char) : Option Nat := match l.filter Char.isDigit with | [] => none | d => some (d.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
/-- An INTEGER: a number, or a word with a minus sign and digits. -/
def IeValue.int? : IeValue → Option Int
  | .number n => some n
  | .word w => match w.toList with | c :: r => if c.toNat == 45 then (digitsOf r).map fun n => -(n : Int) else none | [] => none
  | _ => none

/-- The type allows this value; `none` if the value is a stand-in, or if the type does not say. -/
def ElementType.admits : ElementType → IeValue → Option Bool
  | .integer ranges, v => v.int?.map fun n => ranges.any fun (a, b) => decide (a ≤ n ∧ n ≤ b)
  | .words l, .word w => some (l.any (sameWord w))
  | .bits least most, v => v.bits?.map fun b => decide (least ≤ b.length ∧ b.length ≤ most)
  | .octets (some (least, most)), .octets o => some (decide (least ≤ o.length ∧ o.length ≤ most))
  | .text least most, .word w => some (decide (least ≤ w.toList.length ∧ w.toList.length ≤ most))
  | _, _ => none

/-- The rows that are in no other. -/
def ElementTable.top (e : ElementTable) : List RowOfElement := e.rows.filter fun r => r.place == [] && r.need != .alternative
/-- An element whose table is one row with its own name is written once. -/
def ElementTable.once (e : ElementTable) : Bool := match e.top with | [r] => r.name == e.title && !(r.type matches .choice _) | _ => false
def causeGroups : List (String × String) := [("Radio Network Layer", "Radio Network Layer Cause"), ("Transport Layer", "Transport Layer Cause"), ("NAS", "NAS Cause"), ("Protocol", "Protocol Cause"), ("Miscellaneous", "Miscellaneous Cause")]
/-- The name of an IE as the table of the element has it: see the RAN Status Transfer Transparent Container in `ElementTables.lean`. -/
def ElementTable.nameOf (e : ElementTable) (name : String) (parts : List Ie) : String :=
  if e.title == "RAN Status Transfer Transparent Container" && (name == "12 bits" || name == "18 bits") then (if has parts "DL COUNT Value" then "DL " else "UL ") ++ name else name
/-- What an IE has in it, as the table of its element presents it. A Cause is written as one word, that of any of its groups; an S-NSSAI as its octets. -/
def ElementTable.contentOf (e : ElementTable) (i : Ie) : List Ie :=
  if e.once then [.mk e.title i.value i.parts] else if e.title == "Cause" then (match i.value with
    | .word w => let g := (causeGroups.find? fun (_, c) => e.rows.any fun r => r.name == c && r.type.admits i.value == some true).getD ("Radio Network Layer", "Radio Network Layer Cause"); [group g.1 [word g.2 w]]
    | _ => i.parts)
  else if e.title == "S-NSSAI" then (match i.value with | .octets (a :: r) => raw "SST" [a] :: if r.isEmpty then [] else [raw "SD" r] | _ => i.parts)
  else if e.title == "RAN Status Transfer Transparent Container" then i.parts.map fun l => .mk l.name l.value (l.parts.map fun d => .mk d.name d.value (d.parts.map fun c => .mk (e.nameOf c.name c.parts) c.value c.parts))
  else i.parts

/-- An element of the radio network layer in a message, by the title of its clause, with what is in it: a content for each place where the message has it.
From: 38.413 9.3.1 -/
structure ElementSent where
  element : String
  content : List Ie
deriving DecidableEq

/-- The same with its context: the name under which it is sent, those of the IEs that it is in, the nearest one first, and the PDU session and the QoS flow that it is about.
From: none, a view of a course of events -/
structure Placed where
  name : String
  outer : List String
  sent : ElementSent
  session : Option Nat
  flow : Option Nat

/-- The IEs whose element depends on the list they are in: the list, the IE and the element. -/
def namesInLists : List (String × String × String) := [("QoS Flow Notify List", "Current QoS Parameters Set Index", "Alternative QoS Parameters Set Notify Index"), ("QoS Flow Add or Modify Response List", "Current QoS Parameters Set Index", "Alternative QoS Parameters Set Index"),
  ("QoS Flow Accepted List", "Current QoS Parameters Set Index", "Alternative QoS Parameters Set Index"), ("QoS Flow Setup Response List", "Current QoS Parameters Set Index", "Alternative QoS Parameters Set Index")]
def elementNamed (title : String) : Option ElementTable := everyElement.find? (·.title == title)
/-- The element that a clause defines, for a row of 9.3.1 whose type is written as the clause of 9.3.2 to 9.3.6 that defines it. -/
def elementOfClause (clause : String) : Option ElementTable := everyElement.find? (·.clause == clause)
/-- The element that an IE is, where it is in no other element. -/
def elementOf (list name : String) : Option ElementTable :=
  (elementNamed name).orElse fun _ => (((namesInLists.find? fun (l, n, _) => l == list && n == name).map (·.2.2)).orElse fun _ => (otherNames ++ moreOtherNames).lookup name).bind elementNamed

mutual
/-- The elements in an IE, itself included. `inside`: the element that it is in, and its place there; `outer`: the names of all the IEs that it is in, the nearest one first. -/
def Ie.placed (inside : Option (ElementTable × List String)) (outer : List String) (session flow : Option Nat) : Ie → List Placed
  | .mk name value parts =>
    if name == "Item" then placedAll inside outer ((numberIn parts "PDU Session ID").orElse fun _ => session) ((numberIn parts "QoS Flow Identifier").orElse fun _ => flow) parts else
    let row := inside.bind fun (e, p) => e.rows.find? fun r => r.name == e.nameOf name parts && r.place == p
    let element := match inside, row with
      | some _, some r => (match r.type with | .element t => elementNamed t | .elsewhere c => elementOfClause c | _ => none)
      | _, _ => elementOf (outer.headD "") name
    match element with
    | some e => let c := e.contentOf (.mk name value parts); (if c.isEmpty then [] else [⟨name, outer, ⟨e.title, c⟩, session, flow⟩]) ++ placedAll (some (e, if e.once then [e.title] else [])) (name :: outer) session flow parts
    | none => placedAll (match row with | some _ => inside.map fun (e, p) => (e, p ++ [e.nameOf name parts]) | none => none) (name :: outer) session flow parts
def placedAll (inside : Option (ElementTable × List String)) (outer : List String) (session flow : Option Nat) : List Ie → List Placed
  | [] => []
  | i :: l => i.placed inside outer session flow ++ placedAll inside outer session flow l
end

/-- The elements of a message. -/
def Message.placed (m : Message) : List Placed := placedAll none [] none none m.ies
/-- The elements of the message that is sent. -/
def elementsSent (m : Moment) : List ElementSent := match m.anySending with | some s => s.message.placed.map (·.sent) | none => []

/-- The names under which a row can be there: those of the alternatives, for a CHOICE. -/
def RowOfElement.names (r : RowOfElement) : List String := match r.type with | .choice l => l | _ => [r.name]
/-- How many times the row is in these IEs. -/
def RowOfElement.countIn (r : RowOfElement) (l : List Ie) : Nat := l.countP fun i => r.names.contains i.name
/-- The clauses of the elements that have a row like this. -/
def clausesWith (p : RowOfElement → Bool) : List Source := (everyElement.filter (·.rows.any p)).map fun e => ⟨"38.413", e.clause⟩
def tableOf (x : ElementSent) : List RowOfElement := ((elementNamed x.element).map (·.rows)).getD []

/-! ## What the tables ask for -/

def exampleCount : ElementSent := ⟨"COUNT Value for PDCP SN Length 12", [num "PDCP SN Length 12" 4095, num "HFN for PDCP SN Length 12" 0]⟩

/-- An element has every IE whose presence is M, and one of the alternatives of every CHOICE whose presence is M, in each place where the table wants them: in the element itself, and in each item or group that is there. -/
abbrev hasMandatoryParts : Rule ElementSent where
  sources := clausesWith (·.need == .mandatory) ++ [⟨"38.413", "9.1.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "MB-SMF", "NG-RAN node", "SMF"]
  applies x := ∃ r ∈ tableOf x, r.need = .mandatory
  demands x := ∀ r ∈ tableOf x, r.need = .mandatory → ∀ k ∈ insideAt r.place x.content, 1 ≤ r.countIn k
  respected := exampleCount
  broken := ⟨"NG-RAN CGI", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hasMandatoryParts.watch : Watch hasMandatoryParts where read := observe elementsSent

/-- An IE of an element comes once in each place, and a CHOICE has one alternative. A list comes once too, with as many items as its range allows. -/
abbrev partsWithinRange : Rule ElementSent where
  sources := clausesWith (fun _ => true) ++ [⟨"38.413", "9.1.3"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "MB-SMF", "NG-RAN node", "SMF"]
  applies x := ∃ r ∈ tableOf x, ∃ k ∈ insideAt r.place x.content, 1 ≤ r.countIn k
  demands x := ∀ r ∈ tableOf x, ∀ k ∈ insideAt r.place x.content, r.countIn k ≤ 1 ∧ ∀ c ∈ r.copies, ∀ i ∈ k, i.name = r.name → i.parts ≠ [] → c.1 ≤ i.parts.length ∧ i.parts.length ≤ c.2
  respected := ⟨"NR CGI", [num "PLMN Identity" 20895, num "NR Cell Identity" 1]⟩
  broken := ⟨"NG-RAN CGI", [group "NR" [], group "E-UTRA" []]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partsWithinRange.watch : Watch partsWithinRange where read := observe elementsSent

/-- An IE of an element has a value that its type allows: a number in the range, one of the values listed, a string with a size allowed. -/
abbrev valuesWithinType : Rule ElementSent where
  sources := clausesWith fun r => match r.type with | .integer _ | .words _ | .bits .. | .octets (some _) | .text .. => true | _ => false
  strength := .must
  actors := ["AMF", "AIOTF", "MB-SMF", "NG-RAN node", "SMF"]
  applies x := ∃ r ∈ tableOf x, ∃ k ∈ insideAt r.place x.content, ∃ i ∈ k, i.name = r.name ∧ r.type.admits i.value ≠ none
  demands x := ∀ r ∈ tableOf x, ∀ k ∈ insideAt r.place x.content, ∀ i ∈ k, i.name = r.name → r.type.admits i.value ≠ some false
  respected := exampleCount
  broken := ⟨"PDU Session ID", [num "PDU Session ID" 256]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesWithinType.watch : Watch valuesWithinType where read := observe elementsSent

/-- The criticality that a message gives to an IE of an element: the element, the IE and the criticality.
From: 38.413 9.1, 38.413 9.3.1 -/
structure CriticalitySent where
  element : String
  ie : String
  criticality : IeCriticality
deriving DecidableEq

/-- Where a message gives the criticality of an IE of an element, it is the Assigned Criticality of the table. -/
abbrev elementCriticalityAsAssigned : Rule CriticalitySent where
  sources := clausesWith (·.criticality != none) ++ [⟨"38.413", "9.1.2"⟩, ⟨"38.413", "9.1.4"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "MB-SMF", "NG-RAN node", "SMF"]
  applies x := ∃ r ∈ tableOf ⟨x.element, []⟩, r.name = x.ie ∧ r.criticality ≠ none
  demands x := ∃ r ∈ tableOf ⟨x.element, []⟩, r.name = x.ie ∧ r.criticality = some x.criticality
  respected := ⟨"Mobility Restriction List", "NPN Mobility Information", .reject⟩
  broken := ⟨"Mobility Restriction List", "Last E-UTRAN PLMN Identity", .reject⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Read where one element only of the message has an IE with this name, and the message itself has none. -/
def elementCriticalityAsAssigned.watch : Watch elementCriticalityAsAssigned where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => if s.message.criticality.isEmpty then [] else
      let there := s.message.placed.flatMap fun p => (tableOf p.sent).filterMap fun r => if r.criticality != none && (insideAt r.place p.sent.content).any (has · r.name) then some (r.name, p.sent.element) else none
      s.message.criticality.flatMap fun (n, c) => if has s.message.ies n then [] else match (there.filter (·.1 == n)).map (·.2) |>.eraseDups with | [e] => [⟨e, n, c⟩] | _ => []

end FiveG.Ngap
