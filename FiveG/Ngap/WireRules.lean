import FiveG.Ngap.WireTypes
import FiveG.Ngap.WireSets
import FiveG.Ngap.WireMessages
import FiveG.Ngap.NonThreeGpp
import FiveG.Ngap.Errors

/-! An NGAP message on the wire (38.413 9.4 and 9.5): its octets are held against the ASN.1, by the reader of `Wire.lean` and the tables that a program made. `onTheWire` writes a message this way.
The tables of 9.2 and 9.3 say most of the same things of a message that is written with its names, and the rules about these tables are elsewhere: here is what the code alone says, or says of the octets. A program compared the two; what differs is in `problems/problems.json`.
A sender that follows a later version may put more than the tables know after an extension mark: these rules are for one that follows this version. -/
namespace FiveG.Ngap
open FiveG.Aper (Outcome)

/-! ## What the octets hold -/

/-- How deep the types of NGAP may go one into the other: more than any message needs. -/
def wireDepth : Nat := 200
/-- What a value of this type holds, in these bits: nothing if they are no whole value of it. -/
def readAs (t : WireType) (b : List Bool) : Option (List WireFinding) := readWhole (readValue wireType wireSet wireDepth t) b
/-- The elementary procedure of a PDU, and the title and the type of its message. -/
def WirePdu.procedure (p : WirePdu) : Option WireProcedure := wireProcedures.find? (·.code == p.code)
def WirePdu.title (p : WirePdu) : Option (String × String) := p.procedure.bind (·.message p.outcome)
/-- What is found in the message of a PDU, if its procedure is known and the message can be read. -/
def WirePdu.findings (p : WirePdu) : Option (List WireFinding) := p.title.bind fun (_, t) => readAs (.ref t) p.body
/-- The IEs at the top of the message, with the bits of each: every message but a private one is a sequence with an extension mark and one container. -/
def WirePdu.ies (p : WirePdu) : List RawIe := (readWhole (do let _ ← Aper.flag; rawIes 0 (bound "maxProtocolIEs")) p.body).getD []
/-- The object set of a message, by its type. -/
def setOfMessage (type : String) : String := match wireType type with
  | some (.sequence [(_, _, .ies set)] _) => set
  | _ => ""

/-- The messages of a course that were written with `onTheWire`, each with the same message as `sends` says it, if this comes right after. -/
def onWire : List Event → List (Nat × List UInt8 × Option Message)
  | [] => []
  | e :: l => match e with
    | .packet p => if p.proto != "ngap" then onWire l else
      let said := l.head?.bind fun f => match f, Said.of f with
        | .packet q, some (_, _, .message _ _ m) => if q.src == p.src && q.dst == p.dst then some m else none
        | _, _ => none
      (p.number, p.data, said) :: onWire l
    | _ => onWire l
/-- What a rule reads in each PDU on the wire. -/
def eachPdu {α : Type} (f : WirePdu → Option Message → List α) (es : List Event) : List (Nat × α) := (onWire es).flatMap fun (n, o, m) => ((wirePdu o).map fun p => (f p m).map (n, ·)).getD []

/-! ## 9.4.3, 9.4.6, 9.4.8 and 9.5: the PDU and its encoding -/

/-- The octets are an NGAP PDU, and the message in it can be read down to the IEs of its container. A procedure that the tables do not know is left to `sendsKnownProcedure`. -/
def isNgapPdu (o : List UInt8) : Bool := match wirePdu o with
  | none => false
  | some p => p.title.isNone || p.findings.isSome

/-- A message is transferred as one NGAP PDU of the ASN.1, in the aligned variant of basic PER: the choice of the kind of message, the Procedure Code on one octet, the criticality on two bits, then the message as an open type, which holds a container with the number of its IEs and, for each, its identifier on two octets, its criticality, and its value as an open type. -/
abbrev encodesInAlignedPer : Rule (List UInt8) where
  sources := [⟨"38.413", "9.5"⟩, ⟨"38.413", "9.4.1"⟩, ⟨"38.413", "9.4.3"⟩, ⟨"38.413", "9.4.6"⟩, ⟨"38.413", "9.4.8"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies _ := True
  demands x := isNgapPdu x = true
  respected := [0x00, 0x04, 0x40, 0x17, 0x00, 0x00, 0x03, 0x00, 0x0a, 0x00, 0x02, 0x00, 0x46, 0x00, 0x55, 0x00, 0x02, 0x00, 0x05, 0x00, 0x26, 0x00, 0x04, 0x03, 0x01, 0x02, 0x03]
  -- the same in the variant without alignment: the length of the message does not start on an octet of its own
  broken := [0x00, 0x04, 0x45, 0xc0, 0x00, 0x00, 0xc0, 0x02, 0x80, 0x00, 0x80, 0x11, 0x80, 0x15, 0x40, 0x00, 0x80, 0x01, 0x40, 0x09, 0x80, 0x01, 0x00, 0xc0, 0x40, 0x80, 0xc0]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encodesInAlignedPer.watch : Watch encodesInAlignedPer where
  read es := (onWire es).map fun (n, o, _) => (n, o)

/-! ## 9.4.3 and 9.4.7: the procedures -/

/-- The first values of a PDU: the Procedure Code, which of the messages of the procedure it is, and the criticality.
From: 38.413 9.4.3 -/
structure PduHead where
  code : Nat
  outcome : Outcome
  criticality : IeCriticality
deriving DecidableEq

/-- The Procedure Code of a PDU is that of an elementary procedure of NGAP, with the criticality of this procedure; a successful or an unsuccessful outcome is sent only for a procedure that has a message for it. -/
abbrev sendsKnownProcedure : Rule PduHead where
  sources := [⟨"38.413", "9.4.3"⟩, ⟨"38.413", "9.4.7"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies _ := True
  demands x := ∃ p ∈ wireProcedures, p.code = x.code ∧ p.criticality = x.criticality ∧ p.message x.outcome ≠ none
  respected := ⟨21, .successful, .reject⟩
  broken := ⟨4, .successful, .ignore⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsKnownProcedure.watch : Watch sendsKnownProcedure where
  read := eachPdu fun p _ => [⟨p.code, p.outcome, p.criticality⟩]

/-- A message by its title in 38.413 9.2, with the Procedure Code and the kind of message of the PDU that is sent for it.
From: 38.413 9.4.4, 38.413 9.4.7 -/
structure TitleOnTheWire where
  message : String
  code : Nat
  outcome : Outcome
deriving DecidableEq

/-- Each message has the Procedure Code of its procedure, and is the initiating message, the successful or the unsuccessful outcome that the table of the procedures says. -/
abbrev givesTheCodeOfTheMessage : Rule TitleOnTheWire where
  sources := [⟨"38.413", "9.4.3"⟩, ⟨"38.413", "9.4.4"⟩, ⟨"38.413", "9.4.7"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := procedureOf x.message ≠ none
  demands x := ∃ p ∈ wireProcedures, p.code = x.code ∧ (p.message x.outcome).map (·.1) = some x.message
  respected := ⟨"DOWNLINK NAS TRANSPORT", 4, .initiating⟩
  broken := ⟨"DOWNLINK NAS TRANSPORT", 46, .initiating⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesTheCodeOfTheMessage.watch : Watch givesTheCodeOfTheMessage where
  read := eachPdu fun p m => m.toList.map fun m => ⟨m.name, p.code, p.outcome⟩

/-! ## 9.4.1, 9.4.4 and 9.4.5: the containers -/

/-- A container of IEs or of extensions, anywhere in a message: the object set that it is for, and the identifiers and the criticalities of what it holds, as they come. `single`: it is a container of one element, which chooses one of its set.
From: 38.413 9.4.8 -/
structure WireContainer where
  set : String
  ies : List (Nat × IeCriticality)
  single : Bool
deriving DecidableEq
/-- The containers of a message, its own first. -/
def containersIn (p : WirePdu) : List WireContainer := (p.findings.getD []).filterMap fun | .container s l => some ⟨s, l, false⟩ | .single s i c => some ⟨s, [(i, c)], true⟩ | _ => none

/-- Where each identifier stands in the object set, those that it does not have left out. -/
def WireContainer.places (x : WireContainer) : List Nat := x.ies.filterMap fun (i, _) => (wireSet x.set).findIdx? (·.id == i)
def ascends : List Nat → Bool
  | a :: b :: l => a ≤ b && ascends (b :: l)
  | _ => true
/-- The IEs of a container come in the order of the object set. -/
abbrev ordersIesAsTheirSet : Rule WireContainer where
  sources := [⟨"38.413", "9.4.1"⟩, ⟨"38.413", "9.4.4"⟩, ⟨"38.413", "9.4.5"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := wireSet x.set ≠ [] ∧ 1 < x.ies.length
  demands x := ascends x.places = true
  respected := ⟨"DownlinkNASTransport-IEs", [(10, .reject), (85, .reject), (38, .reject)], false⟩
  broken := ⟨"DownlinkNASTransport-IEs", [(85, .reject), (10, .reject), (38, .reject)], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ordersIesAsTheirSet.watch : Watch ordersIesAsTheirSet where read := eachPdu fun p _ => containersIn p

/-- How many times an identifier is in a container. -/
def WireContainer.count (x : WireContainer) (id : Nat) : Nat := x.ies.countP (·.1 == id)
/-- An IE that the object set marks mandatory is there exactly once; one that it marks optional or conditional, at most once. A container of one element, for a choice, is not concerned: it holds one of the elements of its set. -/
abbrev givesIesByTheirPresence : Rule WireContainer where
  sources := [⟨"38.413", "9.4.1"⟩, ⟨"38.413", "9.4.4"⟩, ⟨"38.413", "9.4.5"⟩, ⟨"38.413", "9.4.6"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := wireSet x.set ≠ [] ∧ x.single = false
  demands x := ∀ r ∈ wireSet x.set, x.count r.id ≤ 1 ∧ (r.presence = .mandatory → x.count r.id = 1)
  respected := ⟨"DownlinkNASTransport-IEs", [(10, .reject), (85, .reject), (38, .reject)], false⟩
  broken := ⟨"DownlinkNASTransport-IEs", [(10, .reject), (85, .reject)], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesIesByTheirPresence.watch : Watch givesIesByTheirPresence where read := eachPdu fun p _ => containersIn p

/-- A container holds only what its object set has, each with the criticality that the set assigns to it. This is so of the extension containers too, whose criticalities most tables do not show. -/
abbrev takesIesFromTheirSet : Rule WireContainer where
  sources := [⟨"38.413", "9.4.1"⟩, ⟨"38.413", "9.4.4"⟩, ⟨"38.413", "9.4.5"⟩, ⟨"38.413", "9.4.7"⟩, ⟨"38.413", "9.4.8"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.ies ≠ []
  demands x := ∀ i ∈ x.ies, ∃ r ∈ wireSet x.set, r.id = i.1 ∧ r.criticality = i.2
  respected := ⟨"DownlinkNASTransport-IEs", [(10, .reject), (85, .reject), (83, .ignore), (38, .reject)], false⟩
  broken := ⟨"DownlinkNASTransport-IEs", [(10, .reject), (85, .ignore), (38, .reject)], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesIesFromTheirSet.watch : Watch takesIesFromTheirSet where read := eachPdu fun p _ => containersIn p

/-- An IE at the top of a message, with the octets of its value.
From: 38.413 9.4.4, 38.413 9.4.8 -/
structure IeOnTheWire where
  set : String
  id : Nat
  value : List UInt8
deriving DecidableEq
def IeOnTheWire.type (x : IeOnTheWire) : Option WireType := ((wireSet x.set).find? (·.id == x.id)).map (·.type)
/-- The octets are a value of this type, and so are those of every IE and every extension inside. -/
def isValueOf (t : WireType) (o : List UInt8) : Bool := match readAs t (Aper.ofOctets o) with
  | none => false
  | some l => l.all fun | .notAValue _ _ => false | _ => true

/-- The octets of an IE are a value of the type that the object set gives it, and so is all that is in it: numbers within their ranges, strings and lists of an allowed size, words that are in the enumeration, components in their order with none that is mandatory missing, one alternative of each choice. -/
abbrev givesValuesOfTheirTypes : Rule IeOnTheWire where
  sources := [⟨"38.413", "9.4.5"⟩, ⟨"38.413", "9.4.1"⟩, ⟨"38.413", "9.4.4"⟩, ⟨"38.413", "9.4.6"⟩, ⟨"38.413", "9.4.7"⟩, ⟨"38.413", "9.4.8"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := (wireSet x.set).any (·.id == x.id) = true
  demands x := ∀ t ∈ x.type, isValueOf t x.value = true
  -- a UE Aggregate Maximum Bit Rate of 1000000 bit/s downlink and 500000 bit/s uplink; then one without the uplink
  respected := ⟨"DownlinkNASTransport-IEs", 110, [0x08, 0x0f, 0x42, 0x40, 0x20, 0x07, 0xa1, 0x20]⟩
  broken := ⟨"DownlinkNASTransport-IEs", 110, [0x08, 0x0f, 0x42, 0x40]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesValuesOfTheirTypes.watch : Watch givesValuesOfTheirTypes where
  read := eachPdu fun p _ => match p.title with
    | some (_, t) => p.ies.map fun i => ⟨setOfMessage t, i.id, octetsOfBits i.value⟩
    | none => []

/-! ### The names of the tables and the code -/

/-- A name without capitals, spaces and hyphens. -/
def bare (s : String) : List Char := (s.toList.filter Char.isAlphanum).map Char.toLower
/-- The IE of an object set that has this name, or another name of the same IE, in the table of the message. -/
def rowCalled (set name : String) : Option WireRow :=
  let names := name :: (otherIeNames.lookup name).getD []
  (wireSet set).find? fun r => names.any fun n => bare n == bare r.name
/-- The same, where a CHOICE that a message writes by its alternative is found by the name of the CHOICE. -/
def rowNamed (set name : String) : Option WireRow := (rowCalled set name).orElse fun _ => (choices.filter (·.2.contains name)).findSome? fun c => rowCalled set c.1

/-- A message by its title: the IEs at its top, by the names that the table of the message gives, and the identifiers in the container that is sent.
From: 38.413 9.4.4, 38.413 9.4.7 -/
structure IdsOnTheWire where
  message : String
  ies : List String
  ids : List Nat
deriving DecidableEq
/-- The object set of a message, by its title. -/
def setOfTitle (title : String) : String := ((wireProcedures.flatMap fun p => p.initiating :: p.successful.toList ++ p.unsuccessful.toList).lookup title).elim "" setOfMessage

/-- Each IE of a message travels under the identifier that the code gives it, and no other IE travels. -/
abbrev givesTheIdOfEachIe : Rule IdsOnTheWire where
  sources := [⟨"38.413", "9.4.4"⟩, ⟨"38.413", "9.4.7"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := setOfTitle x.message ≠ "" ∧ ∀ n ∈ x.ies, rowNamed (setOfTitle x.message) n ≠ none
  demands x := (∀ n ∈ x.ies, ∀ r ∈ rowNamed (setOfTitle x.message) n, r.id ∈ x.ids) ∧ ∀ i ∈ x.ids, ∃ n ∈ x.ies, (rowNamed (setOfTitle x.message) n).map (·.id) = some i
  respected := ⟨"DOWNLINK NAS TRANSPORT", ["AMF UE NGAP ID", "RAN UE NGAP ID", "NAS-PDU", "Index to RAT/Frequency Selection Priority"], [10, 85, 38, 31]⟩
  broken := ⟨"DOWNLINK NAS TRANSPORT", ["AMF UE NGAP ID", "RAN UE NGAP ID", "NAS-PDU"], [10, 85, 39]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesTheIdOfEachIe.watch : Watch givesTheIdOfEachIe where
  read := eachPdu fun p m => m.toList.map fun m => ⟨m.name, m.ies.map (·.name), p.ies.map (·.id)⟩

/-- An IE at the top of a message that is one number, one word or octets: its value as the table of the IE writes it, and what the octets sent hold.
From: 38.413 9.4.5 -/
structure ValueOnTheWire where
  value : IeValue
  sent : WireFinding
deriving DecidableEq
/-- The two are of one kind, and can be compared. -/
def ValueOnTheWire.comparable (x : ValueOnTheWire) : Bool := match x.value, x.sent with
  | .number _, .number _ | .word _, .word _ | .octets _, .bits _ => true
  | _, _ => false
def ValueOnTheWire.same (x : ValueOnTheWire) : Bool := match x.value, x.sent with
  | .number n, .number k => k == n
  | .word w, .word v => bare w == bare v || otherSpellings.contains (w, v)
  | .octets o, .bits b => Aper.ofOctets o == b
  | _, _ => false

/-- A number, a word of an enumeration or octets are sent as the code writes this very value: for a word, the place that it has in the enumeration. -/
abbrev sendsTheValueItself : Rule ValueOnTheWire where
  sources := [⟨"38.413", "9.4.5"⟩, ⟨"38.413", "9.4.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.comparable = true
  demands x := x.same = true
  respected := ⟨.word "Handover desirable for radio reasons", .word "handover-desirable-for-radio-reason"⟩
  broken := ⟨.word "User inactivity", .word "radio-connection-with-ue-lost"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsTheValueItself.watch : Watch sendsTheValueItself where
  read := eachPdu fun p m => match m, p.title with
    | some m, some (_, t) => m.ies.filterMap fun i => (rowNamed (setOfMessage t) i.name).bind fun r => (p.ies.find? (·.id == r.id)).bind fun w => match readAs r.type w.value with
      | some [f] => some ⟨i.value, f⟩
      | _ => none
    | _, _ => []

/-! ## 9.4.1: lists, and messages that are wrongly constructed -/

/-- An IE container list of a message, and the kinds of the elements in it.
From: 38.413 9.4.1 -/
structure ContainerList where
  list : String
  kinds : List String
deriving DecidableEq

/-- An IE container list holds elements of one kind only. -/
abbrev oneKindOfElementInAList : Rule ContainerList where
  sources := [⟨"38.413", "9.4.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.kinds ≠ []
  demands x := ∀ a ∈ x.kinds, ∀ b ∈ x.kinds, a = b
  respected := ⟨"UE-associated Logical NG-connection List", ["UE-associated Logical NG-connection Item", "UE-associated Logical NG-connection Item"]⟩
  broken := ⟨"UE-associated Logical NG-connection List", ["UE-associated Logical NG-connection Item", "PDU Session Resource Item"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneKindOfElementInAList.watch : Watch oneKindOfElementInAList where
  read := observe fun m => (m.told "constructs a list").map fun (_, a, _) => ⟨a.detail, a.ies.filterMap (·.word?)⟩

/-- The ways in which a message is not constructed as 9.4.1 asks of its sender, in the words of `Act.detects`; the last one is of `Act.handlesErrorBy` only. -/
def wrongConstructions : List String := ["IE in wrong order", "too many occurrences of an IE", "mandatory IE missing", "several kinds of elements in a list"]
/-- How the receiver handles an error of construction: the class in which it puts it, if it was said, and the clause that it follows, if it was said.
From: 38.413 9.4.1 -/
structure WrongConstruction where
  finding : String
  class_ : Option String
  clause : Option String
deriving DecidableEq

/-- A message that is not constructed as 9.4.1 asks, by the order, the number or the kind of its IEs, is an Abstract Syntax Error for its receiver, which handles it as 10.3.6 defines. 9.4.1 also says this of a mandatory IE that is missing, for which 10.3.5 has a handling of its own. -/
abbrev wrongConstructionIsAbstractSyntaxError : Rule WrongConstruction where
  sources := [⟨"38.413", "9.4.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.finding ∈ wrongConstructions ∧ (x.class_ ≠ none ∨ x.clause ≠ none)
  demands x := (∀ c ∈ x.class_, c = "Abstract Syntax Error") ∧ ∀ c ∈ x.clause, c = "10.3.6"
  respected := ⟨"IE in wrong order", some "Abstract Syntax Error", some "10.3.6"⟩
  broken := ⟨"too many occurrences of an IE", some "Transfer Syntax Error", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongConstructionIsAbstractSyntaxError.watch : Watch wrongConstructionIsAbstractSyntaxError where
  read := observe fun m => ((m.told "treats as an error").map fun (_, a, _) => ⟨a.detail, some (a.word? a.detail), none⟩) ++ (m.told "handles an error by").map fun (_, a, _) => ⟨a.detail, none, some (a.word? a.detail)⟩

/-! ## 9.4.2: private messages -/

/-- A feature that an operator or a vendor provides: of which kind, whether it uses private messages, and whether 3GPP standardised it.
From: 38.413 9.4.2 -/
structure FeatureProvided where
  kind : String
  withPrivateMessages : Bool
  standardised : Bool
deriving DecidableEq
def featuresProvided (m : Moment) : List FeatureProvided := (m.told "provides a feature").map fun (_, a, _) => ⟨a.detail, a.numbers.headD 0 == 1, a.numbers.getD 1 0 == 1⟩

/-- Private messages may be used for a special feature of an operator or of a vendor that is not part of the basic functionality, and by a vendor for research, such as to try something before it is proposed for standardisation. -/
abbrev mayUsePrivateMessages : Rule FeatureProvided where
  sources := [⟨"38.413", "9.4.2"⟩]
  strength := .may
  actors := ["operator", "vendor"]
  applies x := x.kind = "special feature of an operator or a vendor" ∨ x.kind = "research of a vendor"
  demands x := x.withPrivateMessages = true
  respected := ⟨"research of a vendor", true, false⟩
  broken := ⟨"research of a vendor", false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUsePrivateMessages.watch : Watch mayUsePrivateMessages where read := observe featuresProvided

/-- Private messages are not used for basic functionality, which is standardised. -/
abbrev basicFunctionsAreNotPrivate : Rule FeatureProvided where
  sources := [⟨"38.413", "9.4.2"⟩]
  strength := .must
  actors := ["operator", "vendor", "AMF", "NG-RAN node"]
  applies x := x.kind = "basic functionality"
  demands x := x.withPrivateMessages = false ∧ x.standardised = true
  respected := ⟨"basic functionality", false, true⟩
  broken := ⟨"basic functionality", true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def basicFunctionsAreNotPrivate.watch : Watch basicFunctionsAreNotPrivate where read := observe featuresProvided

end FiveG.Ngap
