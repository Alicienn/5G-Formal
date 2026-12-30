import FiveG.Pfcp.Traffic

/-! The PFCP header: its fields, its flags, its spare bits. TS 29.244 7.2.2.1, 7.2.2.2, 7.2.2.3, 7.2.2.4.1. The SEID values are in `Seid.lean`. -/
namespace FiveG.Pfcp

/-- A correct node related message: a Heartbeat Request. -/
def aHeartbeat : Message := compose 0x20 1 none [0, 0, 1] 0 [0, 96, 0, 4, 1, 2, 3, 4]
/-- A correct session related message: a Session Deletion Request. -/
def aDeletion : Message := compose 0x21 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0
/-- The same with a message priority, 2. -/
def aPrioritizedDeletion : Message := compose 0x23 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0x20

/-! ## 7.2.2.1 -/

/-- The header length is a multiple of 4 octets. -/
abbrev headerLengthMultipleOf4 : Rule Message where
  sources := [⟨"29.244", "7.2.2.1"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands m := m.headerLength % 4 = 0
  respected := aHeartbeat
  broken := ⟨[(.flags, [0x20]), (.type, [1]), (.length, [0, 3]), (.sequence, [0, 0, 1])]⟩
  respected_ok := by decide
  broken_ok := by decide
def headerLengthMultipleOf4.watch : Watch headerLengthMultipleOf4 where read := messagesByElements

/-- Figure 7.2.2.1-1: where each field is, with n = 5 without SEID and n = 13 with it. -/
abbrev headerLayout : Rule Message where
  sources := [⟨"29.244", "7.2.2.1"⟩, ⟨"29.244", "7.2.1"⟩, ⟨"29.244", "7.2.1A"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands m :=
    let n := if m.sFlag then 13 else 5
    m.place .flags = some (1, 1) ∧ m.place .type = some (2, 2) ∧ m.place .length = some (3, 4)
      ∧ m.place .sequence = some (n, n + 2) ∧ m.place .last = some (n + 3, n + 3) ∧ m.headerLength = n + 3
  respected := aHeartbeat
  broken := ⟨[(.flags, [0x20]), (.type, [1]), (.length, [0, 4]), (.last, [0]), (.sequence, [0, 0, 1])]⟩
  respected_ok := by decide
  broken_ok := by decide
def headerLayout.watch : Watch headerLayout where read := messagesByElements

/-- The SEID field is there exactly when S = 1, and then right after the Length field, in octets 5 to 12.
One rule for both values: the S flag is itself something the sender chooses, not a circumstance. -/
abbrev seidAsFlagged : Rule Message where
  sources := [⟨"29.244", "7.2.2.1"⟩, ⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands m := (m.sFlag = true → m.place .length = some (3, 4) ∧ m.place .seid = some (5, 12)) ∧ (m.sFlag = false → m.place .seid = none)
  respected := aDeletion
  broken := compose 0x20 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0
  respected_ok := by decide
  broken_ok := by decide
def seidAsFlagged.watch : Watch seidAsFlagged where read := messagesByElements

/-- The first octet of a header, and the values that its sender put in it.
From: 29.244 7.2.2.1, 29.244 7.2.2.4.1
Also: PFCP flags -/
structure FirstOctet where
  version : Nat
  fo : Bool
  mp : Bool
  s : Bool
  octet : UInt8

/-- Which bits of octet 1 carry which value. -/
abbrev firstOctetEncoding : Rule FirstOctet where
  sources := [⟨"29.244", "7.2.2.1"⟩, ⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands f :=
    let bit (b : Nat) : Bool := f.octet.toNat / 2 ^ (b - 1) % 2 == 1
    bit 1 = f.s ∧ bit 2 = f.mp ∧ bit 3 = f.fo ∧ f.octet.toNat / 2 ^ 5 = f.version
  respected := ⟨1, false, true, true, 0x23⟩
  broken := ⟨1, false, true, true, 0x25⟩
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "a packet holds the octet; the values that its sender meant, apart from the octet, stay in the sender"
/-- The sender notes inside: version, FO, MP, S. -/
def firstOctetEncoding.watch : Watch firstOctetEncoding where
  read es := (noted "first octet" es).filterMap fun (d, p) =>
    match d with
    | [v, fo, mp, s] => some (p.number, ⟨v.toNat, fo == 1, mp == 1, s == 1, (p.message.octet 1).toUInt8⟩)
    | _ => none

/-- Bits 4 and 5 of octet 1, as (octet, bit). -/
def spareInOctet1 : List (Nat × Nat) := [(1, 4), (1, 5)]

/-- The sender sets the two spare bits of octet 1 to 0. -/
abbrev spareBitsSentAsZero : Rule Message where
  sources := [⟨"29.244", "7.2.2.1"⟩, ⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["sender", "sending entity"]
  applies _ := True
  demands m := ∀ x ∈ spareInOctet1, m.bit x.1 x.2 = false
  respected := aHeartbeat
  broken := compose 0x28 1 none [0, 0, 1] 0 [0, 96, 0, 4, 1, 2, 3, 4]
  respected_ok := by decide
  broken_ok := by decide
def spareBitsSentAsZero.watch : Watch spareBitsSentAsZero where read := messages

/-- One node, in the same state both times, receives two messages. What it does about each is written as octets: what it sends back, or a note.
From: none, it is how "ignore" can be tested: what is ignored changes nothing -/
structure ReceivedTwice where
  first : Message
  second : Message
  reactionToFirst : List UInt8
  reactionToSecond : List UInt8

/-- The two messages are not the same, and all their differences are in these bits. -/
def differOnlyIn (a b : Message) (bits : List (Nat × Nat)) : Bool :=
  a.octets != b.octets && a.octets.length == b.octets.length &&
    (List.range a.octets.length).all fun i => (List.range 8).all fun j => bits.contains (i + 1, j + 1) || a.bit (i + 1) (j + 1) == b.bit (i + 1) (j + 1)

/-- The message with sequence number 0. -/
def Message.unnumbered (m : Message) : Message := ⟨m.parts.map fun (p, os) => (p, if p = .sequence then os.map fun _ => 0 else os)⟩

/-- Two requests that a node received one after the other from the same peer, both answered. The first changed nothing in the node:
it was a heartbeat, or it was refused. The sequence numbers, which are always new, are taken out of the requests and of the responses. -/
def receivedTwice (es : List Event) : List (Nat × ReceivedTwice) :=
  (history es).filterMap fun (past, r) => do
    let (q, before) ← requestWithPast r past
    let q' ← before.find? (·.dst == r.src)
    let r' ← past.find? (answers q')
    if r'.dst == r.dst && (r'.message.typeValue == 2 || r'.message.cause.any (64 ≤ ·)) then
      some (r.number, ⟨q'.message.unnumbered, q.message.unnumbered, r'.message.unnumbered.octets, r.message.unnumbered.octets⟩)
    else none

/-- The receiver ignores the two spare bits of octet 1. -/
abbrev spareBitsIgnored : Rule ReceivedTwice where
  sources := [⟨"29.244", "7.2.2.1"⟩, ⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["receiver", "receiving entity"]
  applies t := differOnlyIn t.first t.second spareInOctet1 = true
  demands t := t.reactionToFirst = t.reactionToSecond
  respected := ⟨compose 0x20 1 none [0, 0, 0] 0, compose 0x38 1 none [0, 0, 0] 0, [0x20, 2], [0x20, 2]⟩
  broken := ⟨compose 0x20 1 none [0, 0, 0] 0, compose 0x38 1 none [0, 0, 0] 0, [0x20, 2], []⟩
  respected_ok := by decide
  broken_ok := by decide
def spareBitsIgnored.watch : Watch spareBitsIgnored where read := receivedTwice

/-! ## 7.2.2.2 -/

/-- Figure 7.2.2.2-1: no SEID, the sequence number in octets 5 to 7, then one spare octet. -/
abbrev nodeHeaderFields : Rule Message where
  sources := [⟨"29.244", "7.2.2.2"⟩]
  strength := .must
  actors := ["any"]
  applies m := m.nodeRelated = true
  demands m := m.place .seid = none ∧ m.place .sequence = some (5, 7) ∧ m.place .last = some (8, 8) ∧ m.headerLength = 8
  respected := aHeartbeat
  broken := compose 0x21 1 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 1] 0
  respected_ok := by decide
  broken_ok := by decide
def nodeHeaderFields.watch : Watch nodeHeaderFields where read := messagesByElements

/-- Figure 7.2.2.2-1: FO = 0, MP = 0, S = 0. -/
abbrev nodeHeaderFlags : Rule Message where
  sources := [⟨"29.244", "7.2.2.2"⟩]
  strength := .must
  actors := ["any"]
  applies m := m.nodeRelated = true
  demands m := m.foFlag = false ∧ m.mpFlag = false ∧ m.sFlag = false
  respected := aHeartbeat
  broken := compose 0x24 1 none [0, 0, 1] 0
  respected_ok := by decide
  broken_ok := by decide
def nodeHeaderFlags.watch : Watch nodeHeaderFlags where read := messages

/-- The spare bits of figure 7.2.2.2-1: two in octet 1, and octet 8. -/
def spareInNodeHeader : List (Nat × Nat) := [(1, 4), (1, 5), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (8, 8)]

abbrev nodeSpareSentAsZero : Rule Message where
  sources := [⟨"29.244", "7.2.2.2"⟩]
  strength := .must
  actors := ["sender", "sending entity"]
  applies m := m.nodeRelated = true
  demands m := ∀ x ∈ spareInNodeHeader, m.bit x.1 x.2 = false
  respected := aHeartbeat
  broken := compose 0x20 1 none [0, 0, 1] 0xff
  respected_ok := by decide
  broken_ok := by decide
def nodeSpareSentAsZero.watch : Watch nodeSpareSentAsZero where read := messages

abbrev nodeSpareIgnored : Rule ReceivedTwice where
  sources := [⟨"29.244", "7.2.2.2"⟩]
  strength := .must
  actors := ["receiver", "receiving entity"]
  applies t := t.first.nodeRelated = true ∧ t.second.nodeRelated = true ∧ differOnlyIn t.first t.second spareInNodeHeader = true
  demands t := t.reactionToFirst = t.reactionToSecond
  respected := ⟨compose 0x20 1 none [0, 0, 0] 0, compose 0x20 1 none [0, 0, 0] 0xff, [0x20, 2], [0x20, 2]⟩
  broken := ⟨compose 0x20 1 none [0, 0, 0] 0, compose 0x20 1 none [0, 0, 0] 0xff, [0x20, 2], []⟩
  respected_ok := by decide
  broken_ok := by decide
def nodeSpareIgnored.watch : Watch nodeSpareIgnored where read := receivedTwice

/-- A message and what was sent back because of it.
From: 29.244 6.4
Differs: FiveG.Http.Exchange, another protocol -/
structure Exchange where
  received : Message
  sentBack : Message

/-- A Version Not Supported Response may have any sequence number, not only the one of the message that caused it. -/
abbrev versionNotSupportedAnyNumber : Rule Exchange where
  sources := [⟨"29.244", "7.2.2.2"⟩]
  strength := .may
  actors := ["any"]
  applies x := x.sentBack.typeValue = MessageKind.versionNotSupportedResponse.value
  demands x := x.sentBack.sequenceNumber.isSome ∧ x.sentBack.sequenceNumber ≠ x.received.sequenceNumber
  respected := ⟨compose 0x40 1 none [0, 0, 1] 0, compose 0x20 11 none [7, 7, 7] 0⟩
  broken := ⟨compose 0x40 1 none [0, 0, 1] 0, compose 0x20 11 none [0, 0, 1] 0⟩
  respected_ok := by decide
  broken_ok := by decide
/-- The message that caused it is the last one that came the other way with another version. -/
def versionNotSupportedAnyNumber.watch : Watch versionNotSupportedAnyNumber where
  read es := (history es).filterMap fun (past, r) =>
    (past.find? fun q => q.src == r.dst && q.dst == r.src && q.message.version != 1).map fun q => (r.number, ⟨q.message, r.message⟩)

/-- The sequence number of figure 7.2.2.2-1: octets 5 to 7. -/
def sequenceInNodeHeader : List (Nat × Nat) := [5, 6, 7].flatMap fun i => [1, 2, 3, 4, 5, 6, 7, 8].map fun b => (i, b)

/-- The receiver of a Version Not Supported Response ignores its sequence number. -/
abbrev versionNotSupportedNumberIgnored : Rule ReceivedTwice where
  sources := [⟨"29.244", "7.2.2.2"⟩]
  strength := .must
  actors := ["receiver", "receiving entity"]
  applies t := t.first.typeValue = MessageKind.versionNotSupportedResponse.value ∧ differOnlyIn t.first t.second sequenceInNodeHeader = true
  demands t := t.reactionToFirst = t.reactionToSecond
  respected := ⟨compose 0x20 11 none [0, 0, 1] 0, compose 0x20 11 none [7, 7, 7] 0, [1], [1]⟩
  broken := ⟨compose 0x20 11 none [0, 0, 1] 0, compose 0x20 11 none [7, 7, 7] 0, [1], [0]⟩
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "nothing answers a Version Not Supported Response: what its receiver concludes from it stays inside"

/-- Each Version Not Supported Response, with what its receiver noted as its reaction. -/
def reactions : Option Passed → List Event → List (Nat × String × Message × List UInt8)
  | _, [] => []
  | held, .packet p :: rest => reactions (((passed [.packet p]).find? (·.message.typeValue == 11)).or held) rest
  | held, .inside n _ node what data :: rest =>
    match held with
    | some p => if what == "reaction" && node == p.dst then (n, node, p.message, data) :: reactions none rest else reactions held rest
    | none => reactions held rest

def versionNotSupportedNumberIgnored.watch : Watch versionNotSupportedNumberIgnored where
  read es :=
    let rs := reactions none es
    (rs.zip (rs.drop 1)).filterMap fun ((_, a, m, did), (n, b, m', did')) => if a == b then some (n, ⟨m, m', did, did'⟩) else none

/-! ## 7.2.2.3 -/

/-- Figure 7.2.2.3-1: the SEID in octets 5 to 12, the sequence number in 13 to 15, then one octet. -/
abbrev sessionHeaderFields : Rule Message where
  sources := [⟨"29.244", "7.2.2.3"⟩]
  strength := .must
  actors := ["any"]
  applies m := m.sessionRelated = true
  demands m := m.place .seid = some (5, 12) ∧ m.place .sequence = some (13, 15) ∧ m.place .last = some (16, 16) ∧ m.headerLength = 16
  respected := aDeletion
  broken := compose 0x20 54 none [0, 0, 2] 0
  respected_ok := by decide
  broken_ok := by decide
def sessionHeaderFields.watch : Watch sessionHeaderFields where read := messagesByElements

/-- Figure 7.2.2.3-1: S = 1. -/
abbrev sessionHeaderSFlag : Rule Message where
  sources := [⟨"29.244", "7.2.2.3"⟩]
  strength := .must
  actors := ["any"]
  applies m := m.sessionRelated = true
  demands m := m.sFlag = true
  respected := aDeletion
  broken := compose 0x20 54 none [0, 0, 2] 0
  respected_ok := by decide
  broken_ok := by decide
def sessionHeaderSFlag.watch : Watch sessionHeaderSFlag where read := messages

/-- The spare bits of figure 7.2.2.3-1: two in octet 1, and bits 1 to 4 of octet 16. -/
def spareInSessionHeader : List (Nat × Nat) := [(1, 4), (1, 5), (16, 1), (16, 2), (16, 3), (16, 4)]

abbrev sessionSpareSentAsZero : Rule Message where
  sources := [⟨"29.244", "7.2.2.3"⟩]
  strength := .must
  actors := ["sender", "sending entity"]
  applies m := m.sessionRelated = true
  demands m := ∀ x ∈ spareInSessionHeader, m.bit x.1 x.2 = false
  respected := aPrioritizedDeletion
  broken := compose 0x21 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 1
  respected_ok := by decide
  broken_ok := by decide
def sessionSpareSentAsZero.watch : Watch sessionSpareSentAsZero where read := messages

abbrev sessionSpareIgnored : Rule ReceivedTwice where
  sources := [⟨"29.244", "7.2.2.3"⟩]
  strength := .must
  actors := ["receiver", "receiving entity"]
  applies t := t.first.sessionRelated = true ∧ t.second.sessionRelated = true ∧ differOnlyIn t.first t.second spareInSessionHeader = true
  demands t := t.reactionToFirst = t.reactionToSecond
  respected := ⟨aDeletion, compose 0x21 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0x0f, [0x21, 55], [0x21, 55]⟩
  broken := ⟨aDeletion, compose 0x21 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0x0f, [0x21, 55], []⟩
  respected_ok := by decide
  broken_ok := by decide
def sessionSpareIgnored.watch : Watch sessionSpareIgnored where read := receivedTwice

/-- Figure 7.2.2.3-1: the Message Type in octet 2, the Message Length in octets 3 and 4. -/
abbrev sessionTypeAndLengthOctets : Rule Message where
  sources := [⟨"29.244", "7.2.2.3"⟩]
  strength := .must
  actors := ["any"]
  applies m := m.sessionRelated = true
  demands m := m.place .flags = some (1, 1) ∧ m.place .type = some (2, 2) ∧ m.place .length = some (3, 4)
  respected := aDeletion
  broken := ⟨[(.flags, [0x21]), (.length, [54, 12]), (.type, [0]), (.seid, [0, 0, 0, 0, 0, 0, 0, 9]), (.sequence, [0, 0, 2]), (.last, [0])]⟩
  respected_ok := by decide
  broken_ok := by decide
def sessionTypeAndLengthOctets.watch : Watch sessionTypeAndLengthOctets where read := messagesByElements

/-- The header of a session related message, and the values that its sender put in the fields smaller than an octet.
From: 29.244 7.2.2.3
Differs: FiveG.Pfcp.FirstOctet, it has the whole message, and the Message Priority of octet 16 -/
structure SessionHeaderValues where
  message : Message
  version : Nat
  fo : Bool
  mp : Bool
  messagePriority : Nat

/-- The sender notes inside: version, FO, MP, Message Priority. -/
def sessionHeaderValues (es : List Event) : List (Nat × SessionHeaderValues) :=
  (noted "session header" es).filterMap fun (d, p) =>
    match d with
    | [v, fo, mp, priority] => some (p.number, ⟨p.message, v.toNat, fo == 1, mp == 1, priority.toNat⟩)
    | _ => none

/-- Figure 7.2.2.3-1: in octet 1, the Version has bits 6 to 8, FO bit 3 and MP bit 2. S is in `sessionHeaderSFlag`. -/
abbrev sessionFirstOctet : Rule SessionHeaderValues where
  sources := [⟨"29.244", "7.2.2.3"⟩]
  strength := .must
  actors := ["any"]
  applies x := x.message.sessionRelated = true
  demands x := x.message.version = x.version ∧ x.message.bit 1 3 = x.fo ∧ x.message.bit 1 2 = x.mp
  respected := ⟨aPrioritizedDeletion, 1, false, true, 2⟩
  broken := ⟨aPrioritizedDeletion, 1, true, false, 2⟩
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "a packet holds the octet; the values that its sender meant, apart from the octet, stay in the sender"
def sessionFirstOctet.watch : Watch sessionFirstOctet where read := sessionHeaderValues

/-- Figure 7.2.2.3-1: the Message Priority has bits 5 to 8 of octet 16. What it means, and the MP flag, are in 7.2.2.4.1. -/
abbrev sessionPriorityBits : Rule SessionHeaderValues where
  sources := [⟨"29.244", "7.2.2.3"⟩]
  strength := .must
  actors := ["any"]
  applies x := x.message.sessionRelated = true
  demands x := x.message.priorityBits = x.messagePriority
  respected := ⟨aPrioritizedDeletion, 1, false, true, 2⟩
  broken := ⟨compose 0x23 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 2, 1, false, true, 2⟩
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "a packet holds the four bits; the priority that its sender meant, apart from them, stays in the sender"
def sessionPriorityBits.watch : Watch sessionPriorityBits where read := sessionHeaderValues

/-! ## 7.2.2.4.1 -/

/-- A message, and how far below the highest priority its sender ranks it: 0 is the highest, 15 the lowest.
From: 29.244 7.2.2.4.1, 29.244 6.2.4.5.2
Also: Message Priority -/
structure Prioritized where
  message : Message
  stepsBelowHighest : Nat

/-- The sender notes inside the rank it gives to its next message. -/
def prioritized (es : List Event) : List (Nat × Prioritized) :=
  (noted "message priority" es).map fun (d, p) => (p.number, ⟨p.message, number d⟩)

/-- All messages but the node related ones have S = 1. -/
abbrev sFlagUnlessNodeRelated : Rule Message where
  sources := [⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies m := m.nodeRelated = false
  demands m := m.sFlag = true
  respected := aDeletion
  broken := compose 0x20 54 none [0, 0, 2] 0
  respected_ok := by decide
  broken_ok := by decide
def sFlagUnlessNodeRelated.watch : Watch sFlagUnlessNodeRelated where read := messages

/-- MP = 1: bits 5 to 8 of octet 16 are the priority in binary, 0 for the highest and 15 for the lowest. -/
abbrev priorityEncoding : Rule Prioritized where
  sources := [⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies x := x.message.mpFlag = true
  demands x := x.message.priorityBits = x.stepsBelowHighest
  respected := ⟨aPrioritizedDeletion, 2⟩
  broken := ⟨compose 0x23 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0xd0, 2⟩
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "a packet holds the four bits; the priority that its sender meant, apart from them, stays in the sender"
def priorityEncoding.watch : Watch priorityEncoding where read := prioritized

/-- Any priority from 0 to 15 may be used. -/
abbrev priorityRange : Rule Prioritized where
  sources := [⟨"29.244", "7.2.2.4.1"⟩]
  strength := .may
  actors := ["any"]
  applies x := x.message.mpFlag = true
  demands x := 0 ≤ x.stepsBelowHighest ∧ x.stepsBelowHighest ≤ 15
  respected := ⟨aPrioritizedDeletion, 2⟩
  broken := ⟨compose 0x23 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0, 16⟩
  respected_ok := by decide
  broken_ok := by decide
/-- A message with a priority uses the permission: the rank is the one that octet 16 announces. -/
def priorityRange.watch : Watch priorityRange where read es := (messages es).map fun (n, m) => (n, ⟨m, m.priorityBits⟩)

/-- A message, and the octets that come after it in the same UDP packet.
From: 29.244 7.2.1A, 29.244 6.5
Also: bundled message -/
structure InPacket where
  message : Message
  after : List UInt8

/-- FO = 1: another PFCP message follows in the packet, at least 8 octets and as long as its own Message Length says. -/
abbrev followOn : Rule InPacket where
  sources := [⟨"29.244", "7.2.2.4.1"⟩, ⟨"29.244", "6.5"⟩, ⟨"29.244", "7.2.1A"⟩]
  strength := .must
  actors := ["any"]
  applies x := x.message.foFlag = true
  demands x := 8 ≤ x.after.length ∧ number ((x.after.drop 2).take 2) + 4 ≤ x.after.length
  respected := ⟨compose 0x25 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0, aDeletion.octets⟩
  broken := ⟨compose 0x25 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0, []⟩
  respected_ok := by decide
  broken_ok := by decide
def followOn.watch : Watch followOn where read es := (passed es).map fun p => (p.number, ⟨p.message, p.after⟩)

abbrev versionIsOne : Rule Message where
  sources := [⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands m := m.version = 1
  respected := aHeartbeat
  broken := compose 0x40 1 none [0, 0, 1] 0
  respected_ok := by decide
  broken_ok := by decide
def versionIsOne.watch : Watch versionIsOne where read := messages

/-- A message, and which one of Table 7.3-1 its sender means it to be.
From: 29.244 7.3 -/
structure MeantAs where
  kind : MessageKind
  message : Message

/-- Octet 2 is the value that Table 7.3-1 gives to the message. -/
abbrev messageTypeFromTable : Rule MeantAs where
  sources := [⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands x := x.message.octet 2 = x.kind.value
  respected := ⟨.heartbeatRequest, aHeartbeat⟩
  broken := ⟨.heartbeatResponse, aHeartbeat⟩
  respected_ok := by decide
  broken_ok := by decide
/-- What a message is meant to be is known without its octet 2 when it is the first to come back, with the same sequence number, after a request:
it is the response to that request. -/
def messageTypeFromTable.watch : Watch messageTypeFromTable where
  read es := (history es).filterMap fun (past, r) => do
    let q ← past.find? (goesBack · r)
    let kind ← q.message.responseKind
    if q.message.version != 1 || r.message.responseKind.isSome || (past.takeWhile fun x => !goesBack x r).any (goesBack q) then none
    else some (r.number, ⟨kind, r.message⟩)

/-- The Message Length counts all that comes after the first 4 octets, the SEID if present and the sequence number included. -/
abbrev messageLength : Rule Message where
  sources := [⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands m := m.lengthField + 4 = m.octets.length ∧ m.size .seid + m.size .sequence ≤ m.lengthField
  respected := aDeletion
  broken := ⟨[(.flags, [0x20]), (.type, [1]), (.length, [0, 0]), (.sequence, [0, 0, 1]), (.last, [0])]⟩
  respected_ok := by decide
  broken_ok := by decide
def messageLength.watch : Watch messageLength where read := messages

/-- The sequence number has octets 13 to 15. In node related messages, which have no SEID, it has octets 5 to 7: 7.2.2.2. -/
abbrev sequenceNumberOctets : Rule Message where
  sources := [⟨"29.244", "7.2.2.4.1"⟩]
  strength := .must
  actors := ["any"]
  applies m := m.nodeRelated = false
  demands m := m.place .sequence = some (13, 15)
  respected := aDeletion
  broken := ⟨[(.flags, [0x21]), (.type, [54]), (.length, [0, 12]), (.seid, [0, 0, 0, 0, 0, 0, 0, 9]), (.last, [0]), (.sequence, [0, 0, 2])]⟩
  respected_ok := by decide
  broken_ok := by decide
def sequenceNumberOctets.watch : Watch sequenceNumberOctets where read := messagesByElements

end FiveG.Pfcp
