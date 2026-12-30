import FiveG.Ngap.TransferRules
import FiveG.Ngap.InterfaceServices
import FiveG.Ngap.Messages

/-! What the messages and elements of 38.413 9.2 and 9.3 ask for beyond their tables, conditions and meanings, and what 8.9.1.2 asks of a response to a warning already broadcast: the sizes written in the tables of messages, the parts of the NG-RAN Trace ID of a CELL TRAFFIC TRACE,
what the NG-RAN node gives the UE of a warning, the value 111 of the Periodic Registration Update Timer, the sign of the Burst Arrival Time Window Start, what the NR ARFCN stands for, and the number of CAGs of a cell in this release. -/
namespace FiveG.Ngap

/-! ## 9.2: the sizes written in the tables of messages -/

/-- The IEs whose type, with its size, the table of a message of 9.2 gives itself rather than by an element of 9.3: the message, the IE and its type. -/
def sizedIes : List (String × String × ElementType) := [("NG SETUP REQUEST", "RAN Node Name", .text 1 150), ("RAN CONFIGURATION UPDATE", "RAN Node Name", .text 1 150),
  ("WRITE-REPLACE WARNING REQUEST", "Warning Security Information", .octets (some (50, 50))), ("TRACE FAILURE INDICATION", "NG-RAN Trace ID", .octets (some (8, 8))),
  ("DEACTIVATE TRACE", "NG-RAN Trace ID", .octets (some (8, 8))), ("CELL TRAFFIC TRACE", "NG-RAN Trace ID", .octets (some (8, 8)))]
/-- The type that `sizedIes` gives to this IE of this message, if it gives one. -/
def sizedType (message ie : String) : Option ElementType := (sizedIes.find? fun e => e.1 == message && e.2.1 == ie).map (·.2.2)

/-- An IE at the top of a message that a node sends, with its value.
From: 38.413 9.2.6.1, 38.413 9.2.6.4, 38.413 9.2.8.1, 38.413 9.2.10.2, 38.413 9.2.10.3, 38.413 9.2.10.4 -/
structure SizedIe where
  message : String
  ie : String
  value : IeValue
deriving DecidableEq

/-- The RAN Node Name of an NG SETUP REQUEST or a RAN CONFIGURATION UPDATE has 1 to 150 characters, the Warning Security Information 50 octets, the NG-RAN Trace ID of a TRACE FAILURE INDICATION, a DEACTIVATE TRACE or a CELL TRAFFIC TRACE 8 octets. -/
abbrev keepsTheSizes : Rule SizedIe where
  sources := [⟨"38.413", "9.2.6.1"⟩, ⟨"38.413", "9.2.6.4"⟩, ⟨"38.413", "9.2.8.1"⟩, ⟨"38.413", "9.2.10.2"⟩, ⟨"38.413", "9.2.10.3"⟩, ⟨"38.413", "9.2.10.4"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ t ∈ sizedType x.message x.ie, t.admits x.value ≠ none
  demands x := ∃ t ∈ sizedType x.message x.ie, t.admits x.value = some true
  respected := ⟨"DEACTIVATE TRACE", "NG-RAN Trace ID", .octets [1, 2, 3, 4, 5, 6, 7, 8]⟩
  broken := ⟨"DEACTIVATE TRACE", "NG-RAN Trace ID", .octets [1, 2, 3, 4, 5, 6]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsTheSizes.watch : Watch keepsTheSizes where
  read := observe fun m => match m.anySending with
    | some s => s.message.ies.filterMap fun i => if (sizedType s.message.name i.name).isSome then some ⟨s.message.name, i.name, i.value⟩ else none
    | none => []

/-! ## 9.2.10.4: the parts of the NG-RAN Trace ID -/

/-- The NG-RAN Trace ID of a CELL TRAFFIC TRACE, if its value is octets, and the Trace Reference and the Trace Recording Session Reference of TS 32.422 that the NG-RAN node said to be true before it.
From: 38.413 9.2.10.4 -/
structure TraceIdLayout where
  sent : Option (List UInt8)
  reference : List UInt8
  session : List UInt8
deriving DecidableEq

/-- The NG-RAN Trace ID is the Trace Reference, 6 octets on the left, followed by the Trace Recording Session Reference, the last 2 octets. -/
abbrev traceIdLaidOut : Rule TraceIdLayout where
  sources := [⟨"38.413", "9.2.10.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.reference.length = 6 ∧ x.session.length = 2
  demands x := x.sent = some (x.reference ++ x.session)
  respected := ⟨some [2, 248, 89, 0, 0, 1, 0, 7], [2, 248, 89, 0, 0, 1], [0, 7]⟩
  broken := ⟨some [0, 7, 2, 248, 89, 0, 0, 1], [2, 248, 89, 0, 0, 1], [0, 7]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Read where both parts were said with `isTrue_`, as octets. -/
def traceIdLaidOut.watch : Watch traceIdLaidOut where
  read := observe fun m => match m.sending "CELL TRAFFIC TRACE" with
    | none => []
    | some s => let part (n : String) := (m.was.act "truth" none none n).bind fun (_, a) => a.ies.head?.bind (·.octets?)
      match part "Trace Reference", part "Trace Recording Session Reference" with
      | some r, some k => [⟨octetsIn s.message.ies "NG-RAN Trace ID", r, k⟩]
      | _, _ => []

/-! ## 9.3.1.35, 9.3.1.41: what the UE gets of a warning -/

/-- The Message Identifier and the Data Coding Scheme come from the core network and reach the UE through the NG-RAN node unchanged: what the node gives the UE, said by `uses` for the purpose "warning broadcast to the UE", is what the last WRITE-REPLACE WARNING REQUEST to it had. -/
abbrev givesTheWarningAsReceived : Rule PassedOn where
  sources := [⟨"38.413", "9.3.1.35"⟩, ⟨"38.413", "9.3.1.41"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.ie ∈ ["Message Identifier", "Data Coding Scheme"]
  demands x := x.sent = x.received
  respected := ⟨"Data Coding Scheme", num "Data Coding Scheme" 1, num "Data Coding Scheme" 1⟩
  broken := ⟨"Message Identifier", num "Message Identifier" 4370, num "Message Identifier" 4371⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesTheWarningAsReceived.watch : Watch givesTheWarningAsReceived where
  read := observe fun m => match m.telling "uses", m.was.sent "WRITE-REPLACE WARNING REQUEST" with
    | some (n, a), some q => if a.detail != "warning broadcast to the UE" || q.target != n then [] else
        each a.ies fun i => if ["Message Identifier", "Data Coding Scheme"].contains i.name then (get q.message.ies i.name).map fun r => ⟨i.name, r, i⟩ else none
    | _, _ => []

/-! ## 9.3.3.24: the deactivated timer -/

/-- The bits of a Periodic Registration Update Timer that a node sends, the first one bit 8, and whether the node means by it that the timer is deactivated.
From: 38.413 9.3.3.24 -/
structure TimerOff where
  bits : List Bool
  off : Bool
deriving DecidableEq

def offFact : String := "the timer is deactivated"
/-- Bits 8 to 6 are 111 exactly when the node means that the timer is deactivated. -/
abbrev deactivatedTimerIs111 : Rule TimerOff where
  sources := [⟨"38.413", "9.3.3.24"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.bits.length = 8
  demands x := (x.bits.take 3 == [true, true, true]) = x.off
  respected := ⟨[true, true, true, false, false, false, false, false], true⟩
  broken := ⟨[false, false, true, false, false, true, false, true], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- What the node said with `means` "Periodic Registration Update Timer" `offFact` before the message. -/
def deactivatedTimerIs111.watch : Watch deactivatedTimerIs111 where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => (s.message.placed.filter (·.sent.element == timerName)).filterMap fun p =>
      match (get p.sent.content timerName).bind (·.value.bits?), m.was.saidOf "means" (timerName ++ ": " ++ offFact) p.session p.flow with
      | some b, some a => some ⟨b, a.yes⟩
      | _, _ => none

/-! ## 9.3.1.255: the start of the burst arrival time window -/

/-- The value n of the Burst Arrival Time Window Start stands for n microseconds before the Burst Arrival Time: the amount, said with `amount` and `positive := false`, is -n µs. -/
abbrev windowStartIsNegative : Rule AmountSent where
  sources := [⟨"38.413", "9.3.1.255"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.element = "Burst Arrival Time Window" ∧ x.ie = "Burst Arrival Time Window Start" ∧ x.amount ≤ 0 ∧ -640000 ≤ x.amount
  demands x := x.value = .number x.amount.natAbs
  respected := ⟨"Burst Arrival Time Window", "Burst Arrival Time Window Start", -300, .number 300⟩
  broken := ⟨"Burst Arrival Time Window", "Burst Arrival Time Window Start", -300, .number 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def windowStartIsNegative.watch : Watch windowStartIsNegative where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => (s.message.placed.filter (·.sent.element == "Burst Arrival Time Window")).filterMap fun p =>
      match get p.sent.content "Burst Arrival Time Window Start", m.was.saidOf "amount" "Burst Arrival Time Window Start" p.session p.flow with
      | some i, some a => some ⟨"Burst Arrival Time Window", "Burst Arrival Time Window Start", if a.yes then a.numbers.headD 0 else -(a.numbers.headD 0 : Int), i.value⟩
      | _, _ => none

/-! ## 9.3.1.181: the NR ARFCN -/

def frequencyMeanings : List (String × List Meaning) := [
  ("NR Frequency Info", given "NR ARFCN" "it is the RF reference frequency of TS 38.104 clause 5.4.2.1: where common resource block 0 of the carrier lies, whose lowest subcarrier is Point A")]
def frequencyMeaningOf (element : String) : List Meaning := (frequencyMeanings.lookup element).getD []

/-- The NR ARFCN of an NR Frequency Info gives the absolute place in frequency of the common resource block 0 of the carrier, the RF reference frequency of TS 38.104; the lowest subcarrier of this block is Point A. -/
abbrev arfcnIsPointA : Rule Meant where
  sources := [⟨"38.413", "9.3.1.181"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.meaning ∈ frequencyMeaningOf x.element
  demands x := x.said = x.meaning.so
  respected := ⟨"NR Frequency Info", { ie := "NR ARFCN", written := .any, fact := "it is the RF reference frequency of TS 38.104 clause 5.4.2.1: where common resource block 0 of the carrier lies, whose lowest subcarrier is Point A" }, true⟩
  broken := ⟨"NR Frequency Info", { ie := "NR ARFCN", written := .any, fact := "it is the RF reference frequency of TS 38.104 clause 5.4.2.1: where common resource block 0 of the carrier lies, whose lowest subcarrier is Point A" }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def arfcnIsPointA.watch : Watch arfcnIsPointA where read := observe (meantIn frequencyMeaningOf)

/-! ## 9.3.3.47: the CAGs of a cell -/

/-- How many CAG IDs a Cell CAG List that a node sends has.
From: 38.413 9.3.3.47 -/
structure CellCagList where
  ids : Nat
deriving DecidableEq

/-- A Cell CAG List has at most 12 CAG IDs: the range allows 64, and the explanation of its bound sets the maximum of this release at 12. -/
abbrev cagListOfThisRelease : Rule CellCagList where
  sources := [⟨"38.413", "9.3.3.47"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies _ := True
  demands x := x.ids ≤ 12
  respected := ⟨2⟩
  broken := ⟨13⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagListOfThisRelease.watch : Watch cagListOfThisRelease where
  read := observe fun m => (elementsSent m).filterMap fun e => if e.element == "Cell CAG List" then some ⟨(itemsIn e.content "Cell CAG List").length⟩ else none

/-! ## 8.9.1.2: the response to a warning already broadcast -/

/-- An area of a WRITE-REPLACE WARNING REQUEST whose warning message, by its Message Identifier and Serial Number, was already broadcast somewhere before: whether it was broadcast in this area, and whether the Broadcast Completed Area List of the response has the area.
From: 38.413 8.9.1.2 -/
structure CompletedArea where
  area : Ie
  ongoing : Bool
  listed : Bool
deriving DecidableEq

/-- Where the warning message asked for was already being broadcast, the response lists the area in its Broadcast Completed Area List, which follows the ongoing broadcast. -/
abbrev listsTheOngoingBroadcast : Rule CompletedArea where
  sources := [⟨"38.413", "8.9.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.ongoing = true
  demands x := x.listed = true
  respected := ⟨num "TAI" 5, true, true⟩
  broken := ⟨num "TAI" 5, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The areas asked for that the NG-RAN node told with `broadcasts` before the request. -/
def listsTheOngoingBroadcast.watch : Watch listsTheOngoingBroadcast where
  read := observe fun m => match m.sending "WRITE-REPLACE WARNING RESPONSE", m.was.sent "WRITE-REPLACE WARNING REQUEST" with
    | some r, some q =>
      let w := warningOf q.message.ies
      let areas := (m.was.told.filter fun (k, b) => b.what == "broadcasts warnings" && k < q.number).filterMap fun (_, b) => b.ies.head?.map fun i => (i, (warnings b).contains w)
      if !areas.any (·.2) then [] else
        areas.filterMap fun (area, on) => if asksFor q.message.ies area then some ⟨area, on, contains_ area 6 (partsIn r.message.ies "Broadcast Completed Area List")⟩ else none
    | _, _ => []

end FiveG.Ngap
