import FiveG.Ngap.InterfaceMessages

/-! Warning messages, trace, location reports, radio capability and timing synchronisation (38.413 8.9, 8.11, 8.12, 8.14 and 8.19), and the messages that a failure calls for: what is more than the use of one IE or one action. -/
namespace FiveG.Ngap

/-! ## Warning messages -/

/-- What a WRITE-REPLACE WARNING REQUEST says of the broadcast. `warningType`: it has the Warning Type IE, and thus a Primary Notification; `contents`: it has the Data Coding Scheme and the Warning Message Contents IEs, and thus a secondary notification.
From: 38.413 8.9.1.2, 38.413 8.9.1.4 -/
structure WarningRequest where
  concurrent : Bool
  repetition : Nat
  number : Nat
  warningType : Bool
  contents : Bool
deriving DecidableEq

/-- The case in which the text has the secondary notification, or with the Concurrent Warning Message Indicator IE the warning message, not broadcast: no broadcast is requested without that IE, or the Repetition Period is 0 and the number of broadcasts is not 1. -/
def WarningRequest.barred (r : WarningRequest) : Bool := (!r.concurrent && r.number == 0) || (r.repetition == 0 && r.number != 1)
/-- The case that the text leaves open: with the Concurrent Warning Message Indicator IE and a Repetition Period of 0, the warning message is not to be broadcast, but its Primary Notification is, irrespective of the Repetition Period. -/
def WarningRequest.unsettled (r : WarningRequest) : Bool := r.barred && r.concurrent && r.warningType
def requestOf (l : List Ie) : WarningRequest := ⟨has l "Concurrent Warning Message Indicator", (numberIn l "Repetition Period").getD 1, (numberIn l "Number of Broadcasts Requested").getD 1, has l "Warning Type", has l "Data Coding Scheme" && has l "Warning Message Contents"⟩

/-- The warning messages broadcast in one area, by their Message Identifier and Serial Number, before a WRITE-REPLACE WARNING REQUEST for the warning message `received` and after it. `asked`: the area is in the Warning Area List IE, or this IE is absent, which means all the cells of the NG-RAN node.
From: 38.413 8.9.1.2, 38.413 8.9.1.4 -/
structure WarningBroadcast where
  request : WarningRequest
  received : Nat × Nat
  asked : Bool
  before : List (Nat × Nat)
  after_ : List (Nat × Nat)
deriving DecidableEq

/-- In each area asked for, or in all cells if there is no Warning Area List IE: a warning message already broadcast there starts nothing new and replaces nothing. A new one is broadcast; with the Concurrent Warning Message Indicator IE beside those that are ongoing, without it instead of them. It is not broadcast when it only has a secondary notification and this one is not to be broadcast.
Other areas keep what they had. -/
abbrev broadcastsTheWarning : Rule WarningBroadcast where
  sources := [⟨"38.413", "8.9.1.2"⟩, ⟨"38.413", "8.9.1.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.request.unsettled = false ∨ x.asked = false ∨ x.received ∈ x.before
  demands x := if x.asked = false ∨ x.received ∈ x.before then x.after_ = x.before
    else if x.request.barred = true ∧ x.request.warningType = false then x.received ∉ x.after_
    else if x.request.concurrent = true then (x.received :: x.before).all x.after_.contains = true ∧ x.after_.all (x.received :: x.before).contains = true
    else x.after_ = [x.received]
  respected := ⟨⟨true, 10, 0, false, true⟩, (2, 1), true, [(1, 1)], [(1, 1), (2, 1)]⟩
  broken := ⟨⟨false, 10, 5, false, true⟩, (2, 1), true, [(1, 1)], [(1, 1), (2, 1)]⟩
  respected_ok := by decide
  broken_ok := by decide
def warnings (a : Act) : List (Nat × Nat) := let rec pairs : List Nat → List (Nat × Nat) | i :: s :: r => (i, s) :: pairs r | _ => []; pairs a.numbers
def warningOf (l : List Ie) : Nat × Nat := ((numberIn l "Message Identifier").getD 0, (numberIn l "Serial Number").getD 0)
/-- This IE is somewhere inside, at most `depth` levels down. -/
def contains_ (i : Ie) : (depth : Nat) → List Ie → Bool
  | 0, _ => false
  | d + 1, l => l.any fun j => j == i || contains_ i d j.parts
/-- The area is in the Warning Area List IE, or there is none. -/
def asksFor (l : List Ie) (area : Ie) : Bool := !has l "Warning Area List" || contains_ area 6 (partsIn l "Warning Area List")
/-- For what is told of the warnings broadcast in an area: the last request, the area, what was broadcast before the request, if it was told, and what is now. -/
def Moment.broadcastAfter (m : Moment) (request other : String) : Option (SentMessage × Ie × List (Nat × Nat) × List (Nat × Nat)) := match m.telling "broadcasts warnings", m.was.sent request with
  | some (n, a), some q => if q.target != n || q.number < m.was.sentAt other then none else
      a.ies.head?.bind fun area => (m.was.told.find? fun (k, b) => b.what == "broadcasts warnings" && b.ies.head? == some area && k < q.number).map fun (_, b) => (q, area, warnings b, warnings a)
  | _, _ => none
def broadcastsTheWarning.watch : Watch broadcastsTheWarning where
  read := observe fun m => match m.broadcastAfter "WRITE-REPLACE WARNING REQUEST" "PWS CANCEL REQUEST" with
    | some (q, area, before, now) => [⟨requestOf q.message.ies, warningOf q.message.ies, asksFor q.message.ies area, before, now⟩]
    | none => []

/-- One part of a warning message, broadcast or not, where the warning message was not already being broadcast. "indefinitely": until requested otherwise.
From: 38.413 8.9.1.2, 38.413 8.9.1.4 -/
structure WarningPart where
  request : WarningRequest
  part : String
  done : Bool
deriving DecidableEq

/-- What the text asks for this part, if it asks for something. -/
def WarningRequest.expects (r : WarningRequest) (part : String) : Option Bool :=
  if part == "Primary Notification" then (if r.warningType && !r.unsettled then some true else none)
  else if part == "secondary notification" then (if r.barred then some false else if r.contents then some true else none)
  else if part == "indefinitely" then (if r.concurrent && r.number == 0 && r.repetition != 0 then some true else none)
  else none
/-- The Primary Notification is broadcast if there is a Warning Type IE, irrespective of the Repetition Period and the number of broadcasts. The warning message of the Data Coding Scheme and Warning Message Contents IEs is scheduled as these two say; it is not broadcast if the number is 0 without the Concurrent Warning Message Indicator IE, or if the Repetition Period is 0 and the number is not 1.
With the Concurrent Warning Message Indicator IE, the number 0 and another Repetition Period than 0, the broadcast goes on until it is asked to stop. -/
abbrev broadcastsEachPart : Rule WarningPart where
  sources := [⟨"38.413", "8.9.1.2"⟩, ⟨"38.413", "8.9.1.4"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := (x.request.expects x.part).isSome = true
  demands x := x.request.expects x.part = some x.done
  respected := ⟨⟨false, 0, 0, true, true⟩, "Primary Notification", true⟩
  broken := ⟨⟨false, 10, 0, false, true⟩, "secondary notification", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastsEachPart.watch : Watch broadcastsEachPart where
  read := observe fun m => match m.telling "broadcasts part of the warning", m.was.sent "WRITE-REPLACE WARNING REQUEST" with
    | some (n, a), some q => if q.target == n then [⟨requestOf q.message.ies, a.detail, a.yes⟩] else []
    | _, _ => []

/-- The warning messages broadcast in one area before a PWS CANCEL REQUEST and after it. `all`: the Cancel-All Warning Messages Indicator IE is there; `asked`: the area is in the Warning Area List IE, or this IE is absent.
From: 38.413 8.9.2.2 -/
structure WarningCancelled where
  all : Bool
  cancelled : Nat × Nat
  asked : Bool
  before : List (Nat × Nat)
  after_ : List (Nat × Nat)
deriving DecidableEq

/-- In each area asked for, or in all cells if there is no Warning Area List IE, the NG-RAN node stops and discards the warning message that the Message Identifier and the Serial Number identify, or with the Cancel-All Warning Messages Indicator IE all of them. The others go on. -/
abbrev cancelsTheWarning : Rule WarningCancelled where
  sources := [⟨"38.413", "8.9.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.after_ = if x.asked = false then x.before else if x.all = true then [] else x.before.filter (· != x.cancelled)
  respected := ⟨false, (1, 1), true, [(1, 1), (2, 1)], [(2, 1)]⟩
  broken := ⟨true, (1, 1), true, [(1, 1), (2, 1)], [(2, 1)]⟩
  respected_ok := by decide
  broken_ok := by decide
def cancelsTheWarning.watch : Watch cancelsTheWarning where
  read := observe fun m => match m.broadcastAfter "PWS CANCEL REQUEST" "WRITE-REPLACE WARNING REQUEST" with
    | some (q, area, before, now) => let l := q.message.ies; [⟨has l "Cancel-All Warning Messages Indicator", warningOf l, asksFor l area, before, now⟩]
    | none => []

/-- A PWS CANCEL RESPONSE. `stopped`: there is an area to report where an ongoing broadcast was stopped; `listed`: it has the Broadcast Cancelled Area List IE; `numbers`: each Number of Broadcasts IE in it; `all`: as in `WarningCancelled`.
From: 38.413 8.9.2.2 -/
structure CancelReport where
  all : Bool
  stopped : Bool
  listed : Bool
  numbers : List Nat
deriving DecidableEq

/-- The response has the Broadcast Cancelled Area List IE if there is an area to report where a broadcast was stopped, and only then: without it, the AMF considers that there was none. If all warning messages were to be cancelled, each Number of Broadcasts IE in it is 0. -/
abbrev reportsCancelledAreas : Rule CancelReport where
  sources := [⟨"38.413", "8.9.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.listed = x.stopped ∧ (x.all = true → ∀ n ∈ x.numbers, n = 0)
  respected := ⟨true, true, true, [0, 0]⟩
  broken := ⟨true, true, true, [3]⟩
  respected_ok := by decide
  broken_ok := by decide
/-- The numbers of the IEs with this name, at most `depth` levels down. -/
def numbersNamed (name : String) : (depth : Nat) → List Ie → List Nat
  | 0, _ => []
  | d + 1, l => l.flatMap fun i => (if i.name == name then i.number?.toList else []) ++ numbersNamed name d i.parts
def cancelledList : String := "Broadcast Cancelled Area List"
def reportsCancelledAreas.watch : Watch reportsCancelledAreas where
  read := observe fun m => match m.sending "PWS CANCEL RESPONSE", m.was.waiting "PWS CANCEL REQUEST" ["PWS CANCEL RESPONSE"] with
    | some r, some q => ((m.was.isSo q.number "there is an area to report where an ongoing broadcast was stopped").map fun b =>
        ⟨has q.message.ies "Cancel-All Warning Messages Indicator", b, has r.message.ies cancelledList, numbersNamed "Number of Broadcasts" 8 (partsIn r.message.ies cancelledList)⟩).toList
    | _, _ => []

/-- An area of the Warning Area List IE of a PWS CANCEL REQUEST, once the response came. `listed`: it is in the Broadcast Cancelled Area List IE; `considered`: the AMF considers that the NG-RAN node had no ongoing broadcast to stop there for the warning message.
From: 38.413 8.9.2.2 -/
structure AreaConsidered where
  listed : Bool
  considered : Bool
deriving DecidableEq

/-- The AMF considers that there was no ongoing broadcast to stop in an area that it asked for and that the response does not list. -/
abbrev considersMissingAreas : Rule AreaConsidered where
  sources := [⟨"38.413", "8.9.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.listed = false
  demands x := x.considered = true
  respected := ⟨false, true⟩
  broken := ⟨false, false⟩
  respected_ok := by decide
  broken_ok := by decide
def considersMissingAreas.watch : Watch considersMissingAreas where
  read := observe fun m => match m.telling "considers no broadcast", m.was.sent "PWS CANCEL REQUEST", m.was.sent "PWS CANCEL RESPONSE" with
    | some (n, a), some q, some r => if r.target != n || r.number < q.number then [] else
        (a.ies.head?.map fun area => (area, contains_ area 6 (partsIn q.message.ies "Warning Area List"))).toList.filterMap fun (area, asked) => if asked then some ⟨contains_ area 8 (partsIn r.message.ies cancelledList), a.yes⟩ else none
    | _, _, _ => []

/-! ## The messages that a failure calls for -/

/-- A message that a node has to send because of what happened, and whether it did when it had the time to.
From: 38.413 8.7.4.2.1, 38.413 8.7.4.2.2, 38.413 8.11.1.2, 38.413 8.11.3.2, 38.413 8.12.1.3 -/
structure MessageDue where
  occasion : String
  message : String
  sent : Bool
deriving DecidableEq

def lostReferences : String := "it has lost transaction reference information in a failure"
def handoverPrevents : String := "it is not able to start or stop the trace session due to an ongoing handover"
def sameReferences : String := "several Location Reporting Reference IDs have the same value"
def messagesDue : List (String × String) := [(lostReferences, resetNg), (handoverPrevents, "TRACE FAILURE INDICATION"), (sameReferences, "LOCATION REPORTING FAILURE INDICATION")]
/-- A node that lost some or all transaction reference information in a failure sends NG RESET: the AMF or the AIOTF to the NG-RAN node, the NG-RAN node to the AMF. An NG-RAN node that cannot start, or stop, a trace session because of an ongoing handover of the UE to another NG-RAN node sends TRACE FAILURE INDICATION; one that received a LOCATION REPORTING CONTROL with the same Location Reporting Reference ID several times, LOCATION REPORTING FAILURE INDICATION.
Their cause is in `givesAppropriateCause`. -/
abbrev sendsMessageDue : Rule MessageDue where
  sources := [⟨"38.413", "8.7.4.2.1"⟩, ⟨"38.413", "8.7.4.2.2"⟩, ⟨"38.413", "8.11.1.2"⟩, ⟨"38.413", "8.11.3.2"⟩, ⟨"38.413", "8.12.1.3"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := (x.occasion, x.message) ∈ messagesDue
  demands x := x.sent = true
  respected := ⟨lostReferences, resetNg, true⟩
  broken := ⟨handoverPrevents, "TRACE FAILURE INDICATION", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The Location Reporting Reference IDs of the areas of interest that a LOCATION REPORTING CONTROL gives: none for an event type for which this list is ignored. -/
def referencesAsked (l : List Ie) : List Nat := let t := partsIn l "Location Reporting Request Type"
  if (wordIn t "Event Type").any presenceTypes.contains then (itemsIn t "Area of Interest List").filterMap (numberIn · "Location Reporting Reference ID") else []
def repeated : List Nat → Bool
  | [] => false
  | a :: r => r.contains a || repeated r
def sendsMessageDue.watch : Watch sendsMessageDue where
  read := observe fun m => match m.telling "settled" with
    | none => []
    | some (n, _) =>
      let u := m.was
      let row (occasion message : String) (since : Nat) : MessageDue := ⟨occasion, message, (u.sent message).any fun s => since < s.number && s.source == n⟩
      let said (fact : String) := (u.act "is so" none none fact).filter (·.2.yes)
      let toAiotf := (m.node n).kind == "NG-RAN node" && (u.sent ngSetUp).any fun s => (m.node s.source).kind == "AIOTF"
      (match said lostReferences with | some (k, _) => if toAiotf then [] else [row lostReferences resetNg k] | none => []) ++
      (match said handoverPrevents, u.lastTo n [traceStart, "DEACTIVATE TRACE"] with | some (k, _), some s => if s.number < k then [row handoverPrevents "TRACE FAILURE INDICATION" s.number] else [] | _, _ => []) ++
      match u.lastTo n [locationControl] with
        | some s => if repeated (referencesAsked s.message.ies) then [row sameReferences "LOCATION REPORTING FAILURE INDICATION" s.number] else []
        | none => []

/-! ## Location reports -/

/-- A reason to send a LOCATION REPORT, after a LOCATION REPORTING CONTROL of this event type, and whether the NG-RAN node sent one when it had the time to. `trigger`: "request", "change of location", "change of PSCell" or "activation of Dual Connectivity"; `pscell`: the Additional Location Information IE is set to "Include PSCell"; `dual`: Dual Connectivity is activated.
From: 38.413 8.12.1.2 -/
structure ReportDue where
  eventType : String
  trigger : String
  pscell : Bool
  dual : Bool
  sent : Bool
deriving DecidableEq

def cellTypes : List String := ["change of serving cell", "change of serving cell and UE presence in the area of interest"]
/-- Asked to report directly, the NG-RAN node sends a report. Asked to report upon change of serving cell, it sends one immediately and whenever the location of the UE changes; with "Include PSCell" and Dual Connectivity activated, also whenever the PSCell changes; with "Include PSCell", also when Dual Connectivity becomes active. -/
abbrev reportsLocation : Rule ReportDue where
  sources := [⟨"38.413", "8.12.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := (x.eventType = "direct" ∧ x.trigger = "request") ∨ (x.eventType ∈ cellTypes ∧ (x.trigger ∈ ["request", "change of location"] ∨ (x.trigger = "change of PSCell" ∧ x.pscell = true ∧ x.dual = true) ∨ (x.trigger = "activation of Dual Connectivity" ∧ x.pscell = true)))
  demands x := x.sent = true
  respected := ⟨"change of serving cell", "change of PSCell", true, true, true⟩
  broken := ⟨"change of serving cell", "change of location", false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsLocation.watch : Watch reportsLocation where
  read := observe fun m => match m.telling "settled" with
    | none => []
    | some (n, _) => match m.was.lastTo n [locationControl] with
      | none => []
      | some q =>
        let u := m.was; let t := partsIn q.message.ies "Location Reporting Request Type"
        let row (trigger : String) (since : Nat) : ReportDue := ⟨(wordIn t "Event Type").getD "", trigger, has t "Additional Location Information", u.saysSo "Dual Connectivity is activated", since < u.sentAt "LOCATION REPORT"⟩
        let changed (trigger fact : String) := ((u.act "is so" none none fact).filter fun (k, a) => a.yes && q.number < k).toList.map fun (k, _) => row trigger k
        row "request" q.number :: changed "change of location" "the location of the UE has changed" ++ changed "change of PSCell" "the PSCell of the UE has changed" ++
          changed "activation of Dual Connectivity" "Dual Connectivity has just been activated"

/-- A LOCATION REPORT after a LOCATION REPORTING CONTROL that stops or cancels. `stopped`: its event type; `cancelled`: the Location Reporting Reference ID to be cancelled; `reported`: the event type that the report is for; `areas`: the Location Reporting Reference IDs whose UE presence it gives.
From: 38.413 8.12.1.2 -/
structure ReportAfterStop where
  stopped : String
  cancelled : List Nat
  reported : String
  areas : List Nat
deriving DecidableEq

def stopTypes : List String := ["stop change of serving cell", "stop UE presence in the area of interest", "cancel location reporting for the UE", "cancel the Aerial UE flight information reporting"]
/-- After a request to stop, the NG-RAN node no longer reports what is stopped: the change of serving cell, the presence of the UE in the area of interest with the reference to be cancelled, the location of the UE at all, or the flight information of the Aerial UE. -/
abbrev endsLocationReports : Rule ReportAfterStop where
  sources := [⟨"38.413", "8.12.1.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.stopped ∈ stopTypes
  demands x := if x.stopped = "stop change of serving cell" then x.reported ≠ "change of serving cell"
    else if x.stopped = "stop UE presence in the area of interest" then ∀ a ∈ x.areas, a ∉ x.cancelled
    else if x.stopped = "cancel location reporting for the UE" then x.reported = "report the Aerial UE flight information"
    else x.reported ≠ "report the Aerial UE flight information"
  respected := ⟨"stop UE presence in the area of interest", [1], "UE presence in the area of interest", [2]⟩
  broken := ⟨"cancel location reporting for the UE", [], "change of serving cell", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsLocationReports.watch : Watch endsLocationReports where
  read := observe fun m => match m.sending "LOCATION REPORT" with
    | none => []
    | some r => match m.was.lastTo r.source [locationControl] with
      | none => []
      | some q =>
        let t := partsIn q.message.ies "Location Reporting Request Type"; let type := (wordIn t "Event Type").getD ""
        if !stopTypes.contains type then [] else
        [⟨type, (numberIn t "Location Reporting Reference ID to be Cancelled").toList, (wordIn (partsIn r.message.ies "Location Reporting Request Type") "Event Type").getD "",
          (itemsIn r.message.ies "UE Presence in Area of Interest List").filterMap (numberIn · "Location Reporting Reference ID")⟩]

/-! ## Radio capability and timing synchronisation -/

/-- A UE RADIO CAPABILITY ID MAPPING RESPONSE to a request for the UE Radio Capability ID `asked`: `held`, the UE radio capability information that the AMF has for it; `given`: that of the response.
From: 38.413 8.14.3.2 -/
structure CapabilityMapped where
  asked : Ie
  held : Ie
  given : Option Ie
deriving DecidableEq

/-- The AMF provides the UE radio capability information mapped to the UE Radio Capability ID of the request. -/
abbrev providesMappedCapability : Rule CapabilityMapped where
  sources := [⟨"38.413", "8.14.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies _ := True
  demands x := x.given = some x.held
  respected := ⟨num "UE Radio Capability ID" 1, raw "UE Radio Capability" [1], some (raw "UE Radio Capability" [1])⟩
  broken := ⟨num "UE Radio Capability ID" 1, raw "UE Radio Capability" [1], some (raw "UE Radio Capability" [2])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def providesMappedCapability.watch : Watch providesMappedCapability where
  read := observe fun m => match m.sending "UE RADIO CAPABILITY ID MAPPING RESPONSE", m.was.sent "UE RADIO CAPABILITY ID MAPPING REQUEST", m.was.act "maps a UE Radio Capability ID" with
    | some r, some q, some (_, a) => match get q.message.ies "UE Radio Capability ID", a.ies with
      | some i, [j, c] => if i == j then [⟨i, c, get r.message.ies "UE Radio Capability"⟩] else []
      | _, _ => []
    | _, _, _ => []

/-- A TIMING SYNCHRONISATION STATUS REPORT for the TSCTSF that its Routing ID indicates. `asked`: the RAN TSS Request Type of the last request with this Routing ID, `none` without one.
From: 38.413 8.19.1.2, 38.413 8.19.2.2 -/
structure TssReport where
  asked : Option String
deriving DecidableEq

/-- The NG-RAN node reports to a TSCTSF for which the AMF started the reporting and did not stop it. -/
abbrev reportsOnceStarted : Rule TssReport where
  sources := [⟨"38.413", "8.19.1.2"⟩, ⟨"38.413", "8.19.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.asked = some "start"
  respected := ⟨some "start"⟩
  broken := ⟨some "stop"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsOnceStarted.watch : Watch reportsOnceStarted where
  read := observe fun m => match m.sending "TIMING SYNCHRONISATION STATUS REPORT" with
    | none => []
    | some r => let id := get r.message.ies "Routing ID"
      [⟨((m.was.sent "TIMING SYNCHRONISATION STATUS REQUEST").filter fun q => get q.message.ies "Routing ID" == id).bind fun q => wordIn q.message.ies "RAN TSS Request Type"⟩]

end FiveG.Ngap
