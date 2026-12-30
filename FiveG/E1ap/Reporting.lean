import FiveG.Aper

/-! RESOURCE STATUS UPDATE and DATA COLLECTION REQUEST of E1AP (37.483 9.2.1.22 and 9.2.1.23): what they contain, who sends them, and what their elements say. -/
namespace FiveG.E1ap
open Aper

/-- The two parts of a gNB-CU that E1 joins.
From: 37.483 3.1 -/
inductive E1Node where
  | cuCp
  | cuUp
deriving DecidableEq

/-- Offered and available capacity of the transport network. Offered is in kbps, available is a share of it from 0 to 100.
From: 37.483 9.3.1.72
Also: TNL Available Capacity Indicator -/
structure TnlCapacity where
  dlOffered : Number
  dlAvailable : Number
  ulOffered : Number
  ulAvailable : Number
deriving DecidableEq

def TnlCapacity.allowed (t : TnlCapacity) : Bool :=
  t.dlOffered.allowed 0 16777216 && t.dlAvailable.allowed 0 100 && t.ulOffered.allowed 0 16777216 && t.ulAvailable.allowed 0 100

/-- Offered throughput of the gNB-CU-UP in kbps, and what is available of it, from 0 to 100.
From: 37.483 9.3.1.73
Also: HW Capacity Indicator -/
structure HwCapacity where
  offered : Number
  available : Number
deriving DecidableEq

def HwCapacity.allowed (h : HwCapacity) : Bool := h.offered.allowed 1 16777216 && h.available.allowed 0 100

/-- The message RESOURCE STATUS UPDATE as received, before any check. An element that is not there is `none`.
From: 37.483 9.2.1.22, 37.483 9.4.4 -/
structure ResourceStatusUpdate where
  messageType : Criticality
  transactionId : Option (Field Number)
  cuCpMeasurementId : Option (Field Number)
  cuUpMeasurementId : Option (Field Number)
  tnlCapacity : Option (Field TnlCapacity)
  hwCapacity : Option (Field HwCapacity)
deriving DecidableEq

/-- What a DATA COLLECTION REQUEST asks for: to start or to stop.
From: 37.483 9.2.1.23, 37.483 9.4.5
Also: Registration Request for Data Collection -/
inductive Registration where
  | start
  | stop
  | added
deriving DecidableEq

/-- A reporting periodicity, in milliseconds, or a value added after the extension mark.
From: 37.483 9.2.1.23, 37.483 9.4.5
Also: Reporting Periodicity for Data Collection -/
inductive Periodicity where
  | ms (n : Nat)
  | added
deriving DecidableEq

/-- How long the performance of a UE is measured, in milliseconds from the setup of its bearer context.
From: 37.483 9.3.1.153
Also: UE Performance Collection Configuration -/
structure UePerformanceCollection where
  duration : Number
deriving DecidableEq

/-- The message DATA COLLECTION REQUEST as received, before any check. An element that is not there is `none`.
The report characteristics are the bits as they came, the first bit first, however many there are.
From: 37.483 9.2.1.23, 37.483 9.4.4 -/
structure DataCollectionRequest where
  messageType : Criticality
  transactionId : Option (Field Number)
  cuCpMeasurementId : Option (Field Number)
  cuUpMeasurementId : Option (Field Number)
  registration : Option (Field Registration)
  characteristics : Option (Field (List Bool))
  periodicity : Option (Field Periodicity)
  uePerformance : Option (Field UePerformanceCollection)
deriving DecidableEq

/-- The bit of this position is 1. The first bit has position 1. -/
def DataCollectionRequest.asksFor (r : DataCollectionRequest) (position : Nat) : Bool := ((content r.characteristics).getD []).getD (position - 1) false

/-! ## From the octets -/

def measurementId : Reader Number := extensible (oneOrTwoOctets 1 true)
def transactionId : Reader Number := extensible (oneOrTwoOctets 0 false)

def tnlCapacity : Reader TnlCapacity := do
  let more ← flag
  let box ← flag
  let a ← extensible (upToFourOctets 0)
  let b ← extensible (nat 7)
  let c ← extensible (upToFourOctets 0)
  let d ← extensible (nat 7)
  skipContainer box
  skipAdded more
  return ⟨a, b, c, d⟩

def hwCapacity : Reader HwCapacity := do
  let more ← flag
  let box ← flag
  let a ← extensible (upToFourOctets 1)
  let b ← extensible (nat 7)
  skipContainer box
  skipAdded more
  return ⟨a, b⟩

def registration : Reader Registration := do
  match ← enumerated 2 1 with
  | some 0 => return .start
  | some _ => return .stop
  | none => return .added

def periodicity : Reader Periodicity := do
  match ← enumerated 5 3 with
  | some i => return .ms ([500, 1000, 2000, 5000, 10000].getD i 0)
  | none => return .added

def uePerformance : Reader UePerformanceCollection := do
  let more ← flag
  let box ← flag
  let a ← extensible (oneOrTwoOctets 1 true)
  skipContainer box
  skipAdded more
  return ⟨a⟩

/-- Every bit of the element. -/
def allBits : Reader (List Bool) := fun s => some (s.left, ⟨[], s.read + s.left.length⟩)

def resourceStatusUpdate (p : Pdu) : Option ResourceStatusUpdate :=
  if p.is 23 .initiating then some ⟨p.criticality, p.get 57 transactionId, p.get 89 measurementId, p.get 90 measurementId, p.get 94 tnlCapacity, p.get 95 hwCapacity⟩ else none

def dataCollectionRequest (p : Pdu) : Option DataCollectionRequest :=
  if p.is 40 .initiating then some ⟨p.criticality, p.get 57 transactionId, p.get 89 measurementId, p.get 90 measurementId, p.get 223 registration, p.get 224 allBits,
    p.get 225 periodicity, p.get 237 uePerformance⟩ else none

/-- Each message of a capture that `f` recognises, with its number. -/
def messages {α : Type} (f : Pdu → Option α) (es : List Event) : List (Nat × α) := (steps ["e1ap"] es).filterMap fun s =>
  match s.what with
  | .message p => (f p).map (s.number, ·)
  | _ => none

/-- What `node` is towards `other`, as the E1 Setup between them shows: the procedure is started by the part it is named after. -/
def partOf (before : List Step) (node other : String) : Option E1Node :=
  before.findSome? fun s =>
    match s.message? node other, s.message? other node with
    | some p, _ => if p.is 3 .initiating then some .cuUp else if p.is 4 .initiating then some .cuCp else none
    | _, some p => if p.is 3 .initiating then some .cuCp else if p.is 4 .initiating then some .cuUp else none
    | _, _ => none

/-- The measurement identifiers that a gNB-CU-CP has allocated: those of its requests to start (RESOURCE STATUS REQUEST, DATA COLLECTION REQUEST), and those it noted. -/
def cuCpAllocated (l : List Step) (cp up : String) : List Number :=
  (l.filterMap fun s => (s.message? cp up).bind fun p =>
    if p.is 22 .initiating && content (p.get 91 registration) != some .stop || p.is 40 .initiating && content (p.get 223 registration) != some .stop
    then content (p.get 89 measurementId) else none)
  ++ (noted l cp "allocates gNB-CU-CP Measurement ID").map fun d => .inRange (Aper.toNat (ofOctets d))

/-- The measurement identifiers that a gNB-CU-UP has allocated: those of its answers to these requests, and those it noted. -/
def cuUpAllocated (l : List Step) (cp up : String) : List Number :=
  (l.filterMap fun s => (s.message? up cp).bind fun p =>
    if (p.code == 22 || p.code == 40) && p.outcome != .initiating then content (p.get 90 measurementId) else none)
  ++ (noted l up "allocates gNB-CU-UP Measurement ID").map fun d => .inRange (Aper.toNat (ofOctets d))

/-! ## RESOURCE STATUS UPDATE: the table -/

/-- An update with every element. -/
def fullUpdate : ResourceStatusUpdate where
  messageType := .ignore
  transactionId := some ⟨.reject, some (.inRange 7)⟩
  cuCpMeasurementId := some ⟨.reject, some (.inRange 1)⟩
  cuUpMeasurementId := some ⟨.ignore, some (.inRange 4095)⟩
  tnlCapacity := some ⟨.ignore, some ⟨.inRange 1000000, .inRange 60, .inRange 500000, .inRange 100⟩⟩
  hwCapacity := some ⟨.ignore, some ⟨.inRange 2000000, .inRange 0⟩⟩

/-- The rows marked M, but the Message Type, for which see `updateType`. -/
abbrev updateMandatory : Rule ResourceStatusUpdate where
  sources := [⟨"37.483", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-CU-UP"]
  applies _ := True
  demands m := m.transactionId.isSome ∧ m.cuCpMeasurementId.isSome ∧ m.cuUpMeasurementId.isSome
  respected := fullUpdate
  broken := { fullUpdate with cuUpMeasurementId := none }
  respected_ok := by decide
  broken_ok := by decide
def updateMandatory.watch : Watch updateMandatory where read := messages resourceStatusUpdate

abbrev updateMayGiveTnlCapacity : Rule ResourceStatusUpdate where
  sources := [⟨"37.483", "9.2.1.22"⟩]
  strength := .may
  actors := ["gNB-CU-UP"]
  applies _ := True
  demands m := m.tnlCapacity.isSome
  respected := fullUpdate
  broken := { fullUpdate with tnlCapacity := none }
  respected_ok := by decide
  broken_ok := by decide
def updateMayGiveTnlCapacity.watch : Watch updateMayGiveTnlCapacity where read := messages resourceStatusUpdate

abbrev updateMayGiveHwCapacity : Rule ResourceStatusUpdate where
  sources := [⟨"37.483", "9.2.1.22"⟩]
  strength := .may
  actors := ["gNB-CU-UP"]
  applies _ := True
  demands m := m.hwCapacity.isSome
  respected := fullUpdate
  broken := { fullUpdate with hwCapacity := none }
  respected_ok := by decide
  broken_ok := by decide
def updateMayGiveHwCapacity.watch : Watch updateMayGiveHwCapacity where read := messages resourceStatusUpdate

/-- The column "IE type and reference", with the elements it refers to. -/
abbrev updateTypes : Rule ResourceStatusUpdate where
  sources := [⟨"37.483", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-CU-UP"]
  applies _ := True
  demands m := isOk m.transactionId (·.allowed 0 255) ∧ isOk m.cuCpMeasurementId (·.allowed 1 4095) ∧ isOk m.cuUpMeasurementId (·.allowed 1 4095) ∧
    isOk m.tnlCapacity (·.allowed) ∧ isOk m.hwCapacity (·.allowed)
  respected := fullUpdate
  broken := { fullUpdate with cuCpMeasurementId := some ⟨.reject, some (.inRange 4096)⟩ }
  respected_ok := by decide
  broken_ok := by decide
def updateTypes.watch : Watch updateTypes where read := messages resourceStatusUpdate

/-- The column "Assigned Criticality". -/
abbrev updateCriticality : Rule ResourceStatusUpdate where
  sources := [⟨"37.483", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-CU-UP"]
  applies _ := True
  demands m := m.messageType = .ignore ∧ hasCriticality m.transactionId .reject ∧ hasCriticality m.cuCpMeasurementId .reject ∧
    hasCriticality m.cuUpMeasurementId .ignore ∧ hasCriticality m.tnlCapacity .ignore ∧ hasCriticality m.hwCapacity .ignore
  respected := fullUpdate
  broken := { fullUpdate with messageType := .reject }
  respected_ok := by decide
  broken_ok := by decide
def updateCriticality.watch : Watch updateCriticality where read := messages resourceStatusUpdate

/-- The row Message Type: procedure code 23, initiating message, is what says that a PDU is this message. -/
abbrev updateType : Rule Naming where
  sources := [⟨"37.483", "9.2.1.22"⟩, ⟨"37.483", "9.3.1.1"⟩]
  strength := .must
  actors := ["gNB-CU-UP"]
  applies x := x.name = "RESOURCE STATUS UPDATE"
  demands x := x.sent.any (·.is 23 .initiating) = true
  respected := ⟨"RESOURCE STATUS UPDATE", some ⟨.initiating, 23, .ignore, []⟩⟩
  broken := ⟨"RESOURCE STATUS UPDATE", some ⟨.initiating, 22, .ignore, []⟩⟩
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "A packet is known to be this message only by its Message Type: which message its sender meant is inside the sender."
def updateType.watch : Watch updateType where read := namings "RESOURCE STATUS UPDATE" "sends RESOURCE STATUS UPDATE"

/-! ## RESOURCE STATUS UPDATE: who sends it, and about what -/

/-- A RESOURCE STATUS UPDATE on its way, with what happened before on this interface.
`requested`: the gNB-CU-CP Measurement IDs under which the gNB-CU-CP requested measurements.
From: 37.483 9.2.1.22, 37.483 8.2.10.2 -/
structure StatusReport where
  sender : E1Node
  receiver : E1Node
  update : ResourceStatusUpdate
  requested : List Number
  allocatedByCuCp : List Number
  allocatedByCuUp : List Number
deriving DecidableEq

/-- Only where the E1 Setup was seen: then the parts are known, and every identifier given since. -/
def statusReports (es : List Event) : List (Nat × StatusReport) := (around [] (steps ["e1ap"] es)).filterMap fun (before, s, _) => do
  let p ← s.message? s.node s.to
  let m ← resourceStatusUpdate p
  let from_ ← partOf before s.node s.to
  let to ← partOf before s.to s.node
  let requested := before.filterMap fun b => (b.message? s.to s.node).bind fun q => if q.is 22 .initiating then content (q.get 89 measurementId) else none
  return (s.number, ⟨from_, to, m, requested, cuCpAllocated before s.to s.node, cuUpAllocated before s.to s.node⟩)

def goodReport : StatusReport := ⟨.cuUp, .cuCp, fullUpdate, [.inRange 1], [.inRange 1], [.inRange 4095]⟩

abbrev updateDirection : Rule StatusReport where
  sources := [⟨"37.483", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-CU-UP", "gNB-CU-CP"]
  applies _ := True
  demands r := r.sender = .cuUp ∧ r.receiver = .cuCp
  respected := goodReport
  broken := { goodReport with sender := .cuCp, receiver := .cuUp }
  respected_ok := by decide
  broken_ok := by decide
def updateDirection.watch : Watch updateDirection where read := statusReports

/-- "to report the results of the requested measurements" -/
abbrev updateReportsRequested : Rule StatusReport where
  sources := [⟨"37.483", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-CU-UP"]
  applies r := (content r.update.cuCpMeasurementId).isSome
  demands r := (content r.update.cuCpMeasurementId).any (r.requested.contains ·) = true
  respected := goodReport
  broken := { goodReport with requested := [] }
  respected_ok := by decide
  broken_ok := by decide
def updateReportsRequested.watch : Watch updateReportsRequested where read := statusReports

abbrev updateCuCpId : Rule StatusReport where
  sources := [⟨"37.483", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-CU-CP", "gNB-CU-UP"]
  applies r := (content r.update.cuCpMeasurementId).isSome
  demands r := (content r.update.cuCpMeasurementId).any (r.allocatedByCuCp.contains ·) = true
  respected := goodReport
  broken := { goodReport with allocatedByCuCp := [.inRange 2] }
  respected_ok := by decide
  broken_ok := by decide
def updateCuCpId.watch : Watch updateCuCpId where read := statusReports

abbrev updateCuUpId : Rule StatusReport where
  sources := [⟨"37.483", "9.2.1.22"⟩]
  strength := .must
  actors := ["gNB-CU-UP"]
  applies r := (content r.update.cuUpMeasurementId).isSome
  demands r := (content r.update.cuUpMeasurementId).any (r.allocatedByCuUp.contains ·) = true
  respected := goodReport
  broken := { goodReport with allocatedByCuUp := [.inRange 2] }
  respected_ok := by decide
  broken_ok := by decide
def updateCuUpId.watch : Watch updateCuUpId where read := statusReports

/-! ## DATA COLLECTION REQUEST: the table -/

/-- A request to start, with every element allowed there. Bits 1 and 3 are set. -/
def fullStart : DataCollectionRequest where
  messageType := .reject
  transactionId := some ⟨.reject, some (.inRange 8)⟩
  cuCpMeasurementId := some ⟨.reject, some (.inRange 2)⟩
  cuUpMeasurementId := none
  registration := some ⟨.reject, some .start⟩
  characteristics := some ⟨.reject, some ([true, false, true] ++ List.replicate 29 false)⟩
  periodicity := some ⟨.ignore, some (.ms 500)⟩
  uePerformance := some ⟨.ignore, some ⟨.inRange 5000⟩⟩

def fullStop : DataCollectionRequest :=
  { fullStart with cuUpMeasurementId := some ⟨.ignore, some (.inRange 9)⟩, registration := some ⟨.reject, some .stop⟩, characteristics := none }

/-- The rows marked M, but the Message Type, for which see `collectionType`. -/
abbrev collectionMandatory : Rule DataCollectionRequest where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies _ := True
  demands m := m.transactionId.isSome ∧ m.cuCpMeasurementId.isSome ∧ m.registration.isSome
  respected := fullStart
  broken := { fullStart with registration := none }
  respected_ok := by decide
  broken_ok := by decide
def collectionMandatory.watch : Watch collectionMandatory where read := messages dataCollectionRequest

/-- Condition ifRegistrationRequestforDataCollectionStop. -/
abbrev collectionStopNeedsCuUpId : Rule DataCollectionRequest where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies m := content m.registration = some .stop
  demands m := m.cuUpMeasurementId.isSome
  respected := fullStop
  broken := { fullStop with cuUpMeasurementId := none }
  respected_ok := by decide
  broken_ok := by decide
def collectionStopNeedsCuUpId.watch : Watch collectionStopNeedsCuUpId where read := messages dataCollectionRequest

/-- The letter C of the same row: when the condition is not satisfied the element is not included. E1AP takes the meaning of its Presence column from NGAP (37.483 9.1). -/
abbrev collectionCuUpIdOnlyToStop : Rule DataCollectionRequest where
  sources := [⟨"37.483", "9.2.1.23"⟩, ⟨"37.483", "9.1"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies m := content m.registration ≠ some .stop
  demands m := m.cuUpMeasurementId = none
  respected := fullStart
  broken := { fullStart with cuUpMeasurementId := some ⟨.ignore, some (.inRange 9)⟩ }
  respected_ok := by decide
  broken_ok := by decide
def collectionCuUpIdOnlyToStop.watch : Watch collectionCuUpIdOnlyToStop where read := messages dataCollectionRequest

/-- Condition ifRegistrationRequestforDataCollectionStart. -/
abbrev collectionStartNeedsCharacteristics : Rule DataCollectionRequest where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies m := content m.registration = some .start
  demands m := m.characteristics.isSome
  respected := fullStart
  broken := { fullStart with characteristics := none }
  respected_ok := by decide
  broken_ok := by decide
def collectionStartNeedsCharacteristics.watch : Watch collectionStartNeedsCharacteristics where read := messages dataCollectionRequest

/-- The letter C of the same row: when the condition is not satisfied the element is not included. E1AP takes the meaning of its Presence column from NGAP (37.483 9.1). -/
abbrev collectionCharacteristicsOnlyToStart : Rule DataCollectionRequest where
  sources := [⟨"37.483", "9.2.1.23"⟩, ⟨"37.483", "9.1"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies m := content m.registration ≠ some .start
  demands m := m.characteristics = none
  respected := fullStop
  broken := { fullStop with characteristics := fullStart.characteristics }
  respected_ok := by decide
  broken_ok := by decide
def collectionCharacteristicsOnlyToStart.watch : Watch collectionCharacteristicsOnlyToStart where read := messages dataCollectionRequest

abbrev collectionMayGivePeriodicity : Rule DataCollectionRequest where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .may
  actors := ["gNB-CU-CP"]
  applies _ := True
  demands m := m.periodicity.isSome
  respected := fullStart
  broken := { fullStart with periodicity := none }
  respected_ok := by decide
  broken_ok := by decide
def collectionMayGivePeriodicity.watch : Watch collectionMayGivePeriodicity where read := messages dataCollectionRequest

abbrev collectionMayConfigureUePerformance : Rule DataCollectionRequest where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .may
  actors := ["gNB-CU-CP"]
  applies _ := True
  demands m := m.uePerformance.isSome
  respected := fullStart
  broken := { fullStart with uePerformance := none }
  respected_ok := by decide
  broken_ok := by decide
def collectionMayConfigureUePerformance.watch : Watch collectionMayConfigureUePerformance where read := messages dataCollectionRequest

/-- The column "IE type and reference", with the elements it refers to. `Registration` holds the values of the table and no other. -/
abbrev collectionTypes : Rule DataCollectionRequest where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies _ := True
  demands m := isOk m.transactionId (·.allowed 0 255) ∧ isOk m.cuCpMeasurementId (·.allowed 1 4095) ∧ isOk m.cuUpMeasurementId (·.allowed 1 4095) ∧
    isOk m.registration (fun _ => true) ∧ isOk m.characteristics (·.length == 32) ∧
    isOk m.periodicity ([.ms 500, .ms 1000, .ms 2000, .ms 5000, .ms 10000, .added].contains ·) ∧ isOk m.uePerformance (·.duration.allowed 1 5000)
  respected := fullStart
  broken := { fullStart with characteristics := some ⟨.reject, some [true, false, true]⟩ }
  respected_ok := by decide
  broken_ok := by decide
def collectionTypes.watch : Watch collectionTypes where read := messages dataCollectionRequest

/-- The column "Assigned Criticality". -/
abbrev collectionCriticality : Rule DataCollectionRequest where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies _ := True
  demands m := m.messageType = .reject ∧ hasCriticality m.transactionId .reject ∧ hasCriticality m.cuCpMeasurementId .reject ∧
    hasCriticality m.cuUpMeasurementId .ignore ∧ hasCriticality m.registration .reject ∧ hasCriticality m.characteristics .reject ∧
    hasCriticality m.periodicity .ignore ∧ hasCriticality m.uePerformance .ignore
  respected := fullStart
  broken := { fullStart with messageType := .ignore }
  respected_ok := by decide
  broken_ok := by decide
def collectionCriticality.watch : Watch collectionCriticality where read := messages dataCollectionRequest

/-- The row Message Type: procedure code 40, initiating message, is what says that a PDU is this message. -/
abbrev collectionType : Rule Naming where
  sources := [⟨"37.483", "9.2.1.23"⟩, ⟨"37.483", "9.3.1.1"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies x := x.name = "DATA COLLECTION REQUEST"
  demands x := x.sent.any (·.is 40 .initiating) = true
  respected := ⟨"DATA COLLECTION REQUEST", some ⟨.initiating, 40, .reject, []⟩⟩
  broken := ⟨"DATA COLLECTION REQUEST", some ⟨.initiating, 41, .reject, []⟩⟩
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "A packet is known to be this message only by its Message Type: which message its sender meant is inside the sender."
def collectionType.watch : Watch collectionType where read := namings "DATA COLLECTION REQUEST" "sends DATA COLLECTION REQUEST"

theorem stopApart : Apart collectionStopNeedsCuUpId collectionCuUpIdOnlyToStop := ⟨fun _ h k => k h⟩
theorem startApart : Apart collectionStartNeedsCharacteristics collectionCharacteristicsOnlyToStart := ⟨fun _ h k => k h⟩
theorem startStopApart : Apart collectionStopNeedsCuUpId collectionStartNeedsCharacteristics := ⟨fun _ h k => by simp_all⟩

/-- A value of the registration request added later is neither start nor stop: both conditional elements are then left out. -/
def neitherAgree : Agree collectionCuUpIdOnlyToStop collectionCharacteristicsOnlyToStart where
  situation := { fullStart with registration := some ⟨.reject, some .added⟩, characteristics := none }
  ok := by decide

/-! ## DATA COLLECTION REQUEST: who sends it, and what the gNB-CU-UP reads in it -/

/-- What a gNB-CU-CP wants when it sends a message.
From: 37.483 9.2.1.23, 37.483 8.2.11.2 -/
inductive CollectionAim where
  | startReporting
  | stopReporting
  | other
deriving DecidableEq

/-- A DATA COLLECTION REQUEST on its way, with the identifiers allocated so far (its own included when it starts a collection), and what the gNB-CU-UP does with it.
`takenAsRequested`: the positions of the bitmap that the gNB-CU-UP takes as objects it is requested to report.
`averagesOverPeriodicity`: it supports the use of the periodicity as averaging window.
`windows`: for each object, by its position, the length of its averaging window in ms.
`reportsEvery`: the time between its reports in ms, if there are several.
From: 37.483 9.2.1.23, 37.483 8.2.11.2 -/
structure Collection where
  sender : E1Node
  receiver : E1Node
  request : DataCollectionRequest
  aim : CollectionAim
  allocatedByCuCp : List Number
  allocatedByCuUp : List Number
  takenAsRequested : List Nat
  averagesOverPeriodicity : Bool
  windows : List (Nat × Nat)
  reportsEvery : Option Nat
deriving DecidableEq

/-- Notes of a node about one collection: their data start with the gNB-CU-CP Measurement ID on two octets, left out here. -/
def about (l : List Step) (node what : String) (id : Option Number) : List (List Nat) := (noted l node what).filterMap fun d =>
  if some (.inRange (Aper.toNat (ofOctets (d.take 2)))) == id then some ((d.drop 2).map (·.toNat)) else none

/-- What a rule needs to know of a collection before it is judged. A capture that says nothing about it is not a proof that nothing happened.
From: none, a choice of what to look at in a capture -/
inductive CollectionView where
  | sending
  | aim
  | reading
  | averaging
  | reports
deriving DecidableEq

/-- Only where the E1 Setup was seen: then the parts are known, and every identifier given since.
What the gNB-CU-UP does is judged at its first event after the request. The time between reports is rounded to 100 ms, because a capture is not exact and every periodicity is a multiple of it. -/
def collections (view : CollectionView) (es : List Event) : List (Nat × Collection) := (around [] (steps ["e1ap"] es)).filterMap fun (before, s, rest) => do
  let p ← s.message? s.node s.to
  let m ← dataCollectionRequest p
  let from_ ← partOf before s.node s.to
  let to ← partOf before s.to s.node
  let id := content m.cuCpMeasurementId
  let after := rest.takeWhile fun a => !(((a.message? s.node s.to).bind dataCollectionRequest).any fun n => content n.cuCpMeasurementId == id)
  let aims := before.findSome? fun b =>
    if !(about [b] s.node "aims to start information reporting" id).isEmpty then some CollectionAim.startReporting
    else if !(about [b] s.node "aims to stop information reporting" id).isEmpty then some .stopReporting
    else if !(about [b] s.node "aims at something else" id).isEmpty then some .other
    else none
  let taken := about after s.to "takes as requested" id
  let supports := !(noted (before ++ after) s.to "supports averaging over the reporting periodicity").isEmpty
  let windows := (about after s.to "averages" id).filterMap fun | [o, hi, lo] => some (o, hi * 256 + lo) | _ => none
  let times := after.filterMap fun a => (a.message? s.to s.node).bind fun q => if q.is 41 .initiating && content (q.get 89 measurementId) == id then some a.time else none
  let every := match times with | a :: b :: _ => some ((b - a + 50000) / 100000 * 100) | _ => none
  let known := match view with
    | .sending => true
    | .aim => aims.isSome
    | .reading => !taken.isEmpty
    | .averaging => supports && !taken.isEmpty
    | .reports => every.isSome
  let judged := if view == .sending || view == .aim then s.number else ((after.find? (·.node == s.to)).map (·.number)).getD s.number
  if known then
    return (judged, ⟨from_, to, m, aims.getD .other, cuCpAllocated (s :: before) s.node s.to, cuUpAllocated before s.node s.to, taken.flatten, supports, windows, every⟩)
  else none

/-- Bits 1, 3 and 4 are set: the last one means nothing. -/
def goodCollection : Collection where
  sender := .cuCp
  receiver := .cuUp
  request := { fullStart with characteristics := some ⟨.reject, some ([true, false, true, true] ++ List.replicate 28 false)⟩ }
  aim := .startReporting
  allocatedByCuCp := [.inRange 2]
  allocatedByCuUp := []
  takenAsRequested := [1, 3]
  averagesOverPeriodicity := true
  windows := [(1, 500), (3, 500)]
  reportsEvery := some 500

def goodCollectionStop : Collection :=
  { goodCollection with request := fullStop, aim := .stopReporting, allocatedByCuUp := [.inRange 9], takenAsRequested := [], windows := [], reportsEvery := none }

abbrev collectionDirection : Rule Collection where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-CP", "gNB-CU-UP"]
  applies _ := True
  demands c := c.sender = .cuCp ∧ c.receiver = .cuUp
  respected := goodCollection
  broken := { goodCollection with sender := .cuUp, receiver := .cuCp }
  respected_ok := by decide
  broken_ok := by decide
def collectionDirection.watch : Watch collectionDirection where read := collections .sending

/-- "to initiate the requested information reporting". A request to stop is the exception: 8.2.11.2 says that the same message is sent to stop the reporting. -/
abbrev collectionStartsReporting : Rule Collection where
  sources := [⟨"37.483", "9.2.1.23"⟩, ⟨"37.483", "8.2.11.2"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies c := content c.request.registration ≠ some .stop
  demands c := c.aim = .startReporting
  respected := goodCollection
  broken := { goodCollection with aim := .other }
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "What the gNB-CU-CP wants is inside it. A packet shows only what it asks."
def collectionStartsReporting.watch : Watch collectionStartsReporting where read := collections .aim

abbrev collectionCuCpId : Rule Collection where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-CP"]
  applies c := (content c.request.cuCpMeasurementId).isSome
  demands c := (content c.request.cuCpMeasurementId).any (c.allocatedByCuCp.contains ·) = true
  respected := goodCollection
  broken := { goodCollectionStop with allocatedByCuCp := [.inRange 3] }
  respected_ok := by decide
  broken_ok := by decide
def collectionCuCpId.watch : Watch collectionCuCpId where read := collections .sending

abbrev collectionCuUpId : Rule Collection where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-UP", "gNB-CU-CP"]
  applies c := (content c.request.cuUpMeasurementId).isSome
  demands c := (content c.request.cuUpMeasurementId).any (c.allocatedByCuUp.contains ·) = true
  respected := goodCollectionStop
  broken := { goodCollectionStop with allocatedByCuUp := [.inRange 3] }
  respected_ok := by decide
  broken_ok := by decide
def collectionCuUpId.watch : Watch collectionCuUpId where read := collections .sending

/-- Position 1 is Average Packet Delay, 2 Average Packet Drop DL, 3 Average Packet Loss UL: the gNB-CU-UP is requested to report each of them when, and only when, its bit is 1. -/
abbrev collectionBitmap : Rule Collection where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-UP", "gNB-CU-CP"]
  applies c := (content c.request.characteristics).isSome
  demands c := ∀ position ∈ [1, 2, 3], c.takenAsRequested.contains position = c.request.asksFor position
  respected := goodCollection
  broken := { goodCollection with takenAsRequested := [2, 3] }
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "What the gNB-CU-UP takes as requested is inside it. Its reports show only what it admitted and could measure."
def collectionBitmap.watch : Watch collectionBitmap where read := collections .reading

/-- "Other bits are ignored by the gNB-CU-UP." -/
abbrev collectionOtherBits : Rule Collection where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-UP"]
  applies c := ∃ position ∈ (List.range 33).drop 4, c.request.asksFor position
  demands c := ∀ position ∈ c.takenAsRequested, position ≤ 3
  respected := goodCollection
  broken := { goodCollection with takenAsRequested := [1, 3, 4] }
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "What the gNB-CU-UP takes as requested is inside it, and no report exists for a bit without a meaning."
def collectionOtherBits.watch : Watch collectionOtherBits where read := collections .reading

/-- "Periodicity that can be used for reporting of requested objects." -/
abbrev collectionReportsPeriodically : Rule Collection where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .may
  actors := ["gNB-CU-UP"]
  applies c := ∃ n ∈ [500, 1000, 2000, 5000, 10000], content c.request.periodicity = some (.ms n)
  demands c := content c.request.periodicity = c.reportsEvery.map .ms
  respected := goodCollection
  broken := { goodCollection with reportsEvery := some 1000 }
  respected_ok := by decide
  broken_ok := by decide
def collectionReportsPeriodically.watch : Watch collectionReportsPeriodically where read := collections .reports

/-- "Also used as the averaging window length for all objects if supported." -/
abbrev collectionAveragingWindow : Rule Collection where
  sources := [⟨"37.483", "9.2.1.23"⟩]
  strength := .must
  actors := ["gNB-CU-UP"]
  applies c := c.averagesOverPeriodicity = true ∧ ∃ n ∈ [500, 1000, 2000, 5000, 10000], content c.request.periodicity = some (.ms n)
  demands c := (∀ o ∈ c.takenAsRequested, ∃ w ∈ c.windows, w.1 = o) ∧ ∀ w ∈ c.windows, content c.request.periodicity = some (.ms w.2)
  respected := goodCollection
  broken := { goodCollection with windows := [(1, 500), (3, 1000)] }
  respected_ok := by decide
  broken_ok := by decide
  unobservable := "Over what time the gNB-CU-UP averages is inside it: a report gives an average, not its window."
def collectionAveragingWindow.watch : Watch collectionAveragingWindow where read := collections .averaging

/-- A request to start that names a gNB-CU-UP Measurement ID all the same. `collectionCuUpIdOnlyToStop` refuses it, but the rules on what the elements mean still agree about it. -/
def startWithCuUpId : Collection :=
  { goodCollection with request := { goodCollection.request with cuUpMeasurementId := some ⟨.ignore, some (.inRange 9)⟩ }, allocatedByCuUp := [.inRange 9] }

def cuUpIdBitmapAgree : Agree collectionCuUpId collectionBitmap where
  situation := startWithCuUpId
  ok := by decide
def cuUpIdOtherBitsAgree : Agree collectionCuUpId collectionOtherBits where
  situation := startWithCuUpId
  ok := by decide
def cuUpIdPeriodicityAgree : Agree collectionCuUpId collectionReportsPeriodically where
  situation := startWithCuUpId
  ok := by decide
def cuUpIdStartsAgree : Agree collectionCuUpId collectionStartsReporting where
  situation := startWithCuUpId
  ok := by decide

end FiveG.E1ap
