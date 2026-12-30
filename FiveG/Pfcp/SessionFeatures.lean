import FiveG.Pfcp.DataForwarding
import FiveG.Pfcp.ControlInformation

/-! What the CP function may provision for a PFCP session, and what the UP function does with it: user plane inactivity, traces and UE level measurements, framed routes, and pre-defined PDRs (29.244 5.11, 5.15, 5.15A, 5.16, 5.19). That the inactivity is reported is in `SessionProcedures.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## User plane inactivity -/

/-- A request to establish or modify a PFCP session, and the User Plane Inactivity Timer in it, in seconds. `modification`: it modifies one. `had`: the session has a timer already. `newSliceTimer`: the slice specific inactivity timer of the PDU session was updated to this.
From: 29.244 5.11.2 -/
structure InactivityTimerSent where
  modification : Bool
  timer : Option Nat
  had : Bool := false
  newSliceTimer : Option Nat := none
deriving DecidableEq
def inactivityTimersSent (s : PfcpStep) : List InactivityTimerSent := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else
    let modifies := m.message.is .sessionModificationRequest
    [⟨modifies, (m.message.element 117).map fun o => number (o.take 4), (s.before.contentFor m).any fun c => (c.own.first 117).isSome, if modifies then (s.before.node m.source).sliceTimer else none⟩]
  | _ => []

/-- The CP function may ask the UP function to detect and report that a PFCP session receives no user plane packets, with a User Plane Inactivity Timer in the request that establishes or modifies the session. -/
abbrev inactivityMayBeWatched : Rule InactivityTimerSent where
  sources := [⟨"29.244", "5.11.2"⟩, ⟨"29.244", "5.34.2.3"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.had = false
  demands x := x.timer.isSome = true
  respected := ⟨false, some 60, false, none⟩
  broken := ⟨false, none, false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityMayBeWatched.watch : Watch inactivityMayBeWatched where read := observe inactivityTimersSent

/-- The CP function may update the User Plane Inactivity Timer in later PFCP Session Modification Requests. -/
abbrev inactivityTimerMayBeUpdated : Rule InactivityTimerSent where
  sources := [⟨"29.244", "5.11.2"⟩, ⟨"29.244", "5.34.2.3"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.had = true ∧ x.modification = true
  demands x := x.timer.isSome = true
  respected := ⟨true, some 120, true, some 120⟩
  broken := ⟨true, none, true, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityTimerMayBeUpdated.watch : Watch inactivityTimerMayBeUpdated where read := observe inactivityTimersSent

/-- When the slice specific inactivity timer of a PDU session is updated at the SMF, the SMF gives the new timer to the UPF. -/
abbrev newSliceTimerIsPassedOn : Rule InactivityTimerSent where
  sources := [⟨"29.244", "5.11.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.newSliceTimer.isSome = true
  demands x := x.timer = x.newSliceTimer
  respected := ⟨true, some 120, true, some 120⟩
  broken := ⟨true, none, true, some 120⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSliceTimerIsPassedOn.watch : Watch newSliceTimerIsPassedOn where read := observe inactivityTimersSent

/-- A PFCP Session Report Request with the User Plane Inactivity Report. `timer`: the one provisioned, in seconds; 0 when there is none. `told`: such a report was sent since this timer was provisioned. `idle`: for how long no packet came, when known.
From: 29.244 5.11.2 -/
structure InactivityReported where
  timer : Nat
  told : Bool := false
  idle : Option Nat := none
deriving DecidableEq
def inactivitiesReported (s : PfcpStep) : List InactivityReported := match s.happens with
  | .passes m _ => if m.message.is .sessionReportRequest && m.message.all.bit 39 4 then ((s.before.contentFor m).map fun c => ⟨inactivityTimer c.own, c.inactivityTold, c.idle⟩).toList else []
  | _ => []

/-- The UP function reports the inactivity of a session when it lasts longer than the timer provisioned, which is not zero. After the report it stops watching, as if no timer had been provisioned, until a new one comes. -/
abbrev inactivityIsReportedOnlyWhenWatched : Rule InactivityReported where
  sources := [⟨"29.244", "5.11.2"⟩, ⟨"29.244", "5.34.2.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.timer ≠ 0 ∧ x.told = false ∧ ∀ t ∈ x.idle, x.timer < t
  respected := ⟨60, false, some 75⟩
  broken := ⟨60, true, some 90⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityIsReportedOnlyWhenWatched.watch : Watch inactivityIsReportedOnlyWhenWatched where read := observe inactivitiesReported

/-- What a UP function does with user plane packets after it has sent a User Plane Inactivity Report. `processed`: it processes them by the rules of the session.
From: 29.244 5.11.2 -/
structure AfterInactivity where
  processed : Bool
deriving DecidableEq
def afterInactivities (s : PfcpStep) : List AfterInactivity := match s.happens with
  | .acts _ (.did .keepsForwarding b) => [⟨b⟩]
  | _ => []

/-- After the User Plane Inactivity Report, the UP function continues to process the user plane packets by the rules provisioned for the session, until the CP function instructs it otherwise. -/
abbrev packetsAreProcessedAfterTheReport : Rule AfterInactivity where
  sources := [⟨"29.244", "5.11.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.processed = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetsAreProcessedAfterTheReport.watch : Watch packetsAreProcessedAfterTheReport where read := observe afterInactivities

/-- A request that creates or updates URRs. `announced`: the UP function announced the UPIDP feature. `watches`: for each URR with a User Plane Inactivity Timer that is not zero, whether a PDR is associated with it.
From: 29.244 5.11.3 -/
structure InactivityPerPdr where
  announced : Bool
  watches : List Bool
deriving DecidableEq
def inactivitiesPerPdr (s : PfcpStep) : List InactivityPerPdr := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else match s.before.upAnnounces m.source m.target .inactivityPerPdr with
    | none => []
    | some b =>
      let l := m.message.all
      let named := (rulesBy (·.create) l ++ rulesBy (·.update) l).filter (·.kind == 6)
      if named.isEmpty then [] else
      let rules := ((s.before.contentFor m).map fun c => rulesAfter c.rules l).getD (rulesBy (·.create) l)
      [⟨b, (named.filter fun u => inactivityTimer u.elements != 0).map fun u => rules.any fun r => r.kind == 1 && (r.elements.contents 81).any (number · == u.id)⟩]
  | _ => []

/-- The CP function asks to detect the inactivity of PDRs only if the UPIDP feature is supported, and does it with a URR that has the User Plane Inactivity Timer and that is associated with the PDRs. -/
abbrev inactivityPerPdrNeedsTheFeature : Rule InactivityPerPdr where
  sources := [⟨"29.244", "5.11.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.watches ≠ []
  demands x := x.announced = true ∧ ∀ b ∈ x.watches, b = true
  respected := ⟨true, [true]⟩
  broken := ⟨false, [true]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityPerPdrNeedsTheFeature.watch : Watch inactivityPerPdrNeedsTheFeature where read := observe inactivitiesPerPdr

/-- When both functions support the UPIDP feature, the CP function may ask the UP function to detect and report that one or more PDRs receive no user plane packets. -/
abbrev inactivityPerPdrMayBeWatched : Rule InactivityPerPdr where
  sources := [⟨"29.244", "5.11.3"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.announced = true
  demands x := x.watches ≠ []
  respected := ⟨true, [true]⟩
  broken := ⟨true, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivityPerPdrMayBeWatched.watch : Watch inactivityPerPdrMayBeWatched where read := observe inactivitiesPerPdr

/-! ## Traces and UE level measurements -/

/-- A Trace Information. `events`, `interfaces`: the lengths of the Triggering Events and of the List of Interfaces; `collector`: the one of the IP address of the Trace Collection Entity.
From: 29.244 5.15A.2, 29.244 8.2.108 -/
structure TraceSeen where
  events : Nat
  interfaces : Nat
  collector : Nat
deriving DecidableEq
def readTrace (o : Octets) : TraceSeen :=
  let at' (l : Octets) := (l.getD 0 0).toNat
  let a := o.drop 6; let b := a.drop (2 + at' a); let c := b.drop (1 + at' b)
  ⟨at' a, at' b, min (at' c) (c.length - 1)⟩
/-- A UE Level Measurements Configuration: the Job Type, the Measurement Types, and the Time Period in seconds.
From: 29.244 5.15A.2, 29.244 8.2.245 -/
structure MeasurementConfig where
  job : Nat
  types : List Nat
  period : Nat
deriving DecidableEq
def readConfig (o : Octets) : MeasurementConfig := let k := (o.getD 1 0).toNat; ⟨(o.getD 0 0).toNat, ((o.drop 2).take k).map (·.toNat), number ((o.drop (2 + k)).take 3)⟩
/-- Differs: FiveG.Gtpu.echoRequestType, FiveG.Nas.smsData, the same number means something else -/
def measurementsOnly : Nat := 1
/-- Differs: FiveG.Gtpu.echoResponseType, FiveG.Nas.locationData, the same number means something else -/
def traceAndMeasurements : Nat := 2

/-- What a request to establish or modify a PFCP session says of traces and UE level measurements. `trace`, `config`: the Trace Information and the UE Level Measurements Configuration, when they are there and not of null length; `traceEnds`, `configEnds`: they have a null length. `traces`, `configs`: how many there are. `collectorUri`: the Trace Collection Entity URI is there.
`tracing`, `measuring`: what the session had before. `traceAnnounced`, `measurementsAnnounced`: the UP function announced TRACE, ULM.
From: 29.244 5.15, 29.244 5.15A.2, 29.244 5.15A.3 -/
structure TraceRequest where
  modification : Bool := true
  trace : Option TraceSeen := none
  config : Option MeasurementConfig := none
  traceEnds : Bool := false
  configEnds : Bool := false
  traces : Nat := 0
  configs : Nat := 0
  collectorUri : Bool := false
  tracing : Bool := false
  measuring : Bool := false
  traceAnnounced : Bool := false
  measurementsAnnounced : Bool := false
deriving DecidableEq
def traceRequests (s : PfcpStep) : List TraceRequest := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else match s.before.upAnnounces m.source m.target .trace, s.before.upAnnounces m.source m.target .ueMeasurements with
    | some t, some u =>
      let l := m.message.all; let own : Elements := ((s.before.contentFor m).map (·.own)).getD []
      let had := (own.first 353).map readConfig
      let some' (k : Nat) := (l.first k).filter fun o => !o.isEmpty
      let ends (k : Nat) := (l.first k).any (·.isEmpty)
      [⟨m.message.is .sessionModificationRequest, (some' 152).map readTrace, (some' 353).map readConfig, ends 152, ends 353, (l.contents 152).length, (l.contents 353).length, (l.first 352).isSome
        , (own.first 152).isSome && had.all (·.job != measurementsOnly), had.isSome, t, u⟩]
    | _, _ => []
  | _ => []

/-- The CP function activates a trace only if the UP function announced TRACE, UE level measurements only if it announced ULM, and both together only if it announced both. The UE Level Measurements Configuration comes with the Trace Information, and its Job Type says "5GC UE Level Measurements only" or "Trace and 5GC UE Level Measurements". -/
abbrev tracesNeedTheirFeatures : Rule TraceRequest where
  sources := [⟨"29.244", "5.15"⟩, ⟨"29.244", "5.15A.2"⟩, ⟨"29.244", "5.15A.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.trace.isSome = true ∨ x.config.isSome = true
  demands x := (x.config = none → x.traceAnnounced = true) ∧ ∀ c ∈ x.config, x.trace.isSome = true ∧ x.measurementsAnnounced = true ∧ (c.job = measurementsOnly ∨ c.job = traceAndMeasurements ∧ x.traceAnnounced = true)
  respected := { trace := some ⟨0, 0, 4⟩, config := some ⟨1, [1, 2], 60⟩, traces := 1, configs := 1, collectorUri := true, tracing := true, measuring := true, traceAnnounced := true, measurementsAnnounced := true }
  broken := { trace := some ⟨1, 1, 4⟩, traces := 1, measurementsAnnounced := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tracesNeedTheirFeatures.watch : Watch tracesNeedTheirFeatures where read := observe traceRequests

/-- For UE level measurements without trace, the Trace Information has no Triggering Events and no List of Interfaces, so that both lengths are 0, but has the IP address of the Trace Collection Entity; the UE Level Measurements Configuration has Measurement Types and a Time Period. -/
abbrev measurementsOnlyHaveNoEvents : Rule TraceRequest where
  sources := [⟨"29.244", "5.15A.2"⟩, ⟨"29.244", "5.15A.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := ∃ c ∈ x.config, c.job = measurementsOnly
  demands x := (∃ t ∈ x.trace, t.events = 0 ∧ t.interfaces = 0 ∧ t.collector ∈ [4, 16]) ∧ ∃ c ∈ x.config, c.types ≠ [] ∧ c.period ≠ 0
  respected := { trace := some ⟨0, 0, 4⟩, config := some ⟨1, [1, 2], 60⟩, traces := 1, configs := 1, collectorUri := true, tracing := true, measuring := true, traceAnnounced := true, measurementsAnnounced := true }
  broken := { trace := some ⟨1, 0, 4⟩, config := some ⟨1, [1, 2], 60⟩, traces := 1, configs := 1, traceAnnounced := true, measurementsAnnounced := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementsOnlyHaveNoEvents.watch : Watch measurementsOnlyHaveNoEvents where read := observe traceRequests

/-- At most one trace session, and at most one UE level measurement, is activated for a PFCP session at a time. -/
abbrev oneTraceAtATime : Rule TraceRequest where
  sources := [⟨"29.244", "5.15"⟩, ⟨"29.244", "5.15A.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := 1 ≤ x.traces ∨ 1 ≤ x.configs
  demands x := x.traces ≤ 1 ∧ x.configs ≤ 1
  respected := { trace := some ⟨0, 0, 4⟩, config := some ⟨1, [1, 2], 60⟩, traces := 1, configs := 1, collectorUri := true, tracing := true, measuring := true, traceAnnounced := true, measurementsAnnounced := true }
  broken := { trace := some ⟨1, 1, 4⟩, traces := 2, traceAnnounced := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneTraceAtATime.watch : Watch oneTraceAtATime where read := observe traceRequests

/-- The CP function may activate a trace, UE level measurements, or both, when it establishes or modifies a PFCP session, if the UP function announced what that needs. -/
abbrev tracesMayBeActivated : Rule TraceRequest where
  sources := [⟨"29.244", "5.15"⟩, ⟨"29.244", "5.15A.2"⟩, ⟨"29.244", "5.15A.3"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.traceAnnounced = true ∨ x.measurementsAnnounced = true
  demands x := x.trace.isSome = true
  respected := { trace := some ⟨0, 0, 4⟩, config := some ⟨1, [1, 2], 60⟩, traces := 1, configs := 1, collectorUri := true, tracing := true, measuring := true, traceAnnounced := true, measurementsAnnounced := true }
  broken := { traceAnnounced := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tracesMayBeActivated.watch : Watch tracesMayBeActivated where read := observe traceRequests

/-- For Streaming based Reporting, the CP function may include the Trace Collection Entity URI too. -/
abbrev collectorUriMayBeIncluded : Rule TraceRequest where
  sources := [⟨"29.244", "5.15"⟩, ⟨"29.244", "5.15A.2"⟩, ⟨"29.244", "5.15A.3"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.trace.isSome = true
  demands x := x.collectorUri = true
  respected := { trace := some ⟨0, 0, 4⟩, config := some ⟨1, [1, 2], 60⟩, traces := 1, configs := 1, collectorUri := true, tracing := true, measuring := true, traceAnnounced := true, measurementsAnnounced := true }
  broken := { trace := some ⟨1, 1, 4⟩, traces := 1, traceAnnounced := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def collectorUriMayBeIncluded.watch : Watch collectorUriMayBeIncluded where read := observe traceRequests

/-- The CP function may deactivate what is under way in a PFCP Session Modification Request: the trace, the UE level measurements or both, with a Trace Information of null length. When both are under way, it may end the measurements and keep the trace, with a UE Level Measurements Configuration of null length; or end the trace and keep the measurements, with a Trace Information and a UE Level Measurements Configuration for UE level measurements only. -/
abbrev traceMayBeEnded : Rule TraceRequest where
  sources := [⟨"29.244", "5.15"⟩, ⟨"29.244", "5.15A.2"⟩, ⟨"29.244", "5.15A.3"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.modification = true ∧ (x.tracing = true ∨ x.measuring = true)
  demands x := x.traceEnds = true ∨ x.tracing = true ∧ x.measuring = true ∧ (x.configEnds = true ∨ x.trace.isSome = true ∧ ∃ c ∈ x.config, c.job = measurementsOnly)
  respected := { trace := some ⟨0, 0, 4⟩, config := some ⟨1, [1, 2], 60⟩, traces := 1, configs := 1, collectorUri := true, tracing := true, measuring := true, traceAnnounced := true, measurementsAnnounced := true }
  broken := { tracing := true, traceAnnounced := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceMayBeEnded.watch : Watch traceMayBeEnded where read := observe traceRequests

/-- The answer to a request with a Trace Information or a UE Level Measurements Configuration, when the UP function announced all the features that it needs.
From: 29.244 5.15A.1
Differs: FiveG.Pfcp.PreparationAnswered, the answer to a message of the association -/
structure TraceAnswered where
  cause : Nat
deriving DecidableEq
def tracesAnswered (s : PfcpStep) : List TraceAnswered := match s.happens with
  | .passes r (some q) => if !isRequest q.message then [] else
    let l := q.message.all; let config := (l.first 353).filter fun o => !o.isEmpty
    let has (f : UpFeature) := (s.before.upAnnounces q.source q.target f).getD false
    let enough : Bool := match config with
      | some o => has .ueMeasurements && ((readConfig o).job == measurementsOnly || has .trace)
      | none => (l.first 353).isSome && has .ueMeasurements || (l.first 152).isSome && (has .trace || has .ueMeasurements && (l.first 152).any (·.isEmpty))
    if enough then r.message.cause.toList.map (⟨·⟩) else []
  | _ => []

/--  -/
abbrev announcedMeasurementsAreTaken : Rule TraceAnswered where
  sources := [⟨"29.244", "5.15A.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.cause ≠ 76
  respected := ⟨1⟩
  broken := ⟨76⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def announcedMeasurementsAreTaken.watch : Watch announcedMeasurementsAreTaken where read := observe tracesAnswered

/-- The QoS monitoring of some QoS flows that a request asks for in an SRR. `flows`: how many QFIs. `quantities`: 1 for the downlink packet delay, 2 for the uplink one, 3 for the round trip one. `periodic`: the Reporting Frequency has only periodic reporting. `period`: the Measurement Period, in seconds.
From: 29.244 5.15A.1 -/
structure FlowMonitoring where
  flows : Nat
  quantities : List Nat
  periodic : Bool
  period : Option Nat
deriving DecidableEq
/-- An SRR. `forUe`: its Reporting Control Information says that it is for UE level measurements (UELM).
From: 29.244 5.15A.1 -/
structure SrrSeen where
  forUe : Bool
  monitoring : List FlowMonitoring
deriving DecidableEq
def srrSeen (r : SessionRule) : SrrSeen :=
  ⟨r.elements.bit 389 1, (r.elements.contents 242).map fun o => let e := elementsOf o
    ⟨(e.contents 124).length, [1, 2, 3].filter (e.bit 243 ·), e.bit 244 2 && !e.bit 244 1, (e.first 64).map number⟩⟩
/-- The packet delay that a Measurement Type needs: the downlink one for 1 and 5, the uplink one for 2, 3 and 4, the round trip one for 6 to 9. -/
def quantityOf (type : Nat) : Nat := if type == 1 || type == 5 then 1 else if type ≤ 4 then 2 else 3

/-- The next request of a CP function for a PFCP session after it was asked to collect UE level measurements, or to stop. `types`, `seconds`: the Measurement Types and the time period asked for; `[]` to stop. `config`: the UE Level Measurements Configuration that the session has with this request. `created`: the SRRs that the request creates. `left`: the SRRs for UE level measurements that the session has with this request.
From: 29.244 5.15A.1 -/
structure MeasurementsWished where
  types : List Nat
  seconds : Nat := 0
  config : Option MeasurementConfig := none
  created : List SrrSeen := []
  left : Nat := 0
deriving DecidableEq
def measurementsWished (s : PfcpStep) : List MeasurementsWished := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else match (s.before.node m.source).measurementWish with
    | none => []
    | some (types, seconds) =>
      let l := m.message.all
      let c := ((s.before.contentFor m).map (·.changedBy l)).getD (contentFrom m.source m.target 0 0 l)
      let srrs (r : List SessionRule) := (r.filter (·.kind == 212)).map srrSeen
      [⟨types, seconds, ((c.own.first 353).map readConfig), srrs (rulesBy (·.create) l), ((srrs c.rules).filter (·.forUe)).length⟩]
  | _ => []

/-- When the CP function is asked to start collecting UE level measurements, it activates them in the UP function, with the Measurement Types and the time period asked for; when it is asked to stop, it deactivates them, and has the QoS monitoring for them stopped too. -/
abbrev measurementsAreActivatedOnRequest : Rule MeasurementsWished where
  sources := [⟨"29.244", "5.15A.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := if x.types = [] then x.config = none ∧ x.left = 0 else ∃ c ∈ x.config, (∀ t ∈ x.types, t ∈ c.types) ∧ c.period = x.seconds
  respected := ⟨[1, 2], 60, some ⟨1, [1, 2], 60⟩, [⟨true, [⟨1, [1, 2], true, some 30⟩]⟩], 1⟩
  broken := ⟨[], 0, some ⟨1, [1, 2], 60⟩, [], 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementsAreActivatedOnRequest.watch : Watch measurementsAreActivatedOnRequest where read := observe measurementsWished

/-- To activate UE level measurements, the CP function creates one new SRR, whose Reporting Control Information says that the measurements go to the trace collection entity, and which asks QoS monitoring for the QoS flows named by their QFIs: of the downlink, uplink or round trip packet delay as the measurements need, with periodic reporting and a Measurement Period not longer than the time period of the measurements. -/
abbrev measurementsGetTheirSrr : Rule MeasurementsWished where
  sources := [⟨"29.244", "5.15A.1"⟩, ⟨"29.244", "5.2.8.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.types ≠ []
  demands x := (x.created.filter (·.forUe)).length = 1 ∧ ∀ r ∈ x.created, r.forUe = true → r.monitoring ≠ [] ∧ (∀ f ∈ r.monitoring, 1 ≤ f.flows ∧ f.quantities ≠ [] ∧ f.periodic = true ∧ ∃ p ∈ f.period, p ≤ x.seconds) ∧
        ∀ t ∈ x.types, ∃ f ∈ r.monitoring, quantityOf t ∈ f.quantities
  respected := ⟨[1, 2], 60, some ⟨1, [1, 2], 60⟩, [⟨true, [⟨1, [1, 2], true, some 30⟩]⟩], 1⟩
  broken := ⟨[1, 2], 60, some ⟨1, [1, 2], 60⟩, [⟨true, [⟨1, [1, 2], true, some 90⟩]⟩], 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementsGetTheirSrr.watch : Watch measurementsGetTheirSrr where read := observe measurementsWished

/-- The UE level measurements that a UP function performs for a PFCP session. `requested`: the Measurement Types provisioned; `supported`: those that it supports. `monitored`: the packet delays that the SRRs for UE level measurements ask for: 1 downlink, 2 uplink, 3 round trip.
From: 29.244 5.15A.1, 29.244 5.15A.2 -/
structure MeasurementsPerformed where
  requested : List Nat
  supported : List Nat
  monitored : List Nat
  performed : List Nat
deriving DecidableEq
def measurementsPerformed (s : PfcpStep) : List MeasurementsPerformed := match s.happens with
  | .acts n (.measuresUe supported performed) => match (s.before.node n).lastReceived.bind s.before.contentAsked with
    | some c => [⟨(((c.own.first 353).map readConfig).map (·.types)).getD [], supported, (((c.rules.filter (·.kind == 212)).map srrSeen).filter (·.forUe)).flatMap fun r => r.monitoring.flatMap (·.quantities), performed⟩]
    | none => []
  | _ => []

/-- The UP function performs the UE level measurements requested while an SRR for UE level measurements with the QoS monitoring of the packet delay that they need is provisioned; until then it waits. It ignores the Measurement Types that it does not support. -/
abbrev measurementsNeedTheirSrr : Rule MeasurementsPerformed where
  sources := [⟨"29.244", "5.15A.1"⟩, ⟨"29.244", "5.15A.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := (∀ t ∈ x.requested, t ∈ x.supported ∧ quantityOf t ∈ x.monitored → t ∈ x.performed) ∧ ∀ t ∈ x.performed, t ∈ x.requested ∧ t ∈ x.supported ∧ quantityOf t ∈ x.monitored
  respected := ⟨[1, 2, 6], [1, 2], [1, 2], [1, 2]⟩
  broken := ⟨[1, 2, 6], [1, 2], [], [1, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementsNeedTheirSrr.watch : Watch measurementsNeedTheirSrr where read := observe measurementsPerformed

/-- Where the results of the QoS monitoring for UE level measurements go. `toCollector`: the UP function reports them, as UE level measurements, to the trace collection entity.
From: 29.244 5.15A.1 -/
structure MeasurementReported where
  toCollector : Bool
deriving DecidableEq
def measurementsReported (s : PfcpStep) : List MeasurementReported := match s.happens with
  | .acts _ (.did .reportsToCollector b) => [⟨b⟩]
  | _ => []

/-- The UP function reports the results of the QoS monitoring as UE level measurements to the trace collection entity, as TS 32.422 specifies. -/
abbrev measurementsGoToTheCollector : Rule MeasurementReported where
  sources := [⟨"29.244", "5.15A.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.toCollector = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measurementsGoToTheCollector.watch : Watch measurementsGoToTheCollector where read := observe measurementsReported

/-! ## Framed routes -/

/-- The PDRs that a request creates or whose PDI it updates. `framed`: a PDI has a Framed-Route, Framed-Routing or Framed-IPv6-Route. `announced`: the UP function announced FRRT. `ipSession`: whether the PDN Type says IPv4, IPv6 or IPv4v6, when the request has it.
From: 29.244 5.16 -/
structure FramedRequest where
  framed : Bool
  announced : Bool
  ipSession : Option Bool := none
deriving DecidableEq
def framedRequests (s : PfcpStep) : List FramedRequest := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else match s.before.upAnnounces m.source m.target .framedRouting with
    | none => []
    | some b =>
      let l := m.message.all
      let pdis := ((l.contents 1 ++ l.contents 9).filterMap fun o => (elementsOf o).first 2).map elementsOf
      if pdis.isEmpty then [] else [⟨pdis.any fun p => p.any fun e => [153, 154, 155].contains e.1, b, (l.first 113).map fun o => [1, 2, 3].contains ((o.getD 0 0).toNat % 8)⟩]
  | _ => []

/-- The CP function puts Framed-Route, Framed-Routing and Framed-IPv6-Route elements in PDRs only if the UPF announced FRRT, and only for PDN connections and PDU sessions of the types IPv4, IPv6 and IPv4v6, for which framed routing is defined. -/
abbrev framedRoutesNeedTheFeature : Rule FramedRequest where
  sources := [⟨"29.244", "5.16"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.framed = true
  demands x := x.announced = true ∧ x.ipSession ≠ some false
  respected := ⟨true, true, some true⟩
  broken := ⟨true, false, some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def framedRoutesNeedTheFeature.watch : Watch framedRoutesNeedTheFeature where read := observe framedRequests

/-- If the UPF announced FRRT, the CP function may describe the framed routes of the PDU session in the PDRs. -/
abbrev framedRoutesMayBeProvisioned : Rule FramedRequest where
  sources := [⟨"29.244", "5.16"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.announced = true
  demands x := x.framed = true
  respected := ⟨true, true, some true⟩
  broken := ⟨false, true, some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def framedRoutesMayBeProvisioned.watch : Watch framedRoutesMayBeProvisioned where read := observe framedRequests

/-- A range of IP addresses: the first octets of the address, and how many bits of it count.
From: 29.244 5.16 -/
structure RouteRange where
  address : Octets
  length : Nat
deriving DecidableEq
def bitsOf (o : Octets) : List Bool := o.flatMap fun b => (List.range 8).map fun i => b.toNat / 2 ^ (7 - i) % 2 == 1
def RouteRange.has (r : RouteRange) (a : Octets) : Bool := a.length == r.address.length && (bitsOf a).take r.length == (bitsOf r.address).take r.length
/-- Text cut at an octet: 46 is a dot, 47 a slash, 58 a colon, 32 a space. -/
def cutAt (sep : UInt8) (o : Octets) : List Octets := o.foldr (fun b l => if b == sep then [] :: l else match l with | a :: r => (b :: a) :: r | [] => [[b]]) [[]]
def readDecimal (o : Octets) : Option Nat := if o.isEmpty then none else o.foldl (fun n b => n.bind fun n => if 48 ≤ b && b ≤ 57 then some (n * 10 + (b.toNat - 48)) else none) (some 0)
def readHex (o : Octets) : Nat := o.foldl (fun n b => n * 16 + (if b ≤ 57 then b.toNat - 48 else (b.toNat - 55) % 32)) 0
/-- An address as text, with dots for IPv4 and with colons for IPv6, where two colons stand for groups of zeros. -/
def readAddress (o : Octets) : Octets :=
  if o.contains 58 then
    let groups := cutAt 58 o
    let before := (groups.takeWhile (!·.isEmpty)); let after := (groups.reverse.takeWhile (!·.isEmpty)).reverse
    let pack (l : List Octets) := l.flatMap fun g => octets 2 (readHex g)
    if before.length == groups.length then pack groups else pack before ++ List.replicate (16 - 2 * (before.length + after.length)) 0 ++ pack after
  else (cutAt 46 o).map fun p => ((readDecimal p).getD 0).toUInt8
/-- The prefix with which the text of a Framed-Route or a Framed-IPv6-Route starts, when it gives its length. -/
def readRoute (o : Octets) : Option RouteRange := match cutAt 47 ((cutAt 32 o).head?.getD []) with
  | [a, n] => (readDecimal n).map (⟨readAddress a, ·⟩)
  | _ => none

/-- A packet that a UP function compares with the framed routes of a PDR. `matched`: it finds that the packet matches them.
From: 29.244 5.16 -/
structure RouteCompared where
  uplink : Bool
  routes : List RouteRange
  source : Octets
  destination : Octets
  matched : Bool
deriving DecidableEq
def routesCompared (s : PfcpStep) : List RouteCompared := match s.happens with
  | .acts n (.matchesRoutes x) => match (s.before.node n).lastReceived.bind s.before.contentAsked with
    | some c => match ruleWith c.rules 1 x.pdr with
      | some p => let l := detection c.rules p; let routes := (l.contents 153 ++ l.contents 155).map readRoute
        if routes.isEmpty || routes.any (·.isNone) then [] else [⟨x.uplink, routes.filterMap id, x.source, x.destination, x.matched⟩]
      | none => []
    | none => []
  | _ => []

/-- The UP function matches the source IP address of the packets with the Framed-Route and Framed-IPv6-Route elements of an uplink PDR, and their destination IP address with those of a downlink PDR. -/
abbrev framedRoutesAreMatched : Rule RouteCompared where
  sources := [⟨"29.244", "5.16"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.matched = x.routes.any (·.has (if x.uplink = true then x.source else x.destination))
  respected := ⟨true, [⟨[192, 168, 4, 0], 24⟩], [192, 168, 4, 9], [8, 8, 8, 8], true⟩
  broken := ⟨true, [⟨[192, 168, 4, 0], 24⟩], [192, 168, 5, 9], [192, 168, 4, 9], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def framedRoutesAreMatched.watch : Watch framedRoutesAreMatched where read := observe routesCompared

/-! ## Pre-defined PDRs -/

/-- A PDR of a request that activates or deactivates pre-defined PDRs, or groups of them, as it is with this request. `activated`, `deactivated`: the names. `configured`: those configured in the UP function. `had`: those active for the PDR before. `announced`: the UP function announced ADPDP.
`endpoint`: the PDR has a Local F-TEID, a UE IP Address or a Traffic Endpoint ID; `precedence`: a Precedence; `more`: a QFI, FAR, URR or QER. `others`: the request says something else of the PDR than these names.
From: 29.244 5.19 -/
structure PredefinedRequest where
  activated : List Octets := []
  deactivated : List Octets := []
  configured : List Octets := []
  had : List Octets := []
  announced : Bool := false
  endpoint : Bool := false
  precedence : Bool := false
  more : Bool := false
  others : Bool := false
deriving DecidableEq
def predefinedRequests (s : PfcpStep) : List PredefinedRequest := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else match (s.before.node m.target).predefined, s.before.upAnnounces m.source m.target .predefinedPdrs with
    | some names, some b =>
      let l := m.message.all; let old := ((s.before.contentFor m).map (·.rules)).getD []
      let rules := rulesAfter old l
      ((rulesBy (·.create) l ++ rulesBy (·.update) l).filter (·.kind == 1)).filterMap fun p => (ruleWith rules 1 p.id).map fun r =>
        let d := detection rules r
        ⟨p.elements.contents 106, p.elements.contents 107, names, ((ruleWith old 1 p.id).map fun o => o.elements.contents 106).getD [], b, d.any fun e => [21, 93, 131].contains e.1, (r.elements.first 29).isSome,
          (d.first 124).isSome || r.elements.any fun e => [108, 81, 109].contains e.1, p.elements.any fun e => e.1 != 106 && e.1 != 107⟩
    | _, _ => []
  | _ => []

/-- The CP function activates and deactivates pre-defined PDRs only if the ADPDP feature is supported. -/
abbrev predefinedPdrsNeedTheFeature : Rule PredefinedRequest where
  sources := [⟨"29.244", "5.19"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.activated ≠ [] ∨ x.deactivated ≠ []
  demands x := x.announced = true
  respected := ⟨[[1]], [[2]], [[1], [2]], [[2]], true, true, true, true, true⟩
  broken := ⟨[[1]], [], [[1], [2]], [], false, true, true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedPdrsNeedTheFeature.watch : Watch predefinedPdrsNeedTheFeature where read := observe predefinedRequests

/--  -/
abbrev predefinedPdrsAreConfiguredFirst : Rule PredefinedRequest where
  sources := [⟨"29.244", "5.19"⟩]
  strength := .must
  actors := ["CP function", "UP function", "SMF"]
  applies x := x.activated ≠ []
  demands x := ∀ n ∈ x.activated, n ∈ x.configured
  respected := ⟨[[1]], [[2]], [[1], [2]], [[2]], true, true, true, true, true⟩
  broken := ⟨[[3]], [], [[1], [2]], [], true, true, true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedPdrsAreConfiguredFirst.watch : Watch predefinedPdrsAreConfiguredFirst where read := observe predefinedRequests

/--  -/
abbrev activationHasEndpointAndPrecedence : Rule PredefinedRequest where
  sources := [⟨"29.244", "5.19"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.activated ≠ []
  demands x := x.endpoint = true ∧ x.precedence = true
  respected := ⟨[[1]], [[2]], [[1], [2]], [[2]], true, true, true, true, true⟩
  broken := ⟨[[1]], [], [[1], [2]], [], true, true, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationHasEndpointAndPrecedence.watch : Watch activationHasEndpointAndPrecedence where read := observe predefinedRequests

/-- In an establishment or a modification, the CP function is free to turn on pre-defined PDRs of the session, one or several, if ADPDP is supported on both sides. -/
abbrev predefinedPdrsMayBeActivated : Rule PredefinedRequest where
  sources := [⟨"29.244", "5.19"⟩, ⟨"29.244", "5.4.9"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.announced = true
  demands x := x.activated ≠ []
  respected := ⟨[[1]], [[2]], [[1], [2]], [[2]], true, true, true, true, true⟩
  broken := ⟨[], [], [[1], [2]], [], true, true, true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedPdrsMayBeActivated.watch : Watch predefinedPdrsMayBeActivated where read := observe predefinedRequests

/--  -/
abbrev activationMayBringMore : Rule PredefinedRequest where
  sources := [⟨"29.244", "5.19"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.activated ≠ []
  demands x := x.more = true
  respected := ⟨[[1]], [[2]], [[1], [2]], [[2]], true, true, true, true, true⟩
  broken := ⟨[[1]], [], [[1], [2]], [], true, true, true, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationMayBringMore.watch : Watch activationMayBringMore where read := observe predefinedRequests

/-- The CP function may update the use of the pre-defined PDRs that are active in a PFCP session, by activating others, by deactivating some, or by updating the parameters provisioned in the PDR, in a PFCP Session Modification Request. -/
abbrev predefinedPdrsMayBeChanged : Rule PredefinedRequest where
  sources := [⟨"29.244", "5.19"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.announced = true ∧ x.had ≠ []
  demands x := x.activated ≠ [] ∨ x.deactivated ≠ [] ∨ x.others = true
  respected := ⟨[[1]], [[2]], [[1], [2]], [[2]], true, true, true, true, true⟩
  broken := ⟨[], [], [[1], [2]], [[2]], true, true, true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedPdrsMayBeChanged.watch : Watch predefinedPdrsMayBeChanged where read := observe predefinedRequests

def predefinedMatches (s : PfcpStep) : List PredefinedMatch := match s.happens with
  | .acts _ (.matchesPredefined x) => [x]
  | _ => []

/--  -/
abbrev packetMatchesAPredefinedPdr : Rule PredefinedMatch where
  sources := [⟨"29.244", "5.19"⟩, ⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.matched = (x.endpoint && x.qfi.getD true && x.predefined)
  respected := ⟨true, some true, true, true⟩
  broken := ⟨true, some false, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetMatchesAPredefinedPdr.watch : Watch packetMatchesAPredefinedPdr where read := observe predefinedMatches

def predefinedUses (s : PfcpStep) : List PredefinedUse := match s.happens with
  | .acts _ (.appliesPredefined x) => [x]
  | _ => []

/-- To the packets that match a pre-defined PDR, the UP function applies the FAR provisioned with the PDR instead of the one of the pre-defined PDR, if there is one; and the URRs and QERs provisioned in addition to those of the pre-defined PDR. -/
abbrev provisionedRulesCompleteThePredefined : Rule PredefinedUse where
  sources := [⟨"29.244", "5.19"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.appliedFar = x.far.or x.ownFar ∧ (∀ r ∈ x.others ++ x.ownOthers, r ∈ x.applied) ∧ ∀ r ∈ x.applied, r ∈ x.others ++ x.ownOthers
  respected := ⟨some 1, some 9, [2], [8], some 1, [2, 8]⟩
  broken := ⟨some 1, some 9, [2], [8], some 9, [2, 8]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def provisionedRulesCompleteThePredefined.watch : Watch provisionedRulesCompleteThePredefined where read := observe predefinedUses

end FiveG.Pfcp
