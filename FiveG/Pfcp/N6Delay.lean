import FiveG.Pfcp.FeatureReading

/-! The measurement of the N6 delay: 29.244 5.33.8. The elements of the control information and of the reports are in the tables of `NodeTables.lean`; the rules on the time of the reports also hold for the monitoring of QoS flows, 5.39, and for the traffic parameters, 5.37.3. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 5.33.8.2 Asking for measurements -/

/-- What an SMF can ask with the N6 Delay Measurement Control Information elements of a message. `measures`: some measurements. `severalInstances`: measurements towards several endpoints, with several elements. `immediateAlone`, `immediateToo`: an immediate report, alone or with periodic or event triggered ones. `changes`: another content for an instance that exists; `adds`: a new instance; `stopsOne`: the end of one, by its ID alone; `stopsAll`: the end of all, with an element of null length.
From: 29.244 5.33.8.2 -/
inductive DelayWish where
  | measures
  | severalInstances
  | immediateAlone
  | immediateToo
  | changes
  | adds
  | stopsOne
  | stopsAll
deriving DecidableEq
/-- A message of the SMF that can carry N6 Delay Measurement Control Information: a PFCP Association Setup Request or Response, or an Association Update Request. `updates`: it is the last one. `known`: the UPF announced UN6DM; `none`: nothing is known of it yet. `before`: the IDs of the instances that the message of the SMF before this one gave. `asked`: the elements.
From: 29.244 5.33.8.2 -/
structure DelayAsked where
  wish : DelayWish
  updates : Bool := false
  known : Option Bool := some true
  before : List Octets := []
  asked : List Elements
deriving DecidableEq
def DelayWish.all : List DelayWish := [.measures, .severalInstances, .immediateAlone, .immediateToo, .changes, .adds, .stopsOne, .stopsAll]
def onlyItsId (l : Elements) : Bool := l.has 377 && l.all (·.1 == 377)
def DelayAsked.taken (x : DelayAsked) : Bool :=
  let full := x.asked.filter fun l => !l.isEmpty && !onlyItsId l
  let known (l : Elements) : Bool := (l.first 377).any x.before.contains
  match x.wish with
  | .measures => !full.isEmpty | .severalInstances => 2 ≤ full.length
  | .immediateAlone => full.any fun l => l.bit 375 3 && !l.bit 375 1 && !l.bit 375 2
  | .immediateToo => full.any fun l => l.bit 375 3 && (l.bit 375 1 || l.bit 375 2)
  | .changes => full.any known | .adds => full.any (!known ·)
  | .stopsOne => x.asked.any onlyItsId | .stopsAll => x.asked.any (·.isEmpty)
def n6DelaysAsked (s : PfcpStep) : List DelayAsked := match s.happens with
  | .passes m _ =>
    if s.before.side m.source m.target != some .cp || !(m.message.is .associationSetupRequest || m.message.is .associationSetupResponse && m.message.accepts || m.message.is .associationUpdateRequest) then [] else
      let asked := (m.message.all.contents 355).map elementsOf
      let held := ((s.before.toldBy m.source m.target).controls.get? 355).getD []
      let up := s.before.toldBy m.target m.source
      DelayWish.all.map fun w => ⟨w, m.message.is .associationUpdateRequest, up.features.map (upHas · .n6DelayMeasurement), held.filterMap fun o => (elementsOf o).first 377, asked⟩
  | _ => []

/-- Towards a UPF that is known to support it, the SMF may ask for measurements of the N6 delay, in a PFCP Association Setup Request or Response or an Association Update Request: with one or several elements, and with an immediate report, alone or beside the others. In an Association Update Request it may change an instance, add one, stop one by its ID alone, or stop all with an element of null length. -/
abbrev delayMayBeMeasured : Rule DelayAsked where
  sources := [⟨"29.244", "5.33.8.2"⟩, ⟨"23.501", "5.8.2.23"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.known = some true ∧ (x.wish ∈ [.changes, .adds, .stopsOne, .stopsAll] → x.updates = true) ∧ (x.wish ∈ [.changes, .stopsOne] → x.before ≠ [])
  demands x := x.taken = true
  respected := { wish := .measures, updates := true, asked := [[(377, [0, 1]), (375, [1])]] }
  broken := { wish := .stopsAll, updates := true, asked := [[(377, [0, 1]), (375, [1])]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayMayBeMeasured.watch : Watch delayMayBeMeasured where read := observe n6DelaysAsked

/-- The SMF asks for measurements of the N6 delay only if the UPF is known to support them; in a PFCP Association Setup Request, the messages before may not tell it. -/
abbrev delayNeedsTheFeature : Rule DelayAsked where
  sources := [⟨"29.244", "5.33.8.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.taken = true
  demands x := x.known ≠ some false
  respected := { wish := .measures, updates := true, asked := [[(377, [0, 1]), (375, [1])]] }
  broken := { wish := .measures, updates := true, known := some false, asked := [[(377, [0, 1]), (375, [1])]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayNeedsTheFeature.watch : Watch delayNeedsTheFeature where read := observe n6DelaysAsked

/-- One N6 Delay Measurement Control Information does not ask for both periodic and event triggered reports. -/
abbrev reportingTypesExclude : Rule DelayAsked where
  sources := [⟨"29.244", "5.33.8.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.taken = true
  demands x := ∀ l ∈ x.asked, ¬(l.bit 375 1 = true ∧ l.bit 375 2 = true)
  respected := { wish := .measures, updates := true, asked := [[(377, [0, 1]), (375, [1])]] }
  broken := { wish := .measures, updates := true, asked := [[(377, [0, 1]), (375, [3])]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportingTypesExclude.watch : Watch reportingTypesExclude where read := observe n6DelaysAsked

/-! ## 5.33.8.2, 5.39.2, 5.41.2 What a UPF holds after an update -/

/-- An instance after a new content came for it. `elementwise`: element by element, where a null length deletes; otherwise as a whole. -/
def changedInstance (elementwise : Bool) (old new : Elements) : Elements := if elementwise then replaced old new else new
/-- What the instances of a UPF are to be after an update. -/
def InstanceUpdate.expected (x : InstanceUpdate) : List (Nat × Elements) :=
  let read (l : List (Nat × Octets)) : List (Nat × Elements) := l.map fun e => (e.1, elementsOf e.2)
  let old := read x.before; let new := read x.received
  if x.kind = .qosMonitoring then new
  else if x.allDeleted then []
  else (old.filterMap fun e => match new.find? (·.1 == e.1) with
      | none => some e
      | some n => if n.2.isEmpty then none else some (e.1, changedInstance (x.kind = .headerRule) e.2 n.2)) ++ new.filter fun n => !n.2.isEmpty && !old.any (·.1 == n.1)
def instanceUpdates (s : PfcpStep) : List InstanceUpdate := match s.happens with | .acts _ (.updatesInstances x) => [x] | _ => []

/-- After an update, a UPF keeps unchanged the instances that it does not name: of N6 Delay Measurement Control Information, of Header Handling Control Rules, and in these of the control information and the reporting control information. An instance named with its ID alone is gone, and an element of null length takes away all of them. A new content replaces the whole instance; in a Header Handling Control Rule, it replaces the elements that it has, and the rest stays. For the QoS monitoring in an SRR, the list received takes the place of the earlier one. -/
abbrev instancesFollowTheUpdate : Rule InstanceUpdate where
  sources := [⟨"29.244", "5.33.8.2"⟩, ⟨"29.244", "5.39.2"⟩, ⟨"29.244", "5.41.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.after.map (fun e => (e.1, elementsOf e.2)) = x.expected
  respected := { kind := .n6Delay, before := [(1, ie 375 [1]), (2, ie 375 [4])], received := [(1, ie 375 [2])], after := [(1, ie 375 [2]), (2, ie 375 [4])] }
  broken := { kind := .n6Delay, before := [(1, ie 375 [1]), (2, ie 375 [4])], received := [(1, ie 375 [2])], after := [(1, ie 375 [2])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instancesFollowTheUpdate.watch : Watch instancesFollowTheUpdate where read := observe instanceUpdates

/-! ## 5.33.8.2, 5.33.8.3 What the UPF does -/

/-- What the rule below is about, and when. -/
def n6DelayIsMeasuredAsAsked.table : List (RuleDeed × List Circumstance) := [(.measuresTheN6Delay, [.delayAsked]), (.takesOwampRoles, [.owampUsed]), (.takesTwampRoles, [.twampUsed]), (.takesTheStampRole, [.stampUsed]), (.sendsNodeReports, [.delayMeasured]), (.reportsOneWayDelays, [.delayMeasured]), (.reportsTheDelayFailure, [.endpointUnreachable]), (.sendsNodeReports, [.measuresAgain])]
/-- The UPF performs the measurements of the N6 delay that are asked for, with a protocol of the endpoint and in the roles of the sending side for this protocol. It sends the results to the SMF in PFCP Node Report Requests, as delays of one way. When it cannot measure towards an endpoint, it reports the failure; when it can again, it sends a report as soon as it has measured. -/
abbrev n6DelayIsMeasuredAsAsked : Rule (Handling [.measuresTheN6Delay, .takesOwampRoles, .takesTwampRoles, .takesTheStampRole, .sendsNodeReports, .reportsOneWayDelays, .reportsTheDelayFailure]) where
  sources := [⟨"29.244", "5.33.8.2"⟩, ⟨"29.244", "5.33.8.3"⟩, ⟨"23.501", "5.8.2.23"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due n6DelayIsMeasuredAsAsked.table = true
  demands x := x.done = true
  respected := ⟨.measuresTheN6Delay, [.delayAsked], true⟩
  broken := ⟨.sendsNodeReports, [.measuresAgain], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n6DelayIsMeasuredAsAsked.watch : Watch n6DelayIsMeasuredAsAsked where read := observe (handlings [.measuresTheN6Delay, .takesOwampRoles, .takesTwampRoles, .takesTheStampRole, .sendsNodeReports, .reportsOneWayDelays, .reportsTheDelayFailure])

/-- When the SMF stops one instance or all of them, the UPF stops the measurements of the N6 delay for them. -/
abbrev stoppedDelaysAreNotMeasured : Rule (Handling [.goesOnMeasuringTheN6Delay]) where
  sources := [⟨"29.244", "5.33.8.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := .delayStopped ∈ x.known
  demands x := x.done = false
  respected := ⟨.goesOnMeasuringTheN6Delay, [.delayStopped], false⟩
  broken := ⟨.goesOnMeasuringTheN6Delay, [.delayStopped], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stoppedDelaysAreNotMeasured.watch : Watch stoppedDelaysAreNotMeasured where read := observe (handlings [.goesOnMeasuringTheN6Delay])

/-- After it reported a failure, the UPF goes on trying to measure towards the endpoint, until the SMF tells it to stop. -/
abbrev delayShouldBeTriedAgain : Rule (Handling [.triesAgain]) where
  sources := [⟨"29.244", "5.33.8.3"⟩]
  strength := .should
  actors := ["UPF", "UP function"]
  applies x := .failureReported ∈ x.known
  demands x := x.done = true
  respected := ⟨.triesAgain, [.failureReported], true⟩
  broken := ⟨.triesAgain, [.failureReported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delayShouldBeTriedAgain.watch : Watch delayShouldBeTriedAgain where read := observe (handlings [.triesAgain])

/-! ## 5.33.8.3, 5.37.3, 5.39.2, 5.39.3 The time of the reports -/

/-- What the rule below is about, and when. -/
def resultsAreReportedInTime.table : List (RuleDeed × List Circumstance) := [(.reportsResults, [.immediateReport]), (.reportsResults, [.periodOver]), (.reportsResults, [.thresholdMet]), (.reportsTheLastResults, [.waitOver, .metDuringTheWait])]
/-- The UPF sends the results of its measurements of the N6 delay as soon as it has them, if this was asked for. For the N6 delay, the traffic parameters and the QoS monitoring, it reports at the end of each Measurement Period, or when a result reaches its threshold; and if this happened during the Minimum Wait Time, it reports the most recent results as soon as this time is over. Then it goes on in the same way. -/
abbrev resultsAreReportedInTime : Rule (Handling [.reportsResults, .reportsTheLastResults]) where
  sources := [⟨"29.244", "5.33.8.3"⟩, ⟨"29.244", "5.37.3"⟩, ⟨"29.244", "5.39.2"⟩, ⟨"29.244", "5.39.3.3"⟩, ⟨"29.244", "5.39.3.4"⟩, ⟨"23.501", "5.8.2.23"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due resultsAreReportedInTime.table = true
  demands x := x.done = true
  respected := ⟨.reportsResults, [.immediateReport], true⟩
  broken := ⟨.reportsTheLastResults, [.waitOver, .metDuringTheWait], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resultsAreReportedInTime.watch : Watch resultsAreReportedInTime where read := observe (handlings [.reportsResults, .reportsTheLastResults])

/-- The UPF sends no other event triggered report for the same measurement during the Minimum Wait Time. -/
abbrev noReportDuringTheWait : Rule (Handling [.reportsResults]) where
  sources := [⟨"29.244", "5.33.8.3"⟩, ⟨"29.244", "5.39.2"⟩]
  strength := .should
  actors := ["UPF", "UP function"]
  applies x := .waitRunning ∈ x.known
  demands x := x.done = false
  respected := ⟨.reportsResults, [.waitRunning], false⟩
  broken := ⟨.reportsResults, [.waitRunning], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReportDuringTheWait.watch : Watch noReportDuringTheWait where read := observe (handlings [.reportsResults])

end FiveG.Pfcp
