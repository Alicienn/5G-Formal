import FiveG.Pfcp.Association

/-! The PFCP Node Report and the PFCP Session Set Modification: what is reported, and to whom (29.244 6.2.9, 7.4.4.1.2, 7.4.7). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-- What a clock drift report tells of an external time domain.
From: 29.244 7.4.4.1.2, 29.244 7.4.5.1.4 -/
inductive DriftMeasure where
  | timeOffset
  | cumulativeRateRatio
deriving DecidableEq
/-- A clock drift measurement that a UPF reports, the previous one that it reported for the same time domain, and the threshold that the SMF gave: in nanoseconds for the time offset, as a cumulativeRateRatio of IEEE 802.1AS otherwise.
From: 29.244 7.4.4.1.2 -/
structure DriftReport where
  measure : DriftMeasure
  threshold : Int
  previous : Int
  now : Int
deriving DecidableEq
/-- A signed number in two's complement. -/
def signed (o : Octets) : Int := let n := number o; if n < 256 ^ o.length / 2 then n else (n : Int) - 256 ^ o.length
/-- The IE types: of the threshold, and of the measurement; the number of octets. -/
def DriftMeasure.types : DriftMeasure → Nat × Nat × Nat | .timeOffset => (207, 209, 8) | .cumulativeRateRatio => (208, 210, 4)
def driftReports (s : PfcpStep) : List DriftReport := match s.happens with
  | .passes m _ => if !m.message.is .nodeReportRequest then [] else
    let controls := (((s.before.toldBy m.target m.source).controls.get? 203).getD []).map elementsOf
    (m.message.all.contents 205).flatMap fun o =>
      let e := elementsOf o; let domain := (e.first 206).getD []
      let old := ((s.before.toldBy m.source m.target).drift.get? (keyOfOctets domain)).getD []
      let control := (controls.find? fun c => (c.contents 206).contains domain).or (controls.find? fun c => (c.contents 206).isEmpty)
      [DriftMeasure.timeOffset, .cumulativeRateRatio].filterMap fun k =>
        let (limit, value, size) := k.types
        match control.bind (·.first limit), old.first value, e.first value with
        | some l, some a, some b => some ⟨k, signed (l.take size), signed (a.take size), signed (b.take size)⟩
        | _, _, _ => none
  | _ => []

/-- The time offset, or the cumulative rateRatio, is reported only when it exceeds its threshold compared to the previous report. -/
abbrev driftIsReportedBeyondItsThreshold : Rule DriftReport where
  sources := [⟨"29.244", "7.4.4.1.2"⟩, ⟨"29.244", "5.26.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.threshold < x.now - x.previous ∨ x.threshold < x.previous - x.now
  respected := ⟨.timeOffset, 100, 50, -51⟩
  broken := ⟨.timeOffset, 100, 50, 150⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def driftIsReportedBeyondItsThreshold.watch : Watch driftIsReportedBeyondItsThreshold where read := observe driftReports

/-- A PFCP Session Set Modification Request, and whether the UP function had announced the RESPS feature.
From: 29.244 7.4.7.1 -/
structure SetModification where
  restorationAnnounced : Bool
deriving DecidableEq
def setModifications (s : PfcpStep) : List SetModification := match s.happens with
  | .passes m _ => if m.message.is .sessionSetModificationRequest then (s.before.upAnnounces m.source m.target .sessionRestoration).toList.map fun b => ⟨b⟩ else []
  | _ => []

/-- The Session Set Modification is performed only if the UP function indicated support of the RESPS feature. -/
abbrev setModificationNeedsTheFeature : Rule SetModification where
  sources := [⟨"29.244", "7.4.7.1"⟩, ⟨"29.244", "5.22.4"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.restorationAnnounced = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setModificationNeedsTheFeature.watch : Watch setModificationNeedsTheFeature where read := observe setModifications

/-- A PFCP Session Report Request for a session that a PFCP Session Change Info names. `csids`, `groups`, `cpAddresses`: what it names. `alternative`: the addresses that it gives. `sessionCsids`, `sessionGroups`, `sessionCpAddress`: what the UP function knows of the session. `address`: where the report goes.
From: 29.244 7.4.7.1 -/
structure ReportMoved where
  csids : List Octets := []
  groups : List Octets := []
  cpAddresses : List Octets := []
  alternative : List Octets
  sessionCsids : List Octets := []
  sessionGroups : List Octets := []
  sessionCpAddress : Octets := []
  address : Octets
deriving DecidableEq
def ReportMoved.concerned (x : ReportMoved) : Bool := x.sessionCsids.any x.csids.contains || x.sessionGroups.any x.groups.contains || x.cpAddresses.contains x.sessionCpAddress
def reportsMoved (s : PfcpStep) : List ReportMoved := match s.happens with
  | .acts n (.reportsTo id a) => match (s.before.node n).sessions.get? id with
    | none => []
    | some y => (((s.before.node n).changes.map fun l => ({
        csids := l.contents 65, groups := l.contents 291, cpAddresses := (l.contents 292).flatMap addressesIn, alternative := (l.contents 178).flatMap addressesIn
        sessionCsids := y.csids, sessionGroups := y.groups, sessionCpAddress := y.cpAddress, address := a } : ReportMoved)).find? (·.concerned)).toList
  | _ => []

/-- For the sessions that a PFCP Session Change Info names by FQ-CSID, by Group Id or by the CP IP address in their F-SEID, the UP function sends the subsequent PFCP Session Report Requests to the alternative IP address that it gives. -/
abbrev reportsGoToTheAlternative : Rule ReportMoved where
  sources := [⟨"29.244", "7.4.7.1"⟩, ⟨"29.244", "5.22.4"⟩, ⟨"23.527", "4.7.3"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.concerned = true
  demands x := x.address ∈ x.alternative
  respected := { groups := [[7]], alternative := [[10, 0, 0, 9]], sessionGroups := [[7]], address := [10, 0, 0, 9] }
  broken := { groups := [[7]], alternative := [[10, 0, 0, 9]], sessionGroups := [[7]], address := [10, 0, 0, 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsGoToTheAlternative.watch : Watch reportsGoToTheAlternative where read := observe reportsMoved

end FiveG.Pfcp
